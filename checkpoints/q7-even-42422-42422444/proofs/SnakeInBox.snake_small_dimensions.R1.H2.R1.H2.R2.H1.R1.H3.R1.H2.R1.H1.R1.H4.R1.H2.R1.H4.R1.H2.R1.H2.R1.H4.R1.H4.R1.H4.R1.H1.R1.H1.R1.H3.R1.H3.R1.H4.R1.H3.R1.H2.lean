import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s40403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 864779649745649808) (lf 128650914381848) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 140200686117047) (lf 1035953265466703944) (lf 140200686117047) (lf 140200686117047)) (node (lf 127008828350631) (lf 6494001593950499291158) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 9371981903129110954012) (lf 12416508041) (lf 12416508041)) (node (lf 56630151012419) (lf 1144042956669141088) (lf 56630151012419) (lf 56630151012419)) (node (lf 110621361578709332567638062) (lf 7453250305681208459296) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 9731940489) (lf 100060658843659) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 8412580087702768582708) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 855785093397463048) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 936839988938145830) (lf 2023655) (lf 2023655))) (node (node (lf 14698143899) (lf 1080990363466727526) (lf 14698143899) (lf 14698143899)) (node (lf 34638307680279) (lf 9371927874227233570870) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825498701903) (lf 855785093665898508) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 1071961172301643838) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 8486313007608072929308) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421881) (lf 1026940568519524428) (lf 106115691421881) (lf 106115691421881)) (node (lf 66527500755017) (lf 1071957876451164182) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000833945388945089052676) (lf 125353386082328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994736873683535806474) (lf 864785691555921964) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535120437257) (lf 1144046255204139120) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485231) (lf 7305793446681575456800) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403094675) (lf 1144019866924613643) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 98964100186164) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843385361) (lf 7453376393276635529224) (lf 62127843385361) (lf 62127843385361)) (node (lf 141304358953199) (lf 909828291610361904) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 86322065875085) (lf 94564442800152) (lf 86322065875085) (lf 86322065875085)) (node (lf 7010591510958326464662) (lf 981890277923422272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338129) (lf 936825695286984716) (lf 6510338129) (lf 6510338129)) (node (lf 3211553) (lf 8781587038866296668234) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 85768350007324) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595545760) (lf 1144039658134208588) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407411962059) (lf 6051252716781923729434) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385035) (lf 1026906483658555403) (lf 385035) (lf 385035)) (node (lf 1351106279510458380) (lf 8412697176895033917484) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1053962173196812426) (lf 7231799291609604079624) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792259289136) (lf 7453277329477995986980) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12147990677) (lf 128649974611975) (lf 12147990677) (lf 12147990677)) (node (lf 12953460881) (lf 9371972909123995729972) (lf 12953460881) (lf 12953460881)) (node (lf 2023647) (lf 6493920523659648335884) (lf 2023647) (lf 2023647)) (node (lf 3195139) (lf 891817192172601406) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 119852807815192) (lf 4228112411) (lf 4228112411)) (node (lf 104466222563498) (lf 8486484164185122619456) (lf 104466222563498) (lf 104466222563498)) (node (lf 15772475619) (lf 7453250299084138692628) (lf 15772475619) (lf 15772475619)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 8412697168098940895260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 8486529214475047567450) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 891813891624452122) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 864790088797028363) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 8855491092258906521644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376005711) (lf 7453223270889304653832) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 891813892429758502) (lf 679987) (lf 679987))) (node (node (lf 18143619768329) (lf 125351037239307) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466515) (lf 1053942375476953142) (lf 1466515) (lf 1466515)) (node (lf 12765570287405265141786) (lf 7453178237092054122508) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 111063023288394) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 1053962166686400536) (lf 1318945) (lf 1318945)) (node (lf 35738356211759) (lf 128649974612040) (lf 35738356211759) (lf 35738356211759)) (node (lf 125909316706469) (lf 909808495569223700) (lf 125909316706469) (lf 125909316706469)) (lf 3408183)))) (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 105563922088080) (lf 774704902646890524) (lf 105563922088080) (lf 105563922088080)) (node (lf 12819292319) (lf 1144039658134208584) (lf 12819292319) (lf 12819292319)) (node (lf 135805189808295) (lf 6494019608349008805910) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 79174032212100) (lf 3441023) (lf 79174032212100) (lf 79174032212100)) (node (lf 12416589961) (lf 810742495758942252) (lf 12416589961) (lf 12416589961)) (node (lf 12027736546106338197510) (lf 8855473108646722584676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203907735787) (lf 792721502327144480) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805715081) (lf 1026920777309929483) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 1026919677798449204) (lf 12819226791) (lf 12819226791)) (node (lf 44535523156041) (lf 936849886690279432) (lf 44535523156041) (lf 44535523156041)) (node (lf 206716307161192) (lf 909828291207708714) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888236565) (lf 810733698323546136) (lf 18143888236565) (lf 18143888236565)) (node (lf 11437512780695877238806) (lf 1080963973644025910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913153249393756454942) (lf 101164465848332) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 936856481612562500) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 8412535038512355262492) (lf 15235113123) (lf 15235113123)) (node (lf 141300197744825) (lf 119854821228620) (lf 141300197744825) (lf 141300197744825)) (node (lf 66528037642313) (lf 7453367393773962166294) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95118293082253) (lf 819740897712504843) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 94564443029548) (lf 129204227498147) (lf 129204227498147)) (node (lf 12101532530700077006856) (lf 6493884492663606050824) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9372026984762366017710) (lf 7674737335355692335136) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013756563) (lf 9060483144) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 8486484157588052852788) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461298487312) (lf 8191264170624869285896) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140204310388927) (lf 7305793455477668479024) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103914386137229) (lf 98962489376792) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076653869361651826838) (lf 1053947873035092032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457250336) (lf 675621314945531924) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195173) (lf 1071971067906293840) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 1080949679992668188) (lf 15369347237) (lf 15369347237)) (node (lf 1597507) (lf 1144040757645852748) (lf 1597507) (lf 1597507)) (node (lf 1071986469458690250) (lf 8781370839695903424538) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647215) (lf 94567060308012) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 981879284820557868) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 675614717875765256) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057660081) (lf 7453367401470543560740) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 30238247673875) (lf 131950724382796) (lf 30238247673875) (lf 30238247673875)) (node (lf 8855301943827497320592) (lf 9372026952319524274228) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2023575) (lf 7305577262904345001996) (lf 2023575) (lf 2023575)) (node (lf 3318163) (lf 1071961177267748926) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 131948912115736) (lf 6375858207) (lf 6375858207)) (node (lf 104465551409306) (lf 105561170116672) (lf 104465551409306) (lf 104465551409306)) (node (lf 15772442787) (lf 855785094202769428) (lf 15772442787) (lf 15772442787)) (lf 3457325))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 1035913683048071196) (lf 11745419427) (lf 11745419427)) (node (lf 55530505183301) (lf 8855473103149164445786) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826572574823) (lf 7453376403172240179226) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7600842271574581133446) (lf 981883680853491723) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 819754093060210740) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 7453232278088559411208) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 101166210678822) (lf 1859763) (lf 1859763))) (node (node (lf 1261025489527685128) (lf 128649974775815) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 169328347856916) (lf 981884780365316150) (lf 169328347856916) (lf 169328347856916)) (node (lf 122060489179290) (lf 8781388846397831544844) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260685) (lf 130854232637544) (lf 3260685) (lf 3260685))) (node (node (lf 35736342732817) (lf 128649974775832) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823350956063) (lf 119853210615880) (lf 69823350956063) (lf 69823350956063)) (node (lf 125909249589412) (lf 7305604289999667413014) (lf 125909249589412) (lf 125909249589412)) (lf 3244351)))) (node (node (node (node (lf 548875) (lf 3457353) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 8412490002516081475612) (lf 2885984291) (lf 2885984291)) (node (lf 140200551833775) (lf 1144040757645852744) (lf 140200551833775) (lf 140200551833775)) (node (lf 1108012517094375590) (lf 7305703369191469744150) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 352267) (lf 85770966892568) (lf 352267) (lf 352267)) (node (lf 101166211170440) (lf 7084369473998944649260) (lf 101166211170440) (lf 101166211170440)) (node (lf 1035941177349128326) (lf 1080989262948466788) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192058063) (lf 891813892027105312) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14027071633) (lf 105558217064459) (lf 14027071633) (lf 14027071633)) (node (lf 35737416622125) (lf 98964100153396) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434569) (lf 7305766411889671651336) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105533) (lf 7453376411968333201450) (lf 2105533) (lf 2105533))) (node (node (lf 1946378261) (lf 1026906483658555416) (lf 1946378261) (lf 1946378261)) (node (lf 105015777091735) (lf 9371972910223507357750) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967070927) (lf 882782499758440460) (lf 14967070927) (lf 14967070927)) (node (lf 3162395) (lf 8191264204709729747014) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3244383) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 864776896805077020) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557171361) (lf 128649974775884) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030076604459) (lf 7674737329858134196246) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 774698310208405636) (lf 85767007469575) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8633859947400709554314) (lf 981879282807177260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291179273090748661770) (lf 828743704423596040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372022478413690945710) (lf 909815092638990368) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 29139004497941) (lf 119852807847947) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686383) (lf 1026919677798645812) (lf 16174686383) (lf 16174686383)) (node (lf 131955422773392) (lf 999873891047030792) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153061708849987774) (lf 7453376415266868084784) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 846763051944411276) (lf 100062001020952) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526455) (lf 981890277923455040) (lf 12953526455) (lf 12953526455)) (node (lf 6778806339) (lf 7453205263087864905748) (lf 6778806339) (lf 6778806339)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3441003) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 85768350040092) (lf 99517413499013) (lf 99517413499013)) (node (lf 5033746499) (lf 131949449314380) (lf 5033746499) (lf 5033746499)) (node (lf 1071985919098699946) (lf 7453232287984164061210) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302673) (lf 981879282806915083) (lf 1302673) (lf 1302673)) (node (lf 103915728511117) (lf 1080958476085887020) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448837) (lf 7453178234893030866952) (lf 5436448837) (lf 5436448837)) (node (lf 1085498367919390896) (lf 936838889426518052) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256632915856673923078) (lf 119853210615815) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12282405043) (lf 864791190456238134) (lf 12282405043) (lf 12282405043)) (node (lf 16577519767) (lf 666609717644263436) (lf 16577519767) (lf 16577519767)) (node (lf 3514795) (lf 107764488405060) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 6443073560) (lf 14966595743) (lf 14966595743)) (node (lf 1548445) (lf 8634112159970596012096) (lf 1548445) (lf 1548445)) (node (lf 57731139018789) (lf 101165002719252) (lf 57731139018789) (lf 57731139018789)) (lf 3260721))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 1144000075715575836) (lf 15503581351) (lf 15503581351)) (node (lf 11953940561512800755716) (lf 1080989262411497568) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 69826572574767) (lf 909811794104107034) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288473613) (lf 98965375418420) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 8412535051706494795828) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 7305676339897124077576) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 7453367402570055188518) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590831888008332066826) (lf 9060679776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 99517816152213) (lf 1053942375476985910) (lf 99517816152213) (lf 99517816152213)) (node (lf 745549) (lf 7453232280287582666764) (lf 745549) (lf 745549)) (node (lf 3211535) (lf 882809987549134910) (lf 3211535) (lf 3211535))) (node (node (lf 53328528744465) (lf 1035953265466703896) (lf 53328528744465) (lf 53328528744465)) (node (lf 11732696719620923834398) (lf 1080983764853276744) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 61029942616135) (lf 828750302432985110) (lf 61029942616135) (lf 61029942616135)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 810733699934355484) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 131949449314376) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755045) (lf 891813891356016662) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 6442647559) (lf 1400971) (lf 1400971)) (node (lf 58826892337187) (lf 819749696624312364) (lf 58826892337187) (lf 58826892337187)) (node (lf 57729796874311) (lf 1080990362460094566) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773485287) (lf 101165808025632) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1543675923) (lf 1026926274868150283) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 1026919677798481972) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 7305793433487435923464) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438225983) (lf 8191264189316566958122) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214830093) (lf 85769960259608) (lf 2214830093) (lf 2214830093)) (node (lf 105015642841239) (lf 9371999931821271629878) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202699612319) (lf 8781541968785162420236) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293467) (lf 999907975907491910) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 864776898415689756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197695649) (lf 1035953265466703948) (lf 141300197695649) (lf 141300197695649)) (node (lf 1630361895557480490) (lf 909809595080851478) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 139271) (lf 981870490002604060) (lf 139271) (lf 139271)) (node (lf 24741897609229) (lf 1080958476085723180) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768067) (lf 666607518621007880) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856716849) (lf 1071944679627227168) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537312403) (lf 9328918604) (lf 10537312403) (lf 10537312403)) (node (lf 16174686381) (lf 98964100350004) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157645053970) (lf 5903624713299868942348) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 17249067201) (lf 8191264192615101841456) (lf 17249067201) (lf 17249067201))) (node (node (lf 2214846487) (lf 1053947873035026456) (lf 2214846487) (lf 2214846487)) (node (lf 12819259563) (lf 105561169952832) (lf 12819259563) (lf 12819259563)) (node (lf 15504023779) (lf 7453223277486374420500) (lf 15504023779) (lf 15504023779)) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 1080949679992700956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 1053962166686449754) (lf 13624729795) (lf 13624729795)) (node (lf 16175177957) (lf 7305703371390492999706) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433739) (lf 1053936877918584843) (lf 1433739) (lf 1433739)) (node (lf 6936768500368374268044) (lf 9371972904725949218860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12248998395249496195084) (lf 7674566185375712411656) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974947) (lf 828759099599880230) (lf 974947) (lf 974947))) (node (node (lf 12282224791) (lf 1026940571136852058) (lf 12282224791) (lf 12282224791)) (node (lf 1499315) (lf 981884780365283382) (lf 1499315) (lf 1499315)) (node (lf 6376087627) (lf 6493929530858903093260) (lf 6376087627) (lf 6376087627)) (node (lf 3211529) (lf 108864000032838) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 131948912148504) (lf 12819095703) (lf 12819095703)) (node (lf 12685058221) (lf 119852807848008) (lf 12685058221) (lf 12685058221)) (node (lf 1603336999258325028) (lf 7674737328758622568468) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424565))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416508069) (lf 9371972895929856196636) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 126451891093600) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 828753601639006240) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435957257) (lf 1144013269854748683) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 864790089333997620) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 7305703361494888349704) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 7674755353052736733222) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194837147) (lf 1053967664244621323) (lf 120407194837147) (lf 120407194837147)) (node (lf 828761849185206420) (lf 981884780768084022) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 630813) (lf 7453250294686092181516) (lf 630813) (lf 630813)) (node (lf 3326223) (lf 7674755366246876266558) (lf 3326223) (lf 3326223))) (node (node (lf 87046201075363972919820304) (lf 1053968763756265496) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575599) (lf 128649974775880) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798918) (lf 8781370837496880168982) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522881))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 88521290514576) (lf 131949449314328) (lf 88521290514576) (lf 88521290514576)) (node (lf 140200686117039) (lf 1053967664244621384) (lf 140200686117039) (lf 140200686117039)) (node (lf 135805726941383) (lf 828753600967917590) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9740205143286557491204) (lf 3359103) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589989) (lf 9371999917527620468764) (lf 12416589989) (lf 12416589989)) (node (lf 12027628456416746422278) (lf 131949449314400) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 110621361578709332299202606) (lf 828759099197227040) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10805715085) (lf 981884783385329718) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 98961147363380) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 882806691161735176) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 1071947978162110502) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 126452897874022) (lf 14698111123) (lf 14698111123)) (node (lf 34638307581975) (lf 1026920777310273590) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701855) (lf 882806691430170636) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162391) (lf 7674737355146901635140) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 819740898920677404) (lf 12013854883) (lf 12013854883)) (node (lf 106115691421873) (lf 1035947767908483148) (lf 106115691421873) (lf 106115691421873)) (node (lf 66528037642341) (lf 7453340372176197894166) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017446539126980612) (lf 126452897726488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994736874783047434250) (lf 8043645201829859950636) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57729259970569) (lf 5460866824533992112136) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452495) (lf 7453367399271520305184) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013707411) (lf 9060319304) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191824) (lf 1144013269854945332) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192721) (lf 7674737322161552801800) (lf 62128917192721) (lf 62128917192721)) (node (lf 141304358887615) (lf 101166881767472) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521223348365) (lf 1026915279751708696) (lf 88521223348365) (lf 88521223348365)) (node (lf 9076653869361651925158) (lf 105559559307328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338081) (lf 1071933684510949388) (lf 6510338081) (lf 6510338081)) (node (lf 3244321) (lf 8781650089261079969866) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 1026906483658915868) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933595480224) (lf 1053968763756265548) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407411962027) (lf 6125039693076896153626) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647179) (lf 810742494416699403) (lf 647179) (lf 647179)) (node (lf 1351104630041640972) (lf 8486484153190006341676) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478159274122) (lf 7305586267904576503816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419363537) (lf 909828290805055524) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147925125) (lf 128649974611979) (lf 12147925125) (lf 12147925125)) (node (lf 16174817457) (lf 8855473082258443518004) (lf 16174817457) (lf 16174817457)) (node (lf 1826967) (lf 828743704692031500) (lf 1826967) (lf 1826967)) (node (lf 3227907) (lf 909831590682116158) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 6443040792) (lf 6375596059) (lf 6375596059)) (node (lf 104466222563482) (lf 8855419045659984740416) (lf 104466222563482) (lf 104466222563482)) (node (lf 15504007363) (lf 765693307493105684) (lf 15504007363) (lf 15504007363)) (lf 3375405))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 8486484144393913319452) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336097181763) (lf 8855464095949909688410) (lf 42336097181763) (lf 42336097181763)) (node (lf 62129856929895) (lf 909828290133966874) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433759) (lf 98961147199495) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 9371999926323713490988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 738665112659066888) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 909828290939273254) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143619751945) (lf 125353654517856) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 1080963973643829302) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 828750301761896460) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 114361558171728) (lf 3178765) (lf 3178765))) (node (node (lf 18143888220177) (lf 119854821228568) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356211743) (lf 131948912148552) (lf 35738356211743) (lf 35738356211743)) (node (lf 130307497435301) (lf 8781559987581718446100) (lf 130307497435301) (lf 130307497435301)) (lf 3522871)))) (node (node (node (node (lf 286727) (lf 3260743) (lf 286727) (lf 286727)) (node (lf 105563922071696) (lf 774704902915325980) (lf 105563922071696) (lf 105563922071696)) (node (lf 17114325175) (lf 1053968763756265544) (lf 17114325175) (lf 17114325175)) (node (lf 1108016365720846534) (lf 7453250300183650320406) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 828759099600830600) (lf 810742496027377708) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893165251) (lf 1035953266674679908) (lf 13893165251) (lf 13893165251)) (node (lf 132507192090831) (lf 8781442900588476366880) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879456905) (lf 1026920779927552054) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 1035926877187407924) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412365) (lf 101164197412872) (lf 53331750412365) (lf 53331750412365)) (node (lf 25233924214) (lf 7453340383171314171946) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143888236557) (lf 819740897712504856) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107957927) (lf 100063611977782) (lf 101717107957927) (lf 101717107957927)) (node (lf 105785658228184424664121374) (lf 7453340366678639755276) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293463) (lf 999906876395864132) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3277139) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 819740902141902876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691323553) (lf 1144034160575987788) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282160193960349040712) (lf 7674728322658879438870) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95118293049477) (lf 864776894657298439) (lf 95118293049477) (lf 95118293049477)) (node (lf 15772000427) (lf 1026915279751938092) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 7305541231908302716936) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 891800694129475616) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 801725406134829203) (lf 6443040779) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 106114751783085) (lf 8634058110177997701172) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461298454544) (lf 909801898499457032) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203773386943) (lf 7453367408067613327408) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 720662262378037388) (lf 1026919677798285336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9076653868811560468630) (lf 1080969471201968192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 828747003763834900) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 1071978764487688286) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 85769960620060) (lf 12148056197) (lf 12148056197)) (node (lf 4765294659) (lf 1080992560946430028) (lf 4765294659) (lf 4765294659)) (node (lf 1071986469458690218) (lf 7453223280784909303834) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81605370723245044590002182) (lf 94563100622859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125901) (lf 1026915279752134700) (lf 130303739125901) (lf 130303739125901)) (node (lf 5167996997) (lf 5903651732698609958920) (lf 5167996997) (lf 5167996997)) (node (lf 141303419117745) (lf 7674737337554715590692) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 30238650343447) (lf 8053686283) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 1144013269855305780) (lf 1466419) (lf 1466419)) (node (lf 16577716423) (lf 7453151215494289850380) (lf 16577716423) (lf 16577716423)) (node (lf 3350935) (lf 891820490707484740) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 8053653528) (lf 10805829787) (lf 10805829787)) (node (lf 1581245) (lf 1144019866924875840) (lf 1581245) (lf 1581245)) (node (lf 8634112179769926238370) (lf 891813891221798932) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178801))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 12282290339) (lf 1053928081825988636) (lf 12282290339) (lf 12282290339)) (node (lf 11953832472922519257092) (lf 9371999951612480929882) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129856897103) (lf 7674737332057157451802) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187857) (lf 981883684142137396) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 819754093328646196) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 7674593206973476683784) (lf 6375989319) (lf 6375989319)) (node (lf 16510632114) (lf 1071957877524906022) (lf 16510632114) (lf 16510632114))) (node (node (lf 1261025489527668744) (lf 128651921014880) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1387137825643986964) (lf 100062001201206) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698496154) (lf 6272640659568023879692) (lf 14698496154) (lf 14698496154)) (node (lf 3293453) (lf 7305793463174249873470) (lf 3293453) (lf 3293453))) (node (node (lf 53328528777233) (lf 131948912312344) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216672815) (lf 1026940568519524424) (lf 69823216672815) (lf 69823216672815)) (node (lf 1062975421309026468) (lf 7453178242589612261398) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277119)))) (node (node (node (node (lf 286739) (lf 3490121) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 8486276978811053899804) (lf 2886000675) (lf 2886000675)) (node (lf 140200551833759) (lf 1080992560946430024) (lf 140200551833759) (lf 140200551833759)) (node (lf 1108016365720617126) (lf 7453277321781414592534) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 614411) (lf 100059182202891) (lf 614411) (lf 614411)) (node (lf 101166882275464) (lf 819749695013699628) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120453701) (lf 9372026978707803340900) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058031) (lf 909828290536620064) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14027202705) (lf 981890277923356683) (lf 14027202705) (lf 14027202705)) (node (lf 62125695688749) (lf 1144013269854912564) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192783) (lf 7453340364479616499720) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941693) (lf 7674737340853250474026) (lf 1941693) (lf 1941693))) (node (node (lf 1946378253) (lf 1035913683047514136) (lf 1946378253) (lf 1946378253)) (node (lf 101717107859607) (lf 8855473083357955145782) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587355) (lf 7453376395475658784780) (lf 17114587355) (lf 17114587355)) (node (lf 3195163) (lf 909835983359918150) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 8412580074508629049372) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557105825) (lf 131948912312396) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630363545429098570) (lf 891795196571336726) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 774704907479523466) (lf 85770967285788) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1417261) (lf 94564443062316) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 7305577260705321746440) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 8781559994178788212768) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 119856096297036) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 1035926877187604532) (lf 132504104607919) (lf 132504104607919)) (node (lf 131955422773392) (lf 1071931485487693832) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153061708313116862) (lf 7674737344151785357360) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 846764701413179532) (lf 100063611633688) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953526453) (lf 105559559340096) (lf 12953526453) (lf 12953526453)) (node (lf 6778806307) (lf 720657311219318804) (lf 6778806307) (lf 6778806307)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3457387) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 1026906483658948636) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 139646433427532) (lf 13356277955) (lf 13356277955)) (node (lf 16175177963) (lf 8781397861293667696666) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433745) (lf 94564442800139) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 94566053838892) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 828750301493461000) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818464107209818288) (lf 1071946878650482724) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10256632915856606773254) (lf 119856096346202) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1482931) (lf 8412580088802280210486) (lf 1482931) (lf 1482931)) (node (lf 135254830006422) (lf 8781316788803793485836) (lf 135254830006422) (lf 135254830006422)) (node (lf 3547567) (lf 1071964475802632260) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 125351037075480) (lf 10671579287) (lf 10671579287)) (node (lf 12953559221) (lf 1035933475465379904) (lf 12953559221) (lf 12953559221)) (node (lf 1603338648727339076) (lf 7453340371076686266388) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309873))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 15503646887) (lf 8486529180390187106332) (lf 15503646887) (lf 15503646887)) (node (lf 15369543875) (lf 125352379449440) (lf 15369543875) (lf 15369543875)) (node (lf 69826438324327) (lf 8781559990880253329434) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957261) (lf 1026919677798285323) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 8486322028001467220020) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 7453250292487068925960) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 7453376409769309945894) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404368998033204142090) (lf 8053850123) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 101716973625493) (lf 1080963973643862070) (lf 101716973625493) (lf 101716973625493)) (node (lf 745501) (lf 747674510937079820) (lf 745501) (lf 745501)) (node (lf 3244303) (lf 7453376422963449479230) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293657) (lf 1080989262411497496) (lf 53330676293657) (lf 53330676293657)) (node (lf 96114251527134608588390430) (lf 119854821228616) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029942616103) (lf 7305631311597431685142) (lf 61029942616103) (lf 61029942616103)) (lf 3408193)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 8043591149838238384156) (lf 11476967587) (lf 11476967587)) (node (lf 175926223028272) (lf 1144046255204073544) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273498697) (lf 909828289865531414) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1663115) (lf 9060483096) (lf 1663115) (lf 1663115)) (node (lf 10994466657705893576714) (lf 819749698234925100) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535120453641) (lf 1144040757646000230) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411994831) (lf 1071957877122252832) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 1053947873035026443) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 1035926877187440692) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418129) (lf 7453367386077380771848) (lf 62127843418129) (lf 62127843418129)) (node (lf 1720444884563640414) (lf 909820590197129258) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10477894764999764770828) (lf 1144000075715018776) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015642742935) (lf 1080963974181027894) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587343) (lf 7674755338759085572108) (lf 17114587343) (lf 17114587343)) (node (lf 3326235) (lf 1071965570348154950) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 9371810766343270563868) (lf 11611185315) (lf 11611185315)) (node (lf 141300197630113) (lf 1053967664244621388) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407546245347) (lf 8781559988681230073878) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 253969) (lf 85768349646855) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 94566053675052) (lf 26941055082509) (lf 26941055082509)) (node (lf 981897982089117834) (lf 5682272789415183171592) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129454063665) (lf 828753601907441700) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147925139) (lf 125351037075467) (lf 12147925139) (lf 12147925139)) (node (lf 106114751766673) (lf 1144013269855109172) (lf 106114751766673) (lf 106114751766673)) (node (lf 1613973) (lf 6051198665889813790732) (lf 1613973) (lf 1613973)) (node (lf 17248952513) (lf 909823888732012592) (lf 17248952513) (lf 17248952513))) (node (node (lf 4228128799) (lf 105561169854488) (lf 4228128799) (lf 4228128799)) (node (lf 12819259547) (lf 1144019866924712000) (lf 12819259547) (lf 12819259547)) (node (lf 15772459235) (lf 828753600833699860) (lf 15772459235) (lf 15772459235)) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 85769960652828) (lf 1368103) (lf 1368103)) (node (lf 15235342531) (lf 1080983764853325914) (lf 15235342531) (lf 15235342531)) (node (lf 16175177901) (lf 7453277323980437848090) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695883) (lf 1080958476085461003) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486564) (lf 8634112148975479734316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 720650714149552136) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7453277330577507614758) (lf 974899) (lf 974899))) (node (node (lf 819742003734659206) (lf 1053962168632688730) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388643) (lf 100062001168438) (lf 12282388643) (lf 12282388643)) (node (lf 6376087579) (lf 7453160222693544607756) (lf 6376087579) (lf 6376087579)) (node (lf 3227913) (lf 1071965575314260038) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 8053686296) (lf 14966579351) (lf 14966579351)) (node (lf 12685058205) (lf 6443073608) (lf 12685058205) (lf 12685058205)) (node (lf 1603338648727093284) (lf 891794097059708948) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3473717))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 11208532105) (lf 8634112140179386712092) (lf 11208532105) (lf 11208532105)) (node (lf 43435608825923) (lf 1144040757645852768) (lf 43435608825923) (lf 43435608825923)) (node (lf 69826438291503) (lf 7453232291282698944544) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288604689) (lf 864791188308672523) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 864790089602433076) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 7453277314084833198088) (lf 14966972619) (lf 14966972619)) (node (lf 17114783975) (lf 8191264187117543702566) (lf 17114783975) (lf 17114783975))) (node (node (lf 10537361555) (lf 1080989262411497483) (lf 10537361555) (lf 10537361555)) (node (lf 846776247694688404) (lf 8412697182392592056374) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826911) (lf 765688909446594572) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 8191264200311683235902) (lf 3178773) (lf 3178773))) (node (node (lf 87046201075363972919787536) (lf 126451891093528) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953575583) (lf 131948912312392) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798886) (lf 6272631657866327261206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 105563922088092) (lf 139646433427480) (lf 105563922088092) (lf 105563922088092)) (node (lf 140200686117023) (lf 1080989262411497544) (lf 140200686117023) (lf 140200686117023)) (node (lf 135805726941351) (lf 7453232285785140805654) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9740205143287027277830) (lf 3383707) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 1080949680529866780) (lf 11879620745) (lf 11879620745)) (node (lf 98531217785703672605851654) (lf 1144046255204073568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361574202983892762670) (lf 7453277327278972731424) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11879456909) (lf 981884780365135883) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 981883680853655604) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297862) (lf 891813890416492552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023607) (lf 7305703380186586021930) (lf 2023607) (lf 2023607))) (node (node (lf 8043492070650799079562) (lf 1080992560946429963) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11437512784544503578662) (lf 1035927976699232310) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451407) (lf 909828289194442764) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 891820485338775620) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 15235080355) (lf 819740899189112860) (lf 15235080355) (lf 15235080355)) (node (lf 106115691389105) (lf 1053962166686400588) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129454227529) (lf 855766399552307222) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000834017453136398098442) (lf 9060679704) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745468587) (lf 94563100852268) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 6051162634893771505672) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773452463) (lf 882793494874718240) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403111059) (lf 119852807815179) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 981883681256456244) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553310987325458780586000) (lf 891787499989942280) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141304358756543) (lf 7305766433879904206896) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 103914654638229) (lf 94566053412888) (lf 103914654638229) (lf 103914654638229)) (node (lf 9076653869361651925142) (lf 1026926274868215872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332689952801) (lf 828744804740546580) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 1071967769371410506) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 1035913683047874588) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933327044768) (lf 1080990361923141708) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407411765419) (lf 828750302701420570) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385055) (lf 819749693805658123) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 8634058105779951190060) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 7453160220494521352200) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419363505) (lf 101166076461092) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 810733704834072708) (lf 128652189450316) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16174686353) (lf 1035926878395613236) (lf 16174686353) (lf 16174686353)) (node (lf 2023623) (lf 7010429357724455305228) (lf 2023623) (lf 2023623)) (node (lf 3252619) (lf 936853188446388286) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 125351037042712) (lf 4228112407) (lf 4228112407)) (node (lf 104466222497946) (lf 1026926274868412480) (lf 104466222497946) (lf 104466222497946)) (node (lf 15504007331) (lf 7453277320681902964756) (lf 15504007331) (lf 15504007331)) (lf 3391789))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109417990) (lf 981870488727535644) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55530236715075) (lf 1026940569861783642) (lf 55530236715075) (lf 55530236715075)) (node (lf 69826572574827) (lf 7453340374375221149722) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695903) (lf 98961147199499) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 1080958476622889004) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 828753600028393480) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 936849888703545382) (lf 2023651) (lf 2023651))) (node (node (lf 1261025489527685140) (lf 126452897726560) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 29140480991253) (lf 100063611781174) (lf 29140480991253) (lf 29140480991253)) (node (lf 14899962058) (lf 7453205258689818394636) (lf 14899962058) (lf 14899962058)) (node (lf 3195149) (lf 1071971072872398928) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732825) (lf 125351037239320) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823350956087) (lf 8053686344) (lf 69823350956087) (lf 69823350956087)) (node (lf 129757741859012) (lf 936830093333495828) (lf 129757741859012) (lf 129757741859012)) (lf 3162431)))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 8043555121041219354652) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 1080990361923141704) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720846502) (lf 828759098526138390) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 101166882275492) (lf 8043591158634331406380) (lf 101166882275492) (lf 101166882275492)) (node (lf 15503777987) (lf 9371981942711529554020) (lf 15503777987) (lf 15503777987)) (node (lf 132507192090799) (lf 855785095008075808) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026940553) (lf 1080963973643681803) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 1053941275965325364) (lf 16040583343) (lf 16040583343)) (node (lf 62127843434573) (lf 1071957875511640072) (lf 62127843434573) (lf 62127843434573)) (node (lf 25233924200) (lf 7453367404769078444074) (lf 25233924200) (lf 25233924200))) (node (node (lf 2214830107) (lf 85767007469592) (lf 2214830107) (lf 2214830107)) (node (lf 101717107957911) (lf 1144014369366736950) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913288357932668928030) (lf 7453367388276404027404) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326231) (lf 1071964470836527172) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 864776895194464284) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 125351037239372) (lf 141300197744817) (lf 141300197744817)) (node (lf 13282196226605860044872) (lf 882787997316579350) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 6346382602072256233604) (lf 864776894657298443) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 94566053642284) (lf 15772016811) (lf 15772016811)) (node (lf 58829979623499) (lf 7453115184498247565320) (lf 58829979623499) (lf 58829979623499)) (node (lf 9372026984762365821102) (lf 7674755349754201849888) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1220629) (lf 131948912115719) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 8855419039062914973748) (lf 132503030849709) (lf 132503030849709)) (node (lf 16107839694) (lf 8781559980984648679432) (lf 16107839694) (lf 16107839694)) (node (lf 1153061708850118878) (lf 7674728336952530599984) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 846764701413228692) (lf 98964099989528) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115288719541) (lf 105561169920064) (lf 106115288719541) (lf 106115288719541)) (node (lf 6913040483) (lf 7453178241490100633620) (lf 6913040483) (lf 6913040483)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3359083) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 1144000075715379228) (lf 15369412773) (lf 15369412773)) (node (lf 5033730115) (lf 128650914381900) (lf 5033730115) (lf 5033730115)) (node (lf 1071986469458493610) (lf 6494001596149522546714) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187979) (lf 94567328743468) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 1035922479141093420) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 828747002958528520) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153054011731837136) (lf 7674755351953225105444) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84022336846697872777953286) (lf 9329115212) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 864791189114060854) (lf 3691421747) (lf 3691421747)) (node (lf 14966907031) (lf 7674512144379207122956) (lf 14966907031) (lf 14966907031)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251))) (node (node (lf 10805829783) (lf 139646433034264) (lf 10805829783) (lf 10805829783)) (node (lf 1548469) (lf 8486529200181396406336) (lf 1548469) (lf 1548469)) (node (lf 1876069) (lf 909828289731313684) (lf 1876069) (lf 1876069)) (lf 3211569))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 1080949679992864796) (lf 15503515811) (lf 15503515811)) (node (lf 97926681079912863791333380) (lf 1035953265466703968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856897071) (lf 7674755346455666966554) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1140957193) (lf 98962489376775) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 8043600170231632674868) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 747672311913824264) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 7453340380972290916390) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 128649974775819) (lf 1269787) (lf 1269787)) (node (lf 169328347742228) (lf 1026920777310109750) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489179290) (lf 828753600296828940) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326221) (lf 7453367415764194721854) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293661) (lf 8053850136) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823216672799) (lf 1035947767908483144) (lf 69823216672799) (lf 69823216672799)) (node (lf 129757741613220) (lf 8781343815899115896854) (lf 129757741613220) (lf 129757741613220)) (lf 3309887)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 7084360458003596869660) (lf 3422871587) (lf 3422871587)) (node (lf 9371810785588483047582) (lf 128650914381896) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9076870067985174806694) (lf 8781442895090918227990) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 9060319256) (lf 1155211) (lf 1155211)) (node (lf 101166882259080) (lf 819749695282135084) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729259987013) (lf 8855491124144743727206) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735759) (lf 936849888300892192) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252833928) (lf 981890281211904064) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446959) (lf 981883680853688372) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395977) (lf 7674701293364533772296) (lf 53331750395977) (lf 53331750395977)) (node (lf 17181802684) (lf 891806191687614506) (lf 17181802684) (lf 17181802684))) (node (node (lf 18143888187405) (lf 1053928081825431576) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802102669479) (lf 1035927977907241014) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070879) (lf 7674737324360576057356) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 8781560015069509140550) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 8486367050803601473564) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115288670369) (lf 8053850188) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545429098538) (lf 7674755344256643710998) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 774704907278172292) (lf 85767007469579) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055131685) (lf 1026915279751970860) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416439491) (lf 7453151213295266594824) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856913489) (lf 936836690403262496) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182728842672787832836) (lf 6443073543) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953460909) (lf 1053941275965521972) (lf 12953460909) (lf 12953460909)) (node (lf 131955422773392) (lf 5534689831825006821388) (lf 131955422773392) (lf 131955422773392)) (node (lf 1148553160883421374) (lf 891809490222497840) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1302559) (lf 105559559241752) (lf 1302559) (lf 1302559)) (node (lf 105565532897460) (lf 1026926274868248640) (lf 105565532897460) (lf 105565532897460)) (node (lf 7181492323) (lf 6272631656766815633428) (lf 7181492323) (lf 7181492323)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 1035913683047907356) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624713411) (lf 1026940568519573594) (lf 13624713411) (lf 13624713411)) (node (lf 15906726117) (lf 7453250302382673575962) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695889) (lf 94567328907308) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 1144008871808598060) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448781) (lf 7305631303900850290696) (lf 5436448781) (lf 5436448781)) (node (lf 1153054011731607728) (lf 828755801064947750) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10671546515) (lf 1026940568519524359) (lf 10671546515) (lf 10671546515)) (node (lf 12148170915) (lf 864791192066850870) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 6051207673089068548108) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 909835988728627270) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 126450682920984) (lf 12819095707) (lf 12819095707)) (node (lf 12953559213) (lf 9371981922920320254016) (lf 12953559213) (lf 12953559213)) (node (lf 1603338648727339044) (lf 855765300040679444) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3375413))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 8634103132980131954716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369543813) (lf 1144039658134208608) (lf 15369543813) (lf 15369543813)) (node (lf 61030076833839) (lf 1071941381092343834) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214731785) (lf 1035926879670681652) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 819754096281436212) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 765686710423339016) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 7674737338654227218470) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404368998033136959498) (lf 9329115232) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 846777897163571364) (lf 100063611813942) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 794701) (lf 8781397853597086302220) (lf 794701) (lf 794701)) (node (lf 3260687) (lf 7674737351848366751806) (lf 3260687) (lf 3260687))) (node (node (lf 87045020344130017658339344) (lf 125352379449368) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11732696719070564040734) (lf 125351037239368) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 57731273252903) (lf 7453205264187376533526) (lf 57731273252903) (lf 57731273252903)) (lf 3440961)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 810733701276532764) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028256) (lf 139646433427528) (lf 175926223028256) (lf 175926223028256)) (node (lf 66528037642343) (lf 936849887629803542) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 6442647563) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 9371765739143089799212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 1080992561483350122) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411994799) (lf 7453340377673756033056) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812127763) (lf 1053947875249963072) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 1053941275965358132) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 7674728314962298044424) (lf 62128917192777) (lf 62128917192777)) (node (lf 1720444884563640382) (lf 8781559999676346351658) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88521223397525) (lf 864785690750451736) (lf 88521223397525) (lf 88521223397525)) (node (lf 135802505322647) (lf 9372026953419035902006) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587295) (lf 8191264172823892541452) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 8191291228506517274698) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 85767007830044) (lf 12148056227) (lf 12148056227)) (node (lf 7121298999747529801888) (lf 1080989262411497548) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407546245323) (lf 936831192845123606) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 385041) (lf 85768349646859) (lf 385041) (lf 385041)) (node (lf 1351106279510458404) (lf 1144008871808434220) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1053955576127045770) (lf 5903633718300100444168) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662138960) (lf 7453232293481722200100) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 99516339626117) (lf 125353654517836) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607917) (lf 8486529193584326639668) (lf 132504104607917) (lf 132504104607917)) (node (lf 1605780) (lf 6124985642184786214924) (lf 1605780) (lf 1605780)) (node (lf 141304291786944) (lf 936845486496284720) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 6375612447) (lf 1144019866924613656) (lf 6375612447) (lf 6375612447)) (node (lf 12819194011) (lf 981890278326222912) (lf 12819194011) (lf 12819194011)) (node (lf 15369789635) (lf 7453232284685629177876) (lf 15369789635) (lf 15369789635)) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 1144000075715411996) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235375299) (lf 119854821277786) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 8781442897289941483546) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 819754097288069172) (lf 1302663) (lf 1302663)) (node (lf 8707655931444491223180) (lf 8855473077860397006892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465227) (lf 6272631650169745866760) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 855785095410728998) (lf 811091) (lf 811091))) (node (node (lf 18143619768341) (lf 1080983766665396314) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 1026920777310076982) (lf 12282388627) (lf 12282388627)) (node (lf 6107521051) (lf 675616916899020812) (lf 6107521051) (lf 6107521051)) (node (lf 3260681) (lf 936859785516154954) (lf 3260681) (lf 3260681))) (node (node (lf 14966841503) (lf 119853210615832) (lf 14966841503) (lf 14966841503)) (node (lf 12684992669) (lf 125351037075528) (lf 12684992669) (lf 12684992669)) (node (lf 130307497681093) (lf 7674755343157132083220) (lf 130307497681093) (lf 130307497681093)) (lf 3522869))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 8855473069064303984668) (lf 12416589991) (lf 12416589991)) (node (lf 56629748359235) (lf 1080992560946430048) (lf 56629748359235) (lf 56629748359235)) (node (lf 110621361578709332567834670) (lf 747685506053357600) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5436088337) (lf 100060390408199) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 8043645206227906461748) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 7674638242969750470664) (lf 16040714443) (lf 16040714443)) (node (lf 2089207) (lf 909818391173873702) (lf 2089207) (lf 2089207))) (node (node (lf 120407060603027) (lf 1144039658134208523) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 8634058111277509328950) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332690034767) (lf 7453277316283856453644) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195157) (lf 909831585313407038) (lf 3195157) (lf 3195157))) (node (node (lf 106113677910173) (lf 1144040757645852696) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114341567) (lf 8053850184) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 6493992586751244533782) (lf 131407143526599) (lf 131407143526599)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 864779649745649808) (lf 7084324429206577840156) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12819292335) (lf 125352379449416) (lf 12819292335) (lf 12819292335)) (node (lf 131407143297191) (lf 8781397859094644441110) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731907717) (lf 3408255) (lf 9731907717) (lf 9731907717)) (node (lf 12416491657) (lf 1144000075715772444) (lf 12416491657) (lf 12416491657)) (node (lf 12027736546106405347334) (lf 139646433427552) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 132507192090855) (lf 7674638256163890004000) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14026940557) (lf 100062001020939) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 98962489540660) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 909828288926007304) (lf 1712209) (lf 1712209)) (node (lf 206716307161192) (lf 7453277332776530870314) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1286173) (lf 774704900767711256) (lf 1286173) (lf 1286173)) (node (lf 11437512784544503578646) (lf 1053942375477149750) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451359) (lf 936849886958714892) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227927) (lf 909834883848290372) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3260753) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 819740900531290140) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389089) (lf 1080983764853276748) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500738633) (lf 7305793441184017317910) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017453136196747268) (lf 774704900767711243) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611234467) (lf 981879282807144492) (lf 11611234467) (lf 11611234467)) (node (lf 12101532530700077023300) (lf 6272523563778688778248) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9372026984762366017742) (lf 7453376406470775062560) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013723795) (lf 6443040775) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333661712) (lf 8412697181293080428596) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901283135817486237712) (lf 7674755336560062316552) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140204310388959) (lf 7453340386469849055280) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 103914654638221) (lf 98961147199512) (lf 103914654638221) (lf 103914654638221)) (node (lf 9076626847213796245654) (lf 1035933474257174592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510223393) (lf 7453160227091591118868) (lf 6510223393) (lf 6510223393)) (node (lf 3326241) (lf 999913473465630800) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 1053928081825792028) (lf 11611185285) (lf 11611185285)) (node (lf 9445602263833815416992) (lf 126451891093580) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 129207851638955) (lf 7453205266386399789082) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647199) (lf 864785690750451723) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 8855419034664868462636) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448843) (lf 7674521149379438624776) (lf 5436448843) (lf 5436448843)) (node (lf 132507191877809) (lf 7453340379872779288612) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 131950455947340) (lf 1237015) (lf 1237015)) (node (lf 132504104607889) (lf 9371981916323250487348) (lf 132504104607889) (lf 132504104607889)) (node (lf 1630359) (lf 7231790286609372577804) (lf 1630359) (lf 1630359)) (node (lf 3260675) (lf 104465953521726) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 126450682888216) (lf 6375596055) (lf 6375596055)) (node (lf 103366039781530) (lf 1053947873035288640) (lf 103366039781530) (lf 103366039781530)) (node (lf 15772442819) (lf 792714905257377812) (lf 15772442819) (lf 15772442819)) (lf 3440941))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 1026906483659112476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530505150531) (lf 8634112174264247173210) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129856929871) (lf 7305793443383040573466) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695919) (lf 98965375254580) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 9372026947921477763116) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 7305658325498614562824) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 999900283486847014) (lf 2023603) (lf 2023603))) (node (node (lf 1261021641035644936) (lf 126450683084811) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 169328347856932) (lf 1144014369366540342) (lf 169328347856932) (lf 169328347856932)) (node (lf 14899962010) (lf 7453223273088327909388) (lf 14899962010) (lf 14899962010)) (node (lf 3244301) (lf 122058139566174) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 126450683084824) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823350956079) (lf 139646433067080) (lf 69823350956079) (lf 69823350956079)) (node (lf 129757741858980) (lf 6125012669280108625942) (lf 129757741858980) (lf 129757741858980)) (lf 3211583)))) (node (node (node (node (lf 286731) (lf 3342663) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 774704904257503260) (lf 2617548835) (lf 2617548835)) (node (lf 17114325151) (lf 126451891093576) (lf 17114325151) (lf 17114325151)) (node (lf 1071983720075411622) (lf 7231916392896497319958) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 221195) (lf 9060483083) (lf 221195) (lf 221195)) (node (lf 96768164659336) (lf 810742497369554988) (lf 96768164659336) (lf 96768164659336)) (node (lf 15503843527) (lf 9371999957110039068772) (lf 15503843527) (lf 15503843527)) (node (lf 140203907735783) (lf 882806692772347936) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11879587985) (lf 1144014369366392843) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 1080962874132201524) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 7231979435594699227144) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105581) (lf 882798992432857130) (lf 2105581) (lf 2105581))) (node (node (lf 15944730714125) (lf 85768349646872) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015777091751) (lf 8486529194683838267446) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288357382577569822) (lf 7674728317161321299980) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3490073) (lf 7674755370644922777670) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3162463) (lf 1335435) (lf 1335435)) (node (lf 29140078338083) (lf 864776895462899740) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197744801) (lf 126450683084876) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925227) (lf 7453376400973216923670) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 85766739034123) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15771984035) (lf 1144008871808401452) (lf 15771984035) (lf 15771984035)) (node (lf 99739700883462732043010058) (lf 630578721601978376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372026984762097385646) (lf 8191264183819008819232) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 15944596496403) (lf 131948912115723) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953460911) (lf 981883682867068980) (lf 12953460911) (lf 12953460911)) (node (lf 14027440272) (lf 936823496263729160) (lf 14027440272) (lf 14027440272)) (node (lf 1153061708850118846) (lf 882802290967740464) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 846764701413228684) (lf 100060658843672) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416639157) (lf 1144019866924679232) (lf 12416639157) (lf 12416639157)) (node (lf 7181475939) (lf 828750302298767380) (lf 7181475939) (lf 7181475939)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3391851) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 981870486714155036) (lf 15369281669) (lf 15369281669)) (node (lf 5570601027) (lf 1144042956669141068) (lf 5570601027) (lf 5570601027)) (node (lf 1062978719843958954) (lf 828753601236353050) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187975) (lf 981879282806915079) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 1053936877919010860) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996941) (lf 7305604282303086018568) (lf 5167996941) (lf 5167996941)) (node (lf 1153054011731837104) (lf 909817291662245924) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10256524826167014998022) (lf 139647305891916) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557187603) (lf 8043645207327418089526) (lf 3557187603) (lf 3557187603)) (node (lf 16577716375) (lf 8191020978444014092300) (lf 16577716375) (lf 16577716375)) (node (lf 3482023) (lf 936856486981271620) (lf 3482023) (lf 3482023))) (node (node (lf 12819112095) (lf 119852807847960) (lf 12819112095) (lf 12819112095)) (node (lf 1548461) (lf 9371972915721065496640) (lf 1548461) (lf 1548461)) (node (lf 55531981545509) (lf 936849887495585812) (lf 55531981545509) (lf 55531981545509)) (lf 3244337))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 12282355879) (lf 85769960816668) (lf 12282355879) (lf 12282355879)) (node (lf 11953940559313576148996) (lf 1053967664244621408) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69826572574799) (lf 8191264180520473935898) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214731789) (lf 98962489376779) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 819754094670823476) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 6494019600652427411464) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 7305793449980110340134) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404098780955983101962) (lf 131950455947360) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 101716973740181) (lf 1035927976699068470) (lf 101716973740181) (lf 101716973740181)) (node (lf 794715) (lf 7305658327697637818380) (lf 794715) (lf 794715)) (node (lf 3162383) (lf 7674728344649111994430) (lf 3162383) (lf 3162383))) (node (node (lf 35736342700049) (lf 139646433230872) (lf 35736342700049) (lf 35736342700049)) (node (lf 11732417495893667069982) (lf 1053962166686400584) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1892455) (lf 6125039690877872898070) (lf 1892455) (lf 1892455)) (lf 3326271)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 810733699665920028) (lf 6644097059) (lf 6644097059)) (node (lf 1581121) (lf 1144042956669141064) (lf 1581121) (lf 1581121)) (node (lf 62129454243941) (lf 855785094336987158) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1269899) (lf 119855827861528) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 8043600165833586163756) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1053968764695822438) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735727) (lf 999900283084193824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 105559559241739) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 98962489573428) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418185) (lf 855758702970912776) (lf 62127843418185) (lf 62127843418185)) (node (lf 2089087) (lf 7674755355251759988778) (lf 2089087) (lf 2089087))) (node (node (lf 2214830101) (lf 1080949679992307736) (lf 2214830101) (lf 2214830101)) (node (lf 135802102669463) (lf 9371981917422762115126) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202699612367) (lf 891789699013197836) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277083) (lf 936857581124190278) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 8633941003393546321948) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197695665) (lf 139646433230924) (lf 141300197695665) (lf 141300197695665)) (node (lf 1630363545428901930) (lf 8191264178321450680342) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 139275) (lf 85771235721244) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 1035922479140929580) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509461699) (lf 7674512142180183867400) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856913457) (lf 8781587015776552484896) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339626131) (lf 6443073547) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 1080962874132398132) (lf 11879686289) (lf 11879686289)) (node (lf 16107839632) (lf 5682263784414951669772) (lf 16107839632) (lf 16107839632)) (node (lf 17249067249) (lf 7674755358550294872112) (lf 17249067249) (lf 17249067249))) (node (node (lf 2214846491) (lf 1026926274868150296) (lf 2214846491) (lf 2214846491)) (node (lf 12819341483) (lf 1053947873035124800) (lf 12819341483) (lf 12819341483)) (node (lf 6913024067) (lf 6493992585651732906004) (lf 6913024067) (lf 6913024067)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3260783) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 1053928081825824796) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235326147) (lf 1035947767908532314) (lf 15235326147) (lf 15235326147)) (node (lf 15906726061) (lf 765696606027989018) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302667) (lf 1026915279751708683) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 8634103141776224976940) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167947789) (lf 7453205256490795139080) (lf 5167947789) (lf 5167947789)) (node (lf 1153054011597390000) (lf 7453250308979743342630) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 12282159251) (lf 1026940568519524363) (lf 12282159251) (lf 12282159251)) (node (lf 12148170899) (lf 100060658991158) (lf 12148170899) (lf 12148170899)) (node (lf 6376087635) (lf 6272568601973985820684) (lf 6376087635) (lf 6376087635)) (node (lf 3178761) (lf 936857586492899398) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 128649974611992) (lf 14966579355) (lf 14966579355)) (node (lf 12953559197) (lf 1080969471739166784) (lf 12953559197) (lf 12953559197)) (node (lf 13134550210374361710628) (lf 7453376399873705295892) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3391797))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 8855464061865049227292) (lf 11879637157) (lf 11879637157)) (node (lf 125357547602052) (lf 1080990361923141728) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438324303) (lf 7453223284083444187168) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473609) (lf 1080962874132037643) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 9371765743541136310324) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 7231916385199915925512) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 891803992664358950) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671595675) (lf 139647305891936) (lf 10671595675) (lf 10671595675)) (node (lf 846777897163571348) (lf 1144014369366573110) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 794653) (lf 7305676342096147333132) (lf 794653) (lf 794653)) (node (lf 3293455) (lf 891817186803892286) (lf 3293455) (lf 3293455))) (node (node (lf 87046200935750735069642768) (lf 1144039658134208536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953575607) (lf 126450683084872) (lf 12953575607) (lf 12953575607)) (node (lf 61029808136231) (lf 720658410730946582) (lf 61029808136231) (lf 61029808136231)) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 8412526031313100505116) (lf 15235063971) (lf 15235063971)) (node (lf 175926222913568) (lf 119853210615884) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129454243913) (lf 101165136936982) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 80999653353768227677749252) (lf 9328918552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994736874783114616842) (lf 864785691287486508) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 57729796874309) (lf 1144042956669255786) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773485263) (lf 855771897110446112) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10134659219) (lf 1080969471201902603) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 1080962874132234292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750363153) (lf 882780300735184904) (lf 53331750363153) (lf 53331750363153)) (node (lf 1720444884563509310) (lf 855785096081817648) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88521223397517) (lf 94563100622872) (lf 88521223397517) (lf 88521223397517)) (node (lf 135801968320663) (lf 105558217130048) (lf 135801968320663) (lf 135801968320663)) (node (lf 1144036915530023070) (lf 909804097522712588) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178785) (lf 936859780147445834) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 981870486714122268) (lf 15369281699) (lf 15369281699)) (node (lf 9445602264933595545776) (lf 125352379449420) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307900137643) (lf 1071939182069088278) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 647185) (lf 85771235885084) (lf 647185) (lf 647185)) (node (lf 11068262641749675245580) (lf 981879283209945132) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1053962173398212746) (lf 828744803935240200) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1657386792662138928) (lf 7453250307880231714852) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10537312389) (lf 126450682920971) (lf 10537312389) (lf 10537312389)) (node (lf 132503030833297) (lf 8855464075059188760628) (lf 132503030833297) (lf 132503030833297)) (node (lf 1827015) (lf 6272559594774731063308) (lf 1827015) (lf 1827015)) (node (lf 3187075) (lf 1071953475720249392) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 5100863512) (lf 2080595991) (lf 2080595991)) (node (lf 12013887643) (lf 8412697187890150195264) (lf 12013887643) (lf 12013887643)) (node (lf 15369789603) (lf 6494019607249497178132) (lf 15369789603) (lf 15369789603)) (lf 3260715))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 981870487116922908) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1017924579749298371) (lf 1144034160576036954) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1080994218402152620) (lf 882806692369694746) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1433735) (lf 819754091852234763) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 9371981911925203976236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465223) (lf 6493992579054663139336) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 882806693175001126) (lf 811059) (lf 811059))) (node (node (lf 13745439023113) (lf 125351037239303) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466531) (lf 1035927976699035702) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 828747003226963980) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 999910180299456586) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627843104918) (lf 1035947767908483096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 126450682921032) (lf 1564735) (lf 1564735)) (node (lf 130307497681061) (lf 8191264177221939052564) (lf 130307497681061) (lf 130307497681061)) (lf 3359031))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637129) (lf 1035913684256079900) (lf 11879637129) (lf 11879637129)) (node (lf 56630151028807) (lf 128650914381920) (lf 56630151028807) (lf 56630151028807)) (node (lf 110620845065368920025317422) (lf 828755800662294560) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436219409) (lf 100060390408203) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 864790090944610356) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 792708308187611144) (lf 14966972615) (lf 14966972615)) (node (lf 17114783927) (lf 8781559997477323096102) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698127515) (lf 1144039659006836836) (lf 14698127515) (lf 14698127515)) (node (lf 1499191) (lf 8855419040162426601526) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 7674638245168773726220) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 936853183077679166) (lf 3227925) (lf 3227925))) (node (node (lf 106113677893777) (lf 1080992560946429976) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691372719) (lf 139646433230920) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407143526567) (lf 7453223278585886048278) (lf 131407143526567) (lf 131407143526567)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p40403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4556159831ea2a7061c057512388a2448a8a8c00700f941e683c80caa29f0bbc820514d822645228a5c807102f21fc40b514981320bec074507b80ce032c3b7887d0eae02040039042867f0cfc074458f8e32163a404c0cb20f6053a3b9c0cb0ede1dcc43e886d0eae202403f80090905450e065876f0ee621f443687571012450c24144c38136130a8a3c07305fa03a28a2c4a10a4944fe0e0808f227d450e0048080897f026c27d84bea2830e0c82b513f823a44f61c190b0a2770a8c009816ea27300f40515137a16a1ef288ec0f709ca4472899c4dd00ce1144899513580ce44ce24d8484a26303dc27585f5223944be4108526a093412406547798ef2032a896c71907e944ae065876f10fa1d5c040512980ce05840a7512782de15cc0ba5125830e4482891c6310965448606880d7015d3f662d28fd8a23f42d4412511d893a1d160338744a2371dbc0655043a086098288cc1410a7921ae440886b0dc5445e07b903ea21b019c8865115a16a1f3a889c0f52223019c042510f80b202ba886c04100f9442e0b080f505d2415a884c0672075441e20c8324a20b1694295505780ce421c41a87b504be004c0039056a10f019c3af878b210d41e683c82648fd721643f5505b8196416c0fd5103823a06fc048838302de43ac880d07d0f2943fe41a87c0a1f3070404790f8900321b440050fd84360b7a87dc11f2189203e3f8880ea1f30fbc0b790f78fda43d641a879895bf2b7c06550f38ee2032a82fc0cb20be05ba7ecc0cb0a563f643b750f1a1ba107a877d0b703e943b685a8766a1d704740a6429b81220a6a874c8590f7d439e41487f10ed9439614e90e3813e43863e088350ed5437e04a8105059a428286ec8730fe91d263a48828a1b71bbc384482d910220b286cd07d0f7921ce43a88728eef1ddc0654ffd8f723ff418f50d784ee0e8a86ad02d06cd434e3ee87fb21a321ec7db50cf86ce1f743fd887b0e15433630c8fc4a197040c8374883910a220c81950c989ee03a2863c5030b3d2b760808adc90cb034406b8864a18b01c40ec839102b5430e21381090401430614e905d819641743dd50bf90fa1ee285ec16100f942ee0659079208142e643687b0a16f1e8c85ac86d0eb542a603590a8a16705840fa50b180d2032c83d8152a15f40b438450ad8f76420c19050ab80a63f7a854c03f00f940be81787088ecb21fc3b2503da07a0c82058c0950161429e3dc82a2a14b3ee441e50a3820e428602d80aca13f0244035821321220a7484ec7af213721fc3dd5079a0f21ec2058c107016142660359090a0eb026c25f4adf8ede21f43b14add812a014405647ad95be1d2e3328adc8e93032c3a587788e7f1eb43da873f0e921d5c4069074a12f1dcc065474581961dbc3b9873f0e8a1d5c4049075a0ea020284ac86d1011424e3da8835101942461098260a11f0a74846c2b30161422e2288488a1130444104508780fa00140a65085813e0c7c3b2908390fe1f32840c09b20ff13c40745077a0ee032a83ec86d0f0d41ee3c3907990da1dca83bc7751fe205323e9c7490fa541d60048484a0e7016c838c095016141be04a81a310c941b643e8782a0d701a402080f502c240ee03e80cb20761d5a834c8590f2d419e04a80aea0a7414c3d65065837e0532831c87d0f59418643f8792900b21f4402505f8f26417643f8770a09341243bb505ba0761e7a82cc11f02b51e263c488590f65415e0a6807d20ab1e0c829c87d0ead41463d0904f90fe1df2826c0511fcd412e04a805101613fa604d8fe8a093097c823c7490f694116443884f9102213a821c7b501961d243bb50418426097a81fc31f207b032c3e5903b90fa1dba432c05901591d3e3a788649f773eec3835039849a40127dfc6ef1f7d1f8e39b868f0e5d1d4e3a987e2a06f088c11286ea8eab1d5444150358de2188438350338dde1c7a818c70b205f0da4816c8710faf22043eb474d90e61d343fa841a8eab1d54437870aa0570c3c20d502986a20dda813c12d06d14096377870aa047087401c50218dee1c7a80fc1f308391f7e44287dea03b220c44287d48f1f0d341b447518ea21e3a80dc3c3078a0d7c15847d990ea1f6280cc347066603a280bc033006a172a80ac229060e0ac2809c303056114de38d86bd1106221442f452d8a5a035429b50118dee0f941c2500f87860f1c04c821b060a0ac2806c3fd0785402e2a6812aa0130dc409181449fab11647ea5007813613e422c84c2a00b0ecc801c3d306e940061908fff8f5a3ff643e87ca9ff70f3c1e347e590fa1f927fcc73907aa1c527fbc0d501ca080a7fac0750e0212427f9c80b1fe321643c44fef879a0d4c1ba4fed83a21bf42cf4feb81b6038401c421d843a087c3754fe989f6130a7f3c06f022202227f2c1091fc707341004fe18a0603a27efc109105f01bc044420b90fa20ba102c20b01a208127eec4f50a693f6e29288051fb321f44104fd786021aba7eac09b09f212ea7e9c1d104053f2e04d84551f953f46279807508a612427e7c1d109ea167a7e6c06f021a02227e5c4f109753f261ee87149f8f0f5c38a4fc58e1217547e1c871107f220441f4fc18c0e3eba7dfc7091f7b1c747ddc86f1f7322144414fb78de61c2a7dac70b1f671b6c1b34fb186321b027d7c221060609d215ec31905793eb628b851d1869) (ReplayFast.packedGroup 6 0x23c174806b010a41ba3c8c095020602ba042c7911ba601640df80f70426023c174806b030e068c74e910f010a429c0838f79094a3df2887c1bf01ee1d6c43687a3217b15bc0fb50a781ee0214850829d0f7621fc3b887a10f9a032c0fb832109b6143c35985351ef1428604a908c8f2303dc109808f05d242a43ab887d214d1e1e0df80f70426023c174806b0f223a740b08787030e41be837909f053a17bc3de87bb10da21fc3ad87710f9a01f404280cb0642010c23f918ca0df025415982b51d8e016c05a4787823a06fc04781710f2a21b43c391288f2303dc109808f05d2040c3c8815f1ba62a460d1906f05660a743dd887f0f9a462c18f4791823a06fc109808f05d201ac3c8829d0f7a21b43c3814e8f23040c07b808f012a0acc15a90cb1d8e374c02d90a9015a1d5c0c3887d0f2205c223dc08f1521098619182611db63b5c6748e511c0a02440e0811d08f6449a3c1c091012a0a8c14f82110566428475e447b81ee019c04882eb0f2a1e5c43688590eb61efc151829f000e0acc23d90bd1cf511ee03390cb22ba36f2218c11d038203dc033809105d610c40ba816f030e118c77d847b02c239ec0818fd288f7070407b806705d643ac3c1887d0eae019c0489087106a1f048a882a288c742c40a985850f161fb41fa443180ce02443ca879710da21643c387bf21d60a7c0b0815f056639ec8658dbc84c30c8c03582f5086246141c18deb1c263314705808f038203dc10982a30f7a1eec3e0886d10fe20d43ad87ab0f621dc43e687e70f32098406585ef09b6118c2aa847b1c6e443c6fa8419220e0fc4359866f0e2e38ec35780e30b3d443e0e0810303a2443c20b820122e3023c0c381a302de046c6d3510f83a20bd41f887170b3d11ee07b80cb22e213ac71a8e2f1fa238a40218081094638e2231c08f02ea05cc08b80050236061c6d38059028a0d8c1b98dff056a08da218c2f500d610c46688e5b1caa37ac07b809104260714885904120ae391c3d8815f10da36b43de90cb05660a72218c2f500d6023c8c481c105ea02547838e0b19e6442c07b8e8120ae040c0af8dc10346443a191c4630862155423d91871db63b5c6748e511ae20bac048806701ee070401e82b7053e1eec3e0887f106a1dc43e687e70ed6032c89c809f030e062c73d91971df6462c17583f106461c5c2868fcf1df1465e07b806705d6032c2c283f12317105c10251878706462c6f5447b88c6461c2318431011e070423d8edb1dae33a47028d7105d6019c07b803d056e0a7c3de87bb0f8221b443f88350f0e1f9c3b590eb07de027c0b08417030e081473d447b8382023c03582f508f63c1c7098213023a463e15191970f7911ee17a806b011e11ec8c4c21321ef0a8c3de886d0f62410223dc2f50382382c679910b01ee3a0487b847b03a2082429f81111e223c5c26f913e88f7070407b910b1d023c6423d8f1905ea44fc26d857d09c22e1c78b9193231111ee07b847aa1ef047417a806b0382023c20b918f1e3243dc8ce87172331467e83e87e8a31f047417a806b0382463c8ccc3f30fd2465e436878702a5463e17a8585227d11ee17a913f0b0a15f45c644639dda3c9c7328f0b1a26388c6c5806b05d2023c10980f7037e047401e82b7053a427c3de87bb0f8217bc436887f106a1d0c3ad87710f9a1dac00c808101960c84051846308f646362888f6d1ee63f447bc4431a31e10c48c3ce511cb6358472a806b05ea02348cb4431a31e461c04781c1231a070404782f508623c1c7098213023a2a460ba8445a1d20a8a218c2f50382111420b8a910ad2466488584311d0146760e8919aa1ef01ac26d84ff0a0641e478885f71e3943d617a859f09b644fa218c43107892a460e0808f198a0fbc08e90f702e9111617a81c1011e111487a8a910ad2466408e910b1d0207441028209030e03540b8919b0f261c5c43f87e707e52a466798cad056e2a441e783c4a1eb0bd403581c1011e10648cc811d21ea33cc6bc8e8101ee00f40e882050412061c08881711e2e1e543c9879110da21fc43e875b0ee21d8c04080cb0a1202828cdc56b0b3d43d617a806b0382023c87a519985ea01ac0478e0b1ab6465e82082b7213a0a7a8cac7110e61464e34491918e6e1cca8c7d18f1ca20e0c6f5518f811e07048c5918d9db63b5c7028d7105d6047415b8175053e43a68748796a3170704047806b05ea0e0c7098cc51c16356c07b8213007a0adc15187bd0f761f04436887f106a1d6c3b887cd0ed601f404080cb06420c7c04f81e509b61acc2888df51c6a46260888530a30f398c7a19185230e3b8a3f6c8350fd915a617a806b03820fbc2b49040a30f0bd403581c1011e3c2470d811d21eb41040ba90f50f6915a63d8886d0fd111162b483c507921c4c374864e887b1114388843ca30b460c77145698ad22df28c1c3831c3520763f8881ca30321f43c8517f90da21fc3d587b10f9a08e4130917d8c2e0c828bdc09703ae45a28bcc1cd01d1417682e82a2a2ef015c7e65175860e1ac28b9c06b04c145c607f84e101951dd63ba80caa2df061c0b7510380d6440a8b6c06b070641e28b5c11309e603a28b4c11322cf13d40744adf95be028a8b2c32f01d1458e19880e88f0321643c051618d72149a8afc091216145760af807ca2b720143ab5159a0c2201a8abc1870401)) (q (ReplayFast.packedGroup 6 0x24410982a30f7621fc3b887bd10da1ec43a1806b038200d408b844522de03dc065909109b617bc8d9818f007e006424084911b2546ce2f784db1a9600f400c84810922375a8b7ccb5031e32b28aac0911ae236f415b811b031e0a7c874816ea11b073482cc07120b107d6044808503ea396c67d8edb1e0e023c0e0806705ea084c15187bb0f8221fc41a87710f32423474280f50196423c6e2811f00e2056c0ed8f3909d6151c798508f811e046c0c4816ea11b01c40e6815b003e045c8a941f5811202140fa8e551dae33cc04781c100d6423c7408419214642346e051258b8e00e2846c11f00b201c40ad80d108324232851c0f702c6062487790a8a11f07340818ed723460734038815b003e040c03581c1011e423617580f7012a151c2a18f111e3213ac846903e8f930b0c3ed879390ce1f220fac089010a46cc038879300d6084c8928cd11c8e07d46d6811f02b6076c73780d100b206ec07b809105d60254851887f0f76423a851c771019613ac2a38e688f73016483341f5883206ec07b821300d60244175809502c642a43ab875b10fa21b43b787b90f461f3c065829d03f607d488382b3056a144c0c38e4b214639b2892c21300d60244175807103820a8c3de87bb0f8221b443f88350f621dc43e687e70f3245bc8aa811f02b6076c89280f7019642448e084191d5e13ac2a38ea6a38317bc07280e303820bac1f8831f064a1c5c33c82b30d66219435781871f4616140b9512583b601640e082eb19ae34a407d841901960fc42c2912502e545be175809104260a8c3dd887f0ee21ef443687b10eb61d0c0e0806b023611140c48cd701ee00fc06590910032020426d85ef089211f42488ea6a2ab0bac048821305461eec43f87e70f9a1dc43de886d0f6207040358071196a36c407b84190196424488383f109b617bc359866b0e2e378c35780d301c645540ad479381220bac0388ce91ca239ec07b81c1083246ec6de811f02b603440ed8efb238221fc3c987bb05461e0c009916ea383019c3b880cb237f13ac2a38ef2a377058c0c487a103e946ce0448085237646ca8dec0f7215146ee10981cd05d601c40ad801f006a045c08f91531b5a46ec0e485431cdd46ee668803f01ee084c081809105d60254038908f2373084c03580910f7a1eec436887f0e861d6c3d887710032020484880cb08fa17bc26d84911cd146de1ea82daa2a7040c04a9153088946ce044808519d239440e6810300e2056c08f8dbd236607348d151b3807e045c00f81c101ee019c081809105d61e440c3816f0f2a1e4c436887f0eb61dc43e6808101960c9426d86b30a2214d477c5155822e007c04882eb012a0a8c22287bb030e21fc05687cd22a9022604280891cb63b6c783808f03820bd410982a30f8220d43cc91991afa43dc8cb8e8501de062c8d282b91d820a1c790519780e207340ad50f7811e045c08f816f031e3712044c08505d643dc8cb8e55011e46cc74080fb083246646bc818b236e022478451b78076015475f82bb2109022603891b7023e056c0688088a36f35e46e080451d0239540c580fb011e421415d91b5850e3afa8d9c071021207340ad801f0111468e20b8208a2ff01ac3de917f0f75465e17580910426465c8cc91a31ac2391c15b91b1853a1eec43f87cd2339468e10982eb2346361474991af81e20adc0c591a4a35b045c08f8445235746ac0c581891a9546ae6b2818f1b61468e10991a323530adc15a91a7850e359a8d1c2eb01220a8c3dd887f0f9a1ef443687ab233a359407891a5031e468c0298db0a34b024415187c1106a1dac2228005013d4676175919ca347061c6b2818f1b62047c0a2836306e639dc0238236a3433a4c0c48dcca33b03ec20c831ea333014408080710111465e03881cd02b6463e09383c8a31b0a743dd87c110fe20d43e6876b063e027c20b9156a3130adc15a8d66888b02440e0844502dd02be08480aea1ef0bac76b8e51038243dc73d915d883203ec175915d1dc544ee2d28efa8f4302443d287a110b221fc3df87932275457604882871d7a084415a8ffd9ffa0a8a841d0830f7543de0488071039a056c016801f022e047c6de90f71ae203c415b8045031e438e871829ea1ef04240578797821202440c3816f0f2e21643df908d053d021604290f71dda3c9c7328f0b05d2023c109915d1d3a03ec8538d8b056e062c14e87c1106a1dac04f80472315461e8c38f7ca2bb45746c5918923173b1c1438f42a3130ba40478213056e0a743dd887f0f9a1ef443687ab01e2011c84f83210472185c7be51878bea3dca8aec0511fbd43de87b8e5b1db63c1c709808f0382047403582f504260e0c8c750f785d6429c89390f71caa382c0e0811d07061ed48a8cebf050e3c223dac06b041e097c3da88350f16054a87bc2eb0122084c87b8d5b05461ef43dd886d10fe1eac3d887cd1c360adc078821300d60a1c6ff804721220c8411c86171c7143de1c18213012201ac17590f6a24f0bac76b8e511c0a35c404881c1023a0adc14f87c1106a1e640b7818b031e39ec8558dbca1d7014404450a780a20404417506f80a2419a548c1c100d60e0c87547879d7a0c8e1438ee284c301440809066810b0c8c1308eed1e4e39947858d131c460ba4047821301ee02140b0815f1d3a374c0818a90810b1e1c0df80f70426) (q (ReplayFast.packedGroup 6 0x15c40b85129a0fa054a893c25f22471ecc883cff102a51ed617482870f6a3afa80ac11f202943ae057808506fe441c875510b82c24102883d0a7015e02148548e551e1633cc04781c122163a0420c908f1b820dfc42c8e0b00b23c2c07b82e9012a01ac78485431e32448c12f820f1d7e441c7888885910a3c6a891c4190f66411c83187a50fd61ddc3e583f309c246742c08f17056607e408381870159442e17480f722163c2408181cd07620822890c47f223b151c788511b8eb646f2885cf0b03820dfc705905702be3704097c059025d441e08f8071072e0e34375821d08b600e2882c2a321361f9a218c37f086143e638283a2a1ef014441750ef82361112875cf271e0e4396178908a875342e412f43a187421b9c1d450e384ca430e8498484a15302bc1748085213f0dfc845c213086341943d7909b054502be042837f1ca23bb476b8edb05e202bc6b882b701e20a7c3df90ff0fd61dac8518417083239ec771843119d200f404f8797830e0812218cd7101e23b5c15b8e51224e0a1c7f28ebd030e084484540af9ca23bb40e08ed705e23b6c042837f015e33a407b84311cf610641f7909f0fce36f484d805905460a7c00982b321f2061c05a44319ca210c470281cd038242a43cb81a31b791e5e72881c1086238140e687972153040c17882010f06105c3df87eb07dd1e5e728811b020610c470281cd05e2061c8d190f8815f02547288eed03823b5c1788edb22ba014473d80af0ee236f408d879688c70724231509f836e46ea7fec2e71ff9422e17891a4a10b02348424adf811a2b7a821c06b208541e60359078a0d7024c88e488585d244c239fc06d0e7d22060dc906a888b0bc4222487f81f2451243ec4e1220921d6175910690db024c891458f89de163a434c2f5227d219e273908a90bb01d48b5485b837244a242cc1b92215215626f913490a7023489c484d85de427a040c067010101f6033807c8107019c041407f80ce01fa0b7c08f02dd097e035825e8147023405140a7811a029a150c09105410a76048829c82e3023c0b84175811e05d2242c06d0909027e046809e8963024c258448380da120a244c06d0911121e036848682e7023c0b9426380d6098a133c06b04cd0996035826482a701a40a9414f80d2053a0a8c06902a10536034814c895f024c25740a1811a0282052c08d01490a8e04882a28967024c259429f81220a7a420c8751081207e440881e8f8b22043e2479d91021e723a1c86d0e851eae43687aa8eff21b43bf483b90fa446a40ac87d10a91fee43e88148ff31fec3fc47dd8ff61f7241cc83b1071204e41d88129097219c429484990ce2122408c8671021210e43388428dc722143714847910a213241bc885108d1fc63f8885c906b1fc441b48298fe220a2401c7f1100520ce41a885a905720d4425453990b214e23ffc85910651e9642c87a48e8321fc3a047a990fe1ffa3a3c87f0f511b8e43486e28a7320ac29c40198e8e00623a1c74300311d063a080188f6303d403387b0a147070417883eea11f019c0db80f702c600fc0c487b0a0cb01ac8a75041823a01a4832501586e6017c0a25013836e423a804c05d22413f060e790c29f5f026480a47c18132404a3ddc05f201112ee04d84ba816b025405a479980e63f0225ec09b0979130604d84c084eb01cc13a42b181320ac2248c0750921056e038815a815b025405640b3812a02ca0c2c09703091e4602b8fde8efb01cc7d7477180a204be0d1879081971adc35d8eff1df2022618690c8810b02140448eed1e4e399478582e9011e084c0978e9d01f6032c6c582b703160a743e088350ed6027c01e80472316344a065cf27025e3a7473281b71e16023c8cc8d130ede374c08f80fb00e2056c0ed8f7b01960acc15a8ec720823d0a065c21305d201ac14e87bb10fe1dc406581f589d607d23b7c0fb0236058c0c4803f21521d6e3ac887f0efa04d20fac5471ee504be78582131cca023c79382e9211a374c0978d8b01e20adc022818f21c904be8468dd31cca04bc6898f271e1607d40e185431ef507d601f80f70236084c04782e900d6151c2a18f7309023dea097c10300e243aa044c085011207d40978e5b19f63b6c7838d7d011e070417a821301da0a8c3e088350f3243dc79091971d0a062c84791a51b8a0acc15c90411d8104be175812f0eb639446b08e551c8e023415b821323611d6e175808f03821dbc3ad8cf31af23a0407b803d0832062c85190851b820acc15d8ebf1e1241061b9805f023e01c40ad80d70a8e152410e853b04b200e42de845e8f6343bc03e475b80d6070404782eb00e2084c8d682a302b61ef43dd87c101a203940ed886d10fe20d43ad87710f9a1dac82080f7019645543d890e2a2ab03dc035808f21c600f415b818b010244e419085090d6614c475650e39b3a13ac848c5471b2541061758cd7235e32b23d8c2b723491dbe04782eb1dae33a473d8d7101ee062c01e82b721c504be0978e551dae33cc0e0808f05d6151c2a18f111e3244c478d448189d6032c821876f0ee221f443f87570e82020423e8018825f42340e682eb00e202442408dad1ca233446b0803f00d6084c07b82b7053a1ef43dd87c110da21fc41a875b0f621f343b591bd20820c7c04f812f07c6056c01a91b8890342340e682eb00e207048aa815b05d6) (ReplayFast.packedGroup 6 0x64c0058085039e084c2db91d91b094636270905c9ffb03dc10982e7109a0a7485687bd0c3e46622dbc0f705ce024415b803d231912060c980f70016084c1738091010a16dc8f284811b623a4c87d91e91bea034c0688107037e04747568ffd06fe448c8324ffda1f637d408e81bf04260b9c7fe82b323e345548dcc18721d13ff6109806b05ce024414e8ffd215a426c20b86b921e646e420a51b3a08e46ca8f4c5b7010a0244173800b0426064c07b91e5090236c487d8df500b21ee40c390a123d147b621483b4a3d304740df821305ce47a2240c06b023600fc0af8df50a8e150c7538eaf038612028f2c5b7032602148f291ed1d2547be2258ea6a3db43ec6fa811d037e03dc3b8807d008614ec75151eba3d641c2874c16f21d20a8a8f5c2b323d30a743df906902dd479e8aa87bb05aa0f1a8f2c5b70326002c10982e71b62472e8ef91bca3731384759872b1d5d16de0c980f70016084c0488085039e040c8dc91cb0206073c07b821307be373408d85b71d86082402d81030122105c8508ffca3c7087412c51e1a16a02028efc75723bb42fc15151c7830e04d28e2c7af21364546850829ca29f03dc17382b522a11be637c82b51b72046c8de803f0eb51be607b821305ce454414e8db90f7a42d48de419380160b9c04286f90326359466b82b701e2471a0c9c19301fe03c46568d9b22ee36346c2821305ce0a1c8c48d67053a013c3de87ab047217446cf4193839e084c0488193195a0adc7fe90ad082e34ac35d90891a4d064e084914f0326468e02a882e83270b9c8c48d8503263b0a8a7c10904260b9c1ef82871f8246240c3829d21fe1dac417803b00a6027c6a58d67023616da7d0cd9b1de63b3237cc6f9214e335a37cc00b010a1be48e2808500a2040c8508103039e014403780ff012a21347f38f9f0bea17cc7c791d11f411be6081808500160f7c8a7812f196a046c2db8ce100b6428408181cf042602448d18ffc8b6f084c03582e701220ad4057804b109a0a748bf87bd0f5642e43a18239046e097c2db834d0df210743f9883f10d6113c2e951db889612128ecc1cf084e08228ebc1a320cd471e0c991c6a3ab076482c51d3837e04740a751d1861a473e28080e885bb0f440d842d985ba1c4c16c51cd82021ee28e5d0cb03460acc7fe8417040142b617390ad0539471e8e38e76a393061c83351c7850e3a4a8e2d1b91a0d470e4108524a0e741cc67051c18e56466a8dcc427237146ee395830d082946e608191a5839e08228a7d1a5229d46d6081907093ff1b5c4ff51b389d61dda8d8c033024e0ddc12c5041a0ca1e2482051af861a03a28d2c051020642828a7c085039e002c10980911ffa105c85ec10304111e1e83690408017002c73d80fb010a1e1c67490bd1ae20adc0c5803d013e1d9c77190b5229e01f46de816121f6381285ed0bd1dc5466685a9110a2d742d403e515d836e062401f87b0a17b453c6de90fb1c0a058407d90bd056645540c3910f00fa010c29d8ef0a21f04740b081b70eae46048878170a2ab016405a50bd82c2019c07d81b705ce02440c690bd000e0a743de909b216a1f3487991110642136c28886b31df2041c29850bd836e03ec0b0811d00fa1d5c3ae91810f4a42f40b851518422010414e913700f9453e07d818902c6046c8a2c03f22731d6c03e4787801639ec07d82e7214e35c415b818b1de61e1a870c65705bd3bce02382110647027c870829c815f024415a82111ff9002e04280af1ae203c415b82e7012244e475e91451b7a063c022809f0ece1d8c85a90bf053a002c1918ce900fa057c70285430a8e3bec77981c309d620ea8a2cee31ae244e475e80f1056e073c1738091084e43ec1438e0519d201a40df803d0412044477c8205030e027c3b387630ed642d441d87d301021444190513981e20adc1738193808e084414e90ff0ed6064a89ac7f9083944c622b86eaa243070c41d50eb80b60b5c83850a980fa415482040af815e3b8a793c30d0e461052057c0af19d203dc0428f27025e36f2793c4270206073c10081a71e4e3814847d0c5210b049c1e34f27807e046c0df815f123b01f43b8c757072f41b40a740af810a1dc46de80af1dc5032e3d587bc815f01bc0818095039e0b9c1438ebd1dfa0ad4108804b01960a743de909b0f561f3411c83210ba203fc77891771df1021604280af072e3c1c793821305e210c23dac18f21dd0e5e87580af010a1ed48548f0b1e1235e474084191caa062c8908ebf01e20ba41bf913119e600f442c908f210a382c6e082b300e20e5c1c6811f00be0dcc0a281af043a1bac1eb891d04b144c66bc8e81083239540c591b522430ba40788047057642123dac085015e42a472a90eb1af21ed4785837f226a33cc784803d01e2070404782e900d644843d790470eca1d7c3bb808109b644c475f91390142142478b913f822214ba898c03d01e21ebc3b282bb0327064c04f512183820ba41bf825f04ca004c1078ebf227200f4078808f05d201ac89090f30eca41848985121807a03c489087570eb246043b29130923b16f42dd891d007144868908080a273061c0c790151b8144d68a880f105d2011c10782bb04be1ebc83187650f96027c18f8187082e3f923dacf0b0742382c1bf80f1038204743da8cf3007a0ec4102818722521d9c3ca91318142)))) (q (q (ReplayFast.packedGroup 6 0x12c6a54885842603ec17485b7195a469c10982e9056a0a748bf8d9e8b6f03ec0c582d5856e0c8a099c00b05d202c404281331caa35847238213056e03c40e7829d0f7a43fc85a876b05aa334401e808110a642b428b85b7022239b216ac2871f82392c0c38ef28267002c174806b0162021404781931af23a0407882d519e604cc6f08e0b0a86151c78c8f11038622126f0c427039e023c0df815f1b8242246bc803d1e2e3cc441d8757010212846f04f31839e136c27184e11e3a470478c413385aa33cc01e842701e20ba403e8759209e3cc4705839121f6465c6e08117031e04cc1b183b49e6300f403e8757084e073c047806b037e42a441d837f1e62422478b4f37831e04d2798c4e309c23c748dd8f1885ab03c417482871f823afc0c3820f0576011c04f87670ed61eac85c87d3047245cc19086171e35002e728800b1dad02c604290a701623b6c72d8f0719f6446c742839705aa3cc479b514f86ce1f5c3f9841a9e630e5c07a81b7011e3cc403e8759209e247470990fb1b8a046c0c48134923b047448e4f31820e0bbc109806b0076010c795907105660a7442687bd213617bc85a90f31fa2444423f8f30872f058c0b08dc521f6384a16ac0f5036e0e5c70990fb1b8a00fc16a4397823a0e5c3ab9111094a3cea88dce5b1e0e1be470981bf023a0bbc1098427039e46e408182009ffb479c04149ff89e614ba335c1030a610b5607c82ef23ce01f2058d0a7010a19ac76b8e5519e601ac17480f713fe370487d8e0b037e04740978e8110b20dfc7fe8f1722363afc1b98059016247b416a511b82c242863b8910c9ffb43ec7058e55037e023c7fe84df09c23c4429f8f189ffb058441d875700fa010c6f0c53b1e1927fe72a811b007e27fc740818902c6446a4ffce5502361be470581bf02be1dc48de46f9884e040c0e78201034e423a16ac2d705aa1c52335c9ff020e47ac853808523ee19ac66891cb1b5a016487d8deb03723782335c9ff020e47dc8f580850cd61be402c81b7020e378685080fb020e084c03582e701220a74856909b0d6643cc26d85308df306dc07d810704260b9c04880950df2058c0b08da700e207642a185471bbe375c27590430bee02246f146f98df2016c0838de121423ff2848c4290e2927fe4ff810323d6429c04291e52122334473691cb1b5a43ec6f5816123f239c2848c9ff020647948f580850cd6453c87d909102c238d429d8e29008638e407582e7094a443e8f38080a123453c87d80eb212247c48fc9155030e38e4887807d008614ec7c35155856645528f8d0fb21220acc0db821305ce38d408e91f0a3f700dc23b514f836e03ac03582e70122453c8fd816302c2369c2a38dd709be126c8a151fb9bc247e607582e7094a44448f3d1dd0ead47960c98e46a12306dc07d821300d60b9c14e90910f7a38d483e811d10b5453e3b78ddc93ff47ac853808523ee27fc66891cb1b5a43ec6f58161229e392c8f381a923ca39c28e5c21305ce058c8e549ffa3ee47ac042866b13fe007c02c805b218a1be40b181611b4d42461738091053a42b43de909b216a43cc28891109d9b002424146f9a29e1be40c48db893ff06dc10982e713fe43ec7668e3902c204748a78ecf2372479a766d0fb01f6084c76681611c6a1aec8484ecda1f603ec8a78ffd056602b40c381a923ca3b346ff84a5221e44428f2d0fb01f60dcc8ef9111094a38d487588590e2a0dfc8f651df84260b9c8ef49ff93fe37863b78de093ff06dc07d81e104260b9c048809513fe058c0b08da700e247942a390430bea375a4ffcffd056602b40c389ff0df147de8f5821305ce429c042819319a2391c0e78427040204bc0d38dad211e37ac0af91caa3eb0ba42f986b7200245ca8f9c5f5109947ae0058e50a25f20ec89751cd861a1aba8a8c03304b1144e28981f68cd7064c005866b0202041c69380fb036e084c03582e70122417427084df20e734a429f8d208cd70214005819320e6473402c80fb036e084c03582e7012245448f98d2721f6331408e80590cd633848f3818704260b9c8f5466b89b6084c03582e701220ad4426829d215a17bc3de86b30cd634b418686af0e5634a42758d211fa2346c248804f08921d0a8f9c059012a084c03582e7012246be8a884db09c2137c2718d291a4234b40ee8075235d473687d80fb036e084c1738287239a061c874821305ce001408e8dff1c720ad48bf829ca2a31ddc87f9150a3cb136c6ee84e109c6377c6f181dd235d41ce0db821305ce41cc0808cb50312466608d90e8a0e7084c1739199053a0acc15a90f720e527fe0d687130e220f5c1ed91e513720c644ff51e58c9e16ec2e48258a3331efc83490f7202632d2848d0a1215912060d182008327002c10982e7032603dc24090911aca0adc01e829d21fe1dac8fa50918902064c00580852332044407b821305ce47948488f5d1b0a0adc01e829d215a1ef487f90b50ed6020428b8852a123424407b82e7084e43ec8ee876323e60adc01e91f590a615e404f51f38426356c0df811d05461efc834879702dd424607b821305ce47743ab91f31a96366c01f815f0102356c24d9090a3e71d5c3b180f7056e00f4429809f215a02040c785171bb947a603e803d1b09479607b82e723ba1d5c03e9111007a366c2528d9ea3bb084c8ee51998902) (q (ReplayFast.packedGroup 6 0x244035800b05423e847f691791a2632b466b9103012a1e841518cc503ee1efc84d807120d243cc0b984db0afa34a40ed854d01d2348418084ed1a5945e600590f7227545561448e1a9f430a8414f82ef0426002c7d08d13195a111488182a3023633143df8cb5039a1fac0d18f3b04013e86150829f05de084c7d08d8b088a440c15181171ab61ef48cb906fa1721dba7d0c2a1053e002c1448fa10346364e7a18213088a046c6e642a180160a846c9906f22770a246c2513985123d0a837c18720dd446e19a8adc85430a840c3829f05de084c048806b1f42344c65681c1012a0a8c3de909b20fa43cc54884db198a443e03891789f430a7c177821300163e846c582a30f7a41f45488d5b1fca10cc1e24fa185de084c56e82b3053a1ef483e83351fca0a247a18a911c353c860e081bf1c450a860c3800b05423c846c9ccad1b263e82790cf21235642de029882e9e43061c7904fed838206dc74e4fe1a0fa2a427d0c18715ba02b466b8059031232d2150c00b01c60a841034f2186522b726c9c2d107890a8619584351b0a2b74683429f801639440578ce9054235c414f8f211f4239ec0db80ed007a364a7d0c00b053e043c798c42b23491b2636586c90e293c860c3818b1cf6043c778429f815e33a41508d7101da3b5c7288eed053e3c8277fc0e70a5d3be6087852e853f394476b80af19d20a846b880ed007a002c14f807c8fcb15540ba429f831639ec087818f1b7a061c77681c105e203b4033808f0eae460485f87e510760a8c14f8013056605d42aa8f311e760d247f08ef90d8e3bfc2778fa09fc313847d0cefb03a2081a79dc417086a428c1bf908d23093cc626d810f01c60c0477f84e309de3be477d8fcf1fda081c3c1c7390e5d0a860058105012a02bc6748e511dae1e0c73d80f505423c8477682ff1e6200ec0208ef31d793cc607a81b700ce023c03e87570eba42d48c087a503ee3cc47028f39823a05ba798c07103b203a426d909705e63bfc044819322763be2790cefd0eae01f4002800708893bf61789181217e3bf400982a2854303d408281870312437c6de8ebd00b2084402080ad00fa0acc3ab90bf05411e0e3c18ee29de70b3483847839de602bc6748e510f06068c6de811b007e3c843bd81349e570a0c75e4f219ca2046c8c08efd1dda1be47028f07837e05ba77ec1c102dd3bce0c387838016041476b80af0f063bb4778c42b1db7073c100478399d2437c75e8041020a0bc43c187bd216a020c7718105086a3bf42518ef120120802760c4151d0b0d641e34e5b87ba196c17040af815e3b8a1fdc3fb01d1384e17f81dd22d137860ee81928197084414e80cb047137160c380510216419a6cec6af0d5a366e2e0864e9afb112c2414cfb8d1603a2057c289001702bc0058f20923b13ac821408983b201c4044476f86fe4192005c0af00163c223b5d173002e1212058c503016116de1ce83990dd50c8e17485f30d6e19fa0c9c30d1fc104ce2dd864e810b1704308400b815e398c005821305d2021415b829d21fe1dac078809100d602bc0c981b7031616dc3bb8323014a01246838f4d22ee3d7428690ac810b02bc73180af1b0a064c0db80fb0122002c174806b015e02148538d070266058c0b08dcd1c36076408f815b0a860dfc2a38f5f072f41948d98f5485ab42dc0fb4133826603ec8ef807d008614ec7a641338ede3732058c72b239902be04280b1015e3b6c72d8f071afa04cc74281b701de366c67d8397007a0b546e290fb123a384a16ac39705a9366e6be8edb05de396c742818b01de346c1438ec09a370ae477941339e0e396c6be813319f603b401e8d1b1b8a14ec7958f3b05de128c8874d1b84260bbc08d818f05aa057c70985431e72070c8744323807a03b419142d5831e046c01e80ed227104ce21381cf02120822057c0b1010a002c174813301f602bc72a8d6104260adc14e87bd216a0b546d690fb1bd6346c668803d02c201f268dc0fb1caa084c1748d61056e0a741438e4b008e45fc73842d581f6065402282d4815f02bc68d8d791b36058c0b08dc121f6382a6cdc03d031606dc07d8d9380fa1d643ae87650f4a3636050857503ed346e17482131a3600f42db4d1b8ede352c87d80fb1ab6047468d80431b1a1dbc29d8d4a9a370584289c07d0eae41b442d40af81f602bc6bc8cf303160a1c28980471d7d221626980a08a270ba41438f1b1d7e083c15d809f0ece1dac3d590b90fa608e48be9172815f06dc07d82e90426144c44280051a3602bc6f04d1b910a05746c98cad196a012429d8d1a9b27001410981b701f60ba4057c0af056e062c14e87bf21fe41a43b581710ae20292442c213036e023c07d82e900d616dc65688851ab6150c2a38d9d1b2613ac3bb90ff23520a72442c2e9042616dc08e80afa34e084c0db80fb05d202bc0f290e88a27084c174806b1b36221401d8de11f9a144a6f0ccad198a011487d8cb48a2703ec28990fb1ab60adc0c58ef3050e37fa289c0fb03c2144a6cdc21305d2221401d8de11f9a366a767cd930bea367a6f0c11d036e32b40c590e89b37084c07d82e9050e46248568d9b03163bcc7d086bb1d9d366e6cd8d67056a42b435d8d9e8a2746ac6f08513008a469a289c1e1235606dc04780fb1a96377415b829d215a1efc84d87a50a2643ca6f0c2b51de6) (ReplayFast.packedGroup 6 0x84c03582a30f7a42d483e90b90e86020c5489099089211f42f78e2f1b8b13cc24848659ba621946d3457d84263de46ee811b054611143de818720fa2a4471a8e731eb90646005819120dd15a62e880ca83230634075829f001615a40c8857d1b8a32b40778cd71a0e43ec8bf8cc49b8b0a243d080eb1e6115f60c8857d1a0e016487d8cc5023a084c05d80bd01d647248744481839e12022bec059042602f4075857d03b2047c0ad837f238a41922bec0bd01763714144857c8847108c216871485bb0b4c8384191842602f4075819105ba45bc77e918a85bb0a2416e87a19b0a03bc74942dd851210ac3d082dd1fc91e860e7842b01d6455c77e8e1a83231e8465a8191208202f405d811b042643a20c8cd070df233140c88efc9d933a4c07e8f5c8f4303ac05e8f310512025417f82130f42076474980fd1eba022442e904b05660a7442687bf20d2404c6f185f71bad1e8605d80bd234215f63d08e1a8ad306342b4857d1d923b6c65680ef19ad3b6e0298eda9d9315a414f818d017a3e8410982a30f7a42e476490991a5617d42a38d209f43016476dc0eb105d15f62b4800b053e063405e80eb1db63e8468380bd050a15f46c58ec71efa03cc02382b901963de42e891771ed915f610982a30f7a42e42be90a1a0ca0dfc8464fa1842602f41448ec9086310c48464edb825a068c7d08edb1a0d15a614f800b031a03ac05e85692142364a86ccf4304260a82850c29f0426002c0c680eb017a15a47f1c2891fc3344c8778cb49db739cc1448ec98426344c6628a9121b20a8a2b4cedb23423b6c68381871fc63b247f28417223615a46c54ec984263b246c28add05660a743de8f431fc2386a76dcedb0512410665a818919ad3b6e0c38e7305123b266898cc510cb0e0c820418d8016063476488651db63c22783c6950e593b6e72a8edb1b8243ec705811d037e0a0c8508ebe9db7395401f807d0eae460476d8d79031e45747838e0aa2bb10940ec90131d023c7608782089db700fc03e87572302395476d8f071c161be48098e809e0f00fc03e87572302046c7834edb820a10940c381891db63a02432c18d1e12063414f8ec90016395478588651e3a35e288ec18703163a040878e729e3b00f403e81c105ea1d5c83191411c160a0c75f8f1b041e45cc2fa911c90cb3c2c4328e549e1b083c886905304bd2196082809505ea07048a08e0b00e2023c03582831d7e3c6c1078041221a1d5c3ac906310761d1c8b984db0bde17cc2fa8f1d1e220c0407481cd03b63a0478c84e11e2e1b1c7e88f0d0ba208e41598349082e1ec48ae818710ca3702779c35106e93b260c6800b19e636e61448f08831b0a7c005818d1d923bcc17791dd0eae443403e8043007e36e289cc4e110753bce17791dd0eae47a2764d139221a01f401d8043007e36e40828ef31d8536e61418ec90a7636e289cc75705de477280ac03d0942134c03f90ed0141359e8d58d671ab6062c6fa4d67830e359c80a91391b09359e6b3818b1ced0a861508d849ce7073473951999ab61ed46d34e73886a08022b4c2130ad20dfc6c2908d05431ed46e6418d853e002c150818d20dd064e27784e11ce61b1c736418d85de084c0c6810b020a043c6568cd7031606dc0c990c1998a341c87d91991969064e0db90c0831b0bbc1098193031a462e6628d07211f076421290fb196a0a8c3df90692026335c10083d1211d063668382ef031a32b48bf8cd72313062c68d828319c145fe21281cf2207455c77e418d823a06fc177821321d2440c0c68cd6a20706fc77e81871f82073c04a82ff09b603a4285c01b20cd064e0c9850b05de0a2489c9102a27716ec2f2513983163a4a285c2ef08560a242858fe5030e440e68d82851d85142e0e7842b05de455c68d8efd2205064e28591390a16064c89d517d8ca64556344864c832701bc0ec82ff012a03a426d82ef22aa06dc0e18eaf0326384c27f8eb31d5a3a9c2fb90990f6e1fc433f86b51d61455603781d905fe02548aa5139a2760a2404a908500de0bfc1778213012201ac6e2913922aa41740ee8e3701ca13bc2708e3b1eba45e63638530a2ab03a426d8fc0a2734214860c2ef0f43084c3d05085836e06fc6fa450b8a16421489d4e85882a0f44742508588563f940d3908507320f1a842d085232d3f061778213012201ac82e450b8a16061c8aa8efd85de084c0df87a1823a43a2285c1cf05fe3f0470d82ef042601ac0df8d8500de024404a8add01d20acc26d90c085430a7c1778213012201ac00582a102160414087811319a2344c66b8cad1fda349c0c587a121d20a8c77e81f7000a426c3b190f30a160282150c00b054241be3b78cd09b1b10d4731476f8512398a150c29f05de084c00582a10ede3fb483791391a26335c2228efd0f4200143b18d8ca2730bbc68d828505123b0a881c2851bfd41be04e82ef0426061c0c591ab19ae3a7402982a30f7a41f43d58a911bea46b414281451cee0d8c02382b9046d1dbe17782131fc61dbc68987b522060a8c65a8cc50f7a41bc846476f85de346c8c582ef0426111415181170f7a42e42be876f232d3f8e04e82ef0426061c0c78fa11a2645bc15187bd0f7e41f43f58a911e763f8c6624fa1a2720bbc10982a30f7a1efc85c87eb0afa3f9421a8f3b1b9915f6144918520c90a8614f82ef0426))) (q (ReplayFast.packedGroup 6 0x3c7407181b5039a07442b48205030e068c674456985de084c035818d05461ef485c8ce11c6e38e427784eb1c7638bc84c86c70bde0d247e882b3050638a46ff80430ad1338610982ef05461ef485c8ce08edf0bbc109842b0edd1e5e00580b7015e0b44150810f1e621e5a728c5cb0dd51e5e08787971ca23b0c0da81cd03a239ec7a14ec38402061c7a1821300d607040c68445023a3d747618e1b09c215347af4e5185de084c03580911ca206d40e681d11cf63de47bd84e10eee43fc14e82b32196362c14182b91d8d39ee177821300d6063415187bd2172338477d4e51821e0bbc1008187034633a41778213088a0a8c08e87bd217242846ad8d1b050637fa3cbc2ef04261dbe21a8e7b1e850a8608787971f4207343b887971f42073479d810f05de084c0358f430382063415184db0f7e41a47aa876f1ca20a827aac2131eaa0a823cbc10f086a469421a8f1d042606d40e681d11fc2046c0af8e230f2e11127f0c2ef042601ac0488dd31b4e36f46ef4d93823a364a6ebcdd31bbe375c0e084eb0319378e6e98de31bbe0704277818c9f433cec70d4f5584260bbc15187bf0fd6070420b83ef06fe460c6e681cd02b6046c00f91529e77057c6e64f2b89c2377a674c28319d13bee71a84e11c6d394604a820101d201c48b84ce1870641923b7c10f0cf3038c104447d823a057c2228dd285a302bc1778213016e002c23e876f19a2335c7768d0719a239441778ce1036e19e46898f2b084a044c16e8fc109b60b4469684ef09da41ca168c2ff02261b1c6ce83490e460b4233cce5105de06dc109806b031a3bc41518cc50f7a1efc85c87eb1e56084c177811f0cf201c426d8113012a03a40ed8d2909de45e4696467981c60c040ad8d2d06fe099c33c83f49ca3341c6938efb1a260bbc72881051e5539461778ce1036e3944795d18919593946177821300d6024404a91ae99c3016402f8cad1ca2338277dc1b7042601ac0c684e109be34a46908ef10a9a3312778c21305de0a8c3df87eb023a0e0c22281e521453bb666b81b7196a41040ae90c11fc124767588ea71d5e17d40e1891c8edf002c057810b216e1dba761cf431eba3d5426f818c9ca3062c68d476f8ede0a1408582ef051243dc8d58e5088fb02bc17782130016043c23e90ab19a23b0c77682ef042601ac04881b5039e07340e88d13198a34a46dec11d0706364e231847a88fb043c1098d9319a211f40c38f311fc111f623e8d069b271dbc0878dbd030e0a247988d929b7b043c1448dbc9ddb08040c381a3195a346c67082831a0d3b0e2158d131cf7441479d4e519b0a346c7614e059b2602ba6decdbd1de243626dec10f21ed359e1448cd099d3362c68d8ec6853f349c1448f5c815f02dc0058e51015e33a4033829f1cf603d40b181611dc636f470290fb0a863bb477d91bf1acd3af622d86ea9acf39ec0db818d002608440c88ebd030e437c6b3429f815e33a405b800b1e5603b46b8829f1b7a3df686581a305a610cc1024f2b9e563b8a7b9c80f09053cae00580b7015e33a414f8dbd021e10d47388d7108fa061c79591a51dd93cae1788d1b1e5539c621a86f98346081214fc10f02be3b8c77e8e0483230244178905e831b0244178905c816f002c14f818d01d602f405b819119e603d407c80ed1d023c5c6bc8e711caa1be475f82831e111be66e0803f012a083c37c82ff039e21747888f1b093a17d40418a91a0a645ca37cc20f1e161be47058efd1e111be61c18a910f12097a0c8c00b1b7202de0c680bb017a03ac14f800b032203d407c80ed016e391c7368d610df236b4738c05923ad1be604a803f0df20bfc0e7885d23ba39a43ab8083093a39c237cce650df23db66f58e631dfb073421a82088df30e0c08c90650f12053205bc18d032203b407a80bd01d60a7c00580b71aca1be477e8d8b1b0a073c21590fb2206356a77ec21305461ef483e90b9152242846ad46f99a96046c37c8f311b15219615985ef10991dc621582088df3084c22282a3030e1ef483e8a91233239cc15040b7831a064407c80f5017602f414f800b016e1dc40978ead1d26084c87d82831bea39dc08e80410df11dc605b818d032203d414f8213017a03ac00587711d3a0a8c3de907d0f562a446fa811f0ef606a41e2477b80b2437c05681451cee0acc1b18041046d1dc610990cb03460acc14e87bd217241941bf908d08fa46147a1447d886a081205bc18d03220a7c00580b701f203d405d80bd08fa36c4756803f0236084c37cd1b905fe3ac47fe857d812a128c24e8ea31d4e402442e447d817a03ac23e8dcd017a477401f811b0ef6471c0e7842b01d6081a168c2d10e2911f621581cf23ba1dec37c847d22ae00fc299c11b026911f60e7842b2206369a05bc18d032203e407a829f042602dc05e806b0a6636c4756811b007e0a8c3de90b521721d0c2248083213211f42f78dc51d4d14ce0c6819101f202dc05e80eb053e002c2be85331b9a046c01f8770886710ec21987148ee3084c03582a30f7a42d485c874301064264224847d0bde37147aa453381d610d4299866b839a0822299c0eb017a03e42be80b710ca046c01f8efd1c4610d405d8f7d0a6601747b684a30ee2020a299c0eb05ba19ac7d081a70e2a1b2c1a482b3109a14cc2fa84f31ee53e8607590668cd7039c198866a9dfb) (q (ReplayFast.packedGroup 6 0x77c7a18f550411077e0e68770832710d40c98d611ce236b40af866b1bd5064e21a82ef0426064c73881df0862356a0efc11d041208140e78187088a362a0c9c2130cd6082410281cf030e11f46d390ef1c4505ce005906f02e6022405780b70016064c0ef81ef1a0e3b6c04441ef817603ac17782130512335c07781ef03c607c4656805905ba07d466290fb023e344c15187bf0fd6428c1f8837f0e2e056c07180e503b634a438c8d2d0d8e36720fac05905ba0a247788d13084a28c40d487150d9614b20efc2ef04263bb414480eb105e01443d0419382e602240058ec903be0a2407e8d2682e7064c0b98396832705cc7318173011203ac057800b03263cc46838fe700a243620c9c08901d6002c0fa81cd0ee202240b98463001605cc68381f50326061c7024193a2363f920b9c0af05de084c0058d6702e610c4005808901d602bc177821302e607340c98289211d05ce04480bb01d602bc1778213001610d40b990ab198a047414f81cf0ab50a7e08e876e82e710d41048205039e05ca0fac089001607d407e829e83eb002c23d81f5011202bc0058397017603ac1448435198a349c08e80f3195a12043b741f5801611ec04480af001607d468380eb21ee118a0fac0bb03ea0b4408d8569039e0a243b7c2ef0426344c1c182a322521ef22b4c1f5023610d405d80eb05de084c2add1b9040111ee0ef8e9288c73d740798d84872f42ac68342d1851233120fac2891969077e1448cd6832703ac1098435040205ce0c38fe2811302bc177821300d6024405b82d103260224723816302c2398c6d68deb21f6150c7328e6f0376151c73484eb20b902260c982d1015e0bbc0358091016e002c044846303be05cc0fa811f21f607640ad8f5f1d260dfc2a381bd072d07d61778213012242140fa80e508f6058471b8e390ad2410c2f9855a8ad313bc2adc76f1c7511ee0fa80e5210a0bbc10980911d5e3ac43b78eb309de17cc82141f5a10a044c0fa81611c6e3f0426d87b483eb421417f811305de084c0488eaf1d2610947e0891d09b613bc42e8eb300621b1c2488865069105ce2a181dd210a07d40b08fc10ab61cac71d84ed02e507d617f81131f823a4c2128eb10a7e3a9c27685f51d6621343638ce883bf002c05b80af05a2064c231808905de01ac0488fed08f615a40ef87971ef607d43bb90472132151c8c3479788c602242b481df1fda084c035818d0a8e1e5c68d84ef09d63e5268dcf9109da3e8a3cbc0e50edf044c8bc45698ede047c0ad837f0ad11dbe7f68113042601ac3b7818d09b61e5c0b08e370f6b13bc8bc8e3a8f2f0bbc109806b012237d46de8eae88f7064c7f6800b016e02bc1688463042601ac27a847b01c6076c3b7818d1a3605842ce85410a7e38bc2768e3b0d8e021635780850d5915f62e4912488f7150c23d456985de422a23dcfed02260bbc109806b0ede063415187bf0fd611ec0b0855b0e2e0fc420b853f1c5e13b471d83010d8e0d2471c82b323e5156e27a919a88f7084c17782a30f7e1fac6fa811d070611ec1fa85550e2e43d2231c46301120bbc03580910afa15a487d8f5f1d263d740de84e10b4a1dd43ff855b0b1115a6842856902c23bec7e045698ad23f022bec543210a1e5c7e0446381120bbc109806b01223fb4231857d03b61ed4109806b031a151c6c984e109d63e3a6c9cf9d09be3e422bec08908c63fb4109806b0ede077c0c6857d1a3536362fe86030dd5346e10982ef05461ef483e8df5023a0e0c0a944639fda0bbc109806b0122118c08f815b06fe150c87287b59ef246347bd44639fda0bbc109806b01221dbc0c687b51df604740b0838308f6118c75747b584261dbc7f6806b031a1e5e3cb857d82c215f23cbcead09be14fc753476f9d3a0584711457d9c6a137c0b9c53f1c5d0226177821300d60a840388d9302e61e5c089857d05fe07641c890c5082a00b409386fd1c2602241e387110e5915f615082ef042601ac3b782a30f7a42d46c680e303b6346c08d8163007e1ed42228eb11aca061c2be80809a37084c0358d1b054136367f6876f031a136c08982a100e236340b187b51aca150c04a8eaf01d213bc1808eb29b1b0a842a18d1b8a8e375a3cbc06b04260bbc15080910546426c2a18547123a06dc0b1879721e515a675684e11d5d05ce6c982a1082e10947f6876f1b1a06342b482a301c6076c3df90690fd60fc468d871709b6044c7f68ddf1bc6161436386ad02e6367432b8187016646aa6c9cdcd02c63a4a6c6c41705423fb43b7818d0ad20a8c0ed87bf0fd60fc43cb8d1b8236058c23d85851d5d1e5e7958ddc8edf374c0b18e9c8ad3105c038818d0546136c3df87eb21460dfc0ad802d003e045c8d68445020a061c074832b01590a861508df502c6369a150c15f02c236c20c9c2d1015e0bbc05b800b054215a46d68d1b1cda36343b7810f01ca073c0e681d11cca37ac7378797032614d268dc5691b5a0bbc6c68d1b1cca073c3b74d1b9b1a0bbc68d876f8ede398a68dc1d11cde13843cb81cd1bd51e5e177806b012207141c190ba8edf043c100818703460a0c6b08d1b1c9515a6087815f1ed90a86005810f05a202bc05b82a10ede469400580b7015e0b44150876f0f2e15a478e81b5039a07447a182ef042601ac04891851ebe364c70d4ce985660d222b4c10f05de) (ReplayFast.packedGroup 6 0x45567f58490a2a71404248514b8b821942783c7371e0d44de07280d5041144b606a80d30e561ac2894c4550975449e37f872ea24b0bb40789096a23b157c0ba510583920be48965103837e04740a950f780d2071c3bb50f588ba1baa877c2ef04cd1b5617e82c704420ac2368c6d10e1e1b52876c1c502a53f0e7e1867ea1d307cc872c84d0e19436627e864108ba12f26dcc3cb1b71434e438883f0ba5432e1e58714a1831a3c37d872ca1771bc438350ad8e0a1baa851c62321b5428636f836aa11f16bc2e94fa38dfe10047d1508d8aca35fc2a9508b88d2189c2e950858c46421442185d50db21b7c384902d06d542163ed887706d61b6c3845083839e38ea839c633208a1c6a837c5b90bc9417e1ab813b06f5417633185b50c65414e1f2841c9b37026c04c8d9aa09710fc824c30f0d7d41066728edf092e3b82809ced51dc618c477550099082218a6b0c5af0baa35844224fed812a026432e825305c12a4654880808fc71bec3f148b98a2e1af245bc8b71ef23fb245bcf79117215c445b4ffd9f721c727c8c6531f213fe6330871c9b5736bc6d5818b1a853fb62bc857312653f9e1ea809501320cf47ca4fe5869a04c41b44fe3812a025c0d84fe1a1a60da27e1c8330eed3f062d785d49f471ce43984f8f87b23e3a7d0c74f0d793e7632b8ff89f2b196c16f439789ca0e5a7c8c09b013245527c7c24505c13df63798f7c9ef73dec1c34f7d870e1c2c7bdc75310f53de604d80970ad53db604a8097035d3d7e82a814c844f089c11486ea9eab1bac11483c69e77024417387769e7313942288489229612ca798c4e908a217dc2444f2b823a2022790c56709853c6e04984e710753c6617a81c9212d3c5e37a871c9e23043c785c1cf01d13c2608781d101d13bf620e87f30fea1f5c4398fb49df7189c3118c0c9df31874310861918093bc63348c189107220c4374eed8b5e3f1276dc6230bb63b5e7e187089d9316bc2ec4ec78de61c1a761c4c9098a351a75fc6bf1d671d3c43b4eaf909a3eda0c9c19309053ab625d86509d4f14043964ea38222040c6a64e9d89be126c740c2d1090d39ee29f845b0e5a17f42484e77856a0a6a739c63100f139c601e84c9014139be2af84ae9ccb06fc79c4e55a2d61d9a725d0ed013d391e31886809c77026418280e89c6f046408e8d36901301a44044e358232063c717c1bf02de44040a74e29a26e0a6a711c2130535386e03180389c17170c702c7030dd537fe173831f21060a6a6fac2e704220ad414e4de389da17c42424d7f89f235fa6efc35107b60dda6ebc6351ba70f7c6e6c29707813706169810520e136f63ec87f49b730fdc1ac83c08b0b161433b871a9b63140c7eb4dad8b5a17526d3c24506e93676332871c9b270c1420a4d8b8ca61c526bfc4590921359e42088509acb196436b4d618fba0d9a6adc353078d34b60bf81b09a531c142a94d1b8e0a0e92689c73b06861b3a683c3d3049a0df2679c34d07ca0e1a674c3d30e291f0e42387c299c30aac7fd46378cca18da66bc5bb0c91331639d8343088d32d6438870a995b1cec38a493f927e0da24b3c5bf0b7a00e249fc6db0e151b2e3658966867f024c0488636865b0cb419f491d879e1c52432c69701d1213686e841c8f7f0f4438a47b582820dea3d7c31905811eae0bf85668f430f7c20e47978556192a3bdc5bb0bcd1dc615583c08edf086c15846f9812602442b446cb8aea24fa363c87310a119ae19a843e8ad316bc31c455b8dfa1cd2284c06b101a42548239097001e45ca240c09309d220ea23ec095020603a223dc10708c7017483344458eca201a218c0f901da03dc6bf439788a2127416ec48505a3456c04042cd83a204448b342a180d2219c7f98152853f0bac20c83ee846f010c07b84a3010107d62e0864883e30bac20c81ef8eee1fb41f741a98086125c2428193a2b601fa0b9c125232d04ce2c8856481971ad42f8867e816f07141c1814c815f03cc02484d3014501ee32a813280f30ad410890ac8017002c05b80791dae36e4679807b1d02058c0b08f091b82382c2a18f1921f63c2c17a80f51caa06dc047806b0a8e3c44275883b0eae02bc0408041032502be24e8f1a80f73c246dc8cf3086a02bc03d80ed0df235e203dc0af1b7233cc72a81731af200f40658e0b21f6423488e8f0b06fe0bd41418ebf041e097c03d87af208e136c3b2875f014202042848ef91e2d032e72a8435021e06fc08e81a90196469478540cb85ea032a0d4c20f03270a0c75f4173886a043c86581a309020b347398f0b1d7e382c79082f5041e0474065c383224d02be6dc8cf31b82057c705810f1df9022602e907080f7023c03582f50382412203cc0b7001602bc04480eb017e05cc03d80f501f201e407681931d5a35947498e4705de084c03581ef00b20b740f88df521f6047c74e82a30f7a42543d590b90ef6419484c818703520dfc2f784450e2a056c00a84370d96038c241834905063a9c1598eb11cee3f4406541f180b20b746708e9d05fe1094758906703521c5436583490e7a0acc391884d0be63aca065c0cb0ba23a8a0f7ce47054236c40f78e9d218a007c0938ffb078e0f4405641ef8236024422282a3030e04c43de90df0f561d0c73b8237056602b402e854723de3a8a0c9c1931cc6064c0f78f7d1b0907be0c98fa1039a))))) (q (q (q (ReplayFast.packedGroup 6 0xba4917847f0ece052c1d44ef58ac60612765c1b901f62022735c78b053f1fb414f4e23853643fc79d4d958e6e1c52690cd2100de46bc8f48d089a430b5407080cf093612742978f62995710bc865450f838e053a16ac50f00ea0b5407080cf1eb212942978f568a17437438642d59966143c16a91af1956142c0af8d21084e3a82690c50b00ea01cc6908ef71f2e3cd47bb82e901f24862690c07500e6129477a8f331eea0ba407b92188a1701d4038850a99e30c6420f4ce79f0612842518f96999f0a0c2f34cab886a3a8216ac50f00ea0b54755807501c2033c252852f1d5122560e2920a8a1738c42528e3285ab32ac44a850f094a142c65980f5007e0b5403a80711c651ec60dc87b09957142c8d7850f196601c403a8e310232058c07a91448a1746bc2878cb302c603d4067807500e601c400d8187032a06242858ef51c62365473581b9015a0acc65590df058e3b2c789910d041e0bbc7144cab80e201d471880731dea3ccc65591bd22821d5c7ba90bf077a388c789450b9966061c28784a5032a01d42858d96995701d417482f505de3c941de8f0485ab06e416a488f837203d416a450f80de01d40388cc3196634142878cd5037204640ae814f20fa1e8c8d78d2301fa22540fb8187032a32ac07e806f00ea01c466181b9023205740a7878b0fa63fc40398ce7019e019400d80ad056634846788ccf058e14742888cf9111e0ba43ba4d2180de01d40388cc3037204640ae814f0f0a426c0398ce705de388a667c0cf003602b4159807300ea01bc67382c719f20ba407d8320914b065407780a08a1f01d40378071198604644528ea100de01d40388cc3084e34440e2807319ce10d467c82e9070648d407f850f216221a40468ccf033e32aa287c06f00ea143c26e85111a4225bc8f68caca46b03740678202a4671c141d54f37808a3cda65bc4610a7925968d2896499670384067852f196632dc03a806f24663464691849f1a4948ce4518d1f092634ba918c493198d228e24c88a2a4133acc35e4f858706216216ac16105aa01f265bcf850946128465b9208a45f0aec0514f85996e32cc8d780751f073e0c2528f84a3fb21dc3864eef8b1220d43c64cb7893a126c24b91fd196703840678cb30a763bbc037853b196d40d68c685b907961c0c2f38dd9849a0ed23a4c3cd06f514a63a48528996701d48d7853b1bb201d40379035196548b6107825ea457067c83352298cd217e2913c07500e21b942a952258cd20f9478b481387a20612253c813094d488e3738552a44303dc174921f907620243ab800500f948761099042a1330bbc84c521b81c2033c8fb8530a43307148a052179106436a23fc2e9041e0aec56f80a308fe1d9c85c9172a42b1bcc857878ea42705fc1ac83c2a4233a5424d8e90a3331c148cc51e790e21f5c3c75035894a376a777c49b1ddd085e2b19128842b085c10a86e2996f46bc8f38cb69a3b202c84a8ff1212e00340a748a5a35e348a451c4951a392286452870b206a1c3437688a30c4e2282907d1af1a5d48362dc85e69027204c43c520b85ea4502904c0e1019e01d42978f96a4031cec86551fda35e3e22656cea1236632b2777c49d0a5e3792309c7d706d9183e30986e50c1d3a8606e80cf0411390e0dc8e429c33125c7a74dcb802212224a3c6c90525225603a806f23fa251c6828f4b1b9647f40378075128e34140388e1902be2252285c0cf0a15399e836814c928f480425091fd0a1e145428f851d00ea01c444a9209128e14ec71381611d41251e06e80cf00ea01cc038802b0036080c8d98209033a10e4213894708ee389c7778f6b10d2399a4a3c7150cb2251a904c895240212948fe807500e248240af8e32a41347f490084a500ea376a903c5af240b434c38652038dde1c6a900c07523fa01bc0398ce700e2330c287851f01ba033c2d38cd5040608242138d11038a0e0c17a8869199e067c0ce8cab1966023408c90b0a3ff083c8bf51fd8a3a47f428a8946a3fb126424d806f0926347c29d8cb923ca037406791ff0e7608248fe51ff80de126424d84931a3e47dc8f2853b19721c548d991fda3c247e60ae91d6a3ef00ac00d865908ed469637d91a4a3db038401591eca3e711442574f2b837e3caa8f8c7d706cd47be11985daa3db194c25e51eb9e9634128f4c07500de341424c8d0aa3cf01d40378cb9093232ca16ec017000e0b728f2c07500e201bc66484991985478603a806f19b6126466a51df8cb217928eec3d5067a111a8ebc89b112b145444a4dcb8a76372a8e6c4770a793d2e24d84a11e95472e3ab88050905472622280a0a38f126c24c8d30a38b197438a51c1a21a1d5c12e883aa29f0d348a741a9889606a28dfd115064132fe0ae8cbe9b4b46fc0b081631b4946fe6d7815f1be1448e8918266a373195425e51b381ba033c10483d7040546be07080cf0a5d46b63fc888ca35715d444a51a987a205fc0d651a78fae0da274fc3831d3d469603a80730d1e184a450d18d114146861e68714a3370ff41e58442a3330d641d5518d80ea01cc8c5c5b90c21462631882a2a30f1d74405849b0906002403f51858c8a191c305518384420ce4158429f83760a7a8bfc2e920851cfe39f9172a2e30ac48b7c35922d70f3c1e1516785ee45ca8aec52523c220928abc4dd098a12bc23588011031) (q (ReplayFast.packedGroup 6 0x4bbe14b8568a5db0ff48fb52eb90562032974c3430da120de41b886ea5cf08cc866c5ad0de24332972c3450dad40ae3eb884f253a0da27dac3df2055211642288430fba21dc7da52e3868610fa970c23321ab43547db50cf869a433a963c297258d4b7e3e083b123ad4b7618383c0a2c70d148b152db83da07944d452d9a5124b2425e405b80b602d296bca5d259e295296ac23325a70d341b352d1a41a183c13b86d0a59f16d43398632a59b0f2c1ac83f707854b2e38191d6a59313c427e86cca58f46ac2b452c5869a4aea961c61921754b0619c92aaa57f041c83352bd88ba172a95dc22d06cd4ae60c18566a56f1b9c80652b589e212f2959c40b0dfe1cc2958c7010c154abe1ac8e0aa55b116427c84bca26b44d444652ab84920b6a92ac45524a93b060c28ec0a3ef47dc39852a99ff60f040ea8184a54f006c49450d5869a4352952c6fd0dd54a8e0f681e513c94a8619a929f905e0a3a782c3d51e09184e309870aa53b1b7c31c529b827200e2816d02d0e19491e9238a32a533039420a499583da265294bc3b107413abe1f28eaea52b03940ad5293869a0daa878d0f10e154a4619c82e2965f2cbc59c528f8dee0f9438e473588161cd2946c111035d4a2e39c872c8e6b1bfc39a528988ba11542f252878de246ac82e525d8c3a49c492e8888a50b187485d528387ca1e3c80e871ca50318a4383527f8cd218747df527d874a49ee0e98125030949e686a870ca45f0ff491752778c461afa93ac4fd0d59478637791e110a12cbe2b78b2ea4e721cc3865249866a4922938c6f50cd21c6a606c6650ce63032285c50b083d184e3098870a4df00e4936c3610dd549ae2b78b28a4d3055c694512f81fe44ba933c6231f89499619d82e2a45f1ce4917488391061c2a931c6650c4632ca782c33505c5304e7828c12a4c319947df51e7a3ce3eda92fc2550bd5497643990daa4b719a478b5259839603a2369c33d0da5495e3108c6ca4ab09242f552538d8e42ea928c2490bd9493e5258623149149364388706a4970cd421e524984920b8a923c1e7136d49163638636a48707cc4c45241860e1b3a917c7330e621bec81a4af79f6e2bda8aec0f922b939ee2a28e7a832307040c8418d838206328d8c11f2361260627e898085ab186416a52298dea48a28c3c0f9230d455e2269156a24b02348924f1980d63c6274ec0f91d390a860e382a0819713b406551af8dd246ba792c5071e491d5632b875483bf043c0ef4f3782363cda8c1c047245d44761819182914712744514f118386447277dc6191df5221607988849c5f0bfc788411d823a38ba80ac0f3202921f607e887c90eb03ec43a486d89ca21b22c7c1c90b1d219e0368866995b1374656489b83ae226a91fc1d71de9229602288a4a3bb1cec8ee523d8c2e36b291dc3e5204146ee0ee91ba9a0f0ecc683485381da214a806c3cb201946e639c91b8a3670d4c8d94cd78caa335a7f6c3d91fd9430639b90c09f5f190c7d75237917a15e449b5219a0ce017490c47c3a46e023404888d312c21f0c4b65239897a115429e523791a608cc4b0523585121b4290dc5f70e7d486602c853ca41f034c06a82b1006e12f28fcc503060e03a28fbc6e7078147a61878442a3cb08cc16151e190e61c223e1c2c30f861be28ebc359074523a6474857111c946f6472857511dd46e62009126a3670f341e047738ee6000c00881928f071bf43c151af87860f241e78faea3571b1c38542dd85ba098a8b3c6e90c2145162dd86550bcd450636091079d661c32877d05500fd437e1a983cd0785434e15a919ca06b13f418386450d551cfe16e873e9f77140c0ee872b0b3d3e0e10990ee9eeb164c2b34c8b8c4a187c3148c8a9e4b126c6734f139e0a30443318c169e0b19a43328c0a9df31c0c2dc860a9def0f1c162900e9d43310c2348c0a9c97185c3128623181d349e6038ef91801228601e88a09a43083c17a825e99d703cc2718ade99c71bac8988cc78b8a00e2659c6ef1f761c6a369c73b0da532b622684c5095d260e20a83cb078d26063228f208f8308843e048a181da392c03e446d809e127c2e8846c913713ec2b1859e912f0494862489183b21052354c21904e91a9e35380e70d511d5615582da88ff44040ba42d58de216b4869870881c317dc8b3401b80e201bc00d82d501c2033c23f87550a5e331a3aac01b23c911fe038849b093a46bc71e401b9966006c032c12d0a79006e0328d2105aa32cc07080cf00de1d54448815f112e006c23f852f19b111fe039806f235e33ac2fa89830c5226048fb8cac8037057c08c807500e601bc2f7860f1136006c90d847f19b2349c272845100e601bc6758ea1084e122468a880b038a0e0c883489b81c2033c0378f0519b21b0c29a401b8056006c38a903508ed225e037920e91231d54032889b114221e441c85a90af615dc2b788910f56225a3aac755196605748d547559966057444d43a98eaa1c6a032ccb323f20b5424c849b1a4201948f080cf00de00ac00d91b31e0a11dc38a865d20e232ba032c2d5196634840228ef70056006c7898ea123663c1421a871523ae11dc0798499093601cc03780650bc633b46958cff19c613241d44f138936478277bc47f05aa348424d8ef70e2a4784782c4391d413bde24d91b323c111fe070802b003646e423b43a9841e) (ReplayFast.packedGroup 6 0x48049a4926b0cb21bbc9679345241a0856116857126764cbc49b834d07ca4b4c8a787d5062e3ee43ef8585247640442c38557042a45fa9a4d26b268e4d169679344a68f16e499352cf8dde4b3c42888730e1215c43108bdaa68b15c461753438a3a18a49a0d20921b54c7614b931ca04f409c29e533f957e4cf62b88ab2a6772de42b88b6aa67315c461952df87ee36e438292dea66f0d6420583c2a66b0a5c999c35908160f02998c2330c464bee37791f0a5db1154260522f879648bc39c92ec97331bbc3798b98a05b40b41b651f1a1b63f1443886df23e106060c092fb26574c6c992c575263f15bc612531b98b24bf62b88c3098cf0b5463352fb8f56060496c52f38cb6247296cd2e925b12f862ba8be0a5d315dc2ba8a56a5b330c42bc8a6aa5a315d42b78c208cef15dc5544181830219dc935d26b0ae215bc61a526b98ba30a62ba8c28a4a70684742502b83420f12632c27f0c1d2b26564856f15a52996632856f18e5273e4e78c5d0ae629ba4e7c56f0aee299233bc1810cee41d427e92530e6e43048c883df07fa40ac997926b0c324b1c2b7857521d2273a963cb170ae22c92815ca1b07a21c5432c902aa4a7060483a84fd09e24ba433b81810982117483a84fd01ca039c80384ab25a230dc37792c724a54b4696c8677030241d427e84f1200e196c2558c3720561bbc968932524d54b6633b81810982117401b907509fa0394073900709564c1c158902b24a74c3c61b83d124a64bf493552c98f820f02935d26b16654a261e383c3060a0ac2815cb270ade2cc250dca1b143a15cc5924a1b8ade15dc50d4677830219dc83a84f109fa1b4c97984c1006e41d407384f109fa1b4c1588db908aa4bec29e812d0da640ac61b86ef0c261c2c11988710fae0da41a69288986f30dc2b78c2b8aea30aa815d3150dde1f0c1a690308f872e0c2b78b7a8cef060496c90750982115433b873725663c1c27e919107be1bb425587c307a2365432d932f0a7a04b43858613205621c443d87d70ff20da420d834d056a4a2654c856f152d1f0e964865b0cb24c6a33bc1810982115422e907501ca039c96c84ab25124cac997853d025a19dc32d931f0dda1bbc37986eb186e0d642ba8b768cef19dc2b7857518562ac437782330c2519de2d785cd0f8630dc37792530c2619dc1198a99255e2b3261bcc370ae2317a995c5cd006a4cac98d8297079e3b02944c18125114cbe5d88bb30ae22ef25d8c56f0aea2ec2944c4c108aa14f40969288a63f14f409683d12056184c14b822d263e0b82944c455251215bc2ba930718414a26944932d985a15c462a532ba62e1bbc815c53d025a1c2c8158870a64f0d64856531f87a214f409681a10e160f1c438834b234d4b660c092d8a63b0f7c1e252d98ae615e42bb8c1ea5af1ba41e0418183024b5a420c7d910820dac91b85d8a5af1eac52d47e18af2314a0c0c1810fc147b6230930083031eac0c0930ea3c311548d5c06108ed32d631091e1259d06068d58567030248048f686590cb61eac90c93170dde4b5c2ba8a0f046632d296bc5af141608cc7e28627147946ae2b38181240247b432c865b0f5615dc2bc91ab186d47b61fe91eca35748642bb8579156608cc3778cb5a63e32d23f0c7ab14b646ac3f05289a0de4a24438870b0dde4c72944c6590fae0db411685eca3571eac956865909564a2496c84bd0e6e13c427e931725a21bbc99391ab25ad4ca62df823f0bcd4b5e98b92d7259e15d453453278dde15e42bb8c2f264b46ac9675323828e07cc0b2506f8cb241ba98ec6f118f54c4e37786f118911f863d58a5b0fc21eac98e9312a6431c04375531da63a4c6e90c85af264215d4507931b14814c865058a3d263708cc98d531f907e1f5c764923706d94c7690c85af0af215dc559823317b64c6e3138fc50db649e291bc46100c9285650a857715fd1f863d587e114b748dc52d857514dd48de2bc8577186922ce64392cf18f11f8698987ab116628bc956865b123a1cdc3d584ab262e48642d79253263648dc3f08a270cef0f941a68fb71d5e3df4438886f10f606e43eb884f0fbe1fe496986332022106c33b928381f647fa3f0c6ef0af22dac617834d07ca3abc0cb928306d219843eb87e0a63715d42bb8a2526330f947db8eaf10de168c7dc9020a43348642ba857714a528be5178bb30af228c2517c5750aee28ba459c359255a196c48e873725721eac255931711664864929931b0af24c64534531b985e4c6638182730dd643643075219985a15e453348b386b2196c1e7809b095615d42bb88b314a6494c90c8a54a62f4c5c61b857914e14c5e2ba857714b94c5663a857518814c4e3d5930fa61e4c4658b857914394c3e2ba857714314c3658c8579143d486638192af0dd612f42e280d500724864948d2912617018c984c05f0a794c1e32c92888fc31f841c2825b0c1d1b4e32d86d28e9b1d3438452fb8cb24bea982c41507814116319904524054c0e1ac83c8a6033b5c8475253a59e186492952ffa59e411497c52f38e6e0f2c1fe873323ee13f434b92f309854bf6957841507821b9c30552fba512130297cc6730dea1c6a97bc34d10d632d2965c27325954bd61a583c0a5e700dc15852f185620f02056c10301593b060c28ec1078947b68f6865b0e261c3c04d873323ee13f434b920f01d1))) (q (ReplayFast.packedGroup 6 0x1c2c438883f06f608b465b8ec89207240c9db8b80a7770f440a0837b201e4ee60bf926aa76f4ed429e86fd22614ed611e824b00714ece7e2822d20094ec60bf80370f564dfe2c8937ea75f1f143f953ad8b864c82873d0e70a492e5e3118b968ff71cdc34790c10d9e384c36647638ff61d8a8fec84323f94eae15a939e9c470b9c71153a981fe1ae49d3c2ed20794bde37992f6959f2b3c9708b869ffb4b3c074485f9ffa217a9d2c7750ffe1622964c3592592475a9aac3d100664d529d1c57515614dc618c9370a74320fc23085d899c705ec04b83530282338c29e47c984661f2280dc3d1035a42f407181cf20354e7e2d786348e9719cc3a54f559eaa4a229cec3191f621fdc20d539ba0121b026ded01f1b7a0da28e7c075239d4e662ba8bdca72f05fc2b5539582fe4d929c9c65f0e293ef67de870a8fef1d3c3fb539181ca14ba9c7c6fb0e5d30d62b88c34a71b09342f44cb58cca1e4a2c2c58519692cbe1e88353125200e459780df082a46ca12bc13d04ae0dea9c5d1b5271301740d84d93878e364c1e1538786321afa9c2c70f088d4c961fe9324a707105480d538189f612f29bfc4bd0ad54df63148fb0a6f70a5c31a5379862e3acc942426d84da184214dc2110e861ef414d53778b7217a29bac65924194dce32c85eca6e307cc20f536d8dfa36528dac1ad236a06c29b5c057051d4d5e2dc8e049b9b093c2f64b9786321d323e4c7c906cd2d2e1a686f30709009604b802526b52d169a983c0965f4db49ab4929812e00bc94449238dde1bcc3788b96848716fc11f85ea842b085423a847307a22cbc1a981411fc60dec12193570037006c491857512512cbe10a936b0f5605fc2b58b0d89f64bd257ac5190a3a2c0a10ac3d1042a0d4c0a0824d06f5085610a933926d514de2da86630c69085610a83d1165e1eac0bf853d0af615ac0a084fb0a7e15045d892890dd20d648ef8dcd0a6e489c57a8b0d162218745854b0d8c52187c5a24af58c22182c13886ac8a6f489c29b8b111626309c58645378a3a2c749b88b4b15ea199437b8536a6e3309c9b7c57516452c762ba8b1ca44f15d458f4dcd96724d749134b2f842a14f40a08dcd165e4dbc2ee935ca6df1774913cb17166a2cec904cb37160e199486d8517241137361e8865924024d648ef853d027e04e42df85bd1b9a3fac06e859f244d4db606f82b0a6d708549b4c5dd258d4d9e2b88b16a6cb0f4485e83c326c7073c0d653618c522c2a9aecb070c522cda613c665196517762ba856f1629085610a8c270bba1eac0bf859725ea15aa9adc3c3078a02649a945dda6b6309c239847507a208545ba932f0e720ff438a85dd0dfa4a943c18d950a064d749a9935f812e02641e2535d81be4634355535b882e309c23a847307a208549ac86fd17624d5c06780dd0112082429d81b2a6b3033406b82091ed94d5e1e8935300724d560bd9288a6a70d7c1b08038a69f16fc1154c27842a4ce429e812d042a41449a78c26a64b0f141e180990dce4c9294ad00720ea4a542a952b7a56e36529a7d34f06d21f7443d926b1f6e4d2a9a8c3fd08814d3e1a6934aa69b14747d850bd835a42f40d8534b8aea15bc5b4505187a20d6420586ff078241449a4c2270561414620583590782414418385430e69309e10a9339184d4d1618c841aa67b0bec1584c27a4d6085461393398b261eaa992c73907fa406c1e2901d860e1cba613c3d1042a309c80e52fd88be00e2613c543184e41461ac840b0dfe4b241d5501d87a2085480e8c278a7a04b46138fe1267540761ac873508161bfc7d0c3c11f5e1baa78bc13520a207da6cac73907fa1cc2613c34d26752dd632c8d94842b0f4410a87ab02fe15ac27d92f50a7a15040968bb125120d2c1ac8b75184e3c5c2ba8c529e2f15d47f08b76984f321c7f08b8c96eb08540bf856b0f5613ec97a853d07a215045d892890dd2477c1ac834b025a15ec6138f17189a407433285751f422dd280ec57518a131362ba8c4c9e2f4a241a58f16984f08543d5817f0ad613ec1e892f5184e407297ac455097940762bd853d0a8204b45d8928906960d6478b8c7f19062e2c3328fa18dee1c6c80e83689e2f1bbc8184c298cca480a613c2150f5605fc2b584fb260e12f25d8c35f0b7e1baa10acc37042a2ec42b78c2897630854613856f264a196490086ef07a215d45d893190e162da4438886f06b24d1c4278fb91846375e2da86731bae3c5a613c56f0dde4c94613866507521bbc2ba85a10e162f647d08876984f15d461352cf83fe110a94dc70304e616e430646e18dc2409a10ac215186d2ef61a58366842b4c6c5de8c5d042a316c3328c1f0dde1c2c5f4914f90ee145c7d0c6291f4137362df85bd253614f25ded31b24d608541e893390ae219945598bdb0c52436c7df879310e22ef41ef82b50fae0a5c97a8366977b1994438886f109e3ee431b855924051e4e75f90da862f19a430e86bc842b0f4432c9201042a316455f8bbd18ba307c18b8be91b9a315c9069347045a2de496984cf0fb61f543c98fb9058618c49474dcd8b6a19cc31090db1f7e21c41ef83e5109e2de431a83591b990c5e32c8c5d18b22fa465a8c57241a4d1c11690d516f1085697e933d0cb2480418b84ad186a1bbc5ed8585185e48349a382148b0b188486d886f1f72156497c43178cb2) (q (ReplayFast.packedGroup 6 0x3f8606980d50d613ef627b852e9d930d7401c4e2b89ea14ba713c6b10da135863778fbc87531bbc1d44ce380d64882663c1411981317662e90bc9983417c1bd83550071321e382835d0dd52ef63eb8bbc98ff3eec2cf81db24651dce036877298e705e42b54c6b82b234a2091c1230dd531760e881ac831b084c0c640b1815206ba015c3dd0b76195c155864b005631740bf8567078a0c3439581dd1d0900ae2dd86570556192c32784fd01360f74629802b0dce31740bf8567078a48046f0918d0161317615585bb0cae193c32584fd24aa12ea1fdc3f907f500ae04d83dd1ff60f040bb817f07f203a401584ba98a70f74054833b05bd313631185af0466499c36d8d60987f189c3118b62986b188c1f28fbe97331c043064b819c56330424d8e2696fb11848474b698b5e422a597c23323e12cae083808893c7278c2b889da9643034c068841495ef117c9a94af38b5e18ca569c29323460a32567c61b19312b16491870692eb0ecc6624971a4c232d41ef91e892df08cc97d495b846624a693c86df278123769da837491670f9420d488988c20b52420c3e5226a4a3a2eec3d1081e05dc1e14591881a40741e042158bb208542c88c7307a217741a5835306b22cc45c186f3206204b429e8c2d0ae231540bf895b035a06c40ff80888bbb176410a85911d924cb22c8c575108217742ec821525a20d4c1ac834b02fe1eac99c856b0b2248e409688890dde40c458c488996823f845c848418bb2085476492d0907b15d458c45dd842a17642ba8c3e8bb317641a983590bba20f459a8acf18fd20f646e88410b5e17742ec8359107a24a454c86f30e1621c441f8ab321162aa241ec8dd116621042ee85d906b20d2c1e8817f0f5615ac2bd8591095648e441e812d111123762ee85d906a64b1c2ee85d906a62104459835915de1bcc59d83d102fe1eac2b5857b09562da2459c8b3267221042ee85d906b225ba459c5d906a6177499c92c6908349ac2ee85d906b22e2c1a585af06a62ce456988dd190e1bdc119884110a225c44ba817f0f5615ac2bd8591095648e483988b30cc22c8246ed33924d520f654c8c3515a917762ee85d906b220f446e8af30ade2df49708ac495e70d641a5817f0f5615ac27d9239025a40c499c8b9891bb1774626483d8bba17641a98b1c8bbb17641ac883d11ba2cac2ee4a9d8ade4e8a2eec8dd0bb912fe25f929491bb20f42ec8359069605fc3d5856b0b2248e409688dd02fe15ac25587ab0af64ce42d783d111122e0454e8fb710e22abc55e883f211522262d7823310820dac86a885111121f6c2b48843052e3f041e2862707be40cc5b348dd87a21eac2c8817f0ad648e4255857b1ef24ce42d7835906a62bdc82292ff165e19847db835906a623745908af295ef2bdc438883f1626422c5914c35965e3eda5c0c6ef16d31c2c597c87110de213c7dc8569263a40ca595c56f274117762ec83530bb920f641e926a96430d841af86e90dce04fc01c8903891a182a41ec5d906a61ba41a587ab02fe15ac99c883d120612ac2bd85af0466210442886330aea198429f92b118a64bfc623495b87a24d641ac87ab02fe4ce42ca901b270604fc069820920e206ba481c575157520f62ba8b208bb320f496f890312b63b242ec896fa67e24a6970933a9207256c7648902907b256c494883d263524a641e895b267e24a42d785d912de1bbc41e895b04663f143138be90ae22f6a4b7c83d12b64cfc494883d0bb2256c97093c5267525ae38086eb12cb170c663492992b620f4481cc3518b920f63d58593107909b62e2826c8bb3256c1e885d9166a05041bd900f02fe4c6a2eccec912b61764963483d87a205fc7aa8705165d17662ec883d0dde2e02423c17f078520f64ad935507a224a44238b3512d620f46404847908e15542ec895b26ce16bc4ad83d102820dec11693c10c32188c61b83d102820dec9aa8929276e25944b748478bb2256c423933920a2240c59248479d92317a41ec141276e0dea2ecc95b16720f440a0837b201e256c5958c8718fe0f440a0837b045a16bc4b8853d08c2018c2ec883d1f72211c6eb8c790e02338a595c95b07a205041bd897126aa24a49db495b8ade256a441c6ef1105256e4ad83d116d24ec476493bb16562b1463582330dde433c96f8b7c96572da496f8b2aa78347f42ea4b2b8b5e256c76493bb27822a5c7db8871107e2ac48458aa692b72da496f895b1d922cac2d793bb15da3edc438883f162a422c58253c785d603fc81f53c387624b8a9d0d3c127454b8e39d92e296d34eec4ad83d116d21c147aa817f27864f1c9d186ef215a16ac11986130e1604b443893a10a794f1e1e88b690e0a3d540bf93c5a0a230da9e1c3d10e0a3d540bf85dca7834b849a54b2f87a205fc59787aa96d34eec9e093bf274615d49df92e116d147b68f6853ca783256c2ee93bf87a21eac0bf9339165d4ef618c8fb10b4e107a9ddcec924d54ec61fe86fd1f421e0a764c3d102fe4ec49444c6788161bfc96447c9869a1f22597c5951b25256e1e8814106ee0ecc2b793bb12b61bbc38b83d102820dec807817f02ee08b41bb93550e1621c441f823d04960ebc597853d08c244c4764870118cd256e2b793bb07a205041bb83af12070f440a0837b201e05fc9aa892912061bcc5c08c6b12b64eda5c0c3d10282) (ReplayFast.packedGroup 6 0x2874116871714de0ffc86a8a2687ff0ec41398703276e183428086ad06020ffc21f471f84e61c0c36ec5c10c1907be0e484e103dd158627081c9278d129e253870686270f4ca1942bf946250d44378fb910e21f5c38b8a6f0dde48f415f8a670796158438e83df062629b439d8343286e10fc12683b1143a4b145134313946250d44378fb90dde158438e83df24060f2c43b874f10e2213c3eb86dd0bce072445e88bb049209345078a1d25761af43c9834d09c20c4c18d81ee8dbb16ac37485bb07824dec5354561a86a21c43eb86611a2629b42b08669045a09345348a1d06ce0d2c1a69357144d1586332877b14d50afe518923d14de1bbca1a886f1f7221dc3a78871109e4f7c53693f9141e2cbc50e83b3057e480c38e92770af60f7c187843d117e4a9c8d992331fde437c14b805f047a04840e5939f0072061453583878972159215fca6f0dde48f49ef8a6d141e2cbc50e93b3076650d443787df1f7221dc3a78871105a1f1441f88bd0cc2199433786710cd229ac53485c103ea192c14b92331fde0abc02f822d0baa1b742d985610e3e50e41fb8a27070a0e1c0e3904306361b0407982bea8730ecc7a34561895622fc95383df0e32437c0b681210ac200e425c8a5ea7671b7c1a593b2a7f328c49ef8a6d247a29bca1a886f1f7221dc3a78871107e0f5419a943927f21d5453553f98cca4fe2a1cc2b30dde28c445e88bb045a17547e085ab14d60aac3cb8db90cc2289c35e92030e3a49dc0e483eb28614f7e1a1873b247a29bc377943510de3ee4438884f0dae1b3c330871d07be4f7c5078b2f143a0ecca1c53df87aa50bc088820303960f1414b82ab273e29aa91eca6f0dde50d44378fb910e2213c45f92a727be299c30c862314d229b439d83430dae1b3c33086870d261c7453583df273e0a5c91e53df94de1bbc38b943510de3ee443887d7287629b439d8343286e1b3c116824d0cc2287438e836707be4f7aa1dc629148150e61e9843ea86f0d0c39d93750dae1b3c2f385ed09ee16ec3588fe106160a3c02b882ea7bf0f2c1a6843f0762289a91ec3cb078a110c0e593dea14b496c852923ca86b40945375029875a40a2a19c3ad1de550c607f84e1207d4fe62d7884310964fe42ea542f87aa0cf439d8442a85b018c908542b8b261592a14c65b2401509e038935b024a00e283fc1cb012e044483f516181fe4582a12c1a1030944ae033912a96b32d642b78b5aa79300fc08d818901ea05c49e4807ea8471314236542181320c0c074541f89ca1144241541d823606dc0b8541b838e054aa0cc5bb0c95505e34486cea82b1a24325541381ee0202a08c3d72811503e2e08796a80b50141d5540d82fe502e1e883c2a18713b410790c2a8131cec6c554078c8a12f2a02c3df11054f5e1a693d6a807168435e5401892e3e22759ceb30e114ffe0af815d19b54ff637486e5074d4fee39b9126a7f34e7c116829705b54fde3448cd6a7eb196c39d833d0d9d1dc61e78770a7e71e5c15592d68f2f195c3cb53f1860e089c8b8524987aa49228c3c4df230d4fbe0ae93eea6a31ce49a8531b8ca64c6a4bac3d312e9373632c8dcc84af0f6c12b4755879e1d528c1c0f123054e4632e9390a4670f3491951c180d6470283bc06920ed07c60dd81f09a3b01a468e50938bee3cc48498264a18717dc86180e0a7df06e48f453ed8942010c03f53eb8f661d7403e800722e5064e0b0918709363fc442d8015000a064a795c08f1e550cee19d832b01d14fa63bc87f10d09369e1ec8da6a7cf1bec352872ea7cb430434787e31c261b3a9f1c7fb0fc54f861ec8714a7bf044486453dd848a3fba9edc22d0bb54f6632c85e6909b213438453d7826240c2432c69510c94f561808f088807101420180e8a6a30f2c9a850218afe4082932c0a924c94ec606980d50d59411607180e50d593ef60ab83a6874b0e9413c83aa804b0f4404b809901ae0364742802481bf196499493b107ba092419c92c1241a17b42f382e3013216f42dd805d01523ef406f802720894f4e2de84730bc94f4632c93cf88ea37329e6c27d07554f2e37486e5074909ae135822a9f7b1cec7de53c9a0c21d629e2c6050dd54eee2b2856b0266075c07453b78e0618429d8c65907a208542dd85e50bce093c11f847324024d649d0c01b208b4d4c8224cc788ea331a822d04500714e462df82410bcd19e60698678a7073de48398038a6cf151475e5355807205ec9ad4da5a4aa167a675c04919d532fe1a88e0a996336946698cbf19614c76239853ca6371a1c32552ff812e02641e352fb9fc21b42908c09b24214b7e0ee83c2a58f1c4436752b19d9242b294ac12d2059499e17d83010c95495606893909f7b3ef47f086ce910b0124442523386a60dda910c1d3024a056a908c455007147c634087f10fdd47a608c814ea38f0cf41714f338a02154a57bc6e915ed3cb618686b099e71bdc6794cfd99fa3cb424b8f329c4f484466940df9fd600e429780df1c4d46366e291530da141ce0be937f0aca159c25e817d1fd505e60bc8566a0a31b9c8c69352a08b04e40bd93649f7b1b5c7de86ce9ef71bbc7bd9024a0671c0c76486ea9f4f3e648e38fa69a0b12642528d04826f179c37485bd0b7e0dec09b803886af0d541ab8038998f0f6c2398cc69d930d6c764501d871a1baa80dc5490dd5)))) (q (q (ReplayFast.packedGroup 6 0x1ce44da8c4d075e26c43798709260221dc3a7884513423ec426889d0908b2774388838513ca16bc43189eb13da188c2ec8c4d075e26c43798fc5045a211439c89b50e1221c443d87f92602213c763829719d13b1e16d8fb5236531361c289e50bb227b443189eb0c46277439c83b50e2231343864cbf81520b8a626d333052e0e144f285af10c627ac4f6862310e220fc4278ce90ba527761c289e510c627ac4f686230bb227741d883b31d8e26a24eec38513ca218c4f589ed0bb2211465f83af135231344ee4cbfa3420ed24eec91d134117664f686fb0bb227a42e08cbf135227744d883510dd5481e091803893bb32fc4d488450bb227a434c85c10c960e144f2886313d6188c4ee86f3052e1c2443887c505563fbc4d0822d057932fe2ec89e90d321704422864b070a279443189eb0c46256c15589a08bb3176465f89a88bb317649ee89a0997f0e144f2886313d6188c65f8ec78b5e26c476386f3069a21c443793010dc61f5c8cac4610dc119ae39c83d5080219aa674c639099627424eec9b50e7233a22ecc2b30c5e0e144f2886313d6188c37d85d9131e15cc4ee91951dda08b41198fef1351465637989b10816164c8ca92c8997f102c965489f854e3fea422c9ed113e118465f89a910c627ac1c289e50c46211411989a10cae481c4f44845870a279443189eb0c4621142ed4cbf870a279443189eb13da188c44f846128a208b403185db08ee210c65f88771d8d514638989d110c627ac4e1851713da227c1c289e510c627ac31184610df614ec1bd86e906a226c437984a7260211e44f486990c154f8e33091b8a3f700848fd52a7a6a61baa44fc38513ca218c4f589ed0c4627444e1852d08d2145c7c4486393da0e144f2889f0ca627444f489c30c4e218a44fd2a7113e4f8a431c9c308d2481a430c69923710e16953889f27ca27ac4e183850c5227b21c2c9ed070a2744953889f27ca27ac4e185170b721b0443188730e0e1bcc99389b0870b0e14953889f27ca27ac4f6862913850e164e185b9254e227c9f289eb28da26d439c86fb070a218443187d710e627442dc89ed28a208b412689a90af2263c1eb86eb0e2a0d2c2f1806506d5514618794511d8f3b1c4d8546d86322684a35c2491bb319742f34385a54e227c9f2852d13a227ac28b85b90df61af433086eb069627b437d85b90c1a096c7b1838b13621bcc384886f0fbe0e141ef872f0e1e1ce46ec920ca7cb1cdc347865927ca1b329eac50327a94e6e9cd85daa8d31bf42ce8730a5bf075c96f54678df61a64306546380ce518aa32c0f701f603fc66c546380d201b46614cbd837e06dc65e53b381ee1aec9d941f98b4a07e2a30c06701ee0b9c3ba545b8e2606ba014c037005e00a401083d11689445688a910ca40715fc9014f17823206e478b5449a8324e7a91fc65705560f141e086e9025248fc327531b8b824c6a6afd45b2892357aa2fc3af1de5517634381f4a8b706546af5459a14a2812962c5f52589395e048808f1cad09b6380826d117e00e2a2bc6450561486e276921aa8ab03b404054538d4e1aac2818730a8a30ec4139828ca89f1ce42018730a89b11a42e9544b876210f2a1ac27f2869357e6b181891abd51260c78e449d673acc3605447861a1ab2a22c033028928362b88a0ca88716ec32a926722d137961eb81ae842f13ec10b4ddb9bca126c6ed544189f644a218fc2b705ce0c7aa1fc45708ed445688a831ea0b70bac82d543d807a01faa1dc4f125e94fe600f93f8a873018c01c847312e150d61cd8393087950ce2f08970a833084415a8dfea7f300d423b53df82ba350a9e3c09105ce0ad481f53b385ce0c924c9ca69132607cc51a50bda17a07340d652c58a12121495dc011137b005c821499b93362f2c4de81e71475266e4cd8a7103ca27ba4cdc1f303da266a91ec45d0ad6159c58685e8a36f1954a0c468589de1a121c4c06900d60e22867d0a705152ae632d91b68e3741f48f445818cde160438d4ab581ee46fc04048cd8ade2ac2464c7150ca6085245ec8bd15162aec55286291572189c55a88cd1192188455b865927c62af43779375045a16e486793271529412e11690d494631374293497180c6096245ecabb117a28c44b8500987ca35826efc353200928c61269375157218a455248bd917a2ada4b8cab50c4e2a9245fc5c3091a184245ec6211549212e2bb8ab2905b05046ef445d8ace15ac22e93808aaf13ec25d44d78cd236b4852883f07be218482543ff8d7a40242e942bf857e0ffc3898a3114de135c32d83430cb2283c5338557198a4b8c14a81cf0ef7042410144d794620afc5368a6f0dde135c1d98a1d0ef6299c31190db165e21c443b8a0f109e1d3c32b8a6b14a21f6e332930115e61f5626286bc8ef729b438b8a6f0e261c3c32a8a6b14a21994520852d0c52145c7d489712762411410144d794da29bc5288a410a5a18a428b8f6287ff28c411683ff14ce29bc377877b14da3b6c3118fc50b5e29ac32b8a0f14a22cbc50e83b3049602d426b8d888ef729bc377865314d616bc7e286271481155e1d883b3144e4b8450e43ff8e261c3c32e8655047e093432c85df14d6287453683ff14d2155c1a68a2707620fdc6dc933d087d155e2da86f5049a287495d87db0faa212c7dc86e320ba49c42ab84ab0af6159452f43ff849a) (q (ReplayFast.packedGroup 6 0x38ac9c08d4d0c5e1ae407f8fc2a2070b9417e82ff1a7a3514109838304ce1e24881512f8d7244ba97acd531e1b13b42778d490e8f14fc6a742399a6a0e6c6a242258122181c6a4806d1aa203ac06a80d101a603341128ca3021a0424a798d4d1a72350426f86bb05ce0ad481e81bd29d6353a112c211045a181c6a48d510bde03ac06a8041093a02041cb87570eb2352c85f82250e8e350415a8df5047218bc97a9482844b044c6a6822509be138c6a486071aa508960898d4d008217bc1128e9d1a9108960878d3901d6019c04886071aa60bcc440883b1a6a06f4a7d42238216328c020810f1a72044c6a680eb01a606e40b08f0d1a7a088ca52827506fe01f482a949c844703ac0858ca3022635340878d391e1a34f40b081b90082034c1128d49044609d41bf807d2a131d5c8368150844b043c69c810b1946044c6a680eb0325088e075810b1946044c6a6810f1a723c3469e8223044a529aa52c4df09c23524a528d4e9e1b02440b081b905de3c34440920b06fe13842718d431a8a353c6a99507884a46eaa82c1612a07056c69a4e7785ce39da0b9c1c7038606f469a8d3702e634e2a80c309006604a4a8086eb215a1c0413a550180660c242ff94c904e953fe40294c90f321df46a485ef090e53f624e8d50a9f715346a74fd989c23f62a7ccd4304f234eaa7bd4b71a7553d60099172a9e701bc08580e8a9e306ec175883aa9df02441789096a29b0ba41778d41229a34fa70dd1311c3553b66a183931a6953ae0dc85431a6953a624c8d50a9cf1214a72c5f51aa1538e0848ea319464bcca70c04129b5537e0208396a9bb007c7ef54db81f20202a6cc2eb1a89535e6a094d58512350aa69c0ff0d7614aaa68c0cb1aa14bce24d849319461e446a35035860e13f432286b1206a12f439b803725e60ac2a67c73725e5533615a8320a5d70e4c6a14de389da121a315c5f11a8e520c24a8de325d618aaa65c1cb1a7153261c78d42a43b024490e54b9a98a52e2a63c01701c1531607f82f70936486aa61d43b1a8d52f635b85f3297a5306048808f297f34fc1de8d36a97b0ba403590430eee40f4106821310660acc69f867f076e0ef431783b92511526e2f98a91293552ee27c80750d6e17cc1748e3b1a7e42643db87f10cfe18bc95654b9994652de1438d429523000c0078a90a96b024c26e907aa95f0f440d940cb8be2126435c80ff09be032c2429095295d032e35c80ff0932137c06594af904a52ba065c01700121ae417680ff296a0c8415985f10932137c85a90b9010245cc6518d3d04f634ec15a8d3f0f8218bc0658815104252baa5ac5f10932137c3e79095090d52c66a082ed01fe126c90d8d3d296252ce13c8d42a963350424d86b909be03fc69d804101021d8441494afa2c215d42955197a95e34e48cb8127024a34dc0e08d45084e4d9410254af836e488469b54ad8bee112c2768488a203440c8808e64a9570f7405481b2a9531bfc39b840b079a1cbc34492c8a8e315cc6104dab8cb60ce4a384d5f9abe36aaa53c5450dd552962a59036a947159c7ea50b38d520a5274fcfb71721356607a90b29aab0f3c74f42b99aaa0ae415a8d589aab355415b8dfc8aa3154437554a19d92346aa4fc73728d13776a4f8ddd099a3532a4fc4d3098a352aa4ec16102a128c62628a30a9370bdc83d5489a9120b82723c2f31c8d1b7634386dca933202468e801509053a7e7fd81d5078139f66fb8e9f1cf9525e37486431305525608690b6a9272ffc2ba8be6a92326fc2ba89c294472d5c2bc8a22a91b126c2498d1ea49309cc1494f8f803a00bc12c94892919254e04a80991f1d24ce7bc893292731974924493392a624e42b7893292a715c42ba8952a91f23ac2b888e69cb7025404c8e5aa91300740179488a91b0f747ca548b87b605047f1548986720962a43c09501321c3c38882e09b6f0ae415b8db6a90b0f2c97f4d9b8cae366a8a5c09b0132452a305c6e70dd2182a900c22d05b13e5604a80991f29339e24e8ce699bf0d6497f4ca98132025c1ac8ffa994f19649004ca5994e337c65282b51951337e15b82b919bd459e3739166a90734ec2e88d46a607026404b840b260552060c581f6a8ff00c400e84768c231c0c13986110dd20e8a8acc099012e356e1e583c499df026404b83cd1ab533768ac8f10994f329c66e82bb19dd3ff61ee8ffca8fb0f3ca3e82a7168951f601c818326b551ee2dd803505560d843cb807b1ff613f40c184baa8f3026404d807aa4bf197423a925ea8ef0aac1e7875528eb0b84a39c10520cd51c61ec824505b551be08491a29e673ccc39650af8de642bc969546d8dbe0d9a7fec33b1ff951461c289e68107020c8add15b283d14c608384f10a6129c61558db8857f0afc53853ed900a1ff28e4c0f3283e13248e452b7838a47a28d0c0f927d93c1e10d942c9d8f13248ae484d8de62132674c59b1e0d26b64d6823313e9313634b86ce93bb1c0c1d5489da2a6154a44cc6570b82192a431cee91c3e0e0c7a3484583a2072c95b47d58cc61f5482e45d98b821a643254385908a27a434c87170bde0e144f2886313d617644f68899281e268244cc623113222744ad89a9075e0ecc4d889b50de60c64384887710f61d3c3fc8cf11f621afc20d81bb01fa138c1f093e8908b0e144f2886313d627b431185d913ba) (ReplayFast.packedGroup 6 0x353405b84e11a9e21a406ec53f1a9102de05b8ca324aa35347e18d39210e35140ee8d4f0b4a0a7c132907b01ba34f40da80d1234620bc69d8057041e351c82182f71aa635446ee82c4a10f49546a6829f04ca21a46a490870a8e34d2843c0dd1a7a49546a6829f20f606d417a916ca0f749546a6829f01ba34f404780c11a6e074c0ea8d3504ce351205bcfc31a7249546a6829f01ba34f483d808f0006003469b81d303aa34d46a2816121de02da83dd2551a9a0a7c13280dd1a7a06d4a2b907a9f8749546a6829f04ca037469e81b52906072c0e78ca31a6e351404782f520f50a7e07c80fd053d09962f782651f86328a6eec8691a92116406e8d3d05ea0bbc6a28d3f03aa07744c042c5a4aa353406e8d3d00d606d40718d4b1bba113429288251046208440088171076508c25882ef05d234ec3178d3f1a82086c16282b09f8721a46a480e501a21244011882e84cb17bc4348d49036a039413284911afe114c6a58d47012652ea132c0dd1a7a0bd412e8d4504ca3f0c84354bb808644aa434c0dd1a7a21a469a81d91a8a0bd492a8d4d039a34e407e94bb1946126c26f873f0bee354c92a8d4d10d234d40e68d3901fa137c0e98d37011e06d406e8d3d00d607646a282f503b6353c2d294bb1946126c7ec86b30eea1ffc07280e30bde1abc38b858b0aaa157c6a5912b2252010c6a354bb81ba34f403592551a9a21a469a81cd1a7203f426f81d31a6e023c0da81d91a8a0bd484b909501a220bc02b8d472937124c6be4869a4aa35344348d3901fa137c06e8d3d00d606d4a5d8d4503aa34dc04794cb2936425c84a94e9090d526e06e8d3d05d2350492a8d4d10d234e426f80fd0326526aa65c0dd29ca34f2a5dd2551a9a21a469c84df01fa037469e82f529ca099a434d2551a9a137c06e8d3d2906072c0e78ca31a6e351407c8868a9375354651545785ea351413294bb1f8741548884265839e076469c81611a6903760da826528ae34e4a4181cb03a2073c6518d371a9e351406e808f1aa6350c13e82791aa2350469d80f705d601047e18d4d293644ac27584e71a92352c3038d7ea937128c24e8d471a92181c7e84fc3894a3f0aa2bd10904ca06d40b080f51a6a350c0ec81d303b609e413e8d451a6e353c6a88d3b1a820bac04780410a8e352424e84eb22550996a8b82650d5303ec07b829f9a72520c6514265a93606d40718d43050209e46518d511a76019c35482650ebe353c3e994cb1a8a0bac78d8d4b053e34d40e68d390832434c8ce88331a7e0acc6a9822128ad0a7e6a18281299635441328d4f293641b414f8d39039638dc28754cba93641b4a5dc1b503b2075469a8e37029d526e3ab86a9221120ce17694ba8d533544a8b949b01c603dc888910d093a34ec6a486a90c0e354c2a388331a69526ea598d3b2a2e5294651804106fe03dc03e875720da421c6a183931aa234d4854829f299634da843c1cf03b2075469c90871a6941e6a648d449f871384895426583b607740e88d35053e34e206ecf0d1aa206d407280d101ba34f417b85f31f8634d40b08d39039607440e78d371a9e351404787190706099483c87b701f21fc46a686830d6614d27e1c2f7036a073469c80f52a2a526a06ec06700ee06d441980dd1f8634d46a281d3039a34dc69c808f01ea20ec6a187cb2a15545624e910b8a8e3522419c833039e34e48858161221352946514833a94a328c419808f1a6e072c69c81612a2920ce6518d4505f206d488481611a8634e413e827903a235046a88d3b1a9e03dc35b804109de1c6487b912b1066127425184a50d0635246a38d4d0bde3f42884cca31a8a0be4a8a8d390396074469b8d4f09de54640208d3b04ee442407b8d40aa3307446a784ef05f201a40da903b01ee545ea888d40aa2b0a7c6a8510ba94a07746a784ef03aa34dc65180f501ba3caa14fd511053d421e8858d36853f54546a98ca301ea35140da80e31a8244541bf829f210d44566518d4508320bac07a94b31a76010488a82b3056a34fc11087990efa0ac46a485ef0c8a0e5c6a55515994603d46a295111a821adc43a87cf296642d4a89d10d1a75544613e8d42aa1709f46a0841929771adc1925109811e06d4a8591089f87073c0ec81d51a7234d469b80f502c23caa06ec0e501a2037465180bd05e60be41768d3f1a8a350484181d903aa34e469a8e3702c209dc69d85138082144a191c075126603a471d82e506120bfc69f8d3d1a82084c7e191730f6e1fc419186312976352aa87c2f709b613fc27984f90d06353c6a68d4b094a03e4a5a85830a55089607c912a84470bcc6a982e71a820894111550d893a032405e82e508a254342f786a91a7601048e58080aa1b02f41cb950b808253e2a7dc2eb05f235046a9811309ee451a16ec49d0bea0b72a75c5190af207daa68c4dd089a12c2315cd47089618aaa5cc27f29a23502a52c2811a85520e3c8853ca3a3128c891c49108a6351a7e1c9330bea17cc6a491d11aa519fe6a986b909c603fc2f782e50a8e34d403481c504ce34f41818d3f1e7620cc33f86830c621c646a58d4f1f863f52133c1c500d20e0c8819097216242e40098266a207003400791229fff1ae407f82e506120c1469e8d3f297234ec84c8fff29993f0e24692f51aa617bc04882e501a615342b18d351a6e01a40df91031a82))) (q (ReplayFast.packedGroup 6 0x139c2aec77520d23c420f5c729073a260a0f1c1eb031a351413f8125016e0a7c2c78d4d09ea13c42b681e3194603dc07a8d411a7210ac84441e39a6e0a7c6a684f11a9613d46a7855f09e6354ca4181ab0c1e520c69c8d3d053e35342798d490bee298c0f189de83d706346a281eb1a860e448cb41eb89b609fc69e806b024a34dc04780bd003e1dd43bb909720d2411c84a81eb1aa6157427c84f11a9235342fb94c701aa21544178ca28abb049469b808f017a136c13f8d3d00d61dd483481171a963c442a8c5431a9d07ae08b8550831b049469b811703d61c9c834818d0aa3140c27e93f0831b1c9c83481eb0b1e049469b81c104fe34f40938117006a15443d9855d1a9606343f28fe88abb049469b81c10e4e41a408b855d02e91ece0f5858f024a34dc13f8d3d006a049c2a8872720d2045c6a793c51a6e3c840c6c06b0c5e19140c68d3e8aa31ecc6a784eb09ce35246a5916d0aa11ece2a68d490f6613946a547b3a1b2153c375472783d6163c0928d37038209fc69e806b011e049c05e80350eea1ffc6a7872709be15346a44727806a049c0f581251a6e070404780bd04fe34f4035858f0eea00b401380b709b603a43ff8d4f0fa21ecc1ef80331a9a3a8c8b48d391a82106419286b30d0a35242728d4b0e4e17bc84c8d3f0c8a20d2393c6ab0d5e190439386ea8fff13ac6a486859b1a454a2c7c027005a02dc075829f01d213dc6a641eb824a34dc0e083df04fe34f409380bd022e009c0168033016e354c2c780eb053e03a46a684f309ea13c46a48d4f1a9617dc38c855f03d6215c40d868510da18bc41a8d3e83d70a7c6a684f51a9e13c46a5855f017e41a43ff81710b16061c0f58ff71a71163e6a981251a6e070413f8d3d00d6023c05e8c650eea425c3ff90950b1e35242fb89bd937a12222c7c1251a6e15346a7858f0aaa157c7ea8d4a99bb17cc6a84c65824e049427784ed1a9e402c6a44835a2d60ac213fd2eb04fd1d1627694b91946126c3a284858be2354213fc127006609d413f8d49073f180430486ea84ff049c01982750bfe354c2f781251a6e02f423c827f294a328c242839f0386353c27d84f51a96353463294b0890b13b408b829f1a9a13c427a8d4b1a9e3544228849d19ba12121cfc5ff294a328c6a984ed0bde023c1cf427f824e00cc13a85ff1aa6009c01680b701d209fc65194b9021a353213fc02d004e02dc07480eb024e00cc13a85ff1aa613b42f781251a6e023c05e827f073f53f43a2427f805a009c05b80e9038606dc6a78d391d463c24a5840bd80660b9441a94571aa641e413a80bd1a6a049c2ff40bd805a0b9401380b7073e515c6a98033106a41e413a869b01d2354434385ef254e352406480c5022e02f413f8ca3093a053c0b084871a8634e440782790ec2538c69d427fa9060a0413f810d1a7235046a693df0d7612644e440bd805a0b9401380b7073e515c6a98033106a41e413a869b01d235442f792a71a92032405e878d1fe2203c3ae94bb0932121aa5dcd4d1d46043469c8ca302c212748885079906a54446a082eb20f131966a4827504ee17bc6328d3b1946537c6a85457a8ae20d2953c835254e41e41ae839f05f20bc46a98d3f0c8642b2953c39f106a0b9401a801f004e00b401982750b821824953439f906a0e7c6a9945785da545a9f8cd4f278b3c446a5507ba0f6054a1cfc83505ca045c01993c509ee140428184fd1a9a35246a78d4b28ae09d41bf94e9073e34d4a0d907b9fe6507a1cfc033106a0b94a2b8275024a0e7c1cd8d4527e241eaa2bc835006a007c013802d26a617fa9e2c02d05ca009c05b80e9106a00d400f803326a617fc13a86ab0d620d1420594d91a8117fe2ff93c4a84745ac3e083c8906b0b9401a801f004e00b401980b71a7a0bdc17a82e905de354c6a28d411a7e508ca798ca326a60ef41db883505623bdc1968d3b0d5a1aac02087290bde02f43758d8d1a9235441cb90d91a9520d669e82ef1a7e0bd46a283bd006a00b4013801f26a60bdc6a980330c8620d46a7926f0a9e04aa41acd3d05de34fc17b8d530c8a352c17a8d45077a34dc1748d41005a508c0138e2f1a7245346a680c9018a045c2d2855f1e221e6c41a8588a84734f417b8d5309fa352c2808d4908a2140c6a78027229a35341778d3f05ea35140648117077a34dc7888795212a53a4a73514d85ee354c05b84f72299260639686e50c91225e2bd8897218a34dc08b81270a8e15246a486eb093626046a58cdd283d26068628035112e26046a0916d1aa60bdc13e8d3ca2db13f4877c6411e41260617682e71aa6260469f50878392465c1c88d449fb306f47ec47e98be60bdc8b987b710521fc4a8743f38e2e34e40dc837f01d603346a080b700ee058408a8d43071e3514a7d841907e61fa485a82792a2541ee1788d3ea0870714034829f0eae003441d82f505d6545c69e50078bde181c42a8d489f8701043fec2771a7511b617494831a7203ec28081b900d63f0c2f784911afe14fc22484531a96353c6a38f1b1d861ff42368d509f870ba407d81b9041e45cc3d990470ffe14fc6a784e121ee169490e80931a7e352c32290071bbb15542c44d1d86024322434cd1d09050b168238f82816f0b1465180b724aa3534068882f00ae351c24f8d50858b02dc92a8d4d04cb12946a840b7a4aa) (q (ReplayFast.packedGroup 6 0x34fc04880bd05fa350435480171a6a01a41848d45038a425c83e811702fa34e4404885b27be0a046514609864634dc0e08d490aaa158c4368d4a82fb520c651854f05fa0c241858d5301a60a846a783231a6e07046a480b71fa652c40be82091a9a1e0c7e7454f8542353c1918d370252005c69a80bd022e00cc242854f1aa617fc261827506fe42c40e295011a89153e2a78609194607046a49511296118260e094b91a91181e27d858f8ac612ea2a7c2a11a9e121400b8d35004e00b405b8d4d059a13d469c80e90372043465181610542353c1918d370382352400b8d35017a045c40487730126125c6a58d470ac63f2a242c027005a02dc075829f01d213d46a642a18c0e34f415086a92a2d0a861918d37090a0a841bf80330c0e34f41848275025217fc1de8d3f0122354c2f780171a6a071c0e08d4900d202f408b802710121de43a2880f1a9a121c43386091a964f7c83f8d388543181c69e84850612005c69a81c7064634dc05e8117054242c4048855c854307046a4858f054112163038d3d03823524013802d016e153c39480eb053e1aa46a68d411a3a0bf4150cd53090a0a82394cd450e5207046a48117002e34d42a7941b0f1a203c83e86071a7a071c1918d37025201a405e8033216253bc0088d3f09120c0c2f78d1b04e91ca62a781c11a92045c00b8d3528361e3440786071a7a071c05e827d0c12350424186a9002242c22a7c6071a7a005c69a81c70382352405e837f2a2235046a186a9050209e43048ca31a76010404087610a9e44ac40785ef1b9518261408d51093a328a303c6071a7218246a081c11a921e246a985f7002e34d405e8d430f6603d439447b3838e1422303c7891aa618246a083231a6e005c69a811702f6181c17f8d45070644148cf941a8c0f18246a0810f038235243c48d530bee005c69a80b70c0e0a841c18d451a86109410047898c12350400b8d35038e0c8c69b80bd022e02dc180858f098642c43c483831a723514215810f02f60802261c3231a6e00d426147898c123504180858f002e34d40e380bd022e20240b093df0e530a2465146098d52181e00b8d35038e07046a480bd0c03539428444c38122024c69f8d4b09fa19140c184c28a13142495d8488864700b4013801702da00d400f935302550a860e08d49002e34d408b8027005a02dc075829f01d2353427a84f11a9e0a846a541c18646070469e86090c0249b20e0c0171a6a0704301c1c70e8d070601a802d004e007c00b8d3503820e0c6a280bd064617bc3038729016e180c6a0935310ba353414f921d1a7e0ef4095460386461e242fe860324d91e263548607002e34d40e083831a8a354ca5e8d508e530bfc1828d411a7e1aa490e4727a94a34f2303c323006a007c013802d00663c346a986030bfa49ba2b6c0171a6a009c01680b70ad90c8e01a8323092115b670981131a8a451c1c18d3c8abb0ef469f454f817a1df469f809122550c8e0e0837f002e34d405e8117003e00cc07380d509b613fc27c84f304ea353c6a58d4d1a7a071c049829f070635146a18809105e476465181611a71070600b8d35017a045c0e084db09fe13e42798d4f1a9635340e38093053e42c20e0c01f064635340e08fcd194507060e08d410646353401a8491002e34d408b853f1a9e071c0a98ff10a9e058469c8ea30a5d153e35485ef002e34d405e93eb1a7a0e7c30381291aa634dc2778f2a83830c8c6a68027005a02dc0e081131a3a4bd2191c747053e00d424885ef002e34d405e8117038e1384858808f220634dc69e8129073d078ea09800704bd070600b8d35022e00d40e082fd05fe0bec69e8d451a7e12442f790ed0f123e0a0e0c0171a6a02f408b8027005a02dc074885d29e603ac0878d4d194634e40b081b9029a41dc7f880030eba099403f4191aa2234f20c6c4ff09f2353c2af8d4a81c30e0c12f4017831a005c6a98307061a04948c74017831a005c6a0812505fe0bec8c74017a216005c69e80e11946019c0928d37031a0c246a283031a7e1aa40e080d3011e02f408b80b709da1ddc0c887d3030e078c20b8419040234e20f1c6a910663542070c18d002e34f418483031a7e3514a418d3908321aa4a0c827b1a75005e35485431a9e13bc0e0806b024a34dc04780bd212e42543bb90470a8e35242fb801701c107060c680e701a6049469b8027005a031c0e181b70382353c69c8d451bc2520c71783091aa6328c6a08d3d03c63524a62827f9c5635320f1c0b7064635420c6d10b031a354c0168027016e078c07480eb04fe34f40928d37011e02f42fb84ed0a9e34e40db85091379005e00b84888a9f03aca418ea303d74bcc90d8ca2831b02dc0c68d4504fe34f40928127017a15b4393862f03d61bac3219497213e34fa0f5c56d03c6157435786b3016e0494093818d1a8a1c9c0f58d4b005a009c07480eb1a6e02f408b839d082a105c80c8d41064a1f348308f110a9e353a2aec0b7024a049c0c68d450e4e07ac6a58d8d0aba35220f5c6410c8a07ac37547278ada078c0c68d45024e00d47968d8d1a92157425e8d4a8abb00b401380b703c603a4075827f1a7a049469b80bd022e13942a8806b011e070c2ae456d805a009c05b81e301d203ac0c68d4504fe34f403581251a6e023c09380bd022e00d4394872b0dd6353c0e190ef1a96) (ReplayFast.packedGroup 6 0x1cc05b81731a9e13d411cc93301d105ce0658d4d00e635440e080c3194602dc49980e909ee354c2f882ed20d60a846a140cb80e6070418780c3194602dc6a88933094a03a419382fd1a92032c6a981730a0613f413a8d4f1a960dfc11c94ed20f6507c002880f0ec20a7a193cd51064e123c6a443278bde030c65184a503821aec35480b70196354c28184fd0d36353c6a59133101a42543e9882510fa34e4104841727660c9c69f82b30f8111b617394cc8543421c0e38d34838307046a0429f8936536a0e0c1c11aa107aea828d38838306440e08933016e17cc2fa8d531a920c048e741c18186328c0f5807300ea070469e8d49093a350c1418d3b041e01040408757100a418c8b980c9090d07ae14f8d53126602dc236847f1a7a183c0f5914901d234fc15082ff012242646a290b90a7e3c3478c8d4e88ff11b449980c3194602dc8a3848f1a9209dc69d81c108fd11b6236819088ff030c651849d0082136c740446d853e354c49980c3194602dc17b81eb229203a469f82a12132418c3ab846d1a9213b416e446d8186328c8e880c319460204021912283d70bdc49980c3194602dc07384db03d60b746a4885d09fe13e46a68d4f1a961ad425294b50fd2070c0e482131a6e15746a242dd893a1cfa0f5c0c303d50a7e49980c3194602dc01683011a9a03a414f84a509b6140427e85031a92352c6a791330126203484a880f208e1d841cb80411a7609dc69e8f1921320b746a28d3f0d3e0edc1de83b91ded0b760618ca3002e02dc78c82dd222235141bf9505082a10ac69c442988a611646a38d4b093e28c2061d4d7296e11b46a9893300de030c6a6810d016e10a427980e91a761c9c6a886b705ca1aa4a418d390be6083c8b991f521720ad43e78d3f10ea0c146a2446d926601bc0618d4d021a02dc21484f301d21aa4a418d39060e0c3469f8d45083252dca0c8d3a8853030c6a6810d1266520c69c806f016e3524214846d1aa613dc074830b060e0c3469e8d3f1a8a426485c87cf21a653da236cd49018635346a886b7296e45dc3154429821a3544499806f016e17d42f88d3d1aa60c2c86440c38e4e35440618d350852442c17484df093217d4a698825212a42e43b540c385d21aa46a894831a7206e40618d4909be126496240c3a90634e40dc82e900d6354435d86a90186099c3bb87d310ea35146a194bd050e354c2368d3a84cf13843a340c38126352c0478d37012234fc06182e90d5235fc2f78267077a3512214d4831a7216942a843f389be124c8ed4323837a34e20b9cd530a06353c106806d053e136c10c82211a7634fc15a8e23047205ca17ecd410d761aa428084f91aa6352c17e8219044234ec7398d3e85fb13e46a584ff1a9e14046a986a9002e09d411c9109094a0bf211cc1c7039208e217ec06701260bb426d912f22563b0c01d84531fd50bee2dd85ea858b056c2a4901c85430a7c6a680eb1dfd07ae65181c181ea34e43548d41053e353405b8d43086a42220bec65705c5045e05b8073284234fc3af87d30eae2054033893301d2451c18583091a82354c6a286a90d6e13a4240883307d2391a05fc1bd1e3500b60898d1c804f34e46518161017e031c064802700e600b469e8d411a86045c6a2950706fe415a08bc0bf018e01cc05ed20b1a79009e49980b7004e0c048b4402d80e601d469e8d491f0a13946a28d4b0e56226c05e40279a72328c6a0802709b602dc074802d1a7a05f40e083f306fe34e465180c709b602dc2cf81170aaa38dc69b847f29390706651802702c244546a8417d9a72328c39580bd022f226c6a584e501b900b601388591f0a350c1bf8d45237610a401680bd9c6e34dc0638fbb0aaa11fc42d402d8e56136c05b80e90776226c6a584e51a92152c6c686eb219618ec896402786160c3469e8f851a89005e01a81c11a920c8c69b801709b613ac27282fb1a9d005e1918d37002e34d405e8117004e00b405b82a11a9e0b140f58d530986140c074817d1a9a3a8c8bd810d1a72350465181611d9505f616282a11a9e12140be8d3d0382352400b8d35017a0bf469c81b90c010bf616281eb1aa6130c1508d4f090a05f469e81c11a92005c69a8069017a009c016948327aa4bcc6518d4122860bf4406880f208e1d840f1814b22210bf60e08d4925e607ac6a982a11a9e140c1918d37006a507c17dc58f1a9507ae16282a11a9e009c1918d3705f635048bd8d4d038235240be8d3d0bee121400b8d35017a14240dc8d39290607aa17dc1c11a9205f469e85f70542353c1628485002e34d405e8027005a14240dc8d3929060b3465194c51a990b160be8d3d0382352400b8d35017a0bf4162854f1aa617dc1338d4505fe0c146a08d3f1ffe42646a687b7101e3cc4a568d4b1f96351a162c0e702fa34f41508d4f0382352400b8d35022e02ec14f86a91a9a35042b6830105f6054c6a98d3f0f1617dc162454f82fa34f400b8d35017a045c18683071a8a34fc0e2838322bd0bf60be8d3d0542353c1918d37002e34d405e81170ac6352c04982fd0a9e354c1868d45038a44f22a7c2fd064634dc1508d4f0ac6352c2aa817d1a7a07046a480171a6a02f42fb82671e72351431883051a7d0bf607382a11a9e005c69a811701760a7c3548d4d1a8215b418082fb02a6354c69f8785102e18220bec54f0606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3db9047101e038404880931a7e3c1c6a540e18186328c03980791a6a058469c8ea301d643dc6a7853f1a92126c766829e800f01cc03c8d350186328c03a81611a723a8c05e87570472351c03180071042043c6a0800d01d645cc12f85ef022e052c6a88d49297a1aec21491531aa5001e0618ca30472351c03980cf019a005c106800700720a7c2298d48817b00340618ca300f234d403a807301d6019c83194c11076045c0df9065297d01d600680791a6a01cc07580c3194601d420b80bd0eba03843d28d39037235642bb81fa817b01cc07580c3194601f406e8003017903862138d4280eb02dc6a0800d00f234d403980c31946530405e81bf038e06e469b8d4f1a723a8c06e875720c601d46a494c51aa646ec1bf90650ab901d603c807481bb01cc03c8d35037234e475181c71a9e03ac0618ca322224bcc06e40bd816e350403c8d350186338c65140b7801a5304009c0791a6a01cc0878d39037203ac0618ca300ce487a006c0791a6a01cc07580c3194635140e2800d1a82043c69c8161017a545c006c07301d6030c651806700f234d46a281c5001a425c85c907d016e34f41c180e1002643b205bc14d00f234d46a281c50186328c033807301d6003441d8757001e351c05b803b008234ec0b9c21900e6034c06780cd0186328c00b82750bde00e490884531a9635248358d50816f053403c8d351a8a07140618ca300ce01cc075800d10761d5c00b80b72076541469c81911d45003e0618ca3008605ca006c14d1a8a01e469a8073019e005c04880930006003c69f8d4b001a34ec10d942d1a8e05cc3ab906301c252cc69e417380e603ac0618ca3002e02dc11c807d1d4607aa006c30f018608b41478073029a003469c8ea30222030c65180911a7e0044001830f01d61df42f78d510d76129404087570ebe201440a87d31056401c192862d1aa61b443418eaf121900360618ca3001a01e469a807301d60584289414d80f234d46a281c500e603ac06780c31946005c1bf81731a7a05d40488093001a34fc6a58221031a351ca168d3b03823a8c69c816102990706006800306fe01e469a81910eae41b487641918186328c03980eb04ca02020a6c14d20aa44320c6c175001a000c1bf80791a6a071403980eb0186328c0c68d410226043c6a68d39094205847af807e831b05d40498d4b012234fc006837f00f234d40e280730186328c0c68ea31a720584735814c831b01cc0758d4307160e540c6875f0fa6354435d83210566483c32386ea831b030c11c8ca282eb0dfc03c8d35038a01cc07580c31946019c41d8757031a05d411c8d46831b01cc07580c31946019c6a68ea3022634e40f88d4082eb01e469a81c50186328c03980eb019e033400b8d4307160e540ba8d3b0082099489541758432386a0b9c07904b64662065c5a50b1901e603c819100e601e40878d39022635340618ca30a8e150c6a48d4f09be06f40a582f51a86225c6a24079a21605cc3ab8d41019634f417494e50a8601e46a74173802e02dc0ad8d41019634f41bf855105d2030c651807309d6052c0de8d391d464bcc14f81e300123dcc3db414b80e603ac30040cb802e02dc975815a80f313ac402807301d6030c6518067090e122424d80111d460c8c41d407380e601e46a480cb00eb180c69a407382e635340a580791a9207040398d3d05d2030c65186a900ea351c02184a122562a4404985ef1afe352a03ac27f1a7e02640b98d4d029601e46a48075038201cc69e82e90186328c3548067016e114c0ba90970126352c27c8e3b01d235141838d530cfe01cc69e8cdd0d9505d613f8d3f013205cc6a680791a9201d40e080b702ea124471d80e91a8a0c1c33f4175a172030c651806703821aa40a580731a7a0ba403c8d4909f2352c04990f320c213fc6a78f1b0f9605cc6a685011aa61ae4192841701ce09fc69f80b70542351416e8717082a0dfc1de825f1a6e004c0c6817485bb07040398d3d05d21aa40618ca300ce052c03c8d4909f2352c04987790fe205cc6a685011aa61ae481e82b301ce09fc69f86810c5e15149a442a1838201cc69e82e90d52030c651806700f2352427c8d4b09fe353c78d87cb02e635342808d530d720c9420b8875226e34e213fc1731a9a052c03c8d49038201cc69e82e90186328c35480670122084c90e8f3b212e17bc87f90b50472351c2298d7f22a6352c8c48d528473010c25094da82e701e44ff8d488297136c03c8d4900ea02dc7868d530296353c27084e71a9a352c8408d7f0d2614d20a5c07901b9032e885807980f2032a08bc37f002e02dc0a595028197030c65181c10d5201cc69e82e929ca0b746a8407989d6353c13f81c100e634f417480c319461aa424d84df29ca1cfa039c1c1061e030c65180cb0616354c03c8d4d00e652c46a440738196070403c8d4d060634fc17286a90186328c6a884a5022e09c469d8d7f00e5045e02082b5042238a4040407981960c0c69f830b1aa6070435480c31946354435b94b31a7601e4236862f0c621f3c6a590b5287608dc6a34073843207040618ca301960c0c69f830b1aa60b9407380d900e6005c6a58631022e08dc6a380630072114c22b8d490ca212742f882711815032e03980b7019635348408d4b047205cc6a442398196353403980b709e608e20b9c0cb1a9a) (ReplayFast.packedGroup 6 0x355a3c4c5b9264108ae157822a8f0f2aa43bdc57515491de673c8e0302c23392184c30904e91dce0ea84148cef19dc504476b8ae62a9a133c40104cd1da61fe84418882365217dc65505f51d2690b85a321c91d1e26f852684a308cc1284745846620fc3eb946d0ba91b662d586d91ff2192a0b4c06900ce05a239fc4ab0ac91ca6312862318391c9e09f853b25f9064e26f81928d5306e40fb468d82c21ec2340c163279119fe11085cb202e00840a2467d8d461cb2220c739088210fc9ea872e8ca3027415c8dfb05763822316c665273d18ae34491b88c1313c425d4601892e1802302c4e71cdd180e14f84df23951806168941e8b1f019c174903a8b1b0f3c155947b00564aa22b6d1751e5a0f02129c96704a606322b1c1210309157602c92be8aa304840e581848a9f0ecc919454b8d12144e37e87370e5d142632784fd2251130e5a88575169900360068c8b0986189c3108c888987322c64885cd19162b3a242c0c90c4e3b5a240c6231f7d11fe4b385e888db195c1558429879e0b82128c83f0fae42842ea413d827a0942213c65b25210ffe344872e875b194ca2e931b1faa46121c5c737066231321bdc73b0cb60cf436b43278d1a33ea192c5e90bda1ba4389837a85bb0f4c189805f2051088e16e86f316f21bc462b8223064a1f8c62d929b18aa188c89387110db61b6438693c110e208b441f87d728be174c5928461204d0c9616e86f308162de2191c1e521c90c86205872e85fb0f740d642dd8dde317a150c70d02ca1d4443c427f8b86240a111c6ef0446317a12dc3d9048a517a111c25b04461a3c62d8be90cc2441c35e8517183d099e1e9835106260eb486b843e84cb297c2bc8c1e84a3094400b425f90260f0212dc6f118ad088e378822318b61a3c62b42238c522fa2110c0350046051210cc70f0e2610fa107ce1d1b9e057c68441f183961dea0f5c9ed0aea276a0f1c33d087d07062e390ac8357185c2d683fe8353194c66b943f0c910646331861f0d79063632e85ea82eb19848db417387b61ed20a8c3dd02f60f1c16481aa829b0c748bf414b81f640f208bc3db0dce050429e837b08c24f6a070c65711320b6c330904881bb0aac98d40cf87ae1cec46440c98c4e176a063c6570556193a061c1432616005a05ec25102860dea05bc6e90dca0e8a03cc65d0492483203ac4e1039220ea039c30d1e1500ee0909424804f0f5c221400989c203cc264855f02e21e6c834881d0ed212bc00480a0802703f489c400f87a640a2006cd271df6392c60c40078d4e1abc27e864e800b003c69e951100260dfc0078d3d00f234d40618ca3001a34e40b08005019201cc0758d41022a0bb417380071aa634fc6a48d510efa54342f786051a9606a48c294c2802701e469a80c31946003469c8161000a01cc07580131a820b9c17580071a7e35146a48d51093a44441de87570f0e34da009c00f1a7a001403c8d3500e6004c69f82230ff9004e0098d45001e34f403c8d350186328c0068d3902c201cc07583bd1a6e3f0c854401380e6044c6a6800f1a7a01e469a80c31946003469c8161000a032406280eb1f8601f43ab90431ccd003e6a1800505ea351417b8d5300e6033c8a68d4d05d2350403c8d350186328c0068d3902c2032406280eb001e34ec020910d0eba1d843d288291aa2129400995071a9e169443e94eb22b9004e00280791a6a030c651800d1a72058403980eb001e34ec886875720da03141bf8150801f001417482831a8100360028073021e35041758d4505ce34fc1768d5305d234f406480c319460034a7f8756801b01cc0878d41000e352400282e91a7a538ca7c4007800a0bac6a282e71a7e0bb46a982e91a7a53243cc400580e6001c0098d49000a099c7514005800e030c0138073022a00346a58d390026352403c8d35194600ec69e80050eae41b48318d7f0bde53d442d400d80f234d406184e909ce0032002cd39007634f403c8d350186328c0b0802700e6045403a800700263524075807d001e00146a38fd10bde4fac7f8885a807753e403c8d350186328c0b080271a8201cc075910d0eae42fc05b803b1a7d02de3af87d30eae20540138d4100ea001c0098d4900e603ac3be87990bde354c6a886b710660c8443a84170566351459087c10e2e18bc33e4027800e01cc08980271a9901d6003837f00ea34f401380791a6a01cc0618ca31a9a3a8c0898d3910b2350203ac37f018e01e469a807301d6030c65194b31a76009c7518d3902c2542488640278026099c6a4401380f234d403980c309be13b42758d4d1d4600366a980271a9d001e0038d3d001a01e469a80c31946004c0b08d431a720e3c13c8427076a005e1a987488027005c06e8757217e01e469a81bf1a6e00340038d3d2982004c6a083bd1a7e53e401dc2111ced005e00680071a7a53040098d4100f234d403980eb0186328c033903b00760014021804120ee351c69d837f02e5001e0618ca3000e34ec107807301d6003400b875720c6097c03a90bf016e350473b8d3f22e601e469a94c1077a47040df8d3680eb001c69d820f002e1d5c831825f001a01cc07580c31946019c08b94c11075005e0038d3b0186328c02080791a6a01cc075807d0102058469c82651d45001e03c8d3500e6033c0618ca3002e01d40b08d391d4602f43ab82391a8e)) (q (ReplayFast.packedGroup 6 0x6c717432d80360cb223ec01b08f90b3600d82cc9bc3006c6f04e138036384a814c01b22f5409e00d916881d3006c0744039803600e22abc6890556155a811c65b0ff52e865d08b9e8aaf155c3964ba18ae22e8280ec5c7254940662be8796a0171c8c3cb50078e6e362a7ffc6890e6e464c39686e50ace0ef46054ff9845a3f02220c6ff0036100422042678dfe099a7f4cb630c462d927e9cbab0c462eb262dc27318b53f4629f860e8aaf45f42ab8c0a9303006c32986890e6e1b346fb8f911302192470986e507fd3f3e2b88bf097d315d45f44fcd8af215cc5ec4e8b879e3a2a7e1c6e906b246ec3254fbb85564b5c0634f8780360f440bf939709724d6a1c3c01b070e00e2696c3d11a593e162be86ea9f0715d45ef4f7386c20d4c0a2457d803615f234cc699281d237600d88dc9ebf006c9da85c70dd5103620686a10e5d1fde67887f7270d155e2e385569e7702a41e44175852e05d26fbc6531bed3ce632b8714805b006c32b83c90556031c32686e91aaa00b2798d14f2501135e30b84d69e57188c4ad46c785ee1b1a792c44b08d53c8622590c29e37198c9c34f1187a2484a787c3df28193c3626f8482862b0c54777c61d1ddd05c625d855502e13c2e12280169bd7024c0478dea9e0f19747e44ef7848a05ca2d4c1f30b513bbe3788663102902ee05d807e9daf05049194ecd837a07da761c353108d3afe32d93e09d6f198c35e40b183fe02c2753c2af078d3a8e03093889d17195c1558ce1078a1ba41ac81dd0e2a3c9c3cb4e87877e1baa3b4c3cb07fa4d7c3b445978b2e159a333c6671a5e50047cb4cfb8f9a3e02333cf2519f63492288c6670a221af2319c6330d793a065d8926e8827104ca4f4e7788160ffa733c4c910a521a604b925880235264008886884bf0d6412f4e498b4a399a721c3cf078135e6048808d012635e26fcc8070f5211ba295c4e30d7214aa6f9c0c709fa1e5a6f7c5750af20afa177cbab149207b45fd421384260bbc14e4de7836e06fc6f94ccb999606dc0df8dee9997390c6f34cbb997a332c0dc8cba9bdb39246fc81b71bd939260df81b91c9129b60408c4d007e00121e4c3cf0556438212fc25f079129665368a590aee30ca739c4fd280d04ae0c1812a888b31fc22280ae9cdf02648fc4e6b811e4482733c4dd01fa02fc8e1423781ee46fc11b46c781da486a319c4c50c6514de94286c70a6d392e0c085649c8f3e3478786311f0d01be0378053240d38ee49a93a494872f742bc8a429b6f36dc0024e37a6a6364a714c72f27aa1cc2711c5e108ed382601f80f502c601f23e7c09105ce425a3e6c7cf0f9935de048808d1aed37ee39c83fd004d37de39b94169b9f44d492d4dcb8dce1ba43064dc98c3616b4a264db389fa12f23ccc33907ba1c4438982490f31356637e84531a3a12426a7c5771a9d355e2b98c5483eb1a640fa4d53839e51a26a8cec9007217248564bcb81e62f2a6a7c56f0aea293a6a6c57514a9352e27e84ba9a93092419c8799a6e6359423d87989a8f025416c4d45883a437486d4d4382ae04aa6a0cba10c4e2efa69fc23b048e00e25e5c4c909ba2b7a543ca4d0c4e29e249fc41d0fe61fd43eb8873127d28ee51d857717951f863f08a8694db15d42bc8a6c987f24a486a8c3e9a7b36cc9ff8df68d6b1ad474386b71d6d1ad635d86b51d1534ee6e48e8d02ba385a69cd3f90a7934de3798b7685eb0bd41788ed4963b06dc58e49e990b62f1c53581e513d134d612491449a4f09249b94d1d8b363a9a253c629094d07060db81c08ffb04443fe4681836e1a02686c1b9293933ee24c948c863f03c418f4ce9879e48fa671c3d7259d33760489460998b03dc8884ca38cb250da64fc4e322c12a9e0198aa6992f0f5c93247fb8ff61f8a648c4e523e5322e25294e08f67044c3d94c7f89be526a1ffc73707fd09fe380827e817b0f6405e4c65839a4222335c3b10cd5316e2e09466843f087ca194ab981da50f219ec33d1571313601e9454917f1c0445f418983125072605c6532829009601880249523196c5484551833a15425bcc65522752d4637e8ce8969b194ca2e413787b604da59ac3d126a92c962818c7e963b138c9d44acf85ee424a553c01f20e51fee8d287fa872f03dc1cb4aa5803e46c2012c01d00492a461ea91c694c70f2c9924a378cba4b02518c4530a79276e279913e937b3bbc8f449b987964d6a4cad0b30525260e08184629207040c91548999afe0e7c5cc430580be408a0e0c0ef290101c603880990436047c02f8039060a07643b783b90382416244bc05d08aa11da436c3070c8a1dba2cac2f70b29219e8f58f5690bf04fc09c896490bb114c23b485b90b6079c0f98a3690b726544dc48598cc24a6a42bd2ad0ac9215632d8fc888830ec4220478da7ea1e341bd4835963a2cd2419c83f105716ac2e9481d84de09cc355481b8dfe4cdc1ac840b24f9205675f87089027140c35645f9892617e23ffc273252d1ff627b80728bf316b430d85f88fd319741ea83352555078e1ea873b03c51f96184877d07811f3e3e78c990ce632723e7c6650cd2325a3e6cc9b1942198c64f47b59d3638840b08d0c8f6713dc8bc47b1a1f2056a2cac4ed0bee438a0bcc59502f11e6e1e8817f23691e661e782e28f1b13dc1ea92e3198a0444039465190be1af215cc6510572) (q (ReplayFast.packedGroup 6 0x18f486d887b0ff221bc3ef8fb910e21f5c37983e5251e48ec9128d9d1a8a106c33084ef151206f4857878f1696065c45792828b0f30144928ba48187053431e814d1486030c177c769249d030e511814d0b0e436c43d87f901860bbc82940c3a1b621ec3fc83e5242e15ec7df86610cd219946a288b30b460c643b592b90cee030c677901917f11dae523876b1411291e523857317da503c5f74a47948a503c523492587ca436c7df887b0cc219a433287f91802300c459940f06322aaa2c3d075029b288c5498ae9029a188c7e9858715f22fc22c3c6230ade2fea0a6cb5915d22a4c0c38a23153e2e8486d886f1f721bcc1f2928f247613bc0a6892f125a2fc45878587165e1d346a282ed0295053686d886f1f7248ec94784ef0cc20f9443d87f90fbe1bcc9128d9d151242bc78b8cf30e9a2d2c1188925038e0532544cec31e9a2a2257cd02120492a7e0bf83d10de6436c438884f20422eac57c9331153e44441ef9397078a12ac14b82ab0ad22ea2888d0db10de3ee47df925b1b3a19845d3940f175140864378fb9247615ec3d54f17a1b621bc7dc83e520421f7c43887d70de624a43a6878f19e6351411a831d02ba3c5a761cb0b281e20d25acc31f07a20d4c5ac817f1d852d661a9817316b2003412290f1842a3fa62e0932096b30d4c0b9822d02822ba451186f316b243c45d54b5995260d4c0b9822d02822ba451186f316b243c45f84b59a1b621bc7dc83e520422fec11681410de643c209ec353027a33840bd901895d32a4c5118ba507ca2ba45f587ab0af6220a574c57117b92a4e18f94929447288c5ae8fe916c60c7c5b38b590f5615ec8858ae919664cc45b08a92a2170d4c9df50f1996e3b6a877c17f07a20d4c761cec30f5607746c94b618cc219a43328b5f281e2d82689c6871a2541d618f8a4c9f9b12e43244a4d949a15e45f34729863e30243948c1a9ebb1c2486d86f316cd3d3618c88b29c731a6c34e80e883b70d640ed81d71c67508c1d54dc7a4f60eaa464c0d30a5d0c7e18f8737299e23245164a3d9f9a28f22abc7370aad370e34486cc9abb1cdc692c85511930f44464431f863e28b2657c75b14912e7ea29872e947f07946784a3d947e15c451e4af78df625943754a2d945a15e42bb8bda94db188c52c4a2d948215d451e488f81a60c2c94f47698c461d6e2bc8be28c7b28b42bc8b9e88573d646c48f63088a3d4219dc17706750c7e44783fd22b20f5c39c8715063e197c215875b036604e409f853b0afa1bf41fe91590e72365439786eb0c7a14fc57b475b87fa456439c81ff03fa1bf49b6840d0863166c074442b87ae1ce438a842b1bf604146e08089027e14f2215c1ff025e022429e431f911e0c7c19a8dfa863f223c1eb87390e2a38a432b83fd22b2105c0c381ff03fa14b437e936d267214fc3c187690856166c2a19075003603a46ad82d927ce0674143800d1aba0c7c65c8d2f195e34ac692804523910c7e2188a6d0eb61d7c0028dc71b861f4c18f4d5d9b52357471e8e391c66332401f91c89c530ff416982cb1bf6067c6ad442b8e7210ac7144d839eba3d3426484c51b053d367a684d31b093d766c38f5d099a3d3a869c2e71da91d6e08c803f0102057c3ad467d8dfa166c33e4c3f87ae11022cbc17f0f564e5c2cb8e8b2471223e881888f21ae43b431190ef022f1c34438883f06a6045c0b9822d278216ac3754b5b97ca15c45f9488fa216440c1e8911121ae223c99982ab07a24ccc14b840b1e2249ac31189290e1a434c99588710b9e213c31c84cb16b62f6a447d3390a5a44441b183b521ae0f440c3926b0c4630fc386822d046a21c43eb8b590de61e3c09690bd224611b43aa90a7061e342c70f8f6321e2169c44751238e1a21c43eb932b21a616bc890c461222b1b8497b5111a1c644361a98ef696b715bc5ec4b5796b615d45ab510b973e15d45d15109960e256c55451078c46440e5f1857517f53e0e7c18bf6a1df438c4ad8786a1db2f942ba8bfca1c72c1c2ba8b0282fb0f7429e91fb213e225c0d99137041248e4087817ca1bb2fdc2b78beca1af4e645fa50d38e1a21c441f908f17f215bc5f750c9852242fc14650c385220a3402b90bf821620ba342c53d043a44c470d868524d142f691090bca1672c448668b0a8ab315648ab50b1a14e0b4c14750a983aa4d8a843d22f0ac93e861a090869cdf06141b08fa081670414059401b803639ba434c01b10d11da600d87689d03006c7404d5180363542182c01b060938a600d8e289a7f006c69f49b9803626e271bc01b1c6d217e00d885e8ffb006c3fe478d80361e32850c01b22c51c9e00d872688ff006c23f42538036094a4b2c01b12c925ae00d896a864f006c19350818036420270dc01b1c35427e00d942c80e7006c0395099803652827fec01b1ff9424e00d947ca067006c81949678036259a844c01b24dd421e00d9164a107006ca27507f80364f9283dc01b288541e600d943884db006c1364b4580362d1219dc01b0675100e00d840290cb006c432507780364f52839c01b27052cd600d8b3495ef006c57b506b80364eea09bc01b026d418e00d9210a0c3006c95843fb80360fea1abc01b06ad331e00d8cc69983006c6604ec980363b2282bc01b2769415600d9352a093006c9ad50438036420a81dc01b22913c2600d8f089c5f) (ReplayFast.packedGroup 6 0x21c4998bdf0af22a9452246ad924e1ab431091028d5b249c043872912662de432a93d314e61ab2394c927010e24cc394862114fa11d42398be31d921d6c5248aab1f9d29f6493808712661d6c5528a488e532a4c493808712662a7c23a8473188a3b242bc8a7d0e522aae85685bf20e52a7e4938a93010e24cc54f8a7d154b14f409c813f12ce4c9a54fc57918892a4e49385e9010d1c4e126945e86f30de4389945e94831c144998655228a2de4520932906b2386a447c6210d5b31dc2ba8c448bd31c1449985b904e64a6c8c588bf091e321c2f48a890caa223c3564a89849e08fc01c488f86024ddc574888e8bd324cc9069329049e00e2192c9330bd20c942de85bf05191dee499877a884310848484a87945a18a452c4a738b7211d4819437b94e60dea08fc11f024238ca50bcb030af2285a539d3d312661794372877a94a724cc1478295071e2cd2520c5bb190d279e23d89e68d171a2c89449e788c6041497d4379a65224cc1d78351049a179c1bc85bd0519264e4c981e503da279a493c08701be28b4504808701be1ff631087a18f42249a1bdc9330bda179c23a896683c7477449993f506f61ff40f14a09a68e021a4e2ca210af22c6a49fca730af230e235bcc391bae30ea34ec62724ad021e04386b71aba1a72423c5751871021e90c8619010e211c493478da02e321a34ec78d127e188434e8bf48d4b4284147469d927e1bc4310878d0d3a28244e2870b10f61fe42b7901f0d4a2faa504c78d24311a7649f86210f1a1a745d249c786721d524afc577143d24fe3c68087191a31b44f8869d010e2f34812887b0ff2407c2b783df18c23c442bb8a72924f249c534492b8aea3122493c579185d211e04386190f4315dc6a6478d810e1864313869d174e2fdc60889c703e615dc8128a4510f60d641e887f90ade2fb43d088468d3b1adc349c3cb07ee4f0a347cb230d0b15d459d45a3854e0b6a1d4c713258d0e9e203840901d10a360a18a0884db04c40f28dae810f1c0c35b893304e622fc04383b106861a743c6828d249201548f140878d6e09cc38186dd010e0e9c55585a30cc21a3c55283a90af609b22d1c6b7074e021c555870304e61b74307853f04db392c2b78b270c4e2c12043c6b704e6021c3478fd12181021e0438a530d6e1c0c13986dd153e09b46e5860f127e151c1d583df110615fc42b8d4084db2a7c35b902510de3ee433083a9240615ec57c8d40810f1adc1b1870304e61acc49980871732372c30785c50d0a409443d87f90a8e0eac1ef88831ac2107420d84ef037a0c3c07d82ed0b46407c0f286930c4e2904495892704d91a4e18785c50d6624cc4b0895f14ce09b681e885f056614f44b8826c8b47168c34989c28b47409443d87f9083a168c441493f8af61534a0246938c4e2792342ca930d6e2a240f98273010e183c6e587030dba151c1d583df1dfa24fc116812d026214f4543826d06720852136c6d122ee0a3a043c6b704e622fc38189330cc21a44349826d1ac20ea41ef857b06b227740ab815901d242844b58087051e0c14342426d84e609b45578b251626150c4ee4b1395262a240f983df127e04b40989395150d2abe139853f22cd09b635b8aaf0d261a4413988bf0e0624cc6c6926918d609b407490a1010e2ba43bd828e95f31a4413988bf0e061b7425e8564955f1adc5578c3695d3018c9b54aaf84e6459c38186dd10ad2aae583862716612a96589862716812a7e5e2862717451cfe2bd873e952731d43138bfe951327dc31389cc8ed31da45e24a53975e189c5e74a4d907a2cc2394c57118d11ade35b8efb0dc61ca453686b68e531adc311862717f62eac35b86270e52188c812887b0ff2272480f856f07be3c445f843a7875e0e9a523cfa30a0646e2521c35907ee49f49664a23a44e2cda504c13b007124be1d88341087924b6530857114a51ade35b8558924b140c7fe46b78d6e23fe2ba8c3c8d4b0f7c78846a38d4a1a8c07448fd827200e2457c1390a791dee182853c8ed715d44e947698aea2ed235bd2190d6e0fdc788861d0dc61da235bc629174a18a490c87290d6e0f7c78892d08ed315bc63046b7a04a21ec3fc8d610d6e106a371c3f707624b2a1d3cfef0496096c1e6835912661c0c13983a7154a23744b28ebd276d1a761a8800f0a9e1a6e08f83a68ab32fd43148c708a9f415c18942ef879e4fca08bc117220e435a0f7c3b324660d4c802824b03d304ec4b54117822e07a40f790d705de25bc87142ef8ef6442208bd0d7022e28b20f7ca2d22060c7c0f48f5d10ee1d3c438884f107e435c0f782ef0dde199493193011f821af4579804f0ab10bbe5f08bf883df030c0f490d7063e3d7420b88770e9e07bc177854e8c7b02ac23b45879a66429c6d1454f9eba21c43eb86ef066a153c3aa822d21663b6c91b929285df366c17741ef96c623f447f8b6124ee3efc65986bd05d603fc0f7454f86a60ecc6d342ef8cae0aaca078c530d361a741fd80e902ee356a0f4c0c3063e30245b387290de607a4589834d12b63d74557887110de1f5c494822d066a1d5460b85af2602465437141e9863e2934061814d8282153a061ca23029a030c83a81e905de290a0f4c6f321b621bc43d8fb90fbe1fe42c3863d125e24b45d58b0f14920f94947923b165e33cc829841b09de071c0f493a68c7b)))) (q (q (ReplayFast.packedGroup 6 0x33bc09e40b187aa02c2295c0ff0a55032e27080ca83f303f40fc419381ea064a5f5c3cf1f75099e39c826697c31bf468e4aa7806a2a9a284c5090c95163e07b858e8c07126c3014601808618025e6c6f327ad2ebe07d94f0802706f400940cb837a032a004c1c300112eae32b947697530bdc90d41f9837a07e25d2d35f284d094e7f68252968b51e483d4a67a6be2d12232c4650b62174a4f0c1b3035a429c9108cb113ae46a42b889e0932328cc4c881f314cd2e8e96d924314392bae5788b6915d52e8638688710fae20fc2d79121211d2e7e2308b5897273d447ac84931ec52aae1e78aaa94eb15e453a4b6d83ca414a555cd55260902f6555824501792d9e7c58f99092e34c25b1cf771a2e125c7b84b61a55a154a5acd32b211e2d020bec17902fa50aa555cb59049a16e4555938c83d333bc1a981e924652d7609d88dc96b31c040a88cef079a0d4c7aa93210e1a170c2e28871051a20fc00b8b5920ae060c3bd4b598b56170c2e285d3051a32da3bdc2150ef615bc2bb8a608ef7355c3bd4b438aea2f124c5c73d2725166e4c585771361100e3c1859b080519f66fd873907fa354c33e93e71ff92d06968932c967b199480447118e1e1c4416d4b2f8aea2762529ca5317112c964c286f912f52c4e2bb89ea925b24b42bc9470961715bc5284a298aee28a2584ce130e592b7e1748ade960707547934aa587ba02ac21348658ac63d52289c73728d221942894a87881e527a53ec22d144f2a1c34e412b86c204aa512cabd0aea2b5234eca7d0d391ff61a983cd1fde1d6c3b9900e8eb70d4c1e68fef0ede0f0234eca250aea289a0a8c1510d3a1d6c00687fd13cf09344998aa48ffb1a744f381510d3a1d6c006824d12662a943fe4a458ce6402234ec69d02a21d6c52282148d3b1a745164a9382fe4e2a522c08707b2196c6d5824506721df44e2ca9305c510be1ee817b166a06c47fd81ad015210bc89b90428eb705444e2875b1f06187488149e782a2291465785790c3a2f7a4e2c75b02a2271458586191612279c5818798938b1d6c0a889c513ce0f7457c94291626021c5ae861916bd279e10a89c5945a1d6e0a886270c42279c3ad8b3d138a28261e88af8938b18844e249e78d3a1ff4314862102a2189c6448c45010e2e4c2b890d518d208b4504469d82a21ff44f386210c4e0f7457c869c93cf08543fe48478ae215d462b469d908e1a723ccc65b06721e64928824914920b8c39b89e68ffb05443fe4b0387ba2c2c30c8af91611292632d8d48948b291430e8a4895f32dd406f4559871609d20a8caf902a20d4c77b8b0282a31564043815116062be48718b571627412c0438b0f022e0ce432d83dd153d2c3e499865d27224f3c9e993a082a32c0c57c8559010e24cca1481170b7219749c893cf1bb24f4c2f28b3500724154655853b02a12c1623980388e7f30a439f8636960715645164af98ab208545164aab8a76005a2ffc1d71cdd15662ac80790bfd2a9666383248bff17fc314821514b1294e2ba8b728ab317fc314862711fe15622ffca5300f2294c2ff824514a617fc05ec3d91266417c1a980bd12d52a4e853828e914731042bc8a78911f339c4518d19093e348a2ffca5315262a945558a53048e08ec1e783390cb6223c04383b50bfe123445f827b155e1b0c38a4aaf9a0a342424e8f568bff1c041e7893320aa17fc6c68ad301a22c848499427218e154a555caa5048e0f3c19c888f010e24cc13f86d11a7e415423b92550a7a04846c94aa5879e0ce432d8087153f0b8c1da90a705292a4ea148a539266294c83785b908ea19649e99051264129f62bb8a7c950f43549874a7d8af22daa529c2150c4e48624e9c9d3132128f65c1857516d9274e2bc89d2946f1bbc38e4a0982fe48f2447c9332045052e7db887b0ff240242778eaf116606f40a5477b842a299a34bd057002d1a46348848f0c1d184e76486ea8bd30d6437545b795fe15d457d447f8bc21baa13ec799146d021e23f80870bd21bfc3bd827d06f21d6a23fc0870bd21bfc3bd827d126619649e893d3265200e40ab837914e64da213ec5e90dfe021c499847f08ea11cc76490ad0b7e17844b381570b6e184c1e791c50d2e1c941d59099050209f45298a868d2f2824043847f0bd224cc23a84731d9242b44b381570d2d184e2f48087148211fc499847508e63b248568a0912ce055c37f86130e221a5c39283ab0f824cca34bc6ff113a1cd2309ca09010e29042f4847f126611d42398ec9215a16dc4b3815708161bfc1d5826f173d16de043847f08ea24cc2f484731d9242b44b3815714121bfc53987371a4a16da2efc571157d16de3fe8a3c88ff021c50485e90dfe1a5c23f822d14fa1c3c2ef853d025a184c2c98a730b6e1cc2309c6130de24374314888e94fb021c2f48a090d2e11fc12789330bca259c29e8139150d29ce2c9908c88ff021c499853d150e04e409f847e924f0e4414a46978dfe24cc32c873708262d449b991df1b9a428437485bd12ce1b3c8c6815724d21cac1d2441188221a5c9fd477b926616e4643892726ee4abc3bd492788e629ca1bcc24d06f11d6e3ad861d26c11d6e587862116850c9612683248e5315d42bc8a688d5b29542bb8c2e8bd31ab4314861d124e021c49985e914821ca423a847317be3b243ad8aab21b91d6e2bc8a448e53) (q (ReplayFast.packedGroup 6 0xc7c26b4aa5844a44ac0768d86953f2a7c2f985f51eb52a7e77085f11dd52a1e7b18f5109a6362226bcbe717c62f7c26b8bdc94f33b8424d8ee494ef001c3254a7394be3f5c00385c71fd5297e325864d013615f21bed0ab06f926be4d78e949493034c0718202942b18c472384971429278667b849319f1223e78989e083f703d40fd4667911e199a522c4a1092e38c2519ca33094212946c84a339b42128c6c746319a5633d43188d329437126c7d44a159f363e4c3188f14935326a450a84a5093e340a50acd0b09423d42508d1a3105e050c1be4a0d955e28324dbc6650ca1219e43389b71c323422506cd0b1ec6126c7ac4a0799de0d4c37586e90b8617144f4c28d06ed27866068c1a938b145462849b79e96124c68149af89423a3a4d4cf631a12128c7a7499d9826305a4c9c96720c120de41b8708908f211c611856f185d26262d48953932221962bb8573183d20e641c8579141920e6505857315611e6626384550ad51dee32d833904e627123b4d45113dd0c2e185872e8d57026404a82e08bf31cdc52445cf8cb6026404a948905bd0bce72d832d197e03a214dc6f915e615a4179829a87b32cd41ec80388b5315e42b8857514bd168e07c807e8b2f01e43cc4561852e14da2adc215261d156633288b88a7300dc19c8d3f0cb60f3c2d144c7a6fe159a261c661271d113e09f813912cd0f660bd90a91c6d013e03c82490cba2c2a00cc01917f6006434e8019009e054488c846113ce1c34438883f17f104de9a5933a809f08541e781510032013c38688770e9e0ed409b82490cba01e4585830f14a63bbc3608b5f170a14545b7436f8aea2e2209bc15100320dbc0278a3d0e1a21c43eb883f211e118429e812d022e2da457589af16d60da41a58bf4809f0f3c19c8f95154a04dc3868871107e2fb40278a9f045a08ec7e08af124f24e841a5803512d5013e09b870d10de3ee4438883f079e013c1168fc115e22e445c18b8f24f24be41a5857f277e2dea1b7c0190985065e3328cb524c230a42b086bc82930baca184019803205240cb836f13d2081405e81510de61c1c43d87f9083a0f7c86f91b324421df473e436f832e00645f74197832e0852129c44b0c05065e88683cf00320544379870710e21f5c1da88350f1e04b44f0932b226e48e49cb417da02e4a920a4c019178e15d45db401980320544379836f0e0e21dc3a78197017a05240be8a59145a1e849438f1b1d6e131c28e8ab28033006432e819712a60f3c126825308ea11cc29d8cc086df00640cb80bd029205f41b783cd16e9065e0a48151076a0f64379870710e21f5c296930f145a081452c8f630f1e3a6428e8517032e29421ecc14900320f649ba822d02a242bc98743d9803205240be81510cb24ca41da86f30e0e21c43eb93d1040a3a645d1899325a629141168559133505f65178149842a052400c865d02fa1cf47e4417d879e4d6437e817c8703147475b41918dfa2a9c0bc942b0b26056c5b0417d84862ec423a84732741052600c8215026f092403c8137079e013e1da8bfe8033006405e8149009e05f490c819106df4c5c52287a083230544379930108c214f409d86fd02ca0f341a98f550322061407180e525be103c355855a83231bf41a98a8710c905f60a4821482cb1bf453992211ee905260a4910d243105260a886f30e0e21dc3a7884910e220fc05e908f08c244640a4811714b206443d0414982a202f4379870710e220fc8478461223209141ec8bff0a7a0dbc0a8870710e221bc7dc884f299e1e846eb9316809f1bcc3b481510e0e21c441f908f08c24464517401982fa0ed42cb821500324c340a886f30e0e21ec3fc88710fae17e475789d31fca1dec5088a7919e2164c7258a7680330544379870710f21d44438884f0fae20fc2d786f9211e3f0423085cf0a7a2e8c1028a1b025a43942aa8019135215dc4c44019809e05940b58169028e05241c1838100ee1de443587c1089e14e473f82110031165e0a886f30e0e21c43eb8597136e0854519459782a21bcc38388710fae085450a92d50f1e26740988a0682fb05440be92190de61c1c43887d7107e423c2e7930e82fb05445a185a90de61c1c43887d7107205f42ba8b19187a1e3c59e92d1025a165c620417d98e22cc459e878f265a31d40968aa702f920e61e78839153d269e4d38c3d149b147461649a78aea145c6384839845a42bc52645a9879e1bcc3838879107221c43eb883f211e3f042e7822d153e045c5b48b1f162e2bd44d38b170b5216762bd87ab26d110c62ce84309743525424b8d0a94672c047f28a3296870544379870710e220fc5a1822d1f8230045da4b4382a20f3c3798707153e045c5a18afb17422ed25a1c871107e2da45a14a9f8672196c54f4c018de63bb45a14bff8672196c585428b8efa0a2a09bcfed0cba179c374813684af196409bc257026d2226444911897f72e1c2ba8b7097f3423c51e4bf78cc6417426386bc97eb4d2c78790e897e326a42ba89a697df05441da820513d23a62575c83f15d5090e32e8249031a14f412185bd027e23f22acc55921912fb639b885496170b6c171877d219d293e0cb8cf093232c2c527425387b2417c12981430a79173e86a84610b9e44522fcc9912546491c5e241918cc617e40c84be197c239ea0edc40903b507be67781ee827b) (ReplayFast.packedGroup 6 0x2aea138c0c3049a0d4c1e6822b001e16e403c827120be0e1c5cc45eb8186279c007822b00322ee42bc8a388457003c0618643049a005c1e685bb06a608ac030947902762c1225ac245002e0d4c1e6800f15560f1c069832905b212160d087b8888f12144d98447153512161f292251b9e222c0f2874f270e2692223c1e50fed0f6e1a9800f048a0aac3aa8329155508ae11582af04d309a416e43d3a442364c0ec83c287671dbc16e438792ea411493a88130aca0eca138c2710f820b761e0841503ab0f040ea83c68573345c7b884a11efd0a4607387fd25e1055615c815f1949030e0f4800f140e030c853828702aa0f6c0a091190f2206ca0aac00d0e7a0f341a9801720be014ca4a882f01a22c8431d83b307821c5429d829100321f342f5885702a90a4629d835319de15f4157863f294e117c14641559f1a3ea47cd849307a5030e503800d001e030c1ed8141217a4464230948b06a6442c00b93650a5a47ec9fc822d049605dc9d08e1b05ba114c37685411f4e49ac562848510ee1d3c1c3888104122c8431d815505221c6461b43878a3a27c44fb831713e5055637b85471421030e00781e9040a281c0068cef079a0d4c0618017045a09141258387096a111c44092212036364c0aa857c896b07a40078a070186005c11682dd124612d429e43878032403c910899881870d4c1e68cef001a0dcc0a18387027614ec0618999175615f429694a70cce0f4c4e48c19175a4e745564999840a1a9c3e68eb91a6638fc0b0843b88762662061c019018615f429694a7133922065788881197128467bf8d171baa38940af851c940f0d4c4e7910d21e1273e1a983cd19de003c9908fe90b8a170c00c828d0d2e005c122900f0306273a34bccef051a1a5a502c3531fd127e65b189f91a1e12747b549f98946125468849f580ae45dc972882e86fb17241be49eda442150c2b341e9879a07a21bec57d06fa026452f49af950a15e462841e99dae07a24c5c4a3094a3dba223c447136628141f289ba86ef334c1bb8e8e92eb039ca2392dc92d705fc25c856a8ffb039c94c471398f215d46234643849a0bea31dc0d301aa1aba1bec6a70afa190c31d80d906f90d26180834882cf21e43a8816685bb0f4c16e46f79a2e3dfc24d8f768d8b51d416d45eb801a33ea145c2610515153e00c87cd19362f4c9478b9489af3eb44e444b588c2121490c4447940627eca2c89f483cf079c0f28bc8887727b40f689ba87a7030c5d68b6507ca30721bbc4971d2107a667793dd03d20f4c00783530ffa3fbc0698a11066208f41bb87e505250f4e0f4800f1fde09344c543778e02281a1bac01914b50d5e25f845e83d34f747f7824b047a003c1ab80350b8e07a450880d106a60ecc1ba86ea83d30ddc7f7824b047a0d5c1a986530496171c11e81e907a61f9425c87150c921b1414943d3a466003c1a985c7294e0f4a216c9af19a50f4e01a83b324aa14ec59e4377801e3fbc11e824b06ae00d41a983d3142203441bb43d3801e3fbc11e824b06a607a41ab87e5006a0a4c1e9837786ee0eca1e9c0e301a20d221d9c1851b250e1e91091d507850df62e38a5f1fd61aba1bbc24b047a3d7c1bac541070d0d560bc84b520d50d0621d8de4829b3bb46d689f880df4b6452c8a5b196a4c5a007c3b3029a01bc189800f050a42ac1ba41ef9f523c047cf8acf1f2d01be0378975029a0f4c1be406f83de05341e98cef2072093468386e70dd20d5403790ab00a620bc2398341270a17aa0f7c1ef24650dc62498f8c83df05347f78285045a0f4c8558447087a1ce40f7870107be52542a282dd001a14ec5c942dd822e30646078c1d214a301a0f7c14d1fde0154677823d06e21bac14290ab087a0f7c1e984470e7252540f7800d06ae3af489885c71726045c4e486f716c9099e07b8600829b053413342919f36286c69942678522099c1a887051d7a0b740078313047a1b8c09d9154865f1a9c4b5426785220f4c3898a790dc6003453c852d0522003c4ce831304b6016c1338351215a04ec1978ff714921abc1bb80cd01ae080a1bbc26705ba153c2be8449111e368c7cd8fa9163234ca197c29106260ecc197827706eb0fdc21e432f8522003c1a883d30e2629e412d852d133a0c4c02d822d0e0a0ecc1d18293085a135c29d8a8685230a4467783b307a6377c11e824b06ae116c1a994a6852307bc1ba832f14f214b41d983d305220934006835306ee267408b89c91ec5267629d86668523400c148835504e925ae4478f6886eb0ecc91983530276050c67783b307a60dd44b5823d133929e61a18a788c2b1c044b2861494f30ecc53c83d307661cec2238ff7227e0d4c9198fef1d7e362c807855110ae2cf64338a2c963300f430149c1938227342bf89c28def307460a86f71831215e29f8856897f12fc01a84c08013046c0044af39d6a126c7554af19a7a058c0b08da893d727ac66449b78942126c79446f78dee26da575d3670ccd2abe7528d1f02c238b21bed46f06f91ed644787b4939330645f2851917f922069ff8cc885ef0bdc44049bf939226fc28c89c293d738f42508e2c933b0a4c4ca83091339147628e89eb0a2e274225ac4b501d129e629d9232948b29e467249e9970229149188cc293b304bc16c499d949210f2447c88f13390d5e1ab89e88a3b145428e89d889af))) (q (ReplayFast.packedGroup 6 0x1a9419a86ec84bf0f5c2128435036604e412f470794b24b6493093168def00e424685528d4b1bdc35286ec8def04ac376865d07aa0b8c1fb83b1087a260c097853c8ddb04ac8a286ed0deb0f2c1fb870525911bb61d8812a8dbb0f7419a804e8257451409580190d4a451410a812a8d6f1ce47e346a58cba3f24a43818d08e611d421782a70fd110be82a80390a7610ba34fca9d267d1a5e15793a08d0f1cf432a87be889f05ec9c5418d831a113c29e46518b264db2326c1312429176e08582e286871a248db42bf941e15e455942b58a2e2bd458341e98cba0b8a095c12b03d2197403c83351e0a09843f4877d051d07a609582b526e619649ba8ca30e760d0c1c5932904ea07a215aca590bb645140958417002e0f4c32682b521b634dc38342b590ee1d3c15a8a57057e2974613866528050ad64378fb910e2213c3eb930f10ca4c5c34e806f25b215dc969873f056a2aca326c12b0c87105c6f745db8c8604ac32685db1321193609585db10c9190e09585db0b5118fe5fb87288bd720d452b8b711fca275a2edc593210d166e39c856d8caa432a2abc3fd07961ce432a85bb26a2333c2214509855614222a7cf411e8a126c68044b7975612d602e846c895b16ec92f8baa87b715b419686d087b3371c8b543d3a28a05421e6c1c713790f0e054928c876736341d7c667063d0e1e898832483db07940f6838486f300bc01885ca86e71bfc1d585430e61084e832909d04250cc66bf91530c990c9e27b84f50e65092e155824b0aad0c9610e8e5086171a8434f80e885e7196c179430999fa26dc4f042c18cc6280214fcf591ea22e845c941e993ea0a3a00bc0171dae07a2148c0cd105d09c628b8a4c84df171c8e6425b88623cca00bc00f06a60ebc00b93bf03d1093613a83090615092e3728c0a802f005c93542458a7a47ec89885ca83d3005c52d40bd8c9619342e384ba802f003c05e825b003209140f48353002e33840d0846c83d302f4007825b003209140f4823d9756016423641e99e1602f20a6c51d137d02f605e837902990106020829e829b02f4126800f0257451400c40c39b6e36d205ec12b029a030c05e86870ca6452c3fd81e902771c0c13986dc8187030c382812b24663fbc1e683510276403c0908cef049608f401c90f5029a08541c392c907be08b4a5480870aca15ec13892170de209bc98942718e0e21c4437884f1f720a3413888a2851b1c1c438883f0bb63bb46d68ea084df15d463d4269864e192a0a6c0c306a2053438180bd04531704375414d82563fbc1168229018620b40438351001e04ec13783df029a1bc43778bd515020c8c4fe414d879a1c1c438887710de213c3a78fb9029a09c41348bce84df0d443ad826f21f109c649f86b71bae29d2134cc8d19262b6478d8c8e829b1c1c43d87f910e220fc776814d1b5a325456d8a7b147e2f4209dc12b246633bc7f7824b0276030c1a882578afa42b2114c0c306a204ac67783cd246608a45ae422b9ef23e12114d01d18cd079e334938682570ebc061c00f00320f3406190070256079c00b824b047a0d4c67780c3001e40749d041e7828204ae061835319de04ac1e681e707be0f0c9198121203a2372095ca5906a60f340f383df07860f04157812b2442003c10282970456005c14392190c462204114422b86a6030c090901d0d2d08a62cd81a90de60c64384887110ee21ec3e2874f0ff20b049de8cf10332263a0f3c12b03ce296490c869d0c4643a4379884d172e079450741e793a6166c37981a9172e2c4c4cb41a9934205ce2bb89868257003c51740c983ce0c940f98a6e8187030c88680c3001e0f6c1ba40c386a633bc061812b0192093412b40c9825608540958271001e0f341a98cef0186194c877817302824464116823d04960f6423084572262115437686490cc249ac385887110de20fc7dc81a9219a03246088ba7251e2d7a0d4c70b10de3ee498a932f251e1f0a0a1cddb197104ae52d800f04e2248c385886f1f7204ac3308a2f262e4a3c34e412b83d2003c09580c3079a0d4c0a1823d05060ecc14888c90da1050e0f4800f0256030c0a1827106a60f346778017035208ac147833105ba08a429d94a70d92199c516422b8efa09a20d4c7e5052208ac352412b83d2030c0958143850e48d4a4a80168257030c329800f03d20f341a983d302860dcc12582830da204ac29e8fcb035104ae1258cef0256415c2be8fcc8287030c3298271079a33bc00b905f0286297c2be877d055e1924147828d08b212dc1a2852f133a28b21c3d2890456158a0eac3c703aa158a192c9bb03ce28e2138c00f140a00644e790ef24d508ae07182b103a9030e13880c3049a005c1a983cd001e08ac00c832517ae32845cd8a03193a1a9c3e68c99251e16d4443884f070e4dec25a4387a51e22343fc8887109e0f9464e8ae50c6a210414b841b03ca0f1c15a82b7150a06846b44271870e09c2192c0c313ce0c92223cc1517ca12b45f9438793ce030a192c3250456003c00c87e0864b17ac061824d079a003c115801904e21f34192847320be1a5c5d886ed0ca2153c1c383e516ca28ac30f8446870f1c741c3888d0c3e1fe4321454f8032153c8d6863e8ca30a9c25a464393962d945b68a4a8c7f27ec5ca8b6d14fd0c9619280c2870f1bd492d865111161d3c9c38aad0a2e) (q (ReplayFast.packedGroup 6 0xd945c3858512d20d341f692171f7e3dec33881c708c90fb62e6823102da436c438883f10de3ee41b289690b0a2e1c159841707da0fac232c11721b621dc3a788110dde11a428b88b91d6612a43379116883f436c4378fb910e21f5c41f86ef02da0d9420f8c7c86cb195c19d82ab06ca08ea20fcb89070b16bc890930084770cd41eb833b05560f243b88beb04760f141b0909f034214f2070c2af02da436c4378fb910ee1d3c438883f0dde0c9c19a82b307ae105c59b88ed11de065c41a865701c20aac1e4822d1db6175423086d90a7a0f7c8154231a1b621dc3a78871109e1bbc3ed40b9a1b621bc7dc88770e9e21c442786ef196a3bb437c862d0462065c05c8dfe86cb08b41ef86d90ba90c9e1c2836507be05b490b857b0f560c9c2bf841f12b64e8a20fc57f0aea2c521c2c38526de256c51243858d2a2cea1b2c16d07ae0854191832702da0f5c10a832306ca256c54e436582da0f5c10a834f86464da2114c22916690c9e9b4895b0bbe1c9a191c17f1f0e0c7609f8ea30a790c56910815b06c2502a157c16d0e762154067816c854316ac6f942519ae617dc6cb423585560b72114c2af14cd07b625592ee83cb0ff4309419b8cc2503a0b6c01714fa02020b5c53d00be45440a24169a3f625c2040c08102564862098c2730b95020600b8229064e021c18a8359261e256c0b4808102d64c5c51792d90aee102c5598e43299e0a5c52c85370d5a09cc1c281ed13ba04c40a382a082d70d6452e86ff0d0e1bac2c9831d28550206043892906b21bbc86d887110de21e443d8a2f25b220fc3ce87d7109e09447dc87510ff216bc98083cf08c2375c37086ad10d609cc1a7836502d615dc04089d082d7021c86d88790ea229443a483df13ba4c8c4c64169864e021c114930f12b608f442585ea810324a4118823512b60794098832302d2107c0b583df01ee45ac0b6819b011a214c3b390b50e86119404045eb8dda28622d4c6ff1ced119e3b88fb50ea90a6e1ef830f0e9908a600b83270452102c1ac80870aea15e414d930f0b524b644ad8a0f1c86533c14b8a590a6e29a47058593285636cc39a429b864e021c11e930f12b6283a114c32706b2021c2bc930f12b60a6c16a822908ce4c04377931688cf021c5418a7b21b61c0c43888330dd508a61ac823d14261c0c114429b864e021c494823512b615e42ba846108ce132c507823d262e4b6445d86ef21b614f4438812d109e40bc1a7829a867b198445c43338ca61fea193c32714da0ccc18a801700324c3c34e86f30e1221c411e825086670c9c5368315002e006498785750af2256c11e8a0e864f0ccc34e86f3062a005c987832700321c2443889c704a10c9e18a8019002e4c3c2ba8579064e0cce3138a2c864f256c4e38a0e862b04ac90c8333066a0c543aa8150862b1b4c32183330cd6005c18a870d10e220fc3eb869d242a3e7409685eb16fa14f218ac5750666190c3358717062a17bc369832714a22dac5e68768864f190c19986d30cd615e434e86f3242a3e7409691ed14d50c5619983d50c8619ac39c86d3064e0c544e88a510c9a2daa18ac70d10e221dc427874f062a3ce496c43278c860ccc19e832715210cce321870702a2188c1998a588e0f1b4c38386d30e1a21c43a282be8e0f15d438346438256190c90c469592b62b52321c6950c32188c0a886430e52296404381510ca6344c4ea8a55179a2dba394c017163e2c6c3298d128d2b4c5c369841721b621c443b886f0e9e3ee434a8def14b2094415983350e5215dc45a88b1032e1d549744729866a0acc52c90db10de3ee443b874f082e24d449b81970eaa4b62128c83f0e5215dc1288a0a8e5320fc559825184a248dc8f747078e0e1c9e4ad8ab28d2b1b4c20b8def2852436c43887d70d261a52383c5770ddb256c50546958d3a4b8434a46d3802e4c3a34ac99f152a3f94505435580620d52343c5a9132114e601785388c7f04e439342d785ae42c2202c0fd1fb1047e1b0811e868f0ee47e143338e7226046fb86890ca60ccc1a386cd2102101439791930dce40a48064613855633a48fb43278e720ff4152942f108a11f434a83270da50cee32b875508da325c04a80ab06760fec6f986e90afa05ec670423d896e08f429e44bb818e37cc25d458592da15662ba894286770aac5f58d5b05de13f419d43818cae0aac3cb8d551c7229da070c755061e0aac86d88770e9e1bbc59b881501c219a459943498cd222e217dc73b1a4904ae0378079025601bc21293750b7209cc9bb929b08ea321c21a80cd06924a7a135c3d1266501be095842500de09ac17d83dd26b23c1c0c6847508e60f7499982a7085d0bee17d821500dd0bee13582fb0b7604aca3c838084d701bc212812b0ab209ac10a455980de109406f868684d719741ac8025123a063423a8473085e16fc153826a87031bfc1c045118aea31621c0c47508e6184a037c12b00de0e044a9812b00de16a41c0c59328564c9c18ed0d90e690c5631f8a5880df10948a286ed07a61564386886f1f7221dc3a78a2d14b228bc96c931700de1c1c3d08381062a49c4288831d07d2161449b8e3a8e3b4c7c6184559a28a1bb41e9870d10ee1d3c516931714b2156496c46eda28a22dc9ec937308ea259c4c486a583061e62345c5bb0caa193c34591b6886b11d42398992884b) (ReplayFast.packedGroup 6 0x1b8c22083b10c8e02cc0bd83a1125e095c13b8cd70b220cec7b1427786b20f2c1fb92cd14e2521434986e3016605ec1d0892f04ae0fdc1d8843d0c8e005c1ac948514e2346c157943504ee342c7b08e991d8a03d42c081631ba2406c2a3857d1eb201843008f5084af095c5bc800c84af02240d9806104ad0e86349852d074118ee1bf830f0d823d9c7a386dd1ed10e861ac83b107ee02cc68d8db9055a4b340ff88690c8e29c41d08faf21590e862a185470a0902ce1e58359290a1104349864707621b8c96683f7016608641d086492796150c37043a1876210f40e5863b040502ce52d83a107620f2c1ac948508821b8c3498db9055a29c404386ed25be36c48138fa109fe02cc3218277050a3ba45068d0b1ed23d643638d888ddb021c1d88f668743191c1d892cd07ee15ec37682770742159493d46ed87960d64a4284410c86296a370c6e50aca290a323cdb90c8e4c9a36ec2f909de441438c91f08db30ffc9ec42af8e0a0aba146c73b05191b3637e928a851701e43f48939066a092436e828a895b00ac25646af869a0f946de46ad9de2303a34ec687215d1a6e00c93350a6d1a56124812a8d13021c4b74687845a04aa342c15119690a4600e82908cfb0f3c1558ec08ce7095412080388cbf2bcc66d46538dca1ba49e693ca8c9b41840ad41298dd60874094909e8b330db498744fb8cb21cdc32691930d1213ec5bc86cd0d9e44a42cc8b448c9b4c1c25e938109fa464231acc0f183a19cc60a460d85d248b21d6c501075a0542280c3ad083e1c0c1d6841f0c6a1934280853d027e4abc81945018c9a0eb420f82730c6a18341d6841f04e618d49db8501075a107c31a8273276e4ab43298c7308c248142d7932a8ca709cc9db845321422ba4819464d875a107c13986350c1a4edc00b85cd28fe3de46c6853d069604b43868871234e523a31ac017075a173431a8f8f1cb6085231ac85f0a7a11842d59204883f02e400c43ad969a4c6c38083ad230a14fc3d543ff87a22be410d8017083d0a3632986ce817b1a2439b8f910ca626046fb828d022613c405e863518161b9458483fe8c6b40ec2cc8ffe817b2604329828d09e237dc0898689017a40ec207854a8c67338437480c687e7134c7ed83f28c5b03c43e744dd89ba131443f461f89261d1a30ac9ef13620f944da42b98572262c68a849f1a1d184e87a92b4898706cc26181b08bd7034c77f426d975a292c4e5826d1621177e11081451d921a6a2eec1c52255164627b86ae8b0326b44d2456992b61a3a29cc08114b5148e77084eb1dcd135e0438fbe89970a9c9a7445f88be154c27d859e8987072c78e44a99a7e0b621b7c70506dd0d761ae8d428693187c1a44465960207cc4d5441f84b225c49844409a4ce29ca1f6c3cf266d07b60bf83c703da15aa002c0051b6e0aec6df426986b20ce432d83c90ee2338415580a908120e14134438186b21dc41938ce1080e0e141c083371e750e162e3817b0afa34fc055846c86df0d747de436582b20744694434fa1ea130219ec3590ee10cee26b8c83138a3062193c35908161dc2191c53900710c0e9f68f2485df140c3684029854e00a2157c3f723ad0a8604c8d46851b1cdc6e14231915e34fa05cc01702da08c405c825b8e76215205cc0b90c4e173408b4231817205440b694110172188c511862304624b845294231846222f20cbc6fd04b5038639c83d707fa17742c88d95124a1cba05cc0b9055e1c34438873902da038419a81970d6e195c1fe8e2922b20a84379828c8543213c41f8b7316e23f0411682d9052e4e7c29b8661271e2dba0cbc0e1066a065c05c82af0e1a21dc3a78871109e1f5c41f816d0b9a1adc32b83fd1c520a84494878f045a04b416c8d2d052e4cac5ac84cb0ad10a3619a8dfb03fa1ce41fe8ce30d6e38a432b936d0cfa1e0c00d920105190a8639c836f0aea2e1c2d7908f0faa18cc2618b8484770c2c17740e181720abc3868871032e1d140b683d70b9a038455986b70cbe0ff419188cc81c30abc2e680b90e1a21c40cb874510ee1d3c11883fd01c21e0a118c57515a1065e15780b90e1a21c4427883f0e7205b435b8197066a195c41a85af1f8208b41188b1f07fa38a416c82970c6a14dc330938f163508c605c870d10e220fc0b686b7032e195c41a908f1f8208b42d78335109e38a416c8297099618e20cbc16d01721adc15785cd0cbe0f5c1fe834e81c30cf418f40b981720c9c0b6870d10e220fc3eb8197129e2c8c5bb86f301c20e14627419781720c9c342857502da1c3443887d7107e25dc5c680e10de60e1464040e18cae0cec155823b045a314c1fd82a10ba902e60b682af064e436c43880e110de3ee441f82b3082e17341188575032e02e41b2858516e225041f68c43128a045c38e934302fe1eac9cb8aa70cc202c426384fb0a7e008c1fd861506aa0c0c6ad43eda1b621bc7dc86ef0b024974334937924fe072440a852307d640fa0cbc16d082e0c9c15990db10e221dc3a780e1046221bc7dc8575107e238c472819706ca20d2118c16d055e0c9c86d887110de3ee43eb883f0dde08c458f8b7306ca0e1462542318aea038615790db10de3ee443b874f10e220fc19382b3082e05b4070841f046224dc49a819706ca30c2118c2af064e038420f85cd21b621bc7dc8871107e0acc20b816d0462))))) (q (q (q (ReplayFast.packedGroup 6 0x64e76e852901d606ec0c98ce502163b64175853f0a863b847018011036f057436e41938e3a064c77241998e3a0a7477241938a7e064c77041898e3a13547724171820235b40848e79114a36ec07580d1014212f40c3818b0aaa048e2b18e4e80e31c7477280eb02463b842028d6d0332042c76c80711dbe134c77486bb0c3e209484a8c7e80e306640848e7902163b642028d6d011a1c7477281231dc2137c036807101d6035415684c91dc61154a2086070aaa393c29d81b71b7606240b890691dd61dd41f990d2855b06640858ed9080a35b438e8ee502463b8426f852901d60ab475d91830eda20a43998526855b066403880570a8244c471186ea833310146b681231dc233940cc871d1dca137c29480eb189a00f43ac87610eca20a405085770a4906662028ce51ada14a43638071080a35b438e8ee509923b8c2698edf08aa181c7278b0d019a035406981231dc2066473c8f091db2137c03685410a861bac7018641037e449477541999ada339438e8ee509be14a407581e1055a1bb43d1882503323b7c29585250382132410bce4f042e3b8a295c71d0b4e3b9225ec0eb01a222940508c910e4d06660cc9014880b1c747728071053b048c770810119ca040c73c81938a86064c70141238a7e01c603880cb8e3a3b9477385a51cf20424087829280e33b9c0388ee1024635b42028e79021201043a38ee280830424672803d01961c7477284e10a5245740878ed902123394046806d0e3a3b94270852901d6035406880cd09a60fcc86c8edf1daa115417384bd0c5e0a743de909b21fe42d487990f70082070c70180631c9e0494326429d856e0b9c036829d1bea083475d909f0d8e18b40e181c71c9e04947014405811a01b438e8ee509c214a407581bd0a56101484b82ad19ca042c3998ed88a57032c38e8ee509c20e74672810b1db20bac1738edd1daa1d6c41188170eca14ac771845109921814383452b8e3a3b9407580d30c8a0fcc8c18ebb0ede0acc1de85fd01490fce2698e7308aa3b7a1cec71d1dca138429480eb055a209426a8524855b14a438e8ee5212a42d455c81631b7631fc12bc53b1dbd032e036871d1dca138429480eb1dd60e7476c810f1cf2032c7718451099214947248825104614ac40b82ac81973bac1ce8ed90216043c73c806d0a521c74772825707e621f441288210a56082c33d80ca87e70e7476c810f1cf206f438e8ee509c214a407580d50cda19c41f98edf0a5620c42c58555225114ae29490951bc5095e6728e79037a023438e8ee509c214a40758013212e1d5c84a8ab902c636ec29d8256873b0234036871d1dca138429480eb01a20bb435c852b080a209441188211cf242d43b2883b00ea39ac0848041038e3b747278ce50e8e380c01e8ee3024a1b84269815b1dbe0e7410e909e8e671aec7744123820a0404149404199ca010475d40719dce1da40388ee308b2048c6b681050e65048e773876900e23b8c22c812319ca042c399ced905da0b9c3998eea82471c7477284e10e923b6408781228e9314a43ad88250d8f42d4626412380e23b8c062871d1dca1384091875704161d422fec18b1c9d048e03b8529024501c638e8ee509c214a43a48825104642d440b876500e23b64082810f021635b467281238f062ae2038c5290e3a3b9417582ed05ce3b747758ed500e235b426491831d76086c2fe8edf00c63134672810902461b1c73c45fd995a157c383412381aa0334229803909223fd42fe812280e33b54294871d1dca04040818ce51cf23ba46628c8b1c121de475d8dbb059201c23a4c5290e3a3b940758525099235b408287491db11da638e8ee51dce138429487431ada040408281031db21d246728e790e3a3b9429480eb0ed21e0e2a387788ed3019c4128821216a004c001807e8eb714a438e87491dc91d0e38e8ee51dce138429480eb011a151c7018069038e1d0a3a8cddd1fa91d26a698ee88e8f339401e871d1dca13842948ec68e8720ec9d288210aaa149426487468e4f36ec3938ee28a531c7477280d50e863ba4252849f19ca3b7c08581010212114c29f8ed91ada39e424885471dce1aec2d281bd1c0601a429482eb05da0b9c76e8eeb1daa0ee46c645298e3a3b94270808d01d614a49d284c90aaa1d1e7ea8ee28e871c7439fcee51dc21cd624c8ee88e6739cc76a47319dc21ca624e8ee88e4f061c0c58e4f02423bd238ec113021a0a4a383c3bd1c9d1bb62a1877884af339455c87790a8e095c77046e181460adc1de8ed48dbb14ec6dd46c7914a36ea360ce7919ca1de40b190591b751a2e11691448ceb1a1c86a465f810e256a323c665280630a2276c17f09d9142e8a085a70a15190e04392168c774ab42b545f7845a0f4a276ce8b0f5508d63458b78827b08d43b8830d027905c60c7811b011e01b427682ed0eea41a40b84591889a133430287630141055657f8b3706322a3a061c01726d100160aa80050185160601094448a0b197c282849d09323362282cea9094a33521b8cf9b06e23ea21d0d1811cc90ab633a84b084ef02cc10a42579afa121c7a985f71dbd02ce3498a7106b252146dc82ad0dc60f2c1d8864701664b340bd817707ee0e84497843d01d2095c13b862f1a361c3443b901b0a8e150c3a78faf0c76141c282427786b20f2c1fb8db9259a29c4a4282ad0d26) (q (ReplayFast.packedGroup 6 0x40088ee5002649541014013830e010473c80111dca034c082819d034a393c29d8edf128e02bc6b680d319ca00f407680111dca00047ee85351dce13c40094105808239e40088ee501a633946dd815f1c0631941eb80d319ca36ec0af8e03015e06c4157922081a7004477291770197525429e40af808239e405781a31b76069c0088ee50002429c672803f13b63b84297852d09e213dc3648ee31dd63ba476c85f1072d02be0208e790002080c1308ce5008239e40e680cb1c05004606980af1dc201b400880411cf200041018205036a072c0e881cf082e393c7738edd011e041456e911b0566052476c4105808239e400080d304060734701801119ca032e0af80ca81a702bc77084df00da004428380411cf200040d1819f1b76393c0698ce5148a057c01f8e03039a082408481051dbe112c01f86028213070c2a18ee6820b105c67280f9011e041465584331dba3b641758224820b017400090eb1d7602246e082cb1db24f1c76a40d3a14e0042057c011214e00440208e79015e032e0978dba815f02bc67240c59c5e0a4a057c15f014b151c70140118002004476f80a51c0601c40cc40a5815e02940208e79039a48840ad8035003e00040ef831513720802057c0a5008239e40ef8d6d00223b7c05280af018a061c6dd804506de010473c81cd0f620d6c2a38ee912660004770849923923b8c831805719ca3a7454f830109fa443a062c0411cf2073400082af040102be0088256814b004476f80411cf21e4414940118022015624f8ee8802335b4269804900aa029400880af01363b8c226846a815f33942698049008239e4023823922ba1d643b285771109004602a8ce51ada200c00840a580aa339476c8d6d0d8e134c3b38819104a214c8c18c9f05660adc75d8eeb1daa086c436830705623b8c31794d080ab35b4052805500a63aec6dd8ee90ba2134c02480af100211c2057c0411cf21d9c4428187031e07c472740a5800220ba023c4e309c23bac83b8ee680830104701815d008e36ea020c04119ca011c6dd800100e2468c7748ebb0a863b7c2e8804d0a8e3b84291844b092a37e46be407180ae43241428ad2808f01046728001216d01060f080770ef2151c03b81e10dda148c77081631b7603d429d8edf2082010c1688d7c8027164477140118ec23132000c0cd01a201c437380411cf200046b6810119ca004c0c3801102c61b046dd835100b2177a008c0011ada040467281051db2004477380411cf21c74772852901d602940238ed4814b019c0de84e10f9e42d48894047800235b40808ce500ce041476c80111dce010473c81bd0e3a3b942d284e100e21ba437380eb1d0e0ee47278edd011e106482d40138002064c6b6400180223b9c0208e790e3a3b942d284e10a5203ac04681890a4a208c41088270eca1e9405781f901420004023803d00263aec67282851db20c4405240af815e36ec0208e79018a03440c3818b024502be38e8ee500223b9c0208e790b4a138429480eb008a06541058edf015e439c05040af818a1c7477280d50992032a020c0111dce035406880d308fa043c6b68ed9021636ec0208795015e05c472781c3031e046c0b740af80821d9c06880d301aa11f46b6810919ca031438e8ee5015e399c76f80cba2523b8a020c10b1b76034406980d508fa35b40848ce500223b9c2949095216a2ae40af8e030a8e3b84065941f0081042e06280111dce154472781c300e2034406980d508fa35b4046810919ca00f40878ed90e3a3b940088ee709c214a455282eb05ce0a7476e40c5802215542b3871d1dca004477384e100e203441dd8edd077e0d640e48ed5018a35b408081050206339476c8e7919ba169420c87a50d8207ea062c071018a061c1df8ed501220eec76e82f500223b9c0e4810b19ca042473c81951b76014c7b9410b8e3a3b940088ee709c214a401e8224818b031400880ca818b042c73c8109032635b40088ee704a603143a187471dc201060208ee284a71c74772852900223b9c27081931ada042c73c810919ca162436388308217064c6b6871d1dca004477384e100e214a407580d10b4a06f40858edd04a6380c1058edf0b1220c483e93ef0db9082e26990e71109042e0088ee7037a1c7477285a503c2064c6b680eb041607dc0fc84191db2042c67287790a8e0e74770420b80223b9c0de871d1dca169404684e10a5203ac3cf87a7041620a42c5887d0a4a1c5c38c86b309923bac9d88ee30c8a0bd43a1883b00da3b820c9c71d1dca0044773807101d6034408081050206339476c8e7900ce16940c982531dba10f420c82eb03f21e7c48b807484a7049c1cc815a83271c7477280111dce040c73c85a5020203ac70187790d521e8c85a8192836f25ac10a417180e21ba437382b7036d004612982ad00223b7c0808d6d00921c7477284d318fe201c40b876502e1094e0088edf0e3a3b94672853f1dc2010c12940118e3a3b9400884df055b14fc77041b79d0e3b520c9cce50a52444a008c0710e3a3b940c9853f0a863b8470181b7002233948c38ff123a60eec7274011836e3b84038852901d6042c0848ed91cf206e400882e7053b0ee476a41b7833204240db8e78833333940af86dc83273b7406680d501a6064c73c8f091db20bac0cc8d6d0212339401e808d0a5203ac2a185dd1c05) (ReplayFast.packedGroup 6 0x4840d08144809b178429e40478de220dc2fd403d806e008c12c4015879e07a2009c4030d9900467c68da3099a3e92000c013007a39e400089db1dc9000600980a5002200546728ee9094a01046dd803f01f201fc3ab906d216a141c4998013007a39e400091e923a6071c7278ee709fe011c4344015807a39e4020948280270104009801522ee14f200acce50e6201046dd803f002a3b8c77080110105004e77080151dc601046dd80111dca1cfca0f880f0ec2004c672803f0b45004e009818700e235b401e8e790e7e00547718ee1283e201c827879100e5004e01e8e790026073400082028027013400980411b76380c08c80151dc63b8422884e500da00f473c809300ea1e1440b8765192212c42aa862f00a23b9c2af8e4f00aa061c0cf8d6d008a028407880a70e823b64159820d05324cf476a4055807a39e40e594dd0309014677080151dc611442728e030026015424480750f0a205c258862f192215543c587ed0eca17bc026803d1cf200040e880bf00363b5406280bb01c63b740288e4f030a007c01a83cb14cd014617884170bde00f473c80411b7600440df8e3507e235b438b8051015a078c35340e38a061cac79640c5830e038c0628e4e81c7061c01e8e79008236ec04b819f20ee35b476c804501e20282062c011023902fe77080151dc611442728e03002601540b78488817700f473c81d10002081a03ac0151dc63b84701801300aa11442728489008236ec08c80110002143c8e992b71dce393c76e80971bc205ba02ac0411b76046400a8ee308a213940088001100e202c40b8ff10962143c8e992b71dce393c76e80971bc20ef4809404d9c063b8400a8ee3008236ec0088ce5007e013405d941e809b1cc46724013808236ec70180151dc63b84272801100aa3b940098edf099a35b403a8ce5208201346be80bb9016203c7f88761017647a203ac03d209a39e2009cee1007a39e405f8d6d00ea005477180110e52004a05fce0300aa3b9401e8e7908f6069c3c889470a59015600a8ee3007a39e426484c51ada3b7c02e89831206061c727805501f201d63c88ce480ab141c0208dbb007a39e4008879119ca291401f807f07421d5a01ec011000201d40de803d1dca031407e85a51ada015476f8463030e07dc3d180bf00ea06f401e8ee50b4a004407e80c51ada015476f800108c6061c0fb87a320fa017483883dd012a07840208dbb08a611dc8e282fd01c64fbc70140e3824a41542178673099502fe01e80c51ada3b8405f90a7148902fe00a8ee308a2425401e8f0d1dc9015601e80c51ada01d477285a5002a3b8c27381bd002213140878ce500aa03f429288270f4a046c0fb40898ec612ba01ec03d0112380c05f80151dc600040918d6d165614b4297833909ee042a05fc0750112380c0208dbb0232005477184e7037a024c00888091d9603bc76c8d6d16560ce42964089811245dc6728ee9093a151c770408981c6393c04b80ed03a6022400a8ee300ea01046dd80110002019c01f80f500fe1d5c40280bf05ca03a4279941f1dc103b60208dbb0022380c8bb8ce5007e03d403f875720da4fba071c075002a3b8c0208dbb0abe1a04044d17719c901d6773853f1dc201d404487351dc9034e43a8baf0f9502260448ee680eb01d477340c5808236ec0ca80708113000471540758a7e3b8400a8ee3008236ec2a1941f1c063fcc9f7404781c63b9467280f900ce00040628edd038a0a4c023903b29de3b52039c00100a201046dd8edf009a00448338903030e14cc7274015802a00f6020853c802b00f400a8d6c80e33b9407980411b760114008807119ca01cc7718e551ce101ce00a807280e301cc000807080e73b940208dbb008a004476f88850ece42543bf8135008236ec08c8e030a8e31fc770403d800202241e784630022225c57c853101a500560208dbb0022000400a81490a7e151c7738e03038e47a47f8875d157201ca00ac015007a3b9200ac001002a01ce0388ce4802b03cc0a78ee109be01046dd804508aa00448c3807f0f021d5c4028483002a058c70185431dce01d473c80731e6e393a03ac0411b7606542d280ec80e71154770814f01e600440208dbb008a01fc26f8757100a120c00a81631c06074c2a18ee700da023404d800102e213f4074807305ca01d476e41719dc2137c00880411b760114079807f0eae2014243816f953e3ba20b1c011230e3fc48e9850f1c9e181c773414f8a0e00040388a44829314fc77394a309f200047ea8555029214bc7724149808236ec008800109c2151c70183cd0a3e169428a81491cf235b40cf8462829302340208dbb0022000408c81c7101247a4172878510d21d944528e78824701046dd93ef0f0a1d9426788a48237061c130410fa342447c26e4105802e0512076c0ed00222ae4082875d1dce1e94766410b9dd60bb476c41098a0603a2082c0fd00222ae43ac875d0eca1e9473881c1042d034e0a68ee4815f31fc02484d3060501060208ee5015e0104772853b1dbe034c0088001138642dc672804323421d5c3ac906d0f523c9423584711dc200542e6831f0a7e27342a38ee70b06053c70140d38002128485b8ce4815f14ec2688ede80830044000853b007a27fc296852f1c563b9c2b2949520822d444e0403d800213c42974013a2b62ae2008c0411cf2))) (q (ReplayFast.packedGroup 6 0x5c51141cf87a205fc1ac81af078e0b248074161802e0002088c53d112e15aa065c5750001029641a81511f8101f605280ef1f1a0124065852d292a1acc69984971f36151c29f89ff1c7e044c0b08f3f0752005c03e87570ebe41b43e98d0d23a621d41bf8e751f0207141de83bb051a0bec72581d481973e340248fa906e2134c2508d330512151c29f82871e7e38fc7d582811da601a40e384e11e060aec56f40a59f1a010c7d480af09a63e6c5ed85a50a7e3eaa021cf8d292217ac2969255039e032c6998043022214bc4ff8e2b2102136c7cd8fa50aca35f42258447100e1ea423785cd083e02946948f690726183a088cf8d01d6041c0888da31d7214f404681611c7e3da42a1854720b243ec7d58f9b07263e042758d7d1e06425478c41cf8a5a52440e9810d039e34ca0e9c62f24aa17ac7c6852f13fe38ac84084db1f363eac7d285651afa112c4038817096212cc008855f1cea00ec29e41cf80ce1acc089810702223cfc1468da31d7202340b08f691c7e07142a1854707223eac7cd8f8109d6034a052d2551f1a1acca4880cb1a66019c0e78113020e044479f8da31d7214f404681611c7e3da42a4854720b20e441c686131f363e040528fa4839f435c92a85eb0a5e27fc715908109b63e6c7d285651afa111c406841f208e0dfc3c68d291ed20b141c883930b563e047818d212781073618f800d111e1a9c7cd8fa91f1a137c6be844b100e1ea423580af0086161a0e5c3dd1e71071600b83b483872d44209841101d106a636d8173810e1c2207cc6f30fb221cc96985f70e1103c62b780f101f20f740e1884f0c5e05440b990db10de3ee420f83591bae07140f6850113bd03e6317815102e6070c41f80f91f8103c631780f1042a06a20b9c1c501e21c5c0e589a301be03c40b981cb8d2a1daa0e2c62f02a2436c43b886f0e9e3ee43238b2e83871bbc3178151249903c63178577056615d407841c1845a040a0dfc3d1272e1eac0bf845527023a2c9c54075a8f201d2057c493015d06d63178684834f02cc37a41a58c461af20ccc3dd0785064e38086f6831f026434b418b8b7609ba0c4c3dd05e505f632b850882eb17041be4149810e1c3209dc08721b504d639d83d52389000659c807b00021a540a48b30824f01ec0008b39024e02e459882490849049e093883500f629c4000412782762cc4093813500f504ee0008079166601ec00087e9052e14dc59c412780f600040938b31167201e43f485611665049e03d80b9167101ee03d8b33027620d40008b3902a2049c0ba413ba61e000403d8b3302ea000409d8b37162e2c1c15a862508d205f40c4939b045a11b20c4c001061e0f220becb17160e11a409d8b370c4a0ad400086571f9201ec599809d16721cf40fa870d095621c440f84d882eb01e4598413b80f62ccc478813b166241fc06f930e82772ce403d813b166501ee03d8b39000218740a88619166e0aac13e8b3082e32fb42fc407b82e22cc403d8b3882e32c1c58b8dc9108621dc85d8b3880f71a54000cb39261e00040b88b3102922bfc03d8a8f1aba2ccc59892c310ee1d3c16a8619166e3ec42688b1682e301ec0008b330de22a3c10a865502561adc1168aff02aa2cdc30e816f8e1221c443b87c50e9e058e15e8175270d05561ff834280f700045998b3b00f62cdc987859d24b901ee987807b0e76052459886591f8d052609a80b880f7000459986f100f6021c3848871107e037c5988b071b922c5a03dcaff16762bbc1f28b3301be2cc430c859d242d0006547807b16620004577816d01721bcc57f814916760f945cb83ad166d052603d8b310002107c4788717066601ec598800101722bfc58b841f0c5e2bbc3798a8f0bde23b44778b3702aa188c5cb8eb3102a0f841f1850d0a364fa2000c001029104ee1d6930e8003021c03d8b3102762cdc000815518b62cec3c9814f8cc21c7a0a4c08700f62cc4093883480f7156c0a4807b16f105262ad86550bb20a5c0a48b37151e4c3c09586b7045a4d7457f82bd24e61f1a0a4c8f120fe41bc03dc07b02a220d459d8b17261e037c904407ba6222c5c59d86ef00f646dc3308b0701be3cc459b407b80f616ec2308b3b0db22cdc58b86ef160e0ad49bc84a7166611e4380918480f72c5c2dd865516761bbc03d86490db2198459b8f31160d04d659c8087162e052459d90db10e220fc2bc8135143905264788c3f261d04d61eb8b1716722c1c5b488352812000659c85cd010e0dfc09a8b3310c22cec86d8871107e2c5c1d88273000205242e985b304c61edc407808721b621c441f8b370ba616c458b88770e9e1bbc58382b51172129c3378488829311a4583413596622ce459b88f1026a43341168b170102134461f9379167504d616a8b38824f16bc58b8b39160e47f48454103866a4b341fb83b1043210f47828103033e072c101407580ea12b2092d2950a79048e39b84911ab216f48ef411d8cd218743c9411b84a2368a087c3cf2389042e185901881f308b404040f1842a2632076c7392335031614b8db8817f02cc05c40bb8bda17942de8a88815b0fec1d38018814f0d641ec40a589ca034a050c5430ac9020e158933d248101fe71c940e80eb16ec063824104aa51ec25c803880e70f2c15283f9078901c6059883480db056c093817c80ab19949a0405180b2) (q (ReplayFast.packedGroup 6 0x29e0438713039e299430d8b5a8143468c13d949501a203541d1840b07b6023e0fd81f8810b0044001801506b2043c38290ad070e005c33f853c80fb3a646858f591ec2029c7a8401b9d62336c7528eab04ce3a22008c003048e0d6470587050006087400a83cf08ee14f40968011060a3fac066852f020a522c0fb935880230d64705810f024204e400d4003800614f403e801104e60ec4861407d802200541e783590006382c29e847700ba09cc57484c30a7101de3868871107e2d62019c63d0a79006e26389888023000c00a8359021e1c1412290ac800700541ac810f0e0a000c32d90ad0036004481b8033001a172c95e91310a5a014c14f82810ccd014e006831f039a223c3538fa51f1a13147d4403384e60046001865b06b2004400d8033021e183c9d890b7215a4364382828f0652021406d813310be2622019c0030cb600541ac8e0b0a5a46ac387810f0e0a00cc1d983208067014c1488af70816047a008c00300220d64387840b06e50046087801506b2000c85687050cb6006c00b867f027e0034096837f0d4e004486482d7051e0b6403b8fdf105e043429d822728b6018495e83bd111e1f340f783ab0e1a14740a381668023043c00a8359000642b4382865b0036005c33f813f05a6004422e852d033a1a9c00690c9051214ec010c667111e0182008c6a7001a0d3c86482890a7614b433381cd111e004200dc0170e0a043c1ac8015000642b401082d70035008675e9037073e172a00dc705021e0d6400a80030cb642b475e91ab0a8e1c3c5f08857003614b4956837f079e0acc9fe83ab0042171411385810922454c00682d91af2061c07284db0512097c78e803b00c2223c4f58a3300662abc45040619d7201f46d1402187ee070c09c8988803704fc4c44003802a0d640878705079e1aac05080030042008c02c82e3264e172c00d839f091e0eac19b83a68037000c0878015079e01641718429054a014c03080a10d561c142a981db0e2a409c21383af02061cf2001c01506b2043c38290ad0006006c81b81308037000c00d83cf0d5600e409c85388037006c050870506b20eac8568003079e07a429d801506fe0acc2e28227092235fc8a98dc508520b6c07380d501ca136c0978485024651cc7428b51063e00344f58e57007600cc557814d1f1100ee67a8ced0c62084a019c4a11da23ad478082f71f51006e050870506b20eac85693fd00060f3c00a810f0aa6077438a84210e4a1cf400d8033044e10a438882ff24a6041200dc77b0b95000e1ac90ad01420f3c0f4853b0e0a00d422485c308b643d438a801b27fa0eac21081050e0a0d641d584070aa61c9439e86b3021e038c0ee946306fe0f3c15981870312136c27a913706720b6c1de803b220202dc04780930182000c0ef8ab519a102de1848e5d1c9a165472c408fa8ca023c81e82e905da394a047cccb197606e40f18e408077518c6f589e9011e519401d8ded199602dc2ca8de8816f32f45d48de6811f38547078e111bfa3c84700403ba8ca40f417482ed1c0d006e1e7835901421c1438a81e9215a116ca31855321ea14ec00a810f06fe0acc00b8221030e076c08180bb272e00ec05481a3016e3fec8b78e2b0036023c88086d5071e38846f88e0d163a387205dc3cf040210a205bc56b22de0fb42cf838f226e398c6668e611cbe3914053c0f50c01028629d8359215a02dc0ab83cf002a043c0508ef30b02051433f805908520a941e782e302b21aac08787050e2a150c05385631486206c8b8873d07361a4419640a78ace0ef496540a186b242b40ab8015021e1c141c990c5014e390c05082270a8e43d495e8e730c1d02de1e7801506b2043c88c813f0a8e07a48568fc9031a10a41718201016e0ce405d40b783ea0ef405b420185c64474782852d075e1cf20c6c3cf03d201441e3940b058e249a05dc52d075e0ec439e4015879e197412486ab002a055c21a85ec802b0f3c32e82490d5608040c68475086a0d7400a83bd02f61b1200ac0bb079e1c141ac865d0f1242b42df8249040206341d886ab086a0d7423a806f0b7a043c32983ab002a240c9d0847b0b2e0324231833b01aa3ad440e86b5135d06361ac8789049201bc1e7865d0d56063452d42018cba092429d85ec817719741e782490d56080400f8475017508061ac8789215a16f41e7865d04921aac4c981571a3607a408791c50402048c19c85ed00de1cf429d8713067614b4391820f1eca0b04501420184920a520fdc00d053d07e6006832e83ef3f9c04d8095066a0ec41508d83045a25244a6893d210a239a0fac3cf058e06bc1a083651e3907c6361852c821f0d6408741ed8c96352c32741e9a14e176c417410f83d2043c856853d00c6062a0f4c10f215a171c2dd91cd021e12d429e41e381ee0ba4800860c838700e49ac8144821f1c1400b90ad0b8e043a091c4230ca5043e32b83cf25fe3384155812100a20c1421440c9819210ea041d02d26d1001637f873716a2104c32c893320fe428409186cf1bee00148ef937301761ba40ab81e30749001649981c30e6e2d4420990a11aca041c08686590d9e37dc994810f01060d6420592b304d642b48d785930bc2158c93d812b13c6001456441e381c6154a014c0290429074620083b10c2104260e8810883bf3344736849b1cd1075614186d083a7) (ReplayFast.packedGroup 6 0x435c01880b1015a122c3334029803202e405883cf2092002c26080951eda32ac8ec865d1b0624f2011d491175a30745fe8b650d5e2c42010d0ab105e04040d74015803249aa003c007012e008c09f813912ca004c0019321012e04fc09c89650e0248840bf817720aa123429d845e800f00840038015004606740d0813f0006488400983cf05661a9c0148041007642fc027800d1ed2387c6c48f231d323d445438f6300d206e41768cea807701040108007002a008c0ce80032442004c01f803a80830054296403f805200844d4403b8d4e1ed4a4840298a76008a010c003038a008c0d08939066a001c00a819d0272025c00983cf004212a416f82d90a5a1c3c13c8287004e22fc1dd800d0a761a9c0308aeb111d008600181c50046068419a8015033a025c1e783bd08861c3c782828702ee0a9401080e90a5a0452010c0230a76025c0018023027207140d08f051a7e122c0038013002a24e413c88bf0d4e0034143819d0a5a0082003c0150046068400983cf1e721cf400384370791001e0118139012e04fc2be83cf1e72195c00a81a100064884009873d00524384327842914be0cac44d80070e0208740c9402980260f3c79c80150e7a008c0ce83bd2495005619c80230cb605040d08013079e0b7c00a889b0556060200ac0230cb606841e7801505be50a4001801305660aac0e283bd027e04e404b8039033a068491083bf275a1f9402080291fc22b4a014c019038a1acc014803f1c423a6c1c1803a807f006438981c50be63a640e2886300772d544d981f3171500a60358e171b023d0c78f8e8d1e9206e404680ef05d213a481e402380860bec29e802908ae114c00192210026014c01f8029079e14f4011806d08a611cc0218461000648840c38013001a00ec02581ff033e0cd416c877d2541012e2968143082e1414440814d1da234bc71e804b0d1901b63c8882f020206ca01fc53d0052115c229847308aa010c23080032442004c19a806d007e468ca3794aa80db4884029c7010aa6075c990817f218e182a01fc52d001a00ec0a180530172283413c89a7007d019e47f8c70807f3e7c7cb8d2f1e7a38f4780809309ca00fc07b815f0b1e22544fb81c7242d014e296833b1a5e38f40af81ea8077435c8818117183a1ab419d81ab0e2500a6014802b007500a60bd8043012e0f3c02980ab006600e432e8673054e00a421182da80a7010c19a817b012e0f3c0298d3f05c5014e0bf853d08c21974935815100ed010e001804300324ee2028ccb103d5010e29e8013079e3ce439e80df0076115422b80c6807714f423b8033261611b200fc16d0191004e0098657079e007c39c86b703c9007e00982ab0cae0f3c00f8fc9007633841e286e9201500ee009801f26722fb429686990056003400181c5079e4d64159817700761ba41dd84bb018e08ec22a8fd5015210aa01dc01f00260f3c9ac83852549007e00982ab0d32195c001823d038a0594125852d003e00ec80e8d550b1a0cc40c2831f001a4fe45c9403b8dfa087400986e906c21eec063909f0a79007e1e7800300261a640b2801f0556195c37e8ce10c660f147ea83470aa5007e155927b19c20f141b0840f02b5006e22a80c680271bf4001803b0032004c2c98d94802726241e780030076006437e801300860cd400e801f00460c7405584a9077e0382009c0030076006439c8f0717da1adc16780ed083e064400c81ff03fa51bc00989630aea24f2009c1510e1a21c441f852d022e006439c86fd00261a8c036801b210614fc5cf86668087010c39c86fd00060cd415080ed03fe07f4009882f0d46093414740438e723c1c37e821d044e47ec29e833513b203b201dc00314b60644935401b81ce065a00ad0fd05c5004601b86570b920aa40f6400b8072415444f4003800600541ac810f0e0a0f3c0088085001642b419283871d7a0de429e83b10882096c047400b8022000c00a8359021e1c141c380850e0a0d6400a800300fa014c1e78f6d04620a1c11690ad1d7a16ac005866721ae0284876400b810a043c00a80030022014c05380850e0a043c1ac80150006004403e8053079e005c7b6823121ea14b442a81f117da1acc85685ab1d7a14f413c8283050e08b41bf82b3003602ec26d84f50aa60e4404f82c900a200ec00580b70085002e0338e57018227e450a80d300163cbc3008f34813f000c03e8287002a0044382810f06b202141418053079e3db411890f51d7a006c06080bb09ea154c1c8852d10aa07c45f686b3215a16ac29e8279030e08b41bf82b3013e0182060c0f501f633fa05dc0850e0a043c1ac80150006004403e8053079e3db411890f505060a1c75e801b0a5a21540f88bed0cb61acc85685ab0a7a09e40c3822d06fe0acc29780eb0152066416f8061272e0ef46d2809f813e02de86b93c10c69027e4fc8b67220a0be438c84ef0fce1fbc3f587650fe21f44341919d02363cbc024809e80a70044001801506b2043c382838700fa02140088003002a0d640878705079e4d6433c9137046243d475e8287227e0ebc33386b103aa014a03ec011000608b400a8359021e1c14856821d064a0e1c2d592bd08b614f403e812f215644dc89f8d830cce2f9486b80a1810e4f0203ec085000600543828359043a043c0088387215a4af429e8379064a116c1e780a100fa)))) (q (q (ReplayFast.packedGroup 6 0x19146bb4021812602347678d70803f25cc2ba894a8013173405c8009003e002c05c816d00422a6455486f30c4e1c2443887d7002e00042b8878f157e04b400640218aea007e005816d003e2acc010857b0f562332010c16d001602e400f8a95156622f4379870910de3ee4550923b157a15bc99c8ab0803f02e42e6800880370d4c09e400b8036002c98b801b0016007c010892b075a008c38683ad0b9a021c31381168047005c00d800b10e21f5c01180870c462d2496a8b9c8047005c00d800b0ad1008600f801b001631ec1d68c850c46256c0b0401f9112006c00592e70d1d006e159801b017209dc00f401b8036007e0b686890da5006e15985cd042a005c00d85c712d64c9c01083ad022e189c00f4021a6d24b9c423401b85660854005802507a2006c09f813920aa063c114857d1aa20b743fe93bf061a3ab200dc2b30b9a005c1e8853d204a1184438883f02d211dc02e80570986006c0e28294803f25bc9b4401b810e20ac993400d837e14f2005c00b001a256c0a88087017a188c2ba92e116e5002e00b800b02a2188c05e8a228017003400b870d10ee21ec3a787f90da6002c9de8d5d1445002e00580170b6d002e05c80870e1a02e4043895b002e006c51191b90cc2002c4388877107e213c3a79277003e218401090cd11ea30fc5104021845a02e48dc80170cc2021c4ad8871107e213c00d8a2310ee1d3c93b801f0d420c3c2008fa30e7202040138ce31266042200fc8352756029200dc0b9010e256c8dc8661002e18ac41a870d10e2213c009c0c5273d003600b8001001a197c05c400d802e0004006895b010e188c9708b88801b003405e8018801b005c32f80008017061c0b6808712b615dc0b040098012001c10240098006071400480070006007a004c0090016001c0068a2d23c23a3c6b182b3002613c4297810d19a6128c74c401380263a52006c00b1ac60024003800305663a4c0068e950992006c009c0131d22111401040139d2a004c747849f1d31004e22991aa801b002c004801300060f3c159800d1d2227fc296811316420434359865b1d060b8c7468cd305d6017c42e8e8f046e3a62006c00b1ac600240098003079e0acc0068049004314ec747400d8a5a49542f584151d1a52540068cd2803705b45f2400d8d661b247418e9905d6127455a40098016001c00182b3040a071400f8daf1ac601140048e91001a3a4c2728451003615547bc80211d2a00b41ba402181e6132404480a28037001c4c4400d8006001c00f8205038a002c0048e911ac6003400d803527f2182474780af1d29006e00180070026003429e912925da039c072867c801b071410289ed0a7a34e48fd9063213e015c04080508013001c102801300060acc2a385450a7e00249568fd51afe170429e8567025212da004cdf11d2e071c6d781191ac6023474984e7001227fc0758113164204347418e8d19620bac40440099d2637c474b81c71b5e04640348d63008a002474a80f31796132417280a30ece41f48f48153001a1dcc69d400d87d60f845dd40099abe36bc74a8e971ac639140048e928017001c130801300060f3c005812d00b204bc3dc855d1642003429d801f085a3dcc0b683c100460b247f7400d80060712005c003038a001c009800304c20814005801f001a48cc0b6826c801b10b41bb810713fd002e1028261012a4fe48fd847b00ba118c44b803901a22c8422b845302b632c4a48854f1c4e1854064899b018e03c442d400780060f3c003800d0a7a06c40058701003642f462e8553161e114c019401b8006006c1458007079e00340d681fd00161c040d8853d0026000c01993f9022228c40ad8553218e09fa00dc007079e00340d880a9035a476421c8fc905960f12005c007079e00340d880a9035a006c00591d908723f241658d5a8017006c001828b001a001c1e781b1006628c400d800b063a14f4036801304b614b450681f88037002c006853d000e1e6400180148017001c1e7800d063a14f47f1801b161e4fe4005401b801a0f3c00386571e7206b4001843308722c2c0068007079e06c40d68f390872195c29e831d0316000c164864f0516225a005c57d0036002a006c14102720f3c003831d0006003457c825b0b9e002c01085c7018e0aac6708e8b08b20f148ea92228043001c1e7831d0272050429d800d04b62be42e7800b004204b40098003003200a40d780a9002a392c7158036805304b400c83cf15f2173c0058021226e44fc01b926a801b04e41e78007063a004c00686571e7205d406382ab1be61cf404d8d5b01620fea006c139079e001c18e800d1266002a006c029067614b429d83cf000e0c740108141027204b40098003006e00ec35387cd1f52003432e837a807700c43808965091a0d5a01bc63b006e07144338022806f02c40398354805314b40a0800700060064058807300520d549b4852d0052001c01b940b07be00ea01bc0070006006405880730a5a00a41aa8031006e054438688710fae04b41e7831d06961b9c374836b097e08b431f848d04ea4a82014c53b02720f3c003831d0006131c014403b8076004c001853b0062090c00c80b9262900ee001800702a214b429d8139079e0c7490b857b0ace00a434a8003003202e429d83cf000e0c7401090d70572000c1e78007063a008429d80190172) (q (ReplayFast.packedGroup 6 0x1663ec887303520d9a00fc01f0295015e00f93a480a7007c8ff4051803e3c62025c01f212d012600f8776808b2fa45ec4043a5c22dfa020cb2d158e256c631403f803e1bcc18c8f2b12aa42bc3a692150e122054759822f05f20f8c096887110f6138c3e287f919e2078407e877721fe0a8c3d7809d032a52bc5304037863200dc40a403982de00de2858222806b005c0658b14805331542ba8c20804f30ac62f4023a00e0d0c9fb83b709f5008652482cc803f007c010887102920084438801f1f6e00fc01a89091a6a231448380270052008c0f98892806b005c46f8027004221c401f801f2586188c85186cb12b6243c34c88c4804f009c486802110e200fc00f803507be152c812890e806b009c010890700521fcc80f8892804f00844388fb7003d008600b8021007e043c01f8035045a0084013801f0052105c04084ed00721c2a01ac03f00421f5c01a803711be010c02040378fae00d400f92d302da00dc01040398042007c379800700ad00d601080270fae00fc00f8327027605cc7d988f88043005c01c8021004e1f1401f801f006a011446d88d70c464b0c38486cb0de6170499388c4808b00a404680910f5e23dc119897a806b1f1401a40398f8a007c095822d002e00d602480270fae007c46192d306ce06a44624021806a009c00b801f0072002c022812b045a1f5c3e291bd00421b2c37892d302e60182010c017006a46f400f8039001601149ba802120dd01164b08577118100d60228027007e007c02583d1200e00d2025c01f25860eb43654045807e007c06f81550255010600f800900a100e64698577114d009e00b8027237900de01f8029082e13b447440278fae00dc013822d00ca0db2013c03700a6007c3e2808d012204ac04080390096479401388ca80730f4401f808b0a7a05fc4b5813f027241547538038806f014c00f87c5011a0244010812b00824794022402188c20d8c3eb87c5007e022c116821f00c60db41b392d3025a0d2c02f80590caa11cc030802100b60f443cd938b04520ef40f64021803e021c239803f0126023401b8d9f1b12226477c8021072a11fa030c0491189017e00f87d706ce1b7c96987c5107e023404891e50bae021c46240598092235a02bc9050ae622a2029c03f0fae00a400f8043079e195c4378fb9082e022c02984ed0e2a0204116930b06ce1b7c1a586db19c21dc40c183df045640643908661160628dc0438fc512f9014e014887b0ff21f5c01f8053045a119c1a586e906d205f40324053807e1f5c02192d30096014c498856f126d014e00f8929010e15c44824043895a08b41b3834b00ea163201fc585003e054401f927310a100fe00f8029082e006401f86cb0e06024c04886390b5617a201fc093012216d431c4035a04a25f2014c035003e1c2c00f80350292007c3798029120a15c44804029803e014c0218029121a1bcc01a870a8053007c01a8057003e00a402980b9006a022c380803f00f204ac2dc824f1d0222fc13c8059120215e40db88a880b3007c049808d0de61c240a8896b097202d46c2403f807e007a02bd2850d95014e00f80350291010e0148693006a00a400f80b9194e00fe7db8908806f024c04680911b3e39cc6bd4035805221c44278035007e010c00b9429006e0f2ca04893b0af208544604037909e1f1400f808d012202e437c803723ca01c2028c90925a623ca027c6930171012e4ab85711275010e00f897b017e2c9201fc01710e2213c3eb803f194e007c47b804b121900fe059869311ee261401f822d0126024494e8366806b00a401a801f0172010c020404b8d0e4b4a021c01f0d2a010a024c08d01220b0a021c043008b232c2ba88d2808721c43e28091011a0b0c116801f017204ac020c93b0aea258201fc12b003d00d600f8871109e00a404380350df200fc4ad801700e100fe0148871107e00d442786f9006e00fc00f8087016620d40e08928807f007c0438351062608b46d685d50d9616ac7024037803e02fc46c403590e200d401b80b312da02cc2ac403b8492040a01bc84f003e024429b833f10b21b2a01ac84f016625e401b833f27c625f2014c029007e00d4463801f010e0234048895b1232010443887c5008900d601a803a806f007c0498091248a04ea01ac03f006e247c00f809301220104438886f109e3ee402189210c6e246c19e83df09ae496c01a4043808221c442783dd007e00dc48f801f06b20c9c48d869b0df21b2c9ab8918807f00a447d801f011a024402188c7007e246407c87c7008b1a1c1614043803e00640b6891109da15c44894037803e0114021868b1232002400588c7006e22b404582688087246c0258871109e1be40214045803e011448d81510092010e02189188097007c0a8870c80933f046b386f8808b245c01b88ad003e010c48c80090016231c1ac85a909da1dc4490891307be15fc3214043806e28244564041803e3edc386808711f500fe04680910f9100ee45680378af2244201ac19b0d9500ce0bf896b07a20c740bc8e36804702340488022805b33841558361078a103c0854029802e2382008c0a9015613b40bb817b05561d5403f801102ea1022013c57111a1008e3d793af19e10086365808d012200840118d6b1ade40d42f88d7480431b2c010808d012235ec81a811a804702342f985f51b32) (ReplayFast.packedGroup 6 0xa4935806f00420064008806900a22b02014d26b001200860088035004218bc018835924d605244378fb910e2213c03483dd0042375c423802924d600441d680688043008401ac03524d6002c03840358e2e01a400880df168100860168021002e00440318068805b1a5493540218a223092008c069000e01ac9358017007200446318b2d00422b1c020808700850086008895d00d20e04935801100720024631401180de49ac02c8065004200b401a895b006e2a8c01f8011090249fc330940f1781004603789150e2e49ac1ef8010807f01a4037926b0042019401a895b006e2a8c48a8380806f49ac0108065006a256c01690db10de3ee443b874f10f6017401b8a97119e0054561814f1f7e0694659927707ce0fa407f84e10b42015a01bc05900d20f7432b86ab07020194935802d00d20f7402c86570d561bbc38b806f0eaa0a6c008403580ca49ac01690db10de3ee4010801700de2bf401a803715da30d49128661008d00de032802d006a005c475838100d100d6037801715fa49ac86d887b0ff221dc3a78a8d0632079c4598b2915da17041ac8e04805b00d4935802100ca256c0348027005a01c2010c065007200840138017164e01bc5df862f24d601a40168ac1007e01245bd402180722564032926b00d2436c437887b1f7200dc1c08020806f49ac86d887b0ff221dc3a7806f177e2b0418c803703ce22cc3308c610e3e2dea032c06524d50166935805900cb18a40224059845a49ac01c806f018601644948bbe80b349ac01c8069215e24a44ac8b7b0292016443887c70fea1f5c1b3834b07a20e0456082bd1ba64d1201cc01700de49ac01c8bc315fa01e41168a41169e01948574039a4d604ac935807500722dfc0a488710fae01a434a8017165a51e4116836d025a01ce1e8931d0a7a113c544403980ea49ac2dd869500ee01e4116807300ca00e454b81490dfe21c45de86ea807349ac18c803880e701e4116926b00ea009c377807d00e605ba03ed26b0b761a549938a9680f304ac93540778d2a005c5768a8d0292021c43888770f8a1d3c343816280eb49ac34a80170de60114095822d00ea18a40b790af151901d693586751659011ea078b28804301a41ee8b7b00de2efc9358021004e006c9128047164d01c69d18abe80df01c4037800700d101be037926b00d20f5c03580bf18c201d430e940918c501d6037926b00d602fc630801d004e436c43b874f18aa01d4631925d0b420c5a03ac06b282201a2038d26b0dc602e45a0806f818601c4935806f016601cc34e813680e701949354071a4d601a434a80cf00de02cc5bf807120960f4a038d26b00d21a54067806f01661a745bf406fa4d601a4036c695042901ae10a806880a316ec0284049808a052443d87f910ee1d3c043837f1f624e1c6789345269a138c29082f903760fd44a8804880d3353c13240658c520092030c37f02d9016e1f28b4b0ea64342008c0190556195c1e783c508da00440404025804a28b401ec00704290096876805b063e435c0128117002e021c00590e3125208b401e873d0102072c3c3403d817e435a012c05b21da00f402d90ed00c200948768087002e435c50b8929045a271c33b4025a1da016c03090d7063e02fc3c3802504d1018e1ee85cf04d1018600590d680b7290402d405da44a011a02dd0ed002e2d5c02d88710fae04ac11692d321c5016e8768fb716ad00f600490d6805f0d7c7534021804200b615583d10cae00f417083c9066e091c0178633013600b2017c2ab07a2195c01e82e1048e0f2419b8097005d00f61e88095015202ac016802f82f605dc08540218032007600e8695003a008439c83fd22b23654397802f042a10342ab81ff021100be00e80210e720ff43978d95079619442ff856d14c5008600e859b02a200743288017004204ac096822d0105008637d801d0ca21ce4037853d0bc63f1c4c4401d803a02e43288b40803b052443b874f2372198400e8401010e0f5c32887390cd60ec422092e3087e016c18786bf0ade257200ec65100c6194402e84011f460074017803d0042512a01eca4700c20c7c00b8087010200f40b483b109222e4a017d1b9148e018418f80170f66020401e8169050a1244333401d802e00bc00e82590101018e335805c80c3194402e8fa308021ffc2a681d080bb02e4496405381724862028c6d9046900c6028813527220f3c0b880530062197496f80791a4e09f419c8249054a0b8c03082ef00b9018627a818908f501761e783da80a31ba4a3540318132007401880d919be0142029c0530cba0d6465490ad0b7216f41e78d2706720924171805d06464634934405382e24e4409a865d00f2349c19c946b04921b942de83cf05b60b8c8c682a500ba154c4488ba480a30b7437486e72112299c06b8414808f4a3c91d84ef07ca0d343fc87dd0ea6106c20e92d3202203ec0de8052804749740e4811d062e0bac18d84e100920fba00ac6690c2e16b41bf8149008e497408e90cd09ae21dc30688490e9e42e4914831709be03fc02840059266329c00a907f000a1cdc32c838b27a6008c1a286d7021a07144ca402396a21cdc289843101d2076444e872c802b008c65380610dfe0052030c6e50cb24f4c2f385e500463de43528a8880bf1bbc18c816f196a20d2024c7ed0091016e46a800b12c5))) (q (ReplayFast.packedGroup 5 0x52443b874f0032005400786bd0dc61eb200ac009003a002c05c814910e220fc04384170b9a17bc6d680150021003e00580090172003c3718acc801f005c00480b9010e1464371800e803302fc004400b801202e40a48871010e00743a2800b0032005c05988350cca198c3718b468033002405c8087029221c43a281d28017002405c8087029221c43a281d30012005c05c814910ee1d3c93b81a501fe021c4388745109e20fc20b80b3106a512405240098012002c00c801b057e002400580190d3e00361ac800c80370d642ba856f0aee0014505800d801a04e409f87050455006610a8009029221c441f808701023fe496c4015829221dc3a785371d6e3bbc10880ff1bfd004656d8ae115ae00545714001802200041168017144d000600080190caa004400b801b00424ca4a3c801e804300045bc8018803f41e409c807280371a54000401980da0002008c12b00030024000400f956e256c58d40018002005c0078b5316020184379834d178a006c818400f947a0064030800f000e2b2c99c801080330004030801700322fc44f291e7003704b429e81bf00210066379870b00c2003c0128d5d10ee1d3c00c8c2d18e2145c9be401990f61fe42ba93711879003e000801f001e25fc0308019003631d2007c01f0002005c1f28027069a008475791e71efa21bc43d815d0fbe003a013c07b08ca3aba00fc00100322e0c5148b831216006e0198010801f479c1a686f307121fe4757900907ca220c7bd88b309de0bb40de80fb0e36012a000c0b91682000400791e7017228f2007c00f003604b429e801f07ae2a4a010d0251d3d007e040816902d5006e029801d01724c5412d80250172006c3148066803702e40338025017209c402a801b185a30ec9a186610cd2503c61c401b80aa436c43b874f069222e4330857518de503c63640018172003c0008b3f107a049a000c00f017250a4000801b0aee085450f401ba822257a008c56f000b004400d8027000a2d04022926b003e188437880170e1221c441f8dc9162a007c00d804524d61bc4310870910e220fc6e480690022009c5f6895b1561007e03480110036009c9358bed002e011400f8627075a2b0c4ad8b28803f007c008801b004e00145bd8c6108161f8a00fc0690036009c008926b00de0dfc00c83d1200d006e034801124d601bc010801900360acc028802918aa01a4008926b00de008400c801b056601440148bbf26322dea00dc02924d601bc010801900221acc018801b00562efc4aa8b7b07ca016c06e8c6104ba007c441402b805a00c200dc031005249ac037802100321c5c034802b00d20f7400d8b268063) (q (ReplayFast.packedGroup 4 0x16005856b0009002e25c8004801305fc00240018aaa0004935400394b6000600680810012004c001800b000201348ef40018002052443887d7045a178400c8367069642b2005c001029221c43eb822d001a005c0968598800700540008359001a020412780032606102c37f86eb0b76259c08f804c8007003452c801500020d64001814900364d5c007800d10ee1d3c043801100162a045418f1b1475004600e8014801f003c000814900360034040822d10e21f5c2bc836d10f61fe400185771766293c619400f801a020411680150002021c00785790021006e00a801b003b2904000401b802a003c0008087001a005c040822d047e20e47bc8019024a1a9483c4019801a1b4a00ac0090027003490c400f801e003601e800d0002002499385bb16810036000800300190046001801714462bec545805f1645000e0018001076200ec0d340038022001c0b680030023002490c82770001002e0088a351156002a008c15121b621dc3a781e7063206d453d400b829221dc3a7837f004649fa004c0090016003e001816c8017001c004c00b009e0022005c00901721b8c007800901720524438801100160074573884f0e96004a008c00b0012003c05c80b315c1003e0058009017200742e68019001e1b8c008400f8012007400580b9010e) (ReplayFast.packedGroup 0 0x3000e0854000893307a2002418e83d10012001401788fd2369)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40403 : (runProg 6 (evenMask 217) (s40403,get4 s40403 0) p40403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h84 h93 h102 h106 h107 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u100 := (R u108 (R u107 (R u106 Z2270 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2272 106) 107) 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z805 u76 76),(R (R Z4899 u76 76) u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1586,(R Z5693 u100 100),Z1586,Z1586⟩,⟨Z2655,Z7216,Z2655,Z2655⟩⟩,⟨⟨(R Z164 u20 20),Z3875,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),Z5050,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1777,(R Z5849 u112 112),Z1777,Z1777⟩,⟨Z2849,Z7428,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z361 71),(R Z4327 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5346,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R Z6839 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7625 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4698,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1353,Z5487,Z1353,Z1353⟩,⟨Z2409,(R Z6992 u28 28),Z2409,Z2409⟩,⟨Z3417,(R Z7796 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4947,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1633,(R Z5726 u102 102),Z1633,Z1633⟩,⟨Z2674,(R Z7256 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z269,(R Z4026 u76 76),Z269,Z269⟩,⟨(R Z1048 u29 29),(R Z5236 u102 102),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨Z1831,(R Z5872 u124 124),Z1831,Z1831⟩,⟨Z2866,Z7461,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z418 65),Z4467,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),(R (R Z5371 u102 102) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2049,Z6863,Z2049,Z2049⟩,⟨Z3242,(R Z7691 u28 28),Z3242,Z3242⟩⟩,⟨⟨Z683,(R (R Z4777 u76 76) u112 112),Z683,Z683⟩,⟨Z1388,(R Z5590 u100 100),Z1388,Z1388⟩,⟨(R u46 Z2456 46),(R Z7029 u116 116),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3470,Z7836,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,(R (R Z4995 u100 100) u112 112),Z897,Z897⟩,⟨Z1655,(R Z5742 u102 102),Z1655,Z1655⟩,⟨Z2757,Z7293,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z309 7),Z4099,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5286,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1922 u102 102),Z6756,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7516,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4537 u102 102),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u84 Z1225 84),Z5407,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6890,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3319,(R Z7734 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4841 u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5627,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u121 Z2544 121),Z7112,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z5030,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1712,Z5823,Z1712,Z1712⟩,⟨Z2825,(R Z7355 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),Z4263,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,Z5307,Z1127,Z1127⟩,⟨(R u7 Z1986 7),Z6800,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z7590 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z551,(R Z4651 u112 112),Z551,Z551⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5450 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2321 u61 61),Z6926,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3359,(R (R Z7757 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z758,(R Z4879 u76 76),Z758,Z758⟩,⟨Z1558,(R (R Z5659 u100 100) u102 102),Z1558,Z1558⟩,⟨Z2596,(R Z7161 u116 116),Z2596,Z2596⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z809 u76 76) u112 112),(R Z4925 u100 100),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u93 Z1591 93),(R Z5697 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2659,Z7227,Z2659,Z2659⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3883,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1013 84),(R Z5196 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1791 u43 43),Z5854,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2853,(R Z7442 u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z365 71),Z4347,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5357 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2031,(R Z6843 u28 28),Z2031,Z2031⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7646 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z653,(R Z4735 u76 76),Z653,Z653⟩,⟨(R Z1365 u28 28),(R Z5491 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2423 u43 43),(R (R Z6999 u28 28) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3427,(R Z7810 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4960,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1639,(R (R Z5730 u102 102) u124 124),Z1639,Z1639⟩,⟨Z2683,Z7266,Z2683,Z2683⟩⟩,⟨⟨Z287,Z4063,Z287,Z287⟩,⟨Z1056,(R (R Z5251 u100 100) u112 112),Z1056,Z1056⟩,⟨(R Z1844 u44 44),Z6720,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2873,Z7469,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4486 u100 100) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),Z5392,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2054,Z6871,Z2054,Z2054⟩,⟨Z3255,Z7705,Z3255,Z3255⟩⟩,⟨⟨Z695,(R (R Z4792 u76 76) u112 112),Z695,Z695⟩,⟨Z1392,(R Z5594 u100 100),Z1392,Z1392⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7051 u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3489,(R Z7848 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),(R Z4999 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1659,(R Z5746 u102 102),Z1659,Z1659⟩,⟨(R Z2766 u125 125),Z7306,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4210 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R Z5290 u124 124),Z1108,Z1108⟩,⟨Z1928,(R Z6762 u116 116),Z1928,Z1928⟩,⟨Z2920,Z7540,Z2920,Z2920⟩⟩,⟨⟨Z496,(R Z4544 u102 102),Z496,Z496⟩,⟨Z1232,Z5416,Z1232,Z1232⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6894,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3326,(R Z7740 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4846 u76 76) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5636 u112 112) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2551 121),(R Z7128 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z944 84),(R Z5037 u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1724,Z5829,Z1724,Z1724⟩,⟨Z2830,Z7377,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z333 71),Z4283,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R Z5315 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z6812,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4657 u112 112),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5456 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6958,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3376,(R (R Z7768 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z772,(R (R Z4885 u76 76) u112 112),Z772,Z772⟩,⟨Z1563,(R (R Z5680 u100 100) u112 112),Z1563,Z1563⟩,⟨(R (R Z2610 u116 116) u122 122),Z7181,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3656,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z4931,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1597,(R Z5701 u100 100),Z1597,Z1597⟩,⟨(R Z2663 u116 116),Z7241,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3974 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5209,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1814 u100 100),(R Z5860 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2857,(R Z7446 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z369 71),(R Z4427 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1184,(R (R Z5361 u100 100) u124 124),Z1184,Z1184⟩,⟨Z2036,Z6849,Z2036,Z2036⟩,⟨(R u126 Z3203 126),Z7667,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4745 u76 76),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1373,Z5498,Z1373,Z1373⟩,⟨(R u107 Z2438 107),(R Z7014 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3441,Z7820,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3753,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,(R Z4984 u112 112),Z873,Z873⟩,⟨Z1644,(R (R Z5734 u102 102) u112 112),Z1644,Z1644⟩,⟨Z2735,Z7273,Z2735,Z2735⟩⟩,⟨⟨(R Z296 u102 102),(R Z4077 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1072,(R Z5260 u102 102),Z1072,Z1072⟩,⟨Z1894,(R Z6738 u28 28),Z1894,Z1894⟩,⟨Z2877,(R Z7477 u116 116),Z2877,Z2877⟩⟩,⟨⟨Z452,(R Z4523 u102 102),Z452,Z452⟩,⟨(R u84 Z1215 84),(R Z5397 u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6881 u116 116),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z3260 u125 125),Z7712,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4806 u76 76) u112 112),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 Z1425 84),(R Z5600 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2515 57),Z7076,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,(R (R Z5005 u102 102) u112 112),Z907,Z907⟩,⟨(R u1 Z1672 1),(R (R Z5750 u102 102) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2771 u125 125),Z7326,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4223,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1116,(R Z5295 u112 112),Z1116,Z1116⟩,⟨(R u46 Z1935 46),Z6773,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2927 u116 116),(R Z7559 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4621 u112 112),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1265 121),(R Z5436 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2235 107),(R Z6899 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3337,(R (R Z7746 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4852 u76 76) u102 102) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5643,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2576,(R (R Z7135 u28 28) u116 116),Z2576,Z2576⟩,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),(R Z5041 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1738 u42 42),(R Z5840 u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2834,(R Z7386 u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z337 7),(R Z4288 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5321,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z6822,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z7606,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z621,(R (R Z4666 u112 112) u124 124),Z621,Z621⟩,⟨Z1322,(R Z5460 u102 102),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6965,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3384,(R Z7774 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z776,(R Z4889 u76 76),Z776,Z776⟩,⟨(R Z1577 u29 29),(R Z5684 u100 100),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2619,(R Z7192 u28 28),Z2619,Z2619⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z4941 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,(R (R Z5705 u100 100) u124 124),Z1614,Z1614⟩,⟨Z2668,(R Z7250 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4021 u76 76) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1030,(R Z5215 u112 112),Z1030,Z1030⟩,⟨Z1824,(R Z5866 u124 124),Z1824,Z1824⟩,⟨Z2862,(R (R Z7451 u28 28) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z389 1),Z4447,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,(R Z5367 u102 102),Z1197,Z1197⟩,⟨Z2044,Z6856,Z2044,Z2044⟩,⟨Z3231,Z7675,Z3231,Z3231⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4749 u76 76) u124 124),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1379,Z5505,Z1379,Z1379⟩,⟨Z2443,Z7021,Z2443,Z2443⟩,⟨Z3447,(R Z7830 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R Z4989 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1651,(R Z5738 u102 102),Z1651,Z1651⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7281 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z303 7),Z4092,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1082,(R Z5265 u102 102),Z1082,Z1082⟩,⟨Z1914,(R Z6746 u116 116),Z1914,Z1914⟩,⟨Z2888,(R Z7488 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4528 u102 102) u112 112),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1221 84),(R (R Z5401 u112 112) u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2105 u42 42) u43 43),Z6886,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨(R u126 Z3294 126),Z7720,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4834 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1484 93),(R (R Z5606 u102 102) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2535 121),Z7089,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,(R Z5009 u102 102),Z915,Z915⟩,⟨(R u65 Z1698 65),(R Z5819 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2809 126),Z7346,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4239,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1123,Z5302,Z1123,Z1123⟩,⟨(R Z1947 u54 54),Z6788,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z2939 57),(R Z7578 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4628,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5446 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u46 Z2297 46),Z6906,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3352,(R (R Z7752 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4856 u76 76) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1544 126),(R (R Z5655 u100 100) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7153,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3566⟩⟩,⟨⟨⟨Z152,Z3863,Z152,Z152⟩,⟨(R u84 Z998 84),Z5046,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1765,(R (R Z5845 u112 112) u124 124),Z1765,Z1765⟩,⟨Z2842,(R Z7413 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z341 7),Z4311,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z5340 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z6832,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),Z7618,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z629,Z4679,Z629,Z629⟩,⟨(R Z1338 u122 122),(R Z5481 u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6976,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3390,Z7782,Z3390,Z3390⟩⟩,⟨⟨Z782,(R Z4894 u76 76),Z782,Z782⟩,⟨(R u93 Z1581 93),(R (R Z5689 u100 100) u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2634,Z7201,Z2634,Z2634⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R Z4901 u76 76) u124 124),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1588,(R Z5694 u100 100),Z1588,Z1588⟩,⟨Z2656,(R Z7217 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R Z165 u20 20),Z3880,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1007 84),Z5053,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1787 u43 43),(R (R Z5850 u112 112) u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2850,(R Z7434 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z362 71),Z4338,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5352 u100 100) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R Z6840 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R Z7632 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4702 u124 124),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1358,(R Z5488 u112 112),Z1358,Z1358⟩,⟨Z2411,(R Z6993 u28 28),Z2411,Z2411⟩,⟨Z3422,Z7798,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z4954 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1634,(R Z5727 u102 102),Z1634,Z1634⟩,⟨Z2677,Z7259,Z2677,Z2677⟩⟩,⟨⟨Z270,(R Z4030 u76 76),Z270,Z270⟩,⟨(R Z1049 u29 29),Z5239,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1834,Z6713,Z1834,Z1834⟩,⟨Z2868,Z7462,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4470 u100 100) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1206,(R Z5372 u102 102),Z1206,Z1206⟩,⟨Z2050,Z6864,Z2050,Z2050⟩,⟨Z3246,(R (R Z7695 u28 28) u116 116),Z3246,Z3246⟩⟩,⟨⟨Z689,(R Z4778 u76 76),Z689,Z689⟩,⟨Z1389,(R (R Z5591 u100 100) u112 112),Z1389,Z1389⟩,⟨(R u46 Z2458 46),(R Z7036 u116 116),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3471,Z7841,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,(R Z4996 u100 100),Z899,Z899⟩,⟨Z1656,(R Z5743 u102 102),Z1656,Z1656⟩,⟨Z2758,Z7294,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z310 7),Z4191,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5287,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1923,Z6757,Z1923,Z1923⟩,⟨Z2912,(R Z7525 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z486 106),(R Z4539 u102 102),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1226 84),Z5409,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6891 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3321,(R Z7735 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5629,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u121 Z2547 121),(R Z7116 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z941 u20 20),Z5031,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1713,Z5825,Z1713,Z1713⟩,⟨Z2826,(R Z7356 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z330 71),(R Z4269 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,Z5309,Z1128,Z1128⟩,⟨(R u7 Z1987 7),(R Z6804 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7591 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z557,(R Z4652 u112 112),Z557,Z557⟩,⟨Z1288,(R Z5451 u100 100),Z1288,Z1288⟩,⟨Z2336,(R Z6936 u28 28),Z2336,Z2336⟩,⟨Z3372,(R (R Z7761 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z769,(R (R Z4881 u76 76) u124 124),Z769,Z769⟩,⟨Z1559,(R (R Z5660 u100 100) u102 102),Z1559,Z1559⟩,⟨Z2605,Z7162,Z2605,Z2605⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3647,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4926 u102 102),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u93 Z1592 93),(R Z5698 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2660 u116 116),Z7232,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨(R u84 Z1017 84),(R Z5197 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1802 107),(R Z5855 u124 124),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2854,Z7443,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z366 71),Z4348,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5358 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2032,(R (R Z6846 u28 28) u116 116),Z2032,Z2032⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7654,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z654,(R Z4736 u76 76),Z654,Z654⟩,⟨Z1369,(R (R Z5492 u112 112) u124 124),Z1369,Z1369⟩,⟨Z2425,Z7003,Z2425,Z2425⟩,⟨Z3428,(R Z7815 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3703,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R Z4964 u124 124),Z859,Z859⟩,⟨Z1640,(R Z5731 u102 102),Z1640,Z1640⟩,⟨(R Z2689 u20 20),Z7267,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z290,Z4069,Z290,Z290⟩,⟨(R u93 Z1058 93),(R Z5252 u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1871,Z6724,Z1871,Z1871⟩,⟨Z2874,(R Z7472 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R Z436 u105 105),(R (R Z4487 u100 100) u112 112),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1210,Z5393,Z1210,Z1210⟩,⟨Z2055,(R Z6872 u116 116),Z2055,Z2055⟩,⟨Z3257,Z7706,Z3257,Z3257⟩⟩,⟨⟨(R Z700 u110 110),(R Z4793 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1393,(R Z5595 u100 100),Z1393,Z1393⟩,⟨Z2507,(R Z7058 u28 28),Z2507,Z2507⟩,⟨Z3491,(R Z7852 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),(R (R Z5000 u100 100) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1663 1),(R Z5747 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2767 u125 125),Z7314,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4211 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1112,(R Z5292 u112 112),Z1112,Z1112⟩,⟨(R u46 Z1929 46),Z6764,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2924,Z7547,Z2924,Z2924⟩⟩,⟨⟨Z499,(R (R Z4547 u102 102) u124 124),Z499,Z499⟩,⟨Z1235,(R Z5417 u124 124),Z1235,Z1235⟩,⟨(R u107 Z2232 107),Z6895,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3328,(R Z7741 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5637 u112 112),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2556,(R Z7130 u28 28),Z2556,Z2556⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),(R Z5038 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1734 u42 42),Z5834,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2831,Z7378,Z2831,Z2831⟩⟩,⟨⟨Z334,Z4284,Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5316 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z6813,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7596 u28 28),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4658 u112 112),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5457 u102 102) u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z6959,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3378,Z7769,Z3378,Z3378⟩⟩,⟨⟨Z773,(R (R Z4886 u76 76) u112 112),Z773,Z773⟩,⟨Z1571,(R Z5681 u100 100),Z1571,Z1571⟩,⟨(R Z2611 u122 122),Z7182,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4932,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1598,(R Z5702 u100 100),Z1598,Z1598⟩,⟨(R Z2664 u116 116),Z7242,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3991 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5210 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1819,Z5861,Z1819,Z1819⟩,⟨Z2858,(R Z7447 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z370 71),Z4439,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1186,(R Z5362 u100 100),Z1186,Z1186⟩,⟨Z2038,Z6850,Z2038,Z2038⟩,⟨(R u126 Z3208 126),Z7668,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4746 u76 76),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1375,Z5500,Z1375,Z1375⟩,⟨(R u107 Z2439 107),Z7016,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3443,(R Z7821 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z4985,Z882,Z882⟩,⟨Z1646,(R (R Z5735 u102 102) u112 112),Z1646,Z1646⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7276 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4078 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1076,(R (R Z5261 u102 102) u112 112),Z1076,Z1076⟩,⟨Z1897,Z6741,Z1897,Z1897⟩,⟨Z2878,Z7478,Z2878,Z2878⟩⟩,⟨⟨Z461,(R Z4524 u102 102),Z461,Z461⟩,⟨Z1217,(R Z5398 u112 112),Z1217,Z1217⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6883 u116 116),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z3261 u125 125),Z7713,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4811 u76 76) u124 124),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u84 Z1431 84),(R (R Z5601 u102 102) u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2516 57),(R Z7080 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R Z5006 u102 102),Z908,Z908⟩,⟨(R u65 Z1689 65),(R (R Z5752 u102 102) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2800 126),Z7331,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4227 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,(R (R Z5296 u112 112) u124 124),Z1118,Z1118⟩,⟨Z1937,(R Z6783 u28 28),Z1937,Z1937⟩,⟨Z2928,(R Z7566 u116 116),Z2928,Z2928⟩⟩,⟨⟨(R Z519 u43 43),(R Z4624 u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5437,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6900,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3339,(R Z7747 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4853 u76 76) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1539 126),(R Z5645 u124 124),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7139,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),Z5042,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z1746 106),(R (R Z5841 u112 112) u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2836,Z7387,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z338 7),Z4291,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z5322,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),Z6823,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),Z7612,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z4667 u112 112) u124 124),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1328,(R Z5461 u102 102),Z1328,Z1328⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6969 u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3385,Z7776,Z3385,Z3385⟩⟩,⟨⟨Z777,(R Z4891 u76 76),Z777,Z777⟩,⟨Z1578,(R (R Z5685 u100 100) u124 124),Z1578,Z1578⟩,⟨Z2620,Z7195,Z2620,Z2620⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4944,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5706 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2669,(R Z7251 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4022 u76 76) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5220 u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1825,(R Z5868 u124 124),Z1825,Z1825⟩,⟨Z2863,(R Z7452 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),Z4455,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,(R Z5368 u102 102),Z1198,Z1198⟩,⟨Z2046,Z6857,Z2046,Z2046⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7676 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4750 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1384,(R Z5506 u124 124),Z1384,Z1384⟩,⟨(R u107 Z2444 107),Z7022,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3449,(R Z7832 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u84 Z891 84),Z4990,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1652,(R Z5739 u102 102),Z1652,Z1652⟩,⟨Z2746,Z7282,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z304 7),(R Z4093 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R (R Z5266 u102 102) u124 124),Z1088,Z1088⟩,⟨(R Z1919 u102 102),Z6748,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2897,(R Z7491 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u106 Z476 106),(R Z4531 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1222,(R Z5402 u112 112),Z1222,Z1222⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6887,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u126 Z3305 126),(R Z7721 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4836 u76 76) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1485 93),(R Z5607 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2538 121),(R Z7097 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R (R Z5010 u102 102) u124 124),Z917,Z917⟩,⟨(R u65 Z1701 65),(R Z5820 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2813 126),Z7347,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4243,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1124,Z5303,Z1124,Z1124⟩,⟨Z1977,(R Z6791 u116 116),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z7582,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4634,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1276 121),(R (R Z5447 u100 100) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2299 46),Z6911,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3353,(R Z7753 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4857 u76 76) u102 102) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1545 126),(R (R (R Z5656 u100 100) u102 102) u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7156 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3568⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,⟨(R u84 Z999 84),Z5047,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1766,(R Z5846 u112 112),Z1766,Z1766⟩,⟨Z2843,Z7417,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z342 7),Z4319,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5341 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z6833,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3055 121),Z7620,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4683,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1339 u122 122),Z5482,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2401,(R Z6980 u116 116),Z2401,Z2401⟩,⟨Z3412,Z7784,Z3412,Z3412⟩⟩,⟨⟨Z783,(R (R Z4896 u76 76) u124 124),Z783,Z783⟩,⟨(R u93 Z1582 93),(R (R Z5690 u100 100) u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2635,Z7203,Z2635,Z2635⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R (R Z4903 u76 76) u124 124),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1589,(R Z5695 u100 100),Z1589,Z1589⟩,⟨Z2657,Z7221,Z2657,Z2657⟩⟩,⟨⟨(R Z166 u20 20),Z3881,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1008 84),(R Z5054 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1788,(R Z5851 u112 112),Z1788,Z1788⟩,⟨Z2851,Z7438,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z363 71),Z4339,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5355 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2024,(R Z6841 u28 28),Z2024,Z2024⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7636,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z647,Z4711,Z647,Z647⟩,⟨(R Z1363 u28 28),(R Z5489 u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2415,(R Z6995 u28 28),Z2415,Z2415⟩,⟨Z3424,(R Z7801 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R Z4955 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1637,(R Z5728 u102 102),Z1637,Z1637⟩,⟨Z2678,(R Z7263 u116 116),Z2678,Z2678⟩⟩,⟨⟨Z271,(R (R Z4042 u76 76) u124 124),Z271,Z271⟩,⟨(R u93 Z1051 93),(R (R Z5247 u100 100) u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1837,Z6717,Z1837,Z1837⟩,⟨Z2869,(R Z7466 u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z424 65),(R Z4483 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R Z5390 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2052,(R Z6867 u116 116),Z2052,Z2052⟩,⟨Z3247,Z7698,Z3247,Z3247⟩⟩,⟨⟨Z690,(R (R Z4782 u76 76) u124 124),Z690,Z690⟩,⟨Z1390,(R Z5592 u100 100),Z1390,Z1390⟩,⟨Z2463,(R Z7043 u28 28),Z2463,Z2463⟩,⟨Z3472,(R Z7842 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),(R Z4997 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1657,(R Z5744 u102 102),Z1657,Z1657⟩,⟨Z2761,(R Z7297 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z314 7),Z4195,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,Z5288,Z1103,Z1103⟩,⟨Z1925,Z6758,Z1925,Z1925⟩,⟨Z2913,(R (R Z7529 u28 28) u116 116),Z2913,Z2913⟩⟩,⟨⟨(R Z487 u76 76),(R Z4540 u102 102),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1227 84),(R Z5410 u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6892,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3322,(R Z7736 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4843 u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5632 u112 112),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u121 Z2548 121),Z7122,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3528⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R Z942 u20 20),(R Z5034 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1715,(R Z5826 u124 124),Z1715,Z1715⟩,⟨Z2827,Z7364,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z331 71),(R Z4271 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R Z5310 u124 124),Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R Z6808 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z7592 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4654 u112 112),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1296,(R (R Z5452 u100 100) u124 124),Z1296,Z1296⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z6940,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3373,(R Z7762 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z770,(R (R Z4883 u76 76) u112 112),Z770,Z770⟩,⟨Z1560,(R (R (R Z5661 u100 100) u102 102) u124 124),Z1560,Z1560⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7165 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,Z4929,Z811,Z811⟩,⟨(R u93 Z1594 93),(R Z5699 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2661 u116 116),(R Z7238 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5200,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u107 Z1805 107),Z5856,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2855,(R Z7444 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z367 71),Z4359,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R Z5359 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2033,(R Z6847 u28 28),Z2033,Z2033⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7661,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4740 u76 76) u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1370,(R Z5493 u112 112),Z1370,Z1370⟩,⟨(R Z2426 u43 43),Z7010,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3430,(R Z7817 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z4979 u100 100),Z864,Z864⟩,⟨Z1641,(R (R Z5732 u102 102) u112 112),Z1641,Z1641⟩,⟨(R Z2691 u20 20),(R Z7270 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z294,Z4071,Z294,Z294⟩,⟨(R u93 Z1064 93),(R (R Z5256 u100 100) u124 124),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1879,Z6725,Z1879,Z1879⟩,⟨Z2875,Z7474,Z2875,Z2875⟩⟩,⟨⟨Z440,(R Z4501 u100 100),Z440,Z440⟩,⟨Z1212,Z5394,Z1212,Z1212⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6873,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R Z3258 u125 125),Z7707,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4797 u76 76) u124 124),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1421,(R (R Z5596 u100 100) u124 124),Z1421,Z1421⟩,⟨(R u57 Z2509 57),Z7062,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z905 84),(R Z5001 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1666 1),(R (R Z5748 u102 102) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2769 u125 125),Z7321,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4212 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,(R Z5293 u112 112),Z1114,Z1114⟩,⟨Z1931,(R Z6769 u28 28),Z1931,Z1931⟩,⟨(R Z2925 u116 116),Z7552,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z514,(R (R Z4548 u102 102) u124 124),Z514,Z514⟩,⟨(R u57 Z1239 57),(R Z5432 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2233 107),Z6896,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3333,(R Z7742 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4848 u76 76) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5638,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2560,(R Z7131 u28 28),Z2560,Z2560⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),(R Z5039 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1735,(R Z5838 u112 112),Z1735,Z1735⟩,⟨Z2832,Z7383,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z335 7),(R Z4285 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5319,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R Z6816 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z7599,Z3018,Z3018⟩⟩,⟨⟨Z599,(R Z4659 u112 112),Z599,Z599⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5458 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z6961 u28 28),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3380,Z7770,Z3380,Z3380⟩⟩,⟨⟨Z774,(R (R (R Z4887 u76 76) u112 112) u124 124),Z774,Z774⟩,⟨Z1572,(R Z5682 u100 100),Z1572,Z1572⟩,⟨(R (R Z2612 u116 116) u122 122),Z7187,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),Z4939,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1604,(R (R Z5703 u100 100) u124 124),Z1604,Z1604⟩,⟨Z2665,Z7247,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4006 u76 76) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5211 u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1821,Z5863,Z1821,Z1821⟩,⟨Z2859,(R Z7448 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z386,Z4440,Z386,Z386⟩,⟨Z1191,(R Z5365 u102 102),Z1191,Z1191⟩,⟨Z2041,Z6851,Z2041,Z2041⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7671 u116 116),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z663,(R Z4747 u76 76),Z663,Z663⟩,⟨Z1376,(R Z5501 u124 124),Z1376,Z1376⟩,⟨(R u107 Z2440 107),Z7017,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3445,Z7822,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z4986,Z884,Z884⟩,⟨Z1649,(R (R (R Z5736 u102 102) u112 112) u124 124),Z1649,Z1649⟩,⟨(R (R Z2741 u54 54) u61 61),Z7278,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4079 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1077,(R Z5262 u102 102),Z1077,Z1077⟩,⟨Z1908,Z6742,Z1908,Z1908⟩,⟨Z2884,(R Z7481 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4525 u102 102) u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1219 84),(R Z5399 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6884,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z3263 u125 125),(R Z7716 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z705,(R (R Z4831 u76 76) u112 112),Z705,Z705⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5602 u102 102),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u57 Z2518 57),Z7083,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R Z5007 u102 102),Z909,Z909⟩,⟨(R u65 Z1692 65),(R Z5817 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2803 126),Z7337,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4228 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,(R Z5297 u112 112),Z1119,Z1119⟩,⟨(R u46 Z1939 46),Z6786,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2929 u116 116),(R Z7568 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u107 Z532 107),Z4625,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u121 Z1270 121),(R Z5441 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,Z6903,Z2295,Z2295⟩,⟨Z3341,(R Z7748 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4854 u76 76) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1541 126),Z5646,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7143 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,Z5043,Z969,Z969⟩,⟨(R u106 Z1758 106),(R Z5842 u112 112),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2838,(R Z7397 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z339 7),Z4296,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5325 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z6827 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),Z7613,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4668 u112 112) u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1336 u122 122),(R (R Z5462 u102 102) u124 124),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6970,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3386,Z7777,Z3386,Z3386⟩⟩,⟨⟨Z779,(R (R Z4892 u76 76) u124 124),Z779,Z779⟩,⟨(R Z1579 u29 29),(R (R Z5687 u100 100) u112 112),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2623,Z7196,Z2623,Z2623⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z4945 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5707 u100 100) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2671,(R Z7252 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z247,(R (R Z4023 u76 76) u112 112),Z247,Z247⟩,⟨Z1046,Z5221,Z1046,Z1046⟩,⟨Z1828,(R Z5869 u124 124),Z1828,Z1828⟩,⟨Z2864,Z7455,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z398 1),Z4456,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,(R Z5369 u102 102),Z1202,Z1202⟩,⟨Z2047,Z6858,Z2047,Z2047⟩,⟨(R (R Z3233 u61 61) u64 64),Z7677,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z679,(R Z4771 u76 76),Z679,Z679⟩,⟨Z1386,Z5507,Z1386,Z1386⟩,⟨(R u107 Z2446 107),Z7024,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3452,Z7834,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),(R (R Z4991 u100 100) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1653,(R Z5740 u102 102),Z1653,Z1653⟩,⟨Z2748,(R Z7285 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z305 7),(R Z4095 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5267 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1920 u102 102),Z6749,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7495,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z483,(R Z4532 u102 102),Z483,Z483⟩,⟨Z1223,Z5403,Z1223,Z1223⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z6888,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,⟨(R (R Z3315 u112 112) u124 124),(R Z7725 u116 116),(R (R Z3315 u112 112) u124 124),(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4837 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1487 93),(R Z5625 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2541 121),Z7101,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,(R Z5011 u102 102),Z935,Z935⟩,⟨(R u65 Z1704 65),(R (R Z5821 u112 112) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),Z7352,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4254,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1125,Z5304,Z1125,Z1125⟩,⟨(R u7 Z1981 7),Z6794,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z7588 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z547,Z4640,Z547,Z547⟩,⟨(R u121 Z1277 121),(R Z5448 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2304 46),(R Z6915 u116 116),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3355,(R Z7754 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4876 u76 76) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1546 126),(R (R Z5657 u100 100) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2592,Z7158,Z2592,Z2592⟩,Z3570⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),Z5048,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1768,(R Z5847 u112 112),Z1768,Z1768⟩,⟨Z2847,(R Z7421 u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u7 Z343 7),(R Z4321 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z5344,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z6834,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7621 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z632,Z4691,Z632,Z632⟩,⟨(R Z1340 u122 122),Z5484,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2403,Z6986,Z2403,Z2403⟩,⟨Z3413,(R Z7785 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z787,(R Z4897 u76 76),Z787,Z787⟩,⟨(R u93 Z1583 93),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2651,Z7204,Z2651,Z2651⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z808 u112 112),Z4924,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u93 Z1590 93),(R (R Z5696 u100 100) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2658,Z7226,Z2658,Z2658⟩⟩,⟨⟨(R u84 Z179 84),Z3882,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1010 84),(R Z5056 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1790 u43 43),(R (R Z5852 u112 112) u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2852,Z7439,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z364 71),(R Z4343 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R (R Z5356 u100 100) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,(R Z6842 u28 28),Z2030,Z2030⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7637,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R Z4734 u76 76),Z652,Z652⟩,⟨(R Z1364 u28 28),(R Z5490 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2417,(R Z6996 u28 28),Z2417,Z2417⟩,⟨Z3425,(R Z7806 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4959 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1638,(R Z5729 u102 102),Z1638,Z1638⟩,⟨Z2680,Z7265,Z2680,Z2680⟩⟩,⟨⟨Z272,Z4055,Z272,Z272⟩,⟨(R u93 Z1054 93),(R Z5250 u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1839 u44 44),Z6719,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2872,Z7468,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4485 u100 100) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1208 u20 20),Z5391,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2053,Z6869,Z2053,Z2053⟩,⟨Z3254,Z7699,Z3254,Z3254⟩⟩,⟨⟨Z692,(R (R Z4788 u76 76) u102 102),Z692,Z692⟩,⟨Z1391,(R Z5593 u100 100),Z1391,Z1391⟩,⟨(R u46 Z2469 46),Z7047,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3475,(R Z7846 u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),(R Z4998 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1658,(R (R Z5745 u102 102) u124 124),Z1658,Z1658⟩,⟨Z2764,Z7301,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z315 7),Z4203,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,Z5289,Z1105,Z1105⟩,⟨(R u46 Z1926 46),Z6759,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2914,Z7533,Z2914,Z2914⟩⟩,⟨⟨Z493,(R Z4542 u102 102),Z493,Z493⟩,⟨Z1228,Z5411,Z1228,Z1228⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6893,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3323,(R (R Z7739 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4844 u76 76) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5634 u112 112),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u121 Z2550 121),(R Z7126 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z5036 u112 112),Z943,Z943⟩,⟨Z1718,Z5828,Z1718,Z1718⟩,⟨Z2828,Z7370,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z332 71),(R Z4272 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z5311,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z6811,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z7594 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4655 u112 112),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5453 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z6953,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3375,(R (R Z7766 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z771,(R (R Z4884 u76 76) u112 112),Z771,Z771⟩,⟨Z1562,(R (R Z5662 u100 100) u102 102),Z1562,Z1562⟩,⟨(R (R Z2608 u116 116) u122 122),Z7175,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z4930 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u93 Z1595 93),(R (R Z5700 u100 100) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2662 u116 116),Z7240,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3947 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5201 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u107 Z1808 107),Z5859,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2856,(R Z7445 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z368 71),Z4367,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R Z5360 u100 100),Z1182,Z1182⟩,⟨Z2035,Z6848,Z2035,Z2035⟩,⟨(R u126 Z3201 126),(R Z7665 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z657,(R (R Z4744 u76 76) u112 112),Z657,Z657⟩,⟨Z1372,Z5494,Z1372,Z1372⟩,⟨(R Z2427 u43 43),Z7011,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3437,Z7818,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z869,(R Z4980 u102 102),Z869,Z869⟩,⟨Z1642,(R (R Z5733 u102 102) u112 112),Z1642,Z1642⟩,⟨Z2719,Z7272,Z2719,Z2719⟩⟩,⟨⟨(R Z295 u102 102),(R Z4075 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1067 93),(R Z5257 u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1893,(R Z6729 u116 116),Z1893,Z1893⟩,⟨Z2876,Z7476,Z2876,Z2876⟩⟩,⟨⟨Z441,(R Z4503 u100 100),Z441,Z441⟩,⟨(R u84 Z1213 84),(R Z5395 u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6876 u116 116),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R Z3259 u125 125),(R Z7710 u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4802 u76 76) u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 Z1422 84),(R Z5597 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2512 57),(R Z7072 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),(R Z5004 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1668 1),(R Z5749 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2770 u125 125),(R Z7322 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4221,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1115,(R Z5294 u112 112),Z1115,Z1115⟩,⟨(R u46 Z1933 46),Z6772,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R Z2926 u116 116),(R Z7555 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4552 u102 102),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u57 Z1245 57),Z5435,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2234 107),Z6898,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3335,(R Z7743 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4851 u76 76) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5642,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2570,(R Z7132 u28 28),Z2570,Z2570⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5040 u112 112) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1736 u42 42),(R Z5839 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2833,Z7385,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z336 7),(R Z4287 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5320 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z6818,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),Z7605,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4662 u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1317,(R Z5459 u102 102),Z1317,Z1317⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6964,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3382,Z7771,Z3382,Z3382⟩⟩,⟨⟨Z775,(R (R Z4888 u76 76) u112 112),Z775,Z775⟩,⟨(R Z1574 u29 29),(R Z5683 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2613,Z7189,Z2613,Z2613⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R Z4940 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1606,(R Z5704 u100 100),Z1606,Z1606⟩,⟨Z2667,(R Z7248 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5214,Z1023,Z1023⟩,⟨Z1822,(R Z5864 u124 124),Z1822,Z1822⟩,⟨Z2860,(R Z7450 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z387,(R Z4443 u112 112),Z387,Z387⟩,⟨Z1196,(R (R Z5366 u102 102) u112 112),Z1196,Z1196⟩,⟨Z2042,(R Z6854 u116 116),Z2042,Z2042⟩,⟨Z3211,Z7673,Z3211,Z3211⟩⟩,⟨⟨(R u46 Z665 46),(R Z4748 u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1377,Z5502,Z1377,Z1377⟩,⟨Z2441,(R Z7020 u116 116),Z2441,Z2441⟩,⟨Z3446,(R Z7825 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),Z4987,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1650,(R (R Z5737 u102 102) u112 112),Z1650,Z1650⟩,⟨(R (R Z2743 u54 54) u61 61),Z7280,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4080 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,(R Z5263 u102 102),Z1079,Z1079⟩,⟨Z1909,Z6743,Z1909,Z1909⟩,⟨Z2885,Z7482,Z2885,Z2885⟩⟩,⟨⟨Z472,(R (R Z4527 u102 102) u112 112),Z472,Z472⟩,⟨(R u84 Z1220 84),(R Z5400 u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6885,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u126 Z3292 126),Z7718,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4832 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1475 93),(R Z5604 u102 102),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u57 Z2521 57),Z7084,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3822,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,(R Z5008 u102 102),Z910,Z910⟩,⟨(R u65 Z1695 65),(R Z5818 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2807 126),(R Z7341 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4231,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,Z5299,Z1121,Z1121⟩,⟨(R u46 Z1942 46),Z6787,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2930 u116 116),Z7572,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u107 Z535 107),Z4627,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1271 121),(R (R Z5443 u100 100) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2296 46),Z6905,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3351,(R Z7749 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4855 u76 76) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1542 126),(R Z5650 u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2584 u58 58),Z7152,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3564⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R u84 Z997 84),Z5044,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5844 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2839,Z7405,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z340 7),Z4303,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5326,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z6831,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),(R Z7616 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4672 u112 112),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1337 u122 122),(R Z5463 u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6975,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3388,(R Z7780 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z780,(R Z4893 u76 76),Z780,Z780⟩,⟨(R u93 Z1580 93),(R (R Z5688 u100 100) u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2632,(R Z7200 u116 116),Z2632,Z2632⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z4946,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5725 u102 102) u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2672,(R (R Z7255 u28 28) u116 116),Z2672,Z2672⟩⟩,⟨⟨Z268,(R (R Z4024 u76 76) u112 112),Z268,Z268⟩,⟨(R Z1047 u29 29),(R Z5235 u100 100),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1830,(R Z5871 u124 124),Z1830,Z1830⟩,⟨Z2865,(R Z7459 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z415 65),Z4459,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),(R Z5370 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2048,(R Z6861 u116 116),Z2048,Z2048⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7688 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z680,(R (R Z4773 u76 76) u102 102),Z680,Z680⟩,⟨Z1387,(R (R Z5587 u100 100) u102 102),Z1387,Z1387⟩,⟨(R Z2451 u112 112),(R Z7025 u116 116),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3469,(R Z7835 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),(R Z4994 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1654,(R (R Z5741 u102 102) u124 124),Z1654,Z1654⟩,⟨Z2755,(R Z7292 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z306 7),(R Z4096 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1099 u54 54),(R Z5285 u112 112),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z1921 u102 102),(R Z6754 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7506,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4535 u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1224,Z5405,Z1224,Z1224⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6889,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3318,(R Z7732 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1490 93),Z5626,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2542 121),Z7107,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),(R Z5029 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1706 u105 105),(R Z5822 u112 112),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R Z2821 u102 102),(R Z7354 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z328 71),Z4255,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,Z5306,Z1126,Z1126⟩,⟨(R u7 Z1984 7),Z6795,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z7589 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z548,(R Z4649 u112 112),Z548,Z548⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5449 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2310,(R Z6922 u28 28),Z2310,Z2310⟩,⟨Z3357,(R Z7756 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z754,(R Z4878 u76 76),Z754,Z754⟩,⟨Z1553,(R (R Z5658 u100 100) u102 102),Z1553,Z1553⟩,⟨Z2593,Z7160,Z2593,Z2593⟩,Z3572⟩⟩,⟨⟨⟨Z163,Z3868,Z163,Z163⟩,⟨(R u84 Z1002 84),(R Z5049 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1771,(R (R Z5848 u112 112) u124 124),Z1771,Z1771⟩,⟨Z2848,(R Z7424 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z344 7),(R Z4323 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5345 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z6837 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3057 121),Z7622,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4692,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1341,Z5485,Z1341,Z1341⟩,⟨Z2404,Z6987,Z2404,Z2404⟩,⟨Z3415,(R Z7789 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z798,(R Z4898 u76 76),Z798,Z798⟩,⟨Z1584,(R (R Z5692 u100 100) u112 112),Z1584,Z1584⟩,⟨Z2652,Z7209,Z2652,Z2652⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40403 ok40403)
