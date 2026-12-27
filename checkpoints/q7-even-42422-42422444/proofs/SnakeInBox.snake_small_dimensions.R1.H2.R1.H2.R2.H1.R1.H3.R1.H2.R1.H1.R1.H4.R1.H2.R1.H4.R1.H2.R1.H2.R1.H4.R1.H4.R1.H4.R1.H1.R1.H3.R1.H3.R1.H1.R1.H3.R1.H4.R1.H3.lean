import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s26170 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 102263037624378) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 8560081960708442816524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66527500509225)) (node (node (lf 80999653353768227677749252) (lf 1008900880973791272) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 8412724216084984234060) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 8781478932684030279718) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 811091)) (node (node (lf 46732801187861) (lf 1035951066443415592) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 1103473177566429196) (lf 12550840499) (lf 12550840499)) (lf 1761481) (lf 3195139)) (node (node (lf 18143888236565) (lf 8265096207105371308084) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 1103489672254357546) (lf 16711622839) (lf 16711622839)) (lf 1876195) (lf 3391797))) (node (node (node (lf 1597579) (lf 8456044555) (lf 1597579) (lf 1597579)) (node (lf 99517413499043) (lf 1117004865827602496) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503843529) (lf 8191183112428646236180) (lf 15503843529) (lf 15503843529)) (lf 1117024664621465800)) (node (node (lf 647185) (lf 98964502642728) (lf 647185) (lf 647185)) (node (lf 103915460059301) (lf 981902374967394390) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510190665) (lf 8560172056890246201400) (lf 6510190665) (lf 6510190665)) (lf 2007269)) (node (node (lf 1237015) (lf 9150395803058917769260) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 1103489670777962516) (lf 101716973740181) (lf 101716973740181)) (lf 122610379350171) (lf 3162383)) (node (node (lf 8117414157133615939732) (lf 1035926878798266420) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855787295844155546) (lf 6493884492663606050824) (lf 855787295844155546) (lf 855787295844155546)) (lf 128108474425541) (lf 3342661))) (node (node (node (lf 10000343173) (lf 1080949679992406044) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 123153758814272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646789) (lf 6789149501329412243482) (lf 1646789) (lf 1646789)) (lf 16175177957)) (node (node (lf 2214731789) (lf 116553870213160) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 1035951068054077536) (lf 3288719399) (lf 3288719399)) (lf 14430134419) (lf 16712130743)) (node (node (lf 1237141) (lf 918828890439909420) (lf 1237141) (lf 1237141)) (node (lf 101717107957927) (lf 1103512760656707606) (lf 101717107957927) (lf 101717107957927)) (lf 15101304989) (lf 3244315)) (node (node (lf 10805829783) (lf 1008906378532094006) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705591) (lf 7231952413996934955016) (lf 69823216705591) (lf 69823216705591)) (lf 16040927463) (lf 3473749))) (node (node (node (lf 9740205152082650513412) (lf 1080949679992602652) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 9150539933640156676168) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980291) (lf 6789194542823244169252) (lf 13758980291) (lf 13758980291)) (lf 1974385)) (node (node (lf 1204243) (lf 109959619084328) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 1103469878763061256) (lf 62126769446953) (lf 62126769446953)) (lf 1761491) (lf 134156258083004)) (node (node (lf 50031738724379) (lf 900818886352961588) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 1103473179177041956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 122610245099727) (lf 3408169)) (node (node (lf 10625756967207516225552) (lf 8486511180285328752694) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6644342851) (lf 8559955859918876213260) (lf 6644342851) (lf 6644342851)) (lf 57731273498665) (lf 3457381)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 1026922978078392378) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 8560117989505461846028) (lf 125908377182403) (lf 125908377182403)) (lf 136904835916005)) (node (node (lf 95118293082253) (lf 819754091852234792) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550774955) (lf 9150611993433217990732) (lf 12550774955) (lf 12550774955)) (node (lf 909391) (lf 7231979454286396899370) (lf 909391) (lf 909391)) (lf 2023669)) (node (node (lf 10537312403) (lf 1035953265466703912) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 1103489670241091596) (lf 12282388643) (lf 12282388643)) (lf 1745097) (lf 3350935)) (node (node (lf 88521223397525) (lf 9150548929844295155764) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576115755) (lf 1103489673193881656) (lf 34638576115755) (lf 34638576115755)) (lf 15504007363) (lf 3359031))) (node (node (node (lf 873787397950750852) (lf 123151745286155) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125905692565637) (lf 116556688949312) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503909071) (lf 8560009908611962896406) (lf 15503909071) (lf 15503909071)) (lf 16040878251)) (node (node (lf 647199) (lf 963870381587218472) (lf 647199) (lf 647199)) (node (lf 103915728511141) (lf 1026938371241181270) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644405983100600336) (lf 8560172060188781084734) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 8523817079)) (node (node (lf 10256777044239291965446) (lf 819749698637578284) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002857885867424759956) (lf 1103512760522489876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 122610245001371) (lf 3293455)) (node (node (lf 1302559) (lf 7527109351664846848054) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 6493974564656153624584) (lf 12685107373) (lf 12685107373)) (lf 9003056068993060733092) (lf 3244363))) (node (node (node (lf 11074117765) (lf 6863008536317934354460) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 125352782102592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646729) (lf 8560027928508030550048) (lf 1646729) (lf 1646729)) (lf 15906676909)) (node (node (lf 3288473609) (lf 125351036977192) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 8855473108646722584676) (lf 4228243499) (lf 4228243499)) (lf 1744981) (lf 1117028512710705334)) (node (node (lf 1515671) (lf 8855446056262632734764) (lf 1515671) (lf 1515671)) (node (lf 101717107859607) (lf 1103483074110750746) (lf 101717107859607) (lf 101717107859607)) (lf 1826911) (lf 3211553)) (node (node (lf 12819095707) (lf 1116992771199598646) (lf 12819095707) (lf 12819095707)) (node (lf 105015844192414) (lf 5534689831825006821388) (lf 105015844192414) (lf 105015844192414)) (lf 15638257831) (lf 3408215))) (node (node (node (lf 13490069641) (lf 9150485866255372320796) (lf 13490069641) (lf 13490069641)) (node (lf 57727112241161) (lf 1008916276150272072) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043708269824413548682) (lf 8560118002699601379364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584161841)) (node (node (lf 5570224147) (lf 1080976068271767592) (lf 5570224147) (lf 5570224147)) (node (lf 91882494649641645491159056) (lf 1103483072902791176) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1761431) (lf 14093884494345342271550)) (node (node (lf 120407194837147) (lf 981883680853590068) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813353) (lf 1103489671851704356) (lf 31339772813353) (lf 31339772813353)) (lf 1008928926708973726) (lf 3260715)) (node (node (lf 10805813393) (lf 1026920779055136822) (lf 10805813393) (lf 10805813393)) (node (lf 15235326147) (lf 7010456379322219577356) (lf 15235326147) (lf 15235326147)) (lf 66527500755017) (lf 3408231)))) (node (node (node (node (lf 548883) (lf 98965375057960) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 918844280247222336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 7010456383720266088468) (lf 125907840311429) (lf 125907840311429)) (lf 136904835915977)) (node (node (lf 112711552835717) (lf 954862082686615592) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 1117004866230616140) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695947) (lf 8560118009296671146032) (lf 1695947) (lf 1695947)) (lf 2023651)) (node (node (lf 10537312389) (lf 1080990361923141672) (lf 10537312389) (lf 10537312389)) (node (lf 6863008549520194945170) (lf 1103512759985618956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 2040033) (lf 3260681)) (node (node (lf 103914386186381) (lf 8486511179185817124916) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559979) (lf 1103512762938409016) (lf 105016045559979) (lf 105016045559979)) (lf 1876069) (lf 3391803))) (node (node (node (lf 2483101701) (lf 9329164352) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 117656200593472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126458200178888) (lf 8560036930209727168534) (lf 126458200178888) (lf 126458200178888)) (lf 130857723248810)) (node (node (lf 1302673) (lf 1116992771199516712) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 1008926171754922074) (lf 130303739076749) (lf 130303739076749)) (lf 12396716473472743178256) (lf 8523800679)) (node (node (lf 14429642899) (lf 918828887084367916) (lf 14429642899) (lf 14429642899)) (node (lf 1499191) (lf 1103473178237517846) (lf 1499191) (lf 1499191)) (lf 990912328639266970) (lf 3162391)) (node (node (lf 6375612447) (lf 8412553067204515938358) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 8560027915313891016712) (lf 12684992669) (lf 12684992669)) (lf 61029942616103) (lf 3211601))) (node (node (node (lf 13221798021) (lf 8412535038512355262492) (lf 13221798021) (lf 13221798021)) (node (lf 126456052375714) (lf 131949851967552) (lf 126456052375714) (lf 126456052375714)) (node (lf 128106595131529) (lf 8560118000500578123808) (lf 128106595131529) (lf 128106595131529)) (lf 13503521126143398363182)) (node (node (lf 401425) (lf 8456241192) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 1117018060370149476) (lf 7449600047) (lf 7449600047)) (lf 186922681532436) (lf 16712016057)) (node (node (lf 1220745) (lf 9150666019036560490540) (lf 1220745) (lf 1220745)) (node (lf 100617327796375) (lf 1103475377931894816) (lf 100617327796375) (lf 100617327796375)) (lf 69825498701855) (lf 3326241)) (node (node (lf 14966841503) (lf 8855355989767643299894) (lf 14966841503) (lf 14966841503)) (node (lf 105015844192414) (lf 6124985642184786214924) (lf 105015844192414) (lf 105015844192414)) (lf 16577847527) (lf 3162463))) (node (node (node (lf 352267) (lf 8486511165991677591580) (lf 352267) (lf 352267)) (node (lf 31338833158153) (lf 9150620998433449492552) (lf 31338833158153) (lf 31338833158153)) (node (lf 5167947789) (lf 6789167522324991524902) (lf 5167947789) (lf 5167947789)) (lf 132507124990184)) (node (node (lf 14161191059) (lf 1026937269984591912) (lf 14161191059) (lf 14161191059)) (node (lf 131953275011216) (lf 1103503963624030216) (lf 131953275011216) (lf 131953275011216)) (lf 14967038103) (lf 1040449)) (node (node (lf 120409073901723) (lf 1080962874132135988) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136297) (lf 1103512761596231716) (lf 66524279136297) (lf 66524279136297)) (lf 1843297) (lf 3522861)) (node (node (lf 1008894837821505680) (lf 918836583665762362) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161633475) (lf 6789140486433576091660) (lf 14161633475) (lf 14161633475)) (lf 62129454227529) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 126453166161960) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 1117002666804314176) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 8560027921910960783380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136905372803273)) (node (node (lf 7527046280383705464964) (lf 1026919677798285352) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351106279510409228) (lf 8855464092651374805076) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1958095) (lf 8560145035292481929272) (lf 1958095) (lf 1958095)) (lf 1859763)) (node (node (lf 99516339626117) (lf 131949851967528) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387139475112869908) (lf 1103473178103300116) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 52232909840411) (lf 3195149)) (node (node (lf 121506840682637) (lf 9150611980239078457396) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911211163) (lf 1103509465208782916) (lf 105015911211163) (lf 105015911211163)) (lf 1603338648727339044) (lf 3350935))) (node (node (node (lf 4630618117) (lf 136348771008632) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1026943867054456896) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 8560172038198548529174) (lf 4899512329) (lf 4899512329)) (lf 1974509)) (node (node (lf 1695903) (lf 1116994970222805032) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486540) (lf 1117012562812010586) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14430150867) (lf 7986798647)) (node (node (lf 100615985488019) (lf 1080958476085624876) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307680279) (lf 1103489670912180246) (lf 34638307680279) (lf 34638307680279)) (lf 14832853197) (lf 3293463)) (node (node (lf 4228112407) (lf 918834384642506806) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956091) (lf 6789194527430081380360) (lf 69823350956091) (lf 69823350956091)) (lf 131407277777123) (lf 3342673))) (node (node (node (lf 1122313) (lf 837755301054070812) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 8412634141893413404744) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175202411205714526218) (lf 6494001601647080685604) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16175194343)) (node (node (lf 10805715081) (lf 1026930672914726952) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446959) (lf 1103458883646619656) (lf 62126769446959) (lf 62126769446959)) (lf 9003002017000365523092) (lf 2007229)) (node (node (lf 1515681) (lf 8264961099116549947444) (lf 1515681) (lf 1515681)) (node (lf 7010591510958326464662) (lf 1103492970118201376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123710025195735) (lf 3227943)) (node (node (lf 53330676293661) (lf 9150548930943806783542) (lf 53330676293661) (lf 53330676293661)) (node (lf 35737953509409) (lf 7010429357724455305228) (lf 35737953509409) (lf 35737953509409)) (lf 1908841) (lf 3514795))) (node (node (node (lf 1400971) (lf 8855473069064303984668) (lf 1400971) (lf 1400971)) (node (lf 57728186064937) (lf 1117002667207360584) (lf 57728186064937) (lf 57728186064937)) (node (lf 990904631520952460) (lf 7231952430489609371686) (lf 990904631520952460) (lf 990904631520952460)) (lf 132506990739632)) (node (node (lf 12013756563) (lf 1117010363385823272) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 1103464381473275916) (lf 3691421747) (lf 3691421747)) (lf 1761493) (lf 925793)) (node (node (lf 8043618172539944263818) (lf 8412616116499787612212) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 66524816023593) (lf 1103492970520854566) (lf 66524816023593) (lf 66524816023593)) (lf 15101304993) (lf 3260721)) (node (node (lf 3422855203) (lf 1026922976333267002) (lf 3422855203) (lf 3422855203)) (node (lf 55530505183301) (lf 6789149493632830849036) (lf 55530505183301) (lf 55530505183301)) (lf 57731139051561) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 954865384040333370) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 7010591487311040937996) (lf 125907571876035) (lf 125907571876035)) (lf 108807456308923179341512744)) (node (node (lf 81000833945388945089052676) (lf 1026915279751708712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 8486511192379956658252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 8560145025396877279270) (lf 1695823) (lf 1695823)) (lf 811059)) (node (node (lf 10182836931262867980292) (lf 1080987063388209192) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170915) (lf 1103475376589717516) (lf 12148170915) (lf 12148170915)) (lf 2040023) (lf 3252619)) (node (node (lf 18143888236557) (lf 9150539922645040398388) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 1103509463463952426) (lf 16711622837) (lf 16711622837)) (lf 15369789635) (lf 3473717))) (node (node (node (lf 1335443) (lf 98965375156276) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 112158642372672) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503909065) (lf 8560117993903508357140) (lf 15503909065) (lf 15503909065)) (lf 1117024664621449416)) (node (node (lf 253963) (lf 837769590141796392) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 8412724221582542372950) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583932489) (lf 8560199078488010473528) (lf 7583932489) (lf 7583932489)) (lf 2007253)) (node (node (lf 10256632915856606773254) (lf 810742499382820908) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 1103492969312894996) (lf 99517816152213) (lf 99517816152213)) (lf 121510733373595) (lf 3211535)) (node (node (lf 8117414157133615939724) (lf 9150666023434607001652) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 846779546229620890) (lf 6493929528659879837704) (lf 846779546229620890) (lf 846779546229620890)) (lf 128108474179749) (lf 3457353))) (node (node (node (lf 11074084997) (lf 1116978477548240924) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 1035953265466703936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 8560081968405024210970) (lf 15638012101) (lf 15638012101)) (lf 16175177933)) (node (node (lf 3288473613) (lf 117653516058664) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 9150666047623862812768) (lf 4228259887) (lf 4228259887)) (lf 14698569923) (lf 16577781975)) (node (node (lf 1319063) (lf 954857687458938924) (lf 1319063) (lf 1319063)) (node (lf 105015777091751) (lf 1103469879971020826) (lf 105015777091751) (lf 105015777091751)) (lf 14832804045) (lf 3277083)) (node (node (lf 12819112095) (lf 1026920777310011446) (lf 12819112095) (lf 12819112095)) (node (lf 96111964126363120197550110) (lf 7453313342881852227592) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 131407277777063) (lf 3490133))) (node (node (node (lf 9740205152083120300038) (lf 1116978477548437532) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 57727649128487) (lf 963880279876485192) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698520779) (lf 8560081973902582349860) (lf 14698520779) (lf 14698520779)) (lf 7584211049)) (node (node (lf 1543675923) (lf 954875276826345512) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 1103472077786349576) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1827031) (lf 8523735103)) (node (node (lf 85231410240267290920763402) (lf 918833285130879028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 1103475378200330276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122610245099679) (lf 3522857)) (node (node (lf 10805829789) (lf 8855446061760190873654) (lf 10805829789) (lf 10805829789)) (node (lf 1614019) (lf 8781316788803793485836) (lf 1614019) (lf 1614019)) (lf 66528037642343) (lf 3506533)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1035930177333149754) (lf 15235080355) (lf 15235080355)) (node (lf 125907571875973) (lf 7231979437793722482700) (lf 125907571875973) (lf 125907571875973)) (lf 128108608659657)) (node (node (lf 112710479126669) (lf 98960341893160) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550758563) (lf 8855473095452583051340) (lf 12550758563) (lf 12550758563)) (node (lf 6375989323) (lf 8560172049193664806954) (lf 6375989323) (lf 6375989323)) (lf 2007267)) (node (node (lf 12147925139) (lf 1080989262411497512) (lf 12147925139) (lf 12147925139)) (node (lf 12282388627) (lf 1103492968776024076) (lf 12282388627) (lf 12282388627)) (lf 2040021) (lf 3178761)) (node (node (lf 88521223397517) (lf 9150566944242804670516) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576050203) (lf 1103492971728814136) (lf 34638576050203) (lf 34638576050203)) (lf 15504007331) (lf 3178809))) (node (node (node (lf 1089541) (lf 125353654517824) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 1008923970718318656) (lf 125906229436549) (lf 125906229436549)) (node (lf 117661570236610) (lf 6789140491931134230550) (lf 117661570236610) (lf 117661570236610)) (lf 16040681643)) (node (node (lf 647215) (lf 1008906378532012072) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 1035945570495938646) (lf 97318390243469) (lf 97318390243469)) (lf 12396716463577138528272) (lf 8121147495)) (node (node (lf 84023517546408279781031942) (lf 837764092986343468) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 1103466581167652886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 120410684874907) (lf 3326223)) (node (node (lf 2214846491) (lf 7822257256844736544822) (lf 2214846491) (lf 2214846491)) (node (lf 12685107357) (lf 6125057697579801018376) (lf 12685107357) (lf 12685107357)) (lf 9003074083391570215076) (lf 3342667))) (node (node (node (lf 13221601413) (lf 819740898383806492) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 1117019159478976576) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012041) (lf 6789149504627947126816) (lf 15638012041) (lf 15638012041)) (lf 15906480301)) (node (node (lf 139273) (lf 126450682822696) (lf 139273) (lf 139273)) (node (lf 7449468971) (lf 9150621013826612281444) (lf 7449468971) (lf 7449468971)) (lf 186922681647172) (lf 2039929)) (node (node (lf 10805747849) (lf 9150611975841031946284) (lf 10805747849) (lf 10805747849)) (node (lf 135802102669479) (lf 1103489671180615706) (lf 135802102669479) (lf 135802102669479)) (lf 53332690034775) (lf 3244321)) (node (node (lf 14966579355) (lf 100064014368822) (lf 14966579355) (lf 14966579355)) (node (lf 12819316918) (lf 5682263784414951669772) (lf 12819316918) (lf 12819316918)) (lf 16040911075) (lf 3490135))) (node (node (node (lf 109960827576452) (lf 8855392004271011168284) (lf 109960827576452) (lf 109960827576452)) (node (lf 31339370061861) (lf 8486529204579442917448) (lf 31339370061861) (lf 31339370061861)) (node (lf 1679437) (lf 7231979450987862016036) (lf 1679437) (lf 1679437)) (lf 132507192107185)) (node (node (lf 10134659219) (lf 1117004865827602472) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 1103486371437723656) (lf 132503030833297) (lf 132503030833297)) (lf 14967038163) (lf 1040505)) (node (node (lf 102814874558611) (lf 1008905279020466228) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136309) (lf 1103492970386636836) (lf 66524279136309) (lf 66524279136309)) (lf 1008928926708908190) (lf 3309867)) (node (node (lf 15100813469) (lf 1035927978309894198) (lf 15100813469) (lf 15100813469)) (node (lf 1663171) (lf 6789122472035066576908) (lf 1663171) (lf 1663171)) (lf 66527500754985) (lf 3457383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059182333963) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 963880277192015936) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 6789122476433113088020) (lf 125908377182341) (lf 125908377182341)) (lf 136905372803301)) (node (node (lf 112711552966797) (lf 963869282075574312) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 981901275455766612) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 7231979457584931782704) (lf 14966972619) (lf 14966972619)) (lf 2023635)) (node (node (lf 12147990677) (lf 1117019159478976552) (lf 12147990677) (lf 12147990677)) (node (lf 1482805) (lf 1103466581033435156) (lf 1482805) (lf 1482805)) (lf 2040009) (lf 3293449)) (node (node (lf 121506572230797) (lf 8855446060660679245876) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399648939) (lf 1103512763341062206) (lf 103916399648939) (lf 103916399648939)) (lf 57731139264549) (lf 3162431))) (node (node (node (lf 4630585349) (lf 963880277192015879) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682161262724) (lf 1008926169741606976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 126458200178882) (lf 8560081966206000955414) (lf 126458200178882) (lf 126458200178882)) (lf 130857723052202)) (node (node (lf 1695889) (lf 100064014286888) (lf 1695889) (lf 1695889)) (node (lf 6936768500368374268044) (lf 1026940570264436826) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5839167571) (lf 8523800663)) (node (node (lf 12282224791) (lf 1008900880973955116) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930791) (lf 1103475377260806166) (lf 34638441930791) (lf 34638441930791)) (lf 999919527894007962) (lf 3211543)) (node (node (lf 2080595991) (lf 8486340043499488362550) (lf 2080595991) (lf 2080595991)) (node (lf 851282596235411612) (lf 6494001586253917896712) (lf 851282596235411612) (lf 851282596235411612)) (lf 13208400242012188368994) (lf 3244369))) (node (node (node (lf 73735) (lf 8855256896282189807644) (lf 73735) (lf 73735)) (node (lf 15436529831) (lf 136347898544192) (lf 15436529831) (lf 15436529831)) (node (lf 15638012041) (lf 7231979448788838760480) (lf 15638012041) (lf 15638012041)) (lf 13503584177088541343790)) (node (node (lf 9731940489) (lf 918844280247222312) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 9150666050922397696102) (lf 1450033) (lf 1450033)) (lf 14295916741) (lf 1121531563521933496)) (node (node (lf 1515669) (lf 1116987274044571692) (lf 1515669) (lf 1515669)) (node (lf 105015642742935) (lf 1103483074513403936) (lf 105015642742935) (lf 105015642742935)) (lf 69825364451415) (lf 3195173)) (node (node (lf 8191210140627843104918) (lf 8412670160794827784246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356228145) (lf 6272559594774731063308) (lf 35738356228145) (lf 35738356228145)) (lf 16040911015) (lf 3277151))) (node (node (node (lf 614411) (lf 8855446047466539712540) (lf 614411) (lf 614411)) (node (lf 57728185999397) (lf 1035937873914544200) (lf 57728185999397) (lf 57728185999397)) (node (lf 1495237412451287052) (lf 6789194543922755797030) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1085498367919587504)) (node (node (lf 10403111059) (lf 1117009263874179112) (lf 10403111059) (lf 10403111059)) (node (lf 131953275011216) (lf 1103509461182251016) (lf 131953275011216) (lf 131953275011216)) (lf 135804653068439) (lf 991345)) (node (node (lf 120409073868947) (lf 1116991671687970868) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953542185) (lf 1103475378334548006) (lf 35737953542185) (lf 35737953542185)) (lf 6510338081) (lf 3178801)) (node (node (lf 1335331) (lf 954865381221597242) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 7010501415318493364236) (lf 15235375299) (lf 15235375299)) (lf 62129454227497) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 131948911853575) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 109959619084352) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 6789149498030877360148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1117024664621465828)) (node (node (lf 7527046286980775231620) (lf 1035926877187244072) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 9150611997831264501844) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 8781505964177399201848) (lf 16040845519) (lf 16040845519)) (lf 1728691)) (node (node (lf 117110136348821) (lf 136347898544168) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387137825643986964) (lf 1103475377126588436) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1558297154224275530) (lf 3244301)) (node (node (lf 103914386137229) (lf 1026919679543509044) (lf 103914386137229) (lf 103914386137229)) (node (lf 102816351084699) (lf 1103512763743715396) (lf 102816351084699) (lf 102816351084699)) (lf 13134550210374361710628) (lf 3547567))) (node (node (node (lf 2483200005) (lf 810733698323644444) (lf 2483200005) (lf 2483200005)) (node (lf 56628003282983) (lf 1035951066443415616) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259970569) (lf 8781695096670051434518) (lf 57729259970569) (lf 57729259970569)) (lf 1941733)) (node (node (lf 113260302041226) (lf 102263037575208) (lf 113260302041226) (lf 113260302041226)) (node (lf 8707709974640019669132) (lf 8855464099248444571744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14698586323) (lf 7986667575)) (node (node (lf 118209782145171) (lf 1116987273641459756) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 1103492969447112726) (lf 34638307581975) (lf 34638307581975)) (lf 14832853149) (lf 3326231)) (node (node (lf 6375596055) (lf 954863182198341686) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211759) (lf 7231916385199915925512) (lf 35738356211759) (lf 35738356211759)) (lf 15638257891) (lf 3375445))) (node (node (node (lf 9740061023700435124228) (lf 900805692213428252) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 9150503904843137646664) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500821782538) (lf 6789149506826970382372) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16175194319)) (node (node (lf 11879456905) (lf 1035937872303685672) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 1103463281693196296) (lf 35737416605737) (lf 35737416605737)) (lf 1761367) (lf 1941725)) (node (node (lf 1515657) (lf 8412535051706494795828) (lf 1515657) (lf 1515657)) (node (lf 9076653869361651925158) (lf 1103503965234642976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123710025195727) (lf 3260711)) (node (node (lf 10625612834976808796176) (lf 963870384271835190) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 7231790286609372577804) (lf 1597507) (lf 1597507)) (lf 62129454243941) (lf 3375461))) (node (node (node (lf 1663115) (lf 1035913684658733084) (lf 1663115) (lf 1663115)) (node (lf 57727649128457) (lf 9150539935839179931724) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062962225558880396) (lf 7453313359374526644262) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 974947)) (node (node (lf 14161240211) (lf 1117012562409111592) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 1103466580496564236) (lf 3959857203) (lf 3959857203)) (lf 15101255881) (lf 925761)) (node (node (lf 8043618171440365453450) (lf 9150485879449511854132) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11511056563710617616424) (lf 1103503965637296166) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 123709958095008) (lf 3309873)) (node (node (lf 6644080675) (lf 1035930175722225722) (lf 6644080675) (lf 6644080675)) (node (lf 55531042054213) (lf 7010510422517748121612) (lf 55531042054213) (lf 55531042054213)) (lf 66528037642313) (lf 3506547))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 963872583295090746) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 7231952416195958210572) (lf 117111747289283) (lf 117111747289283)) (lf 108807751488355205487591464)) (node (node (lf 81000834017446539126980612) (lf 1116987273641295912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 9150593979034708475980) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 647243) (lf 6789194546121779052586) (lf 647243) (lf 647243)) (lf 679987)) (node (node (lf 10182981046450943836164) (lf 1117015860944044072) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170899) (lf 1103483073171226636) (lf 12148170899) (lf 12148170899)) (lf 15101239497) (lf 3285391)) (node (node (lf 15944730714125) (lf 954862085505450036) (lf 15944730714125) (lf 15944730714125)) (node (lf 136351858475188) (lf 1103512761998884906) (lf 136351858475188) (lf 136351858475188)) (lf 15369789603) (lf 3506485))) (node (node (node (lf 1597587) (lf 1116991672963498036) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 1008922871206674496) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503843523) (lf 8781478922788425629716) (lf 15503843523) (lf 15503843523)) (lf 15906463915)) (node (node (lf 385035) (lf 100059853537320) (lf 385035) (lf 385035)) (node (lf 130303739125925) (lf 8855446079352376918102) (lf 130303739125925) (lf 130303739125925)) (node (lf 7584096333) (lf 8781560007372927746104) (lf 7584096333) (lf 7584096333)) (lf 2007221)) (node (node (lf 10256777031044682629126) (lf 6863008545114027376684) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103915996881045) (lf 1103503964429336596) (lf 103915996881045) (lf 103915996881045)) (lf 122610245066955) (lf 3244303)) (node (node (lf 8117414155484147122316) (lf 1080962875072053300) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855786745484361882) (lf 6493947543058389352456) (lf 855786745484361882) (lf 855786745484361882)) (lf 9003074085041039229124) (lf 3162443))) (node (node (node (lf 13221568645) (lf 85770363011100) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 1080989262411497536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495625) (lf 7231952423892539605018) (lf 13490495625) (lf 13490495625)) (lf 16175177901)) (node (node (lf 139277) (lf 119852807749672) (lf 139277) (lf 139277)) (node (lf 7449485359) (lf 1080987064327864416) (lf 7449485359) (lf 7449485359)) (lf 14698569875) (lf 16577781943)) (node (node (lf 12416376969) (lf 963864886713696300) (lf 12416376969) (lf 12416376969)) (node (lf 105015777091735) (lf 1103472078994309146) (lf 105015777091735) (lf 105015777091735)) (lf 14832803997) (lf 3326235)) (node (node (lf 14966595743) (lf 1035927976698970166) (lf 14966595743) (lf 14966595743)) (node (lf 96114251527134608588390430) (lf 8191183105831576469512) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16577798375) (lf 3539285))) (node (node (node (lf 9731907717) (lf 85770363207708) (lf 9731907717) (lf 9731907717)) (node (lf 31338833174537) (lf 981894678385999944) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698537163) (lf 7010591500505180471332) (lf 14698537163) (lf 14698537163)) (lf 62129856913457)) (node (node (lf 1812111379) (lf 1008918473160097832) (lf 1812111379) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 1103473177297993736) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14967038103) (lf 8523604031)) (node (node (lf 85232590831888008332066826) (lf 954862082686713908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 1103483074781839396) (lf 1515577) (lf 1515577)) (lf 1008928926708973774) (lf 3162411)) (node (node (lf 123705863954589) (lf 1008906380545622070) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624713411) (lf 8559964867118130970636) (lf 13624713411) (lf 13624713411)) (lf 62129454243913) (lf 3539301)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 1080966173606936634) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 8560172032700990390284) (lf 125908377247941) (lf 125908377247941)) (lf 136905372803303)) (node (node (lf 112711552868493) (lf 900818886352863272) (lf 112711552868493) (lf 112711552868493)) (node (lf 837764100167843978) (lf 9150666036628746534988) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 7010591507102250238000) (lf 7449731147) (lf 7449731147)) (lf 2007251)) (node (node (lf 99516339626131) (lf 1117018059967332392) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 1103503963892465676) (lf 12550824099) (lf 12550824099)) (lf 16711950537) (lf 3211529)) (node (node (lf 86322065875085) (lf 981883683269722164) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814629418) (lf 1103503966845255736) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1859779) (lf 3277113))) (node (node (node (lf 872488965) (lf 136348770959424) (lf 872488965) (lf 872488965)) (node (lf 810742502000967812) (lf 1035945568885194816) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 126457663258818) (lf 8560027923010472411158) (lf 126457663258818) (lf 126457663258818)) (lf 15235375275)) (node (node (lf 81605370723245044590002182) (lf 1026920777309929512) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 1080981566769725526) (lf 103915728511117) (lf 103915728511117)) (lf 12396716473472877428752) (lf 8121147479)) (node (node (lf 10671546515) (lf 837764097147093036) (lf 10671546515) (lf 10671546515)) (node (lf 9002857884217955877012) (lf 1103469879702585366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 999920078253867210) (lf 3195157)) (node (node (lf 2214846487) (lf 7896044233139708969014) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 6493992579054663139336) (lf 12685058221) (lf 12685058221)) (lf 9003074085041038983332) (lf 3457357))) (node (node (node (lf 11074183301) (lf 7896026204447548293148) (lf 11074183301) (lf 11074183301)) (node (lf 12215181474) (lf 126452293746752) (lf 12215181474) (lf 12215181474)) (node (lf 15638012101) (lf 8560081971703559094304) (lf 15638012101) (lf 15638012101)) (lf 1957999)) (node (node (lf 3288604689) (lf 131948912050216) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 1035953267077333092) (lf 4228243495) (lf 4228243495)) (lf 186922681647124) (lf 1693419988264484920)) (node (node (lf 1319061) (lf 1026915281496997932) (lf 1319061) (lf 1319061)) (node (lf 105015642841255) (lf 1103472079396962336) (lf 105015642841255) (lf 105015642841255)) (lf 69825498701915) (lf 3277089)) (node (node (lf 12819095703) (lf 900819989488533558) (lf 12819095703) (lf 12819095703)) (node (lf 12819316894) (lf 5903624713299868942348) (lf 12819316894) (lf 12819316894)) (lf 131407143526567) (lf 3359067))) (node (node (node (lf 106507) (lf 8855401011470265925660) (lf 106507) (lf 106507)) (node (lf 26940786647049) (lf 8855464086054305038408) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167996997) (lf 8560172045895129923620) (lf 5167996997) (lf 5167996997)) (lf 132507192074417)) (node (node (lf 10403094675) (lf 112158642372648) (lf 10403094675) (lf 10403094675)) (node (lf 11879678096) (lf 1103489669972656136) (lf 11879678096) (lf 11879678096)) (lf 14430134423) (lf 1040497)) (node (node (lf 120409073885339) (lf 1026919677798383668) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558569) (lf 1103503965503078436) (lf 35737953558569) (lf 35737953558569)) (lf 1008928926440472734) (lf 3326251)) (node (node (lf 123705863938193) (lf 1080963974583681078) (lf 123705863938193) (lf 123705863938193)) (node (lf 1728707) (lf 7010483400919983849484) (lf 1728707) (lf 1728707)) (lf 57731273269289) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 9328656424) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 1008916274136809536) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 7010483405318030360596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132506789388489)) (node (node (lf 6346382602072256233604) (lf 981883680853491752) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 8412724220483030745172) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 8560172052492199690288) (lf 16040714443) (lf 16040714443)) (lf 2023603)) (node (node (lf 12147925125) (lf 126452293746728) (lf 12147925125) (lf 12147925125)) (node (lf 31339638464533) (lf 1103469879568367636) (lf 31339638464533) (lf 31339638464533)) (lf 1117015867253227720) (lf 3326217)) (node (node (lf 88521223348365) (lf 9150593965840568942644) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276715) (lf 1103492972534120516) (lf 105015911276715) (lf 105015911276715)) (lf 57731139018789) (lf 3277119))) (node (node (node (lf 1409392645) (lf 1117015862219309152) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 1117012562409111616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 8560117995003019984918) (lf 1646665) (lf 1646665)) (lf 129757540335786)) (node (node (lf 1302667) (lf 102258876825640) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486564) (lf 1035947769519194202) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6107603027) (lf 8523800631)) (node (node (lf 14429708439) (lf 1026915279751872556) (lf 14429708439) (lf 14429708439)) (node (lf 34638441930775) (lf 1103483073842315286) (lf 34638441930775) (lf 34638441930775)) (lf 15101305051) (lf 3227927)) (node (node (lf 4228112411) (lf 9150422830154240180278) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 6789149491433807593480) (lf 1564735) (lf 1564735)) (lf 108203214782563847118798886) (lf 3260753))) (node (node (node (lf 188423) (lf 819740902544556060) (lf 188423) (lf 188423)) (node (lf 126456052375714) (lf 7896125307828606435400) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 8560172043696106668064) (lf 1663051) (lf 1663051)) (lf 110621361578709332299202606)) (node (node (lf 10805715085) (lf 954873077803057192) (lf 10805715085) (lf 10805715085)) (node (lf 26941189365801) (lf 1117019159881777254) (lf 26941189365801) (lf 26941189365801)) (lf 117112149942421) (lf 2007277)) (node (node (lf 12416458889) (lf 819754092523339828) (lf 12416458889) (lf 12416458889)) (node (lf 135802505322663) (lf 1103486373048336416) (lf 135802505322663) (lf 135802505322663)) (lf 105784551419033653416149022) (lf 3162407)) (node (node (lf 1318945) (lf 954863185017077814) (lf 1318945) (lf 1318945)) (node (lf 35738356228129) (lf 6493920523659648335884) (lf 35738356228129) (lf 35738356228129)) (lf 16577781927) (lf 3318163))) (node (node (node (lf 1155211) (lf 1008892086894460956) (lf 1155211) (lf 1155211)) (node (lf 57727112224777) (lf 9150666034429723279432) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 8560081975002093977638) (lf 112713566560397) (lf 112713566560397)) (lf 132507124990128)) (node (node (lf 12013723795) (lf 1008923970718318632) (lf 12013723795) (lf 12013723795)) (node (lf 16107577488) (lf 1103512759717183496) (lf 16107577488) (lf 16107577488)) (lf 16577650839) (lf 991329)) (node (node (lf 6862900449933387776138) (lf 98964502741044) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 66524816023605) (lf 1103483074916057126) (lf 66524816023605) (lf 66524816023605)) (lf 794657) (lf 3211569)) (node (node (lf 2617548835) (lf 963872580610555962) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 7231862344203410636812) (lf 1613893) (lf 1613893)) (lf 66527500738633) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 131948911853579) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 954875276826345536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 8560081965106489327636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1080992019110461640)) (node (node (lf 253969) (lf 1080962874132037672) (lf 253969) (lf 253969)) (node (lf 103915728511147) (lf 1035944470984310868) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302231113) (lf 7453367412465659838520) (lf 5302231113) (lf 5302231113)) (lf 1108019663920054450)) (node (node (lf 117110136283269) (lf 810742495222071340) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387139475112755220) (lf 1103483073708097556) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1558297154224275482) (lf 3260685)) (node (node (lf 6936696433977169445004) (lf 8855473082258443518004) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295844221098) (lf 1103509465611436106) (lf 855787295844221098) (lf 855787295844221098)) (lf 1603336999258325028) (lf 3195205))) (node (node (node (lf 4630814725) (lf 900805692213231644) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 1080987063388209216) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028745) (lf 6789122479731647971354) (lf 7047028745) (lf 7047028745)) (lf 1941709)) (node (node (lf 1187857) (lf 109955995140136) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 1026943868799320160) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14698602707) (lf 16712130791)) (node (node (lf 118209782210711) (lf 94566456229932) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855654) (lf 1103503964563554326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15101305045) (lf 3162395)) (node (node (lf 6375858207) (lf 963870381587300406) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956087) (lf 8560081958509419560968) (lf 69823350956087) (lf 69823350956087)) (lf 128108608643239) (lf 3391829))) (node (node (node (lf 9740205138888510980100) (lf 1008892084880932892) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57727112241189) (lf 918844283602698312) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175256455500754599946) (lf 8560036937906308562980) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16040911055)) (node (node (lf 11879587985) (lf 1080973869248479272) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 1103464381204840456) (lf 62125695672361) (lf 62125695672361)) (lf 65427317907479) (lf 1941693)) (node (node (lf 828750302433935496) (lf 8855256909476329340980) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651925142) (lf 1103509462792863776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123710025195679) (lf 3309863)) (node (node (lf 10625756950164884652048) (lf 981884782781349942) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 7453151215494289850380) (lf 5033730115) (lf 5033730115)) (lf 66527500755045) (lf 3391845))) (node (node (node (lf 1155085) (lf 1116978477951549468) (lf 1155085) (lf 1155085)) (node (lf 57728185999369) (lf 8265105227498765598796) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472097464460) (lf 8191183122324250886182) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 974931)) (node (node (lf 7748434236364146507923) (lf 119855223881768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1103469879031496716) (lf 3959873587) (lf 3959873587)) (lf 16711950551) (lf 794689)) (node (node (lf 8043618172539877081226) (lf 900818889976905780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416639157) (lf 1103512761730449446) (lf 12416639157) (lf 12416639157)) (lf 6913040483) (lf 3326257)) (node (node (lf 2886000675) (lf 1080966172667019322) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 6789167508031340363788) (lf 55531042086981) (lf 55531042086981)) (lf 66528037642281) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 1008908579568877626) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 7453313345080875483148) (lf 125907840311491) (lf 125907840311491)) (lf 132506789404901)) (node (node (lf 95117487743109) (lf 94566456066088) (lf 95117487743109) (lf 95117487743109)) (node (lf 10994520702000933650442) (lf 1008918475173527628) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 778319) (lf 8560118005998136262698) (lf 778319) (lf 778319)) (lf 1666396739890462770)) (node (node (lf 10182981059645083369476) (lf 123153758814248) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550856883) (lf 1103486371706159116) (lf 12550856883) (lf 12550856883)) (lf 1843413) (lf 3318163)) (node (node (lf 18143888187405) (lf 8265105214304626065460) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 1103486374658949176) (lf 1531963) (lf 1531963)) (lf 1892579) (lf 3522869))) (node (node (node (lf 1597603) (lf 109955995140107) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 1117009263874179136) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909059) (lf 8781695095570539806740) (lf 15503909059) (lf 15503909059)) (lf 16040878283)) (node (node (lf 385055) (lf 954863182198259752) (lf 385055) (lf 385055)) (node (lf 103915460059277) (lf 1008923972731666518) (lf 103915460059277) (lf 103915460059277)) (node (lf 7584096329) (lf 8560289150480558047288) (lf 7584096329) (lf 7584096329)) (lf 2023543)) (node (node (lf 10256777044238822162438) (lf 819749694476828716) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857885867424759972) (lf 1103509461987557396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 122610245066907) (lf 3260687)) (node (node (lf 8117414157133615890572) (lf 1116991672091082804) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107381) (lf 6789095448238279049224) (lf 12685107381) (lf 12685107381)) (lf 9003074085041039229092) (lf 3195211))) (node (node (node (lf 10000375941) (lf 9150395794262824747036) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 1117018059967332416) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1908937) (lf 6789140497428692369440) (lf 1908937) (lf 1908937)) (lf 15906676941)) (node (node (lf 2214731785) (lf 123151745286184) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 1117015861346893920) (lf 3154468903) (lf 3154468903)) (lf 8043744303020015894674) (lf 16577650871)) (node (node (lf 1237129) (lf 8412724198492798189612) (lf 1237129) (lf 1237129)) (node (lf 135802505339063) (lf 1103473178505953306) (lf 135802505339063) (lf 135802505339063)) (lf 14832738461) (lf 3178785)) (node (node (lf 10671579287) (lf 1080963973643763766) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309471) (lf 8560117987306438590472) (lf 105015911309471) (lf 105015911309471)) (lf 135805324288167) (lf 3359063))) (node (node (node (lf 13490004101) (lf 8412616103305648078876) (lf 13490004101) (lf 13490004101)) (node (lf 57728185999399) (lf 9150593976835685220424) (lf 57728185999399) (lf 57728185999399)) (node (lf 14698504387) (lf 7231952429390097743908) (lf 14698504387) (lf 14698504387)) (lf 7584210993)) (node (node (lf 1812127763) (lf 1026932871938015272) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 1103475376321282056) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 2023639) (lf 69826438225983)) (node (node (lf 85232590957989897410068490) (lf 963869282075672628) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35737953558581) (lf 1103486373316771876) (lf 35737953558581) (lf 35737953558581)) (lf 8265145767599913156766) (lf 3195179)) (node (node (lf 15100813471) (lf 8486529194683838267446) (lf 15100813471) (lf 15100813471)) (node (lf 14161584323) (lf 6789095450437302304780) (lf 14161584323) (lf 14161584323)) (lf 62129454243881) (lf 3359079)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 1116994970625966138) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 6789095454835348815892) (lf 117111747289221) (lf 117111747289221)) (lf 132506789404873)) (node (node (lf 112710479093893) (lf 918833285130780712) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 1080976069211586636) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7231952435987167510576) (lf 7449862223) (lf 7449862223)) (lf 2007219)) (node (node (lf 117110136283283) (lf 125352782102568) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 1103509461450686476) (lf 12550824083) (lf 12550824083)) (lf 1843401) (lf 3227913)) (node (node (lf 103914386186389) (lf 8412724202890844700724) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414164371814629402) (lf 1103509464403476536) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1859747) (lf 3359035))) (node (node (node (lf 1409359877) (lf 8456241163) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049378) (lf 1117010363385823296) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 126458200129730) (lf 6789149499130388987926) (lf 126458200129730) (lf 126458200129730)) (lf 130857723248842)) (node (node (lf 1187979) (lf 1035927976698888232) (lf 1187979) (lf 1187979)) (node (lf 103915460010125) (lf 1117010363788755030) (lf 103915460010125) (lf 103915460010125)) (lf 12396716473472877395984) (lf 8121147447)) (node (node (lf 12282159251) (lf 900814488306450476) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424645268) (lf 1103472078725873686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 999920078253867162) (lf 3227925)) (node (node (lf 4228128799) (lf 8264979114614571089974) (lf 4228128799) (lf 4228128799)) (node (lf 12685058205) (lf 6789140484234552836104) (lf 12685058205) (lf 12685058205)) (lf 1892455) (lf 3178833))) (node (node (node (lf 13221666949) (lf 8264961085922410414108) (lf 13221666949) (lf 13221666949)) (node (lf 15436406946) (lf 1117024657037197376) (lf 15436406946) (lf 15436406946)) (node (lf 13490495625) (lf 7231952427191074488352) (lf 13490495625) (lf 13490495625)) (lf 69826572574823)) (node (node (lf 270353) (lf 136347495432232) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 9150666049822886068324) (lf 7449468967) (lf 7449468967)) (lf 1531270608053633044) (lf 16712130793)) (node (node (lf 12416360585) (lf 1035922480751755308) (lf 12416360585) (lf 12416360585)) (node (lf 105015642841239) (lf 1103473178908606496) (lf 105015642841239) (lf 105015642841239)) (lf 69825498701911) (lf 3293473)) (node (node (lf 14966579351) (lf 8265060179407863906358) (lf 14966579351) (lf 14966579351)) (node (lf 12819284126) (lf 6051198665889813790732) (lf 12819284126) (lf 12819284126)) (lf 15504007335) (lf 3440987))) (node (node (node (lf 221195) (lf 8412724189696705167388) (lf 221195) (lf 221195)) (node (lf 57727649128485) (lf 9150611991234194735176) (lf 57727649128485) (lf 57727649128485)) (node (lf 5167996941) (lf 8560199067492894195748) (lf 5167996941) (lf 5167996941)) (lf 132507057856689)) (node (node (lf 12013707411) (lf 1008922871206674472) (lf 12013707411) (lf 12013707411)) (node (lf 16107577516) (lf 1103492968507588616) (lf 16107577516) (lf 16107577516)) (lf 16577716439) (lf 1040481)) (node (node (lf 120407194820755) (lf 1035926877187342388) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023607) (lf 1103509463061299236) (lf 66524816023607) (lf 66524816023607)) (lf 1004422578034032798) (lf 3440941)) (node (node (lf 15100813457) (lf 1116992771602710582) (lf 15100813457) (lf 15100813457)) (node (lf 1859779) (lf 8560009903114404757516) (lf 1859779) (lf 1859779)) (lf 66528037642341) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 125353654517800) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 1080973869248479296) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 8560009907512451268628) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136904835899593)) (node (node (lf 7526974222789667537028) (lf 1008905279020367912) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 1008922873220038740) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827023) (lf 7231979461982978293816) (lf 1827023) (lf 1827023)) (lf 1859795)) (node (node (lf 14295670933) (lf 1117024657037197352) (lf 14295670933) (lf 14295670933)) (node (lf 1387139475112869924) (lf 1103472078591655956) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1794139) (lf 3178765)) (node (node (lf 103914654638221) (lf 1008905281033994292) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911276699) (lf 1103503967650562116) (lf 105015911276699) (lf 105015911276699)) (lf 1603338648727339076) (lf 3309887))) (node (node (node (lf 2483134469) (lf 1117018061242564708) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049348) (lf 119855223881792) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7047028805) (lf 8560145016600784257046) (lf 7047028805) (lf 7047028805)) (lf 130857051963562)) (node (node (lf 1695883) (lf 1008908577555300392) (lf 1695883) (lf 1695883)) (node (lf 8707655931444491223180) (lf 1080983765792981082) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6107619411) (lf 7986798679)) (node (node (lf 14429905047) (lf 1035922479140831276) (lf 14429905047) (lf 14429905047)) (node (lf 31339772698647) (lf 1103486372377247766) (lf 31339772698647) (lf 31339772698647)) (lf 14832853205) (lf 3277079)) (node (node (lf 6375596059) (lf 900819985864589366) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 8560036922513145774088) (lf 35738356244535) (lf 35738356244535)) (lf 13208400238713586335782) (lf 3293521))) (node (node (node (lf 319495) (lf 837755296893321244) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 8043699260418551283784) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 8781695102167609573408) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13503584176538181550126)) (node (node (lf 11879456909) (lf 1008916274136809512) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622121) (lf 1117024657439916144) (lf 35737416622121) (lf 35737416622121)) (lf 14295802005) (lf 2007261)) (node (node (lf 1319049) (lf 8043600170231632674868) (lf 1319049) (lf 1319049)) (node (lf 135802505322647) (lf 1103489671583268896) (lf 135802505322647) (lf 135802505322647)) (lf 105785658228184424664121374) (lf 3211559)) (node (node (lf 53330676293663) (lf 8265105215404137693238) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356162593) (lf 6789068428839538032652) (lf 35738356162593) (lf 35738356162593)) (lf 9076870068535266394278) (lf 3342687))) (node (node (node (lf 1269899) (lf 8855464061865049227292) (lf 1269899) (lf 1269899)) (node (lf 31339370061833) (lf 1080973870188331080) (lf 31339370061833) (lf 31339370061833)) (node (lf 1062970472097464516) (lf 7010591501604692099110) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507124957360)) (node (node (lf 14161207443) (lf 1026938369496236072) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1103463281961631756) (lf 1466419) (lf 1466419)) (lf 15101255893) (lf 991297)) (node (node (lf 8043492070650799079562) (lf 8265042163909842763828) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 66524279119913) (lf 1103489671985922086) (lf 66524279119913) (lf 66524279119913)) (lf 15101321377) (lf 3244337)) (node (node (lf 2885984291) (lf 1008908577555349562) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 8560027917512914272268) (lf 46734412161093) (lf 46734412161093)) (lf 66527500738601) (lf 3359091)))) (node (node (node (node (lf 1335435) (lf 136348770959400) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1008918473160097856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167501956) (lf 7010591491709087449108) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1117020816129425608)) (node (node (lf 385041) (lf 1116991671687872552) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 1117009264277127252) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510207049) (lf 8191237175415384080440) (lf 6510207049) (lf 6510207049)) (lf 2040053)) (node (node (lf 7822230220957683957892) (lf 8264952087519248678956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 1103486372243030036) (lf 101716973740197) (lf 101716973740197)) (lf 1558295504352788506) (lf 3326221)) (node (node (lf 8117288054694580748428) (lf 9150620987438333214772) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 855787295844221082) (lf 5460866824533992112136) (lf 855787295844221082) (lf 855787295844221082)) (lf 1603338648727093284) (lf 3227973))) (node (node (node (lf 9463472261) (lf 1008892084880736284) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 1117015860944044096) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477237857281671176) (lf 7010483408616565243930) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 1941677)) (node (node (lf 1140957193) (lf 112155286831144) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 8855473106447699329120) (lf 3288719403) (lf 3288719403)) (lf 14430134467) (lf 16712130775)) (node (node (lf 963870386419851410) (lf 900814491930394668) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015777091763) (lf 1103509462121775126) (lf 105015777091763) (lf 105015777091763)) (lf 15101305037) (lf 3195163)) (node (node (lf 10805829787) (lf 981884780365217846) (lf 10805829787) (lf 10805829787)) (node (lf 34638576148527) (lf 7010591485112017682440) (lf 34638576148527) (lf 34638576148527)) (lf 135805726957799) (lf 3424597))) (node (node (node (lf 79791760605864921497911300) (lf 1035913683047809052) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061863) (lf 8412670170690432434248) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893214411) (lf 6789167521225479897124) (lf 13893214411) (lf 13893214411)) (lf 131957436235982)) (node (node (lf 792721505079361672) (lf 1117002666804314152) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 62126769446957) (lf 1103466580228128776) (lf 62126769446957) (lf 62126769446957)) (lf 1540295950055694418) (lf 1810621)) (node (node (lf 1269787) (lf 9150404814656219037748) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1103512761327796256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123710025162911) (lf 3326247)) (node (node (lf 87046201075363972919820304) (lf 8412724203990356328502) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5570601027) (lf 8191020978444014092300) (lf 5570601027) (lf 5570601027)) (lf 57731273498697) (lf 3424613))) (node (node (node (lf 42334217805837) (lf 94562295316520) (lf 42334217805837) (lf 42334217805837)) (node (lf 89464347826477860678582308) (lf 981896877409255500) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8707854107422429315212) (lf 8560118003799113007142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974899)) (node (node (lf 1220629) (lf 1026943867054456872) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 1103472078054785036) (lf 12282405043) (lf 12282405043)) (lf 1843415) (lf 3187075)) (node (node (lf 1286173) (lf 9150503893848021368884) (lf 1286173) (lf 1286173)) (node (lf 136901614297269) (lf 1103483075184492586) (lf 136901614297269) (lf 136901614297269)) (lf 15504023779) (lf 3375413)) (node (node (lf 11208532131) (lf 1116994970222854202) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 6789194529629104635916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129453998121) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p26170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33c61d38cf0854301e4150446980f611a204dc0750135026603a80988b4f1a842d3432b8d4a0caa196c6a506590a3603c828c996701e4659409780ea025a04ac0750129169635085a48b5b1a842d645a98d4216a22d5c6a10b55136635184d886531a94194432f8d4a0cba193c6a5064d1b4e34f86d2995f01dc657417780ee05da0bac07702e905ee03b817a99a31a946684ccd87d633326f8c043197937be15786e09b23364402d4ded80de03940c081629bd71634014419f8c7a1b820cec19f0dbe06726f4c2c3019a0f5c1714d8b8c9611da3b4c1b500ae0cec6c547438ed21d0a3cbcd610faa1e5a3d5c7990f55379e0e683cc8e7b201c39e4de580460932091c0e30245378e012841c9b7312bc3c5c6fb03c11cde071878a8e43036c39b40ad815a1c844038db89bc3070405d4a3395621bc45194ddf83fe08c26eec0db05e9376e3b382869bb3010c03549fd93fa29441e089c69baf1bbc4324dd5893202ea393c7270159374e0a283629ba3036c00c873690af359c042484990920ef442b472580a61c940564dcf8cce12aa392c0530e4935761eb81da8e4b093439283311ab91fe62d987f90fd136166c281e09b9b1724338406380a6018a6a8cd510159348e1638d228f4f20243d34dcb80f202ea6e4c053015a1c84403870b00be001411b4dc785d602ea6a9c0ad1aa604926e2c4390951370e05982ec9b8315c4257485b87ae216a6dfc33b0eb936f605982f49b7700b40424db59b6a02b26dcc7af095536de06a80ba9b6b1c94387805e8e571cac0564db38ae607726d8c053024936be198824c997715cc65d4dad8e1e1eca405c721015908de11b82428ff3202c3fc868691470ee44514dab80a6096c018805a9b5311042154da787c610aa6d2c5710ac9368e063826105821d726d0c053006610ec02e4d9f87ae0ba26cec573095d34be05886e70caa198417a475d80a635843ea875d0482003c0028d2e9ac3014c38987391ac135466a882468f2b1fbc3ca4d39815a34e40f04d9b851e0bb23b5c7d50ed51e7e3fe879e9b33080415c4d978cda0bd26b3cd6701593656100822c8e471c8c0564cbb815a12bc65d87209b27035c1764d919ae6076a6a5c1ff1a95363e02980bf010201746c6c70f0e35362e073812285070e2c1414d898dea29a26c3c07105051e4640587909b0b35543a547698fde1da26c1c7b90f321c7a6c0c1ff1aff17241274d7d81ae0aac1764d6b80ea035c1558d6a8e131c243dc4d7b8b92094a394c72901591ef640587bc9af30bec18c4d7785f60c5a6bac1c907a10e3e17e83c1071d358e02187369a83034c6b14cf385f633ca3b3c0ad1a821d9a3b2c8070ec9343e68789528eb31ff43ac4d738e961c3e3fe870e825701540568d53025535c63b982e899e70c5c679838e8f1f203c3c74d6f81720f423bac7670eea0b9238cc8090e3135b669082e49a531a1c69487da9ad7012404a4d6990121d9a6a8cd510eb11c1602b87049acf1c8440387169acb030c14b82e49ac701d401f80948e1302b4384872a8e6b1c94056470583fa090a381c0550e091bfe02a80c904ee02b439087250dfe1c0c38587351ac3016c00181229abf1c643bac8090ee9357638187350245356e0dd8d5980aa048a6abcd5301591c1638280ac9aab1ff439a4d538e6a35463fe87248e0b1c14393477b889201aa383c7070ef51e2e02a831506f6048c3c58731900e1cc26a7c0550062031c6a6c05b1a3f02b468f870a9a970d0c1264d498fde1d0a695c1c907991cde229806a8e0b1c1439b81228eab34ac3aa4d478366048a6a2c8070ea91cfe404873e9a8702b439f8d4190121c8a69fc33107a134f63a381dc9a77076c0568d399a3e1d1a0bcc07702f134de1e68d3581620bb2699c1c3079934c639b87ef0eb534be091805b1a5b1cc4695c8070e151cb6404872c9a53203c3fb4d27862a00ec10e4d258e0e1d7211bc75d015a1c1c394422f845e006411b417d80ee05f2691c1fd048105f6079817c9a4302b43b98d1f900e1c8268ec8850dd6221a68dc0b107a134660ff824c9a2f07fc1274d158a9215ea689c0b1079934463758d0f8dee24f2686c04500d5342e013822c9a1301dc0be4d0781720f32679ccf30f1d3416104820b0d39340e09b835e9a03022c2404cff90021e06405878099f71a9467d4cfd8d6e137a67dc2ff065133e60e883cc99ef08140144789901e1e2267ac6190ce133ce407877e99e31a8c1808117065133be25a84cc8f7f200c3df4ced8dba19d2675c7bb0f9b203c3e64ce981ba0bb2673c4df19cb1eec3e3c80f0f8d338e31e853908c611da35ac6b5077a0cf2670c4b30995337e101820107450a8610082a10519337627884eb01f915a61f5856899b70ea41d14793900e1e4a66cc42d0d8610aa66bc7ef0e6d33562168cd38b76171434e4cd1874e0c041934ccf816e00a2102c203040a1a72666c4910855332e3388cc9893602ea663c0f1098d331629f847c998707142b34cc1890a12b23e8c8070fa132fe29f8480997b036c035445188a201aa65dc8070f5d32e60858221005115a603d849108d115962b480b90ac932de1158223005132d62a386e09967081c14647dd90161f72658c53f0dc109562e98254901b203c4064caf81f605da656c2fd076e0e3212ac20704a932ae11e836d04fd2a1625184a71509) (q (ReplayFast.packedGroup 6 0x1a1e34387c309953c562a3847c8ce719643394c0f9826303c0c18bd69e0b3c143c24f138c863c22788c5991e1f1f843c14f0d85f20c62785c6550faa1ca2784c07b00ea11f2734c07b00ee14dc7344ce599ca1332783c4cd06323c0e3c387c49cd312ec29845b98b721a7241cc82d0de220e261fce69057530563f0859697db085c7534be997d23c0c60a818517d92fa65f48c3e9e0b1f0c2664d8d805a01746c687de98231bdc3758830906b20b437e883497d330440c38be89e0706040c18bd89e03081c1274eff9b423bf66968d5891e3012c04c48e391e2238c1fc88d49df719ec34084de9df30834107869c9def01c415f87289deb0644153809a9c770f8c71d4ef381ce354a778c07309161e92777c27b177a31fa776c25b03ea0872775c115065d3ba60e4839902e93b9e06e81c301753b9606e8ee3838a02ea770c49908613b7e14d820105192ef676f8bbd04ca31d276fc27904be09dc5db4ed98de63b6276ecedb1dba1bb43788a4e9dbb2b5c37d8a529db71bcc3758ed98dee294276bc46f08da2f6a76ac6370c7a11a2769c02d08de020a3b6c7990ed93b462e982509d9f352438e80829d9b36b42554ecb819612146a94ec98ad23b1e31e86309d8b038c0738bca9d8703e46844d5380aa354a760c05100513afe2c48ebd8d8a1a7275dc5ab0c8e192404d4eb9857e07dc14882849d6f02cc127801900d53ad633382e89d6713a4758c1c701e604fa757c4e31d5b125c218441f8922107a6abc1ad1aae04a2755c2ff075e0ca2754c39905193a9e2be85989d4b1f742cc4ea382260ca2750c53d0dc13a7e36086130da53a7625e852e9d3718e4370441f87d610b220ac4150036107a74cc04b08ea3a5e1f284169d2b1e1c18b4e938d3216aa748c30107453a3e3de87dd0b2e1a042654e8d8c2a1692745c6c706b91efe3df84ca9d130bfc1954e87881a16aa742c6c7026e0d72741c28919b53a062c0862e9cff16140144e7d8b0a160c01441ed87521b820f2c1ed03ca02ea73dc2890c6139e6144839c8a3f12d428f4d75873235d273bc073091a1e926dbc0751b6d39d600b822c9ce714e42984da987c636a2081c1db02060202738c04b012d397624b81bf09d6397429381ed0acd39be01a8055018239ac0918e6d8e621c5a735c187010139a635286a10465399e01980c904f610ec02f4e658b0e18ba731c541034d398601f80968ac3158425e852c9cbf071c07981749cbb149c6574e5b8102040c0ee4e5981b6114602284509caf06e419d8d589cab08bc1d7822f04620c0c1944e53818a00e423880849c2b18ec70a4775852207dc3ba4deb8b1e37aa728c02501de03c42198e4f8b96174434e4e4d8dba19c2725c25b1a4539261f783ed0d39391e1d783269bb701c4164838b1bb534c63aa82428ed30cec3b48d310481146e25a851a9c8b152c0ee4e4387aa3642720c1f51b561d541204e3f85fe0c9a71ec497086532962448ca50b8238ee221842c9c73121c3d24e37805a10e4238805d1c6b36340414e338c7a18d269ec7311a7938c62c085a49c4f0f341e783ab1c4d368e16381fd00e2015c39a87290eb21dac6d14e2f85961cd2716c38b05921cf43b28e2b001e0a1a715c38b036a058a714c3cf1c4f0c1c1d14e2583a23322711c5870c69388632d80ba9c3f03ac09f4e1d83ba020c081c7190e9100ee01d83150205386e1f4841a9c330cdc6a34e17858216c433286509c2b160431a4e138c7218d2708cdad0951383e6b981dc9c1b0bec1c64e0b8cc21872704c4710105381e01382329c0b049469882489c0702c41e74e0187c6105a6ffc205046137f634f86e09bf71e9469e4df987c610ca6fbc28f0131368e1208da3050d37d61c381629bdf150c3704dc58e1e017a6ddc3e308590ade31f82b485670adc36e82b28eeb0afc3ba82849b630f8c221841a832f065c04a47cb89be1f2c3434da38662367e1c383c8901f0204407871a9b3b1c3c0314d8f87c6106a6a8c63f057106660cb81990dc10fa61f483e70d390ac61588dee9a9f06dc3d24d2f80b632e66968d4690af1224255480f8e1e016a1b0cd230eb6335c6a3435986b21a541b0480b891e34ba404c06d10ad08de02b8236900f015c6a84803835a353a3fec11519710a0e03882828ff7032c6e247f7890e36723fac2c31b3d1fce0368d8e824706b409147f1835a36c23f7c1ad1b451f7e0368dba80bf014c02f405b80a6016a030c05300c10176029805c82c701bc0b1424180ae0902042c06d01090a16038828482cb01bc0b2416780de059a040c06d010111660398458848b015c122424980ae0922121c0570485091e02b8246824b0154092412780aa049a094c0550251115e039845688b701cc22d408380da020a143c071050d1176039845c8fb3200c3ef472f8ffa1cba3d2c80710151e6e40387a48f0f1e6c3c347718f361dc23b1c79b0ec51f2e3ec87ca8f871f643e147eb8fea1faa3d6c7f50f591e8e3fa87a28fc31fd43f04701901e1c023f3c80f0fcd1e663cc87f28faf1e643eb47b98f321ee23d0c7990f411f563ea87f08fdb1f543f647d38fde1f4a3c6c7ef0f191d363f7874c80272024009479d90121e723a9c8090ea51a1e3fd86868e031fdc34340138e02004a6c8c0c700a636426f9c38b036a0b241e14d2380ae348a6a3c0e700aa351a6f6c1ab1bd9) (ReplayFast.packedGroup 6 0x375c42e50478de21bf443a50458c1a1b4a821c60d20830e04369503fa01a14447f1503d8c1e19c281dc6cb1fcd3e5e06d82ec92830864440493192821bc449843f3804e006c1f9431b8f0e0c6a1f9c3f307ca3e5a81cc5ab0b4e185420b50378092025a816d02d1fff1bdc7ff50338fc61f943c387c320660c6a81ac21911a140ce34284cea0631ab4518502f86d2233a816c87d0de2218a815ca210de22a4245fc377117d40a62bf86070b4d409e1bc888ea04b0ff46704e2982ee38a2811c307078e0e72810c15906bd20be1eb86e7105d407e30085e91211407605c83cea037406437886eb1469406651b86f71571405e54b85111fcf265c3788fe6932f28a437b8a9e932726944c986ed132d269637786f913491bd637a86fb0dee1bf456146f5a02e1bd43798a3ca02f293c37c8a3ea027404c80ac6f50dee1bac5205013a01e1bc4808c6fd158d403e52986ef147d40368068fa78dee3e9a806c9a70de225ca805c01b0465402625f8028a00f078c05d5005899e13363e187e2863320043c087bd06321a142664f858c123e12801c029061e4006260869c99d712d428f8ceb09953ffe37588649ffb125433a4ffb8d3e3b727fccff90de21bf455e4ff994923fde3778a389feb1bc437b8a0e952f2b1437886fd152d2b1651286ef145126164c286f112c9294652886fb0dfa2b12528ca510dde1bb451e4a5194a21be45204ff394621bbc5154fe39fc6265c378896a9fe30fec6704c2586ce3c32610c051090108a620882290b55307e60f8c250dce30827f7c1bf01753f867f086ed0de6269a7f6ca070de227da562cac50de228f26abc0551aad3e067c084d09fd71bf47f4ca291fcf1bac5134fe58dd629227f1c6fd0dde25d27f0c9a50dd6268a7efc44108353f760e480ba9fb706fc0f84fd992e63e9e37589749e8f032c7a34eef80b23bba72dc0c11cb5376e0da8dda9f2303347c84e1d8182387261fc6d5187d0f4e16183d29d6b034475a4769859a1da2728c4991ca1332603a8cc89f0f18fc7d34037806e3e1a7a9c2651ea53cee0db8f3a9e5f1a8c7974eed80623bb2704c0c51c1139ae01a8e6a9faf190c33c4e37818a38da141c2c905051fde06787f68feb03343fa47f3805a1fca7e5c2091f953efe0288fbe88af121422b4fd583960e42751c3af1d453e8606b8fa09f1b00d47c64f6f8a8e3dba7e9c1d1079d048e02a81228fbf02fc3ef4fcf86023f3a740c63b1d01149e0e585268b7b16f47d24f1f875a3c7a755c1131d553cce01f8f329b231bf46c84fd1892e138c6d44fcf874e0e725f6c5e117d93f3601180170465065e06a81969f970d041284fc983fe09427e3c5810c76169a76aced50c613f1634d835e9bef34b402e4de9852237a2173c1f504b209020ebc7b30cce0b1439a84af0956075c2358df705cd15ae24d81d10ad53f0e026811e94bf1adc35686b315a917ee2f885fa92f31b1c362842e90cf25e452f810110cd17fe2fd8a6f0bfa23622fdc5ff0bf624327e0c3fd07f6234a407c02d101d149e07d85269993034c6644e6181a639827dfc29b0b463ef610082309f7714d47dcc4bb0a5d3ede062848910113ed634e83e91f67162c014445787ba11b422b4fb18b823d12407c0bf101d3ebe01e84370b2a10027a8c3ad1ea13eb61c186d29f5718f42c684610c5d3ea6176864505e93bee2a083b11df5390e0d78e429f4f0a2415a4fa58d221a2c34b8fa39a0a093a7d0c29f1f3f012c04a4f9d803610aa7cdc547034d3e460c38f909f3312d42654f8f896a3e3a70ec0351c390e46294817685430e441504f97845a16aa7cac3311ae9040e0c380c102053e4e23584169f230a5c0404f8f8f7a132a7c6c1870182020a70ec1871c393e2e34b84d89f130cc409447ef86761fba7c3c29701093e162bf85a49f0715543eb873a8e131c242564f818f8a1e1c18e4f7f8192098416087a51aa61c2c001805a846f07f411b4f7d863a3dee787859e8e0b0b1c3824e4184b6390277dc6450dc116ce77d85b29c1f383c6d54f798afe169a7acc6a51eb13dde1668dbe9eeb1cc46ac4f7388c618ba7b8c33b059a355a7b7c64b012612027b6c3ab07993bce0d98ef29ed708646bb4f6988d610727b3c03300ba10043ce870c9ecb15f42cb4f63896633f27b0c6490dc13a9e3e18ce09d2b3a547534f5f85f208642be8ea70d7234a21ffc79d07fd3d7636086d29eb70e9c3704f59875e32d27abc29b05d93d5629d86e09ea7098412d8c609ea319241138e93064d30fe36c8c3e9e9f006412643d387a6097c1744f4d9a5a04a27a5c53b034d3d260fa82cf04853d1e2548dc59b8a1eca3cfc79f0f513d1624c842c9e8711d47a0c3e508d13cfe06e857703e134ee0d783d51a75149e2938d089e7b0eac65a4f3b8a32059a79cc05503761ca279bc5290ad13cd607b84ed027d3cce069806a9e63093c00f80ba9e5f12e4783c6c70d3919f633e867f1e0d3cb62a0857a9d570df47554f2b87f63a3a78ec57f1e393a5e2d385a500a23a5a794c305021e0cb2793c403081600a26f1c0171bc53c9610b82db05313c8e025809a9c4701ec03c8e229d2b3a543f24f218d7a18443694f1f80ea01e43248227057534c6698805e990f321c604829319213c5e29f8f169e3b182c2d24f1b842e167a78cc6bd0da53c4e29f8f129e2f01ec03a863d08f9))) (q (ReplayFast.packedGroup 6 0x190408d90290c0e41a432082ab0cf13d4e1f18d1c9e5332dc68e8f52936b1b14184869c832f26d4794411b8c82046c147819720d3364c33c4f53821a0ca2539c02f00b922ee4ba8d771401157e45e855d86ea2232263ca730bd623820cbc11b051e364c32086a1032e0ebc87a4197a026065c2838e98832f046c1478641202619d42a085a100961a843708197098e1bac2a0811b051e15ec24d854900960fd403a8f53004e141c20b808b0176157c2ae901b1fce1bc425a8f99145e292c84687ba898f19048098675098e3852452c8b311760edc46844c7a0ca150408d828f00961a8432086e1032e15ec24d85490b42176403a8f530046009c2838417011602ec2af855d098e3be435388a50f9220043668a9f155e12cc26f48a580ea012c20b808b017615741fa87bd20363e647f348a3a0d2228c4524f538c8213924ddc9bb175e3d4c62d4f5993123d0e47c8373145d3cbe4ca89671deb0ddc46148c1918225941bc88909bcf0d7c07b869c92870c241ad411ba1fa364c08d48f18d8e400208dc641023619e23f7c5a70d320c9a272c28d0c6906460868028823743f402580750c821a842d085a312863a641f2847511e202c4059811b1e8606446f3836a832312ec47880b101aa02cc2a28ef5070a094c0c8852f0a0e13920c8c545032113961e68f330ada13943f74ef591e202c4059804b00ea379e1848f2f0a0e12ec2a2856d0a5e06460c886e09a3b0c0c182802882370ebc204811a86130c2487f47ef8fde26ec68e49438b4616842ec90fd009601d432086a11d0218d432d8f01051a083477a85471d0e022c7ac86e10176065c4a1836506d6379c36385150af6253e71290ee9287009c01190850a2a15ec2a4855d098e3be435389430dd62516378893a9287254c4a18945129e1b3425990ab19f94216809855f0af53bd61468027009623c420b80b101aa15143708ef50a8a13e4809857b0ade134c29849bba10a26ea87fc30b005141a61de83c111693dfe02b8f7e932b0dd4834411b82362652794c9ff078227226f3c35f1bce0d6a4cacf29065a0c0c0144905920a265287ec3b10c821a8487a508584da095c5da5065a10a419448d837314a543ee5e38c9104c231fa87cc4b70aa633f287bc1a7034a078c68450f58dc243ce2a0901291e723cc5134d038d8e340a78ac0931e2943c6089832e93e71a6c1ad49ad87720ef44d649bb98e63d4c5dc498393e60f044dd48f391e60dcc4c149b5877a0ee44da4cad93aa280c6568a28a1df073c1ac4bbd977a09f413c8267176543b607780f10d3943ae31f86e0a00f07a480348b1916231cc1348bb8a10b42144d350418d82410265ac53b0a5928fe1d8863f196924164828a3f06ee231a4cac995112e0de44b54ddb83fa376a874c91706e6293a873c6ab155522c6131827b17690dae1b588b0a1cb0744713495f8c7e0ec487148b19162257c4b9836d113d438e2a086e091131b2c37a436b86d62222870c6c30bad437e3dc84aaa1bb0a5c40750db8cce1c2286cc9c90de227ba623c21b04322212615c3e3085d1fbe5d78c2b18b6318463287ef188d435e2fa85f70bde237286ac8010d9924e637b86f31271434e2fb88cca17b0ff485e50d187fa40aa49fc6f1127d3c0e7818f9894ef29dc3788a16a19f360c25650cd92761bc44a950cb94f243263788a18a18f10f457150c5842e246a861c0b30add430637d8ab6a17f07ac79650bd87f6296a85dc3fb0bf23c6a753cea70f0942e624482cb0e4d3ece361869d0b1316247d950b7804e08c285ac7b90ea142ce51a837311f542c67d48676a15f360c2544d6d81a2199c1628d6ca15b190c79e50ab8f8e1ffa822c6bd2089221e10d88868fa71c9c3e985549f37023c7cd4887910e248a821c6bd208542a6360837f20891dc63b887e48b6b08f42da50a78926159a852c027098d428e7248432a14313342cf509f86ce231a84ec5a500a208b284dc11306594266059856c897f12fc34e50978d2a1b4a499c3cf073d220684b893305c2220284bc2df05ba231a84ac3f719c13a363208e8ca12715fc2d450918c8240a23d6c7ad0f81423e00c8027082d3af6350857f1d79255620385aa911322241b7837111152226444837912a940be1b588b191620d9c817436b86ea0ddc1b588a4a11b1f1c67e48c186ea0ddc460490586ea0dcc482508b861a0e72844c6a90d5e1aac4f5508781ae0bc2842c97506f22282841c39f074201e4186508180ee01e41d0507f8166159a186c30d061e00a283ec07700ea0692765c0731d9541ee05982f0916322c41b989c8a0f31bec4e05077870a057283ac6091e3141ce10a8316a0e3175c837c49908553ed6014830d1f6902560238094a0db19140f6494184362502835c04701ae0252834c3791125408e183902301da0e8a833c699073941961ba837711a1418e320857f0c0e1692830ca2300fe24f282fc6c30d3941762839012a0b71b147da50598a6e12ec028804d09b10fce32083f2a0af086c10c887e9a03151c6804ceb87fa33aa0c9c1930575415625a83fb0995414e53c86ef14cd414656886f1148d3a3e1fe8e8ea0470c1c1d1902302ed413e1ba88c89c5305dc71483a0a09b3ffc43e504b8dee288a443c219110d3c162598f049cff16b42d384111cfd412617c8316a08f0c1c362835e9baf3c14786485da08e) (q (ReplayFast.packedGroup 6 0xc402e47798e9a1de2895c0e7024944a60738164a0e7124c2948f4099ff1ab430083770d9a33fc8395127835a076a892c2070b86093a891c51702ed448677c828c9a730b0c69c511b84da016a88cc02d00b934861628d211d6935b624482971ad936160d68d851ab11e863d0871e92d7010c119822d0c921692427c36d06d225aa41fc84f107e08f443851158afe18242d35113840e0932888c49107d610ca786c63b1e1944362478656a217118c7395103890a12aa880c24b045943fe68e802902160ca2873c3a706593d761bf8f5c8d4f0df417f86a721cd43f624984688ab31a942ac50f18b0e175a7fecffd0cb618ba877c051073d439e1be90ee9b9f03446e74db580a636d284ecd0504a142362e48e3aa10b08b4779828c918b00bc0728181018e0594462805ca0b311b47d74fcb9f9610cc851802706960942107c28d041e18ba814c0f31fa93ee67c68e6d02453c362c086308a6f14dc7dc4f059e0a3c327e7c0c900bd3eee2c38e7a83b7031c0ed8d7300b93ed617d87009cf30ea473c4f9185123f3a7c7ce7b0512419a73dc63f1cf53e1e387805c9f03174c1274f71846608c47a9c3ad05fe0df41944f3f806a3e4275ac2c51d693ca631c91149e070ebc87842298c9608a2743c6471d0d33260e88cc881870ea47c34037818600da735c0c11cd5139629a84e49de70e9c88941d78eee075a405c2d1101539d602b8f709c1f070c79f4ca5890a329223dc0c71c1d11e623d86db08f139a60d691049c4710e4019805c9a1701bc7794cf3808633da65ac7c10fc23c6a642c7dd0b3d317e1d686e0941f013c20b447f80ea01ec23f498b883e11da4bfc30911e1258e0698098928b055c0d345618a7615822d6c5ad0b4e160c20b48eb8d321a441ae48c58e7e1c32374cd3302b9158665a85310ac2072c05d410da1fa043225fd08d14a5079627f9012827b1b1c25f411b94be439a086d05d02360794374813d20c643cc4628407021923160f286e9027a1904814906300a2105c01083651ea63a8a09ec6412052418c028857f0c0e0d94350836b223639d484e822d0d8a092c203801f06be0d6c838813d09da3ed41e648bf84563ca2374c6e920260ebc32086a121c5157645f83790ab922fe4b0837711791ba60f2906521e6046c32090130dd232fc66283f50dd607ac2bd84ff0a921bc44798a4b145e12cc2318cfd0dc63e3c3e446e9a026079483290f30dd122ee37590648dd31bac47981eb09fe1bc4374480d92fe0dcc47546e994963e0451784b319c21eec3e38d1519f91b9645f89628dc742cc4c546a783fe340a2d9c96906ee2312086c6412052388c642810d196d156617f8ebe89cb156474e41e58c821a8480983f3190a07921f9c3ab21c5079682e81e52026190435090e3075e0eac08d83f3197e33141fa846309ca2a7c4a9891b134e283c55c821521fd139637b8a2911763c0c51b43f3a026190435090e3075643cc1f991110b021904272841f210913962d58e3b0b4d0796879811b0c8213940f2840d09010796272811b21e6404c0f286410d42438c1d783ab0dd61b8c2d986f11432292c2f688ce8b6712ec3509059045a081435385810c823654318864d0406084c80686f1149627fc3748d770dca0f043c1877f13921fac3e385b28dc739a42c086a10b56169c20484130bb2251480686f1149627fc62f86b11aee1e0c3bf87eb0f8e1ba437186e50782272418485b39e0e16cc51746e99aee1dfc3c7880d19e638340af82811f7618c42a4864d0dd1079632086a121c60ebc1d585812206443403c85ab223244440f2857b09ee135c2b781cb033913962c090130236190427285ab197e404c32086a121c60eac8428213075e43cc08d910d1a161bac3788f81944e28641fb8a209a170ebc8068fe71f0203fc89044e5a026190435090e3075e0eac08d83f509ca331423186eb201a1bc449d8a2713fe317c87f8a3489cb404c32086a121c60ebc1d590f302360fcc685910122161394890c1eb033a14a42bd51158cb218c2886d1031dbe4452800c6c3200132162c086412052181c32c90850c6232cc8704c5f92e608544674bfd990a317c14b8bfca217160427290398c8216ac0279038873f01ec88641e9875e044c0f481a6834b07441cf410d875e05ac08681a4a07319048859038924b0ef41dc8924a23f0c2478350e1a1c233322f4c6010bd2245245dc97511a224f410a88ba9e0f12f4783511da1c210aa88dc6412235443e2c086412052196476f863087e7190435086e10b0219041d583af221e13942d383f30cda40e431880190519446e8318d0b2051440688a911122021392339c6410c0e19ca685c0511a16105a88cc5810c8216ac2d3866d1d020f9488bcdc308d1382601c8e08a22b42148889100a13b1a64101909ca2270c0419451118c82196c7fe8e80a21f3b7c3208581210a18c43368e969ceb008c73a510d87ca00a2885c3e50b551396320858109ca00640139038a2130494883c00b0f4944160718124a207160432086310c6a196c880c3f308d143fe7818d76a1eb0fc4234411b8236418c80981eb1d5e3cb24a7c94f0add430e05890c2933f244c1b9899e9e530ebc79450ef849e340a855c4970859423650783b713dd42162c086410c6a0804272506986f20dbc459416982d214ba08dc11b0c821a841d590f48237) (ReplayFast.packedGroup 6 0x1b5c3cd8b930922125c21485c908ee2de45bd8b7708da115c21c8a550aa629728c1c6a10d3e1a9453788df043225ea5c9cd450e62096c72b89471e921c141988b931aea2e128aac5af16822ce471185c90e162cc46a2825b1e91452e32290218932111c3384aef9b5a0172576c501086500f617580170ef6005c01286a10d4600f420d844d0d461a8401e8de308d6005c012841b23062bbc1759181025e2b7419880e1003a1914330867122762bc424381bb1ab21cec3dc84ab018a2b64049814d22a900f65779181025e2b7419886a50d423f3457180e1003a008c322828f15da00f48108af30ce2165489d8af10376356439987190ea6394c56c829f15ce07dc10f825d1f022b92810d181025e008c344868f2296183c1279020a2974604350869f0c3e04bc344868f2295460e5779181025e1a84344868f0d3e10d441d861f229717248104aefa30204bc56e83310d4a1a847e68ae301c21a7c5708aef086a20ec30f866d035a35642d78af50e7234942e48ae5059e07d41244aef95c2033c8c0833105d603843308aef01d603b40848add15be06cc6ac873b0f72460c8a58af0a3031a7c35283852301452e084914b01d6033c00e86890d1e1a7c35284ab090602ec0e8815306ba46061b58ae8a297009400b86a10d4611ac20e809715da11c456c4aef95c2033c35082eb002e009400e86a30c8a19848c291810cda2bd424491870f6212ac235841d15da11b42388aef15b2124c8a58096a30f2b6c345828f0e3239ac56c829f0c61461656d8ae10dae15ec57887f70ae61ecc6aa869f0d4a241400b91850ef62ba28c2c6a50d3e0e14198812f0246056c56e5183890e009400b86a10d461fdc255846b012e107457e847116ad460600e868f0d1a332c0e781cb01f94556347868d22aa07040df80fca2ff360c2554b5988de061c5ac51558a1e07c246ac6450ce245548a6483d907a23528aac6a30d42105436b86d90c8a01440489154a2fb3c0468b82baa2f7123c4015179828e0d7a8bbc69f0d4a0e141b58b8e987f009c00d8c3e907710d417586450ce220ec21b843915e6056c0358b8f0036262426d906e907710d441d8f3321f62e6421e8aeca1f7012c8a6483b8c8a19c421a86d70d421b6435182eb1076105487d915588fa18ac15d483b886a1b5c36c86a517322c2421e8aed22aa01ac0ad815716d201045c48b5704e6069c5908315030e20ea87dc6d70d421a8c20a805108fa0f9420d50f18d7a19648784cdb99b631a463f825b178d336e66d826904ba2eba66dcc5b04ea2ed262ec253222630f25dbcbb718ba09f45d54bb784e209cc5db4bbd99b607241ce48b1977a22c487d49af87720ef44d748458dde21128baca6922e71bf437788d0a0bf03e40ba4a69918e1bc44834a0393aa280c1db8a28940b28144ed83b71461222e4459057119125f64be86f112c1153e2a78a1b0dfa29a22a7c6f10dde28522a1ce97082913f660884fc897312e482f44df86fa3a2223fc54f09bd10363238543081a11fa00ac015003e08ca41ac643207913f627e8835016e00842898503085545c6164870289fb02dc010883909fa14342154f098c8e3c228b7c0af05e945b65e7859517b514c62b685350a6145ae7d48670a2d3060c0ee516789ae106a8b2c07900ee0ea41d04e9180f201dc1d38e909cff191c73f5163883e11f2188c027004a0c428b0c6470b4937f63228dfc9f17150c2068f8b1d0d3f761d4829f1fba0e8a8afc07900f638528aec2890752030c15d80d7012d08c66688ef3009a08c28adc6db0ce11dc61b2869f0d4a0dac09b85011e66057214cc2990ee216727a1c0e30376049277ac1ff1f01223e1fe888e9c0f1bac51849898d3e263c4c489959e860dd477a49898d3e1a944c4899512cd263e34f81e4928f07d412d8244923f225c4c78217123d25060288e07083523fe4a08947042a23fa8acc683062d455e063805ca2ab1a9435080430466080411786d90daa3ccc6f882b8a2a71b6436a844b0e423ccc15c4a958d421a8c3528a9511de08644c04d298afa34a42cb515188ea10728a7c0cb1c4521a634f86a30d4a29844bd810110d1453635086a31b1d452e80380bb039631d28a4c69f202522363788aae907b2234080883c9a430344690423185120a2c11845b58d7216d28a3c37f1d3d451663f8c35067632628a1c4e319994506023809aa27f0c0c193513d8c92169a4bfc97f005144ee24d8ee4a273126c2498e64834b072c0d2505b8612416a89bc23d05fa0cf20efc57303bd44d602980c9057e1c9a794c6db0dba068a673c5350a8205da3cfc3dd08b21e7c2004963807e258a631cce10966339a1c6c3c105fa0e3261ec5871e51179e63185e7030a30f2899c6591cc931d636c86d70341318e0c385e697d70b3412349f38d2627ca4e2ca4d13f60f044e24be7817e017a569cbe717d62b4c648825718fd2fae5f5826f04ba31ca5f5cc6104c6316a5f3cbe704f209cc1338c5897cf2b4c12c826b18e92b4e6318c5d04be31a2567cacf1686061c57d4acf830a060457e45e797d606045f345e38bc6179c48689170bb6244a564c90d113e086c44245fd842a085c4cc45e38bfa2b2448585e312112b262ee85ef122117f62f585f70bfa2b222f3cad3159e179c5654ad38bc217cc56951318bf22b3a88dc031223544be13d8062a25b)))) (q (q (ReplayFast.packedGroup 6 0x17438687191ca6191436c821305761a843518b21083a2c8a3aac17f00da061c0ac8b59159e3f547748b5b16aa121c0de862b0f4a0b445af449d8d421a8c3228b891716107620a862b089a19c20b1c399079903ae6a2870b1b5502b634f86a1086a20ec30f866d002a0a3c06580ad01d61a7c350861f006236ac02d82710b921a7c3528b75070a054c0a4815906622c645988e6f169d03ae21c84350d421a8c147870b0e1a1f4438c87df08d6128424e846f082a2e542488569199a450c096851709b62e5c0d48554815b16bc58885c91602096c6d587551e9100563228163002a20ec3368b56802b032c0568163053630fc35086a5002a03ac3228661107a21a420e8b091c461c543dc84ab0906121c7728b0c883b19140b1883d0d421a8c028841d1b6219c220ec0ad02c61a843528051046607fc58086450dae1a8c14d8c3f083a11f4065801501d60bac3368495161e37840968ee704d22be40d48f77160d21a635086a308d621a4028841c90d32c242368b0b172621a461e8f4490d312542808c3d086520f60568163053630fc35280eb007a1a2c35182eb0c8a0a3c43483bf08e21fcc0bf8fc3164218c40c2866d16962e647ed850f107921a606586a10d46014458143bf817e36320b1c0ad15fe058c05f828f1b1a11c45b4844102c602b457f80bf0d421a8c147866111aa1054336846b16e21f7c244917e82c702b457f80bf00da191436c82bb00a61b5c350869f0d460bac14784351076187c3368b71087212245b484150b9211ac23e8b610fbe124416787171b9606a43d240ad855602b421a84391bd902b606582ab053e2d8c03880eb05d61914056817f031606545a28b1702c619b45c94163805e039403a80530ce2126489d805d1b6e37847738b6d0e1606a45978b67090e1cc439e87a502c60efc6ac40ad81960aac14f8b6300e201d40758053007a1a8c352864510ce2c5c01780ad00322e4c24c913b1f0236dc5b68b6100ba06a424382c71a3d02b606582ab053e2d8c03880eb00a61b5c35086a305d61914330809708d621a45b7866d1b622dc423b84890596124405681a91b6d21a606582ab00ea03ac01e86450cc217645a68671090e44ec5b64867808e047a41ec6a10d461a9443488670bee20f25a6c6a30d4a11ac04984ab023e1ecc58b870f14e52bee02586a10d462bea258c46d1c8a1ec43d3845881d703ac06380bf169a35f457e40eb8d421a7c32280eb096210d441d866d0c3e2de41558deda1f62da25bcc43500a61b5c35086a3051e2d5c5b48b71082a11ac23e91430b9236c45b68b61059e2bfc0158fb703622d325abc68b053618c2581cf691b1912c6075803d0d461a9414784b116f22c0c5ab8b090fe605fc0c38fc316412c0e14d8c3f0d421a8c1478051083a11ac5818d8d15f92c0e35086a500a208cc0ff81f30d460a6c61f841d08d600f41478ded1f8636345818b0115ee0b1c017805d0e163dbe3b282849bdb1a843518c3f083a11ac36b86d9051e05fc0d187f3160237b43d9870f00c609a46d88b0e9bdb19843fb84ab161a120c0e5812c96f31a8c3528b4d16d22bfc3f9817f030e2c5c5b5c04f023d2bee1f29150896303ac1558b6900962d3401e86a10d461a9433084b100ba00bc58b811f01260f8c20e44b18e2a1ee43fb8fd116d903ae147866107ea00cc5bc80eb055610e402e870f0e2a1ecc2588e4516d512c6155805d0e161cf414f8b63007a1a8c35286610f721fdc5b68afb0ad211ac7b78091096212ac08f8fd50ae2122458b8b4516e237b42b5838b16cd2bee28b8529168a06ac35186a500ba23143858b170e7a011c08f817f02ca039c0a08b2e81d70a3c5bc803307ea00f436b86d90d461a943228661090203ac57f8439053630fc02e87150f721fdc5868b930936391458584690a2e14a457d81a3035623147e18af69c8b11b48814b938d1618c2075c28f087200cc0754b7b8e1a1c647294b7980662d346be843915fa03ae0758e5294bb1b9c52e47f1859e09a46e4412d8d421b6435282eb0c8a371c6e58075002a0aea075cf870e3500f6096815300461a24347812d01d61a9434f803d06d62de41af455f8a1e404a23dc6a504e2157c8c1403d807a032c09680eb166a00f4350847b003a371c0a68b530906038401280170d3e1a8c330914b08362e2471184390e161c5439887b90fe212bc26d85710a2911ee05c812d01d603b45a486a50d423f345b2803d004611ec0e88b8d17262dec5c44b93804a005c35086a31fbd2dee01e801d004604b407586a50d423f345b280ed169211ec7738b53018e2cd40d980e1004a388c38587110e621da4092818309b62c14219829f18791da60d98cd71a921d340928e4502c911ee59a86890d1e0d745c3824d16ea096c0fa8768825b008c23d868f0d1a04b407e81c90d121a9434f803d00b206fc0ae838506c62de6127864514ab3e046e6447b807a1a943508fcd00461a7c52a812f02860524079836b049a2d4c5a48b65163a2dd40c081ab0aea11ea52ac6a50d423f3401e801d1b8e032c01280170c8a198452a902109061a84351841b16d210e471187150f7212ac236849116d52956347868d01fa0384350803d003a371c0658025002e1a8c322914b0836295424c867094ab1a8434f866d0c3e455452a870b1b56388c2e48b7694ab1a7c350861f0b5e) (q (ReplayFast.packedGroup 6 0x1a3c34582ab053e0844344869f0d4a19141c283630ce2191400a82ab01d20a7c01e8499025a072401f8add15ce2bcc56f825d06c100fe03a86d7007e3ccc0a78445005231d41f584771cc103a657180ad88923cca01dc0ad002a1a24347835f00764602056c0ad053e19b41bd8015020e054c0744107807e454a074cadd15ce2b6c0d68071019e12240718702815b19b400a8af50077114c7994015807a1a7c3528015015a0a7c01d8385066203a41a18345020e031c10e866d03f239041bdc2c7059e2e120fcc0c700a62dcc59881f916fa01c40d68cd72171087608380c700761a9434f838501d20d141a18331015a0a7c00a8031007a0a3c41d912d0e161c343988d450ea607e47208947014e0b3c12d85af03ea348c10f8b33170604a42ca8b8509b62e0424c8df883f31a8c3528b310246351c58c8b47031a219a083c03b0d4a1a7c1c280e9068607e419880ad053e00545a88b4f058e032c72040e983f21a9434f803b070a0cc400a80310292054c0748b55162a2cb40dc80e31ab2335c388810710762d7413a8060820f07e401d86a50d3e05240748b2d02a62c540718b55037210741c283310cda032c5af848903c503a620e80710076052405680150062014c06380e9166e06bc16481070cda2d0424487350e1e0174711843521f62ce2083c41d007605240748b37059206bc063801503ee01c40568031051e20ec59f912d04ea1c2c3868db50eca1d4c2418283043e04b4595859503962ce459e8afb09162cea074c0c7002a10740fb80710d4a1a7c01d838502a60cc41b28031051e06b41bd8b1f020e0b24589847b10762c9c89682750e161c3440187650e621d4c2418d871ab204a410e821f025a0e240748d790b26072c3bf8b2509ba1c0223dc07100a619b459484890e4635a4142437b818e005434786890d4a1a7c01d838502920d8c19880310d420dec091441d8d1e1a24352869f00760e140a4836302a607e419880ad053e005401886a116662c6c5a88123018e0dee66b871100ba10d441d85c90c3d07e60ac803a83c701c48b8410783ee0cc46a387330e7235a46928283163e0d0c7258b18807700f4056803b053e0bac08381430d4a1a7c1b580750dae1a2434786d90d1a0d740e180bb03c6383c6998e2908ca14b20f1c1c30316389a083c6a50d4600f4056803b020e0a7c00a828f16fe07dc58e81f902fe062c0f18b4901ca389c5c382830e8638aa0fcc03b028602b401d829f16fe01d400a82eb0cc22cd40fb807100a60a3c06581f903e23f6c0d481c503862d245c68b87090e0b243b3828283f3014c2b88577171a121c1bd870b0f5e07e423584ac86f72e340dd80710f4a0b241658b87172212647734107832a219a01dc0ad002a00f435186a5007615c420e810716a60dec58e80c7166a219c0d6817f012607746b981f8820f00ec36b80ad053e00f4344868f0d3e1a8c352836b0af6041c4338141031a43941ae41078dae00ec2bd86a50d3e0dac02c815d0266041a20ec05901fe05741bdc03b0dae15ec0e78107892e04b201dc03b16a6031c00a80ad053e2dfc0fb810704ea2e3c3368b9106f61c2c8968e23086a43ec5c4437b85960a3c7b741f98d421a8c8968e23086a10545c4410780762d4c0638015015a0a7c5bf81f700ea00c41758645051e016c38687110e2a1d4c3a687b9043e0dec083817f03f206345a481ab1b2207720fcc03116a6031c02d87150f72016434f86a302ba31d40e3841d171207e41fe8feb1529107635086a30cc2105421a844d0fee332c5c6437b8cc211ac0fc8b8915f62e2c24284ab086a43ea0fcc6610b2a2e3c3368b910872215a083c68b1ce22e242ca8b8f0cda18c201dc0ad00b200f434f86a30d4a19141b5803b10ce05743b881330a2a4084096403b8d4a1a7c1b58331120a005413880ad053e00c402c828f02fe00ec0ae818d020e2d0c59680cb1a5d041e1388031020e2cac0d58d90820f06b46c8403b84e200c434f86a3028204dc28a843500c21c2c3868d450e5a1d4c0838b1b1a4e003c01d4107866209c401881f71a46349c58c8b1506a6390c58f40ad802a00c410986d905d6191415d80ad01960174385873106f6041c0fc8b0508f609c4065803100ba1c543dc870d0e5a107457e814d02862bdc57c80e30075107606580790cc21fdc7218b0d160e07446e58ccb0906124c22684ab161611b458441f98d3e1a940fc410786f6032c05680150062017438587310d3e1a9408381f9870a0cc40a98af702b22bf4091814915f1041e1bd80cb015a0054018805d0e2a1ee438687530e5a191436c8213057600f436b86890d1e1a7c352828f0cc22c141b5847b04e207e41fa8e4509022c2c0838af70c5619c4307917d03f705041af41078d421a946938315001e2264447810683f305fc34f86a30d4a2c245b58af71a4e0c544c4800f03f607e4083889f09661ab4343437b819602b400a803100ba1c443c6870d0e321c2c6a286450db2084c15d869f0d4a0a3c6c687f31ca611ac237817f0eaa12741b5847b04e20cc441e841d062a0dec37b889e907b1a9434f836b0662191436c8213057600f4351811f009e2e5431586711736183c8be8b77059e0b9a3aac0ad051e1fcc0658015006201746c6870b0c8a1b6410982bb00a600f43aa8153083b02b414780cb1b1a11bc23580150062) (ReplayFast.packedGroup 6 0x136c0138b17893210ca58ac2cb17c60afc5ea85d315d51dee0e6813e82b305645e6406781b6093c3bd8be100860114849815b008a2f6c021916d179e2f5c1398067086e2362589c3ad19f52c4606e8de0961b12141ee845896170fac03d8af70c9a198c5f085c90b7a3c041299111223e3b223adc75b0eb2335c39a800b1ab12c1e21a843b085a0f8c5ed4b0587ae0782581c1b900aa0cec580873502561d6400782489603002c0068e0495fb06b40d78afb97920d4c5ec4af583ee0b1c12d824295d7036c5cf80dd179a02f45758bd115ea2bb41274af5817a036c5cf80dd179a2bac5e88af5049d2be66e0856c95eb02f406d8b9f01ba2f3401381ad00a602cc2168433086a136c896870b0e1e1cc44a1812917b22bc61988e0295db2bdc242848717ba2f7c155911095d701c40d682c704b639044018f770662121c5ec8fd317bd24a615f89288b9b2bdc01180f90b9a1a7447886c304a1173601185cd049d2b9e398825506620d4c0948bc895cb0b4c0ea806901bd2b862438cba95bf074431585318a6215ba56ec7b30f5e35548844adb8896172475b842c95b3036c05d417da05214a473183ab02f92b3e3c587f6878701bc052800117960f0c0ed8387152b05fc0ba4a5581ba2f3405e80b301622f6c76b8e2308721c2c38a879b0f72115c25485170ae215cc2b38bde941706bc16187a48f2b0d4c5ec834917ae05140978133066201ec24a80bb017a050c5e687950c562f4a3cac3d5035e01c416487271a761e540bf8df307862f2c1c38174928701c41648734828b05145cf80a10156120c09b833102922f5c242848917ba2f8c6d4911117b616bc2e98e2317a21c2c1328d45048d05160a28137090a12245ee8be300f60fac8888ccd14161b142e980671285282e241807b090e12245ef8be307d610ac0348e24941309c412d8bd706922f424fcc3e91d8127de57b911b00b62f3c01581ff006600a41f48bda856706b415949c586a62f424e1c0b30cbd26ce15f82c1058a2f4c5e8912517c526c63a3815b17ae26261ec81e08567051c5e4403b840e07fc1598dd101b637747d4803b1c9a0aea441cbd3179e2f541598291110524b657b8019004e082c104892c910709bc441492d8892078c215892b816601aa494c2911b3e361a493c0d10cd212ba492c157173d23567a7806a913f10d4666476d85960a143b68650911f351c5e54869888a343211bc071046d215e198883d97a635d45e547f182b62f5a293c0cd036220ea290c52117a61fc43824521892e074457b8dcb073203642938bcd035a2f24278817d1cbe3ac42908357093a448241dc6650b62098c160878d001a090c3f8c75f0f3219423c6c2c100ae1dc639487678faa1942380c5b10e021fc23a1c0a90ece1dc43a18bd88ee306f40da8bdf0a522f2a3b3c6650ad211ac2558e170faa1eda3a1c4910cca0b043a18bcb035606cc3aacbcd02862f223a1c5b1015214a45ef81bb03622f245e680f30e863ba45e987050ebe1ee43cc84af0aa219523a1c4fd200d1c06000800d1a61179e03984851b9116e60318b9e8b2b36fc5e44593a2262f4a277c14517ad13762df85b8897f110c7d8449d876202240d3447b8bce303a20ec9c514160edc4f5438993d229241db8a0886f70dec4e183c113f10dee1de83b913610d8e4e283bd077226ca0f1c4e703c50d861b0892712560f0449e4361924a24a41db892c855713ac2778d048507065c25f421d93820f044fb41f996d211c457f41e389c21a7201dc03b0ba64444280841e831f063c370416987522ef20a7ca2710c604044b9412d89ea1a72091c53b02d1040e2a38476815b11c42368bdc807718e401d403d81963714722403b9f02082c31a4015802a00ec01e8ae102b200f400a8ae900762b848c086a10d121a3c34f864502860d7c1ae81c3025a262426d821d01d2408430f8670807b00ec34f86a5007a0e141b580ac807b056c01e40ad82ae2d4a01ec6890d1e1b64175864508923ccc0358019028e0d7c7c08dcd22f900ee00a803b066246040a886a50d3e00ec198836b070a2c74147803d160a00548c080ad028e2cd2056ce6b0e3635540c380350d3e1a8c0d68e691cb6136c2b884490a2900f601d8331002a02b201dc1d5002a0a3c01d8103029e460456e80cf035a00f40ae8adb068639bc071812315d62b64399829f055635a45738ae303ee078c1418483090e2b7c09681cb15e100f600a814f02062b748c0803b007a1a2434786d905d619140a9835d043a45f412781f9004e120c576842c843b092c52a41f9835a033c35186a500ea0a7c433818d15ce05fc56f807101ce351c3818d5505961d2c57a81dd1c4a15cc578414f80760bac322877b003229541274103807600541478147230205240a0835315d22b6c57583d5035e053c5718d7d020e2b640158102829f1a7c3528315117625ca074c49901d1041e35086a503fe08ca074cf810ba6009c219403b802a00ec57286890d1e1a7c352815b16ea45e41b5403b83aa005436b8645007603a48c08133026e04b408384970af5041e34f86a320421452074c147007500fe3779064807700ec00a828f007e03a456e8ad91cde054c56d40e98076056c01fc0150d121a3c34f86a5051e0d7c1b59181160a2cd47378151163900ee0ea80150d121a3c01d803f06be02b60569180807f))) (q (q (ReplayFast.packedGroup 6 0x4d45e681c1173e02945ec81cd179207445ef857303923b145e5801117a211240ad8bd7066e38646c2873907b234945ea8df1179e07d412c8244814b04cc01d81c1173e029409a8bcd00222f4402b81a9059a1c9c3a683a51792073c5ef857315c219840f084eb81620f5c17a8bd4874b00445e88057026602940d482cd0e6a1d6419d8249001e1c0a052c13300222f4405c807300de02945ee8bcb07d6071c0e48bc917b22c0c26d844908550706099801117a20704037800100162f2c0e381c917922f646fb8e56838304d45e6813300222f440d481c117c209a41398bdf0ae6018c38887150e9a1ee4567423f8df61fda0e0c135179a04cc0088bd1017207045f185c11c762f6c11f82cd058e2f645e981d10c562f7c71180ad0ae6384211fc0b903822f8c2e08e3b17b604cc0088bd100ae06a411dc7350e1e388a0e0c13300222f4402b81a901720b3c39a870f1c4601745ed800307c6110c21584db1aa604e62748bc8826b04cc0088bd1035207040df81c309d62f22099c0cb019e04ca01dc5af00762e7c2248157179a00445e880b9085a10c420f83e307da136c5ee847900e63b5c09a8bc91cea2f640e481d1179614cc5ef851914ad00ee2d780b90076195421683e302722f6a01dc01117a20b3411f823b17b20e9401d413980222f4402b81a90066388c09c870b047a1cc43d2806f00162f2c6ac81c7179119560088bd10352111c2208be117b609a4155803317c636d4038862580e62f4c3158bdc89d72f645e58ec5059a0cec3cb4453866e1fc21e2c48f09162f8c5ee83eb1f610e966968062827300445e88057035235340378bcb038e072409c42ab84d20b3c380427380222f440d481cf03a22f247bb8bd8827316545ec4121887a0482099c92517990496064911a807707340e4888f17910046008803b173e04cc155403b807600440e08bcd018e014c0e78bdf039a2f6413981a900b61c3c092911317a6121c4a141258266004201dc011016a2bdc0188033179e2f6c0ff824f049a1b141a8813913f10046008812517c20aac1988157179a00ec5f18bc900aa09cc0d4892d049e019c36285cf17aa03341628665074a2f5c44183d902520ba43838738874b2f8c1628157179a03341988273035202e457b834306822f64724869d07ae1fd43b987931cee0f145ee86e717be13ac58d8525085618942b28569088a32fa092c92d1afd00ee7c082730162006410581ff002201ac2298501089e220c5f085a922da23da008cbc9173e00ec0088bc88243121c6da403b979a070c5ec81c517be06fc5e5803b049e09347c085af06622f8c6a3848f05a21ce439287d50192202a01dcbcd03862f640df8bcb04e608241038bd3074a0e2c0f388b70dfa22d2008cb9f04e6031c01d8be31f0207fc1038bcf17a600c402d870b0e261cc4383812117b200446f48820824306a40e48b191d8a049201dcb9f018e09cc0d4848900762c94000800300621c0c5e782c5059604845ea865517a52c96139803b018e06a4592805b00163bf2592c05304e606a4063803b1a5e35345e582d103922f62504c031179d220e26d80b9016211247ce806a855724b4126427384e6220c1554273849a006405882ab00d607fc1398bce9107220c2e4824b17c2019c5ea82790fe1220e0588d17049e2f3c00c806b04e7114c5f082730fe10aae0d48b9f164a345c1278f0104a62f3c4418bd3066228241388be300e20b2c5e48bd706860aac5e68aed019606fc7628702964b2c845cf80b104ea09f413d8bcf17ae2f5468c8d1706920d0c5e48011179a33a417a829b1879220e5e7827504da20865f0882117a9136629e84d89017202c5ea403b866202c4126911304a607fc5e98bcf00e20b2c592888300762e7a592c33104a62f6419a8bd702b60044590c5c917c10aae0088be105560cc46bd42ab80222f845cf80c717b202e457b8121179e09b41388bd517ae20845f182d10b92093c7808fcb17a6136c155807117be123c6ab48218162365a3cbc06f0e0504860088d8117c100465cf812117c6004413a8ef5179d00460908be300220cc42e98252802304845f18b9f018e06a405c8797179e00c402d870b0e1a1cc43ce81291ab2136c00885d31b5244445ed905917b91e5e0908ef517c504865cf80c717b206a459081211796072c5ef86e710422f54332827b0f2e1fd419887771a321c3c88d8bce90432e7c06381211796072c5ef848f164206a405a805315ee208413a827d179e2f5c0ff8d191a2e0cc41a583410b9e1a7407d89f917b6368477f91070e1520865ef848f10420cc468c8bcf1007200c591d11300e22f4a410cbd917be1b9c24780c7035235843ea880b0b5e345c4108803179d1e5e06383d704f61e5c1e241d385360bc2090c1d50242057c0e9806f164202e43268b9f15ee2c8c013820b03fe081c1558bcf086609d42ea88031a0a123458d8bdc96472c845cf84890e4b039c03781a90e492c865cf809f05960b441628bd317b22f5410381cd03922f245e58655179e00c413a8daf1a5d195668c83c71dbd154616782690906125c248865517be2f7421e80cb0bce15442574b1f8046073457b820b04120d4c3bd8f3502592c760658db49107070c0e88bcd22f62f7a01dc20703fe162c00c806b0b9211145f085a922da00ec17688829637149476a4b198ba6) (ReplayFast.packedGroup 6 0x9945eb83451c0508d61ab83ce826303f45e8813301e62f2c24b849109322f7c0db8bdd090601bc00380570e561eac39a870f1d0204c428c849717bd04c62418025002e117422d83dd08d62f6c20c8435088a110c5cf8be104d2018a096c13101ee03d457b8e4f025906d6008826304d22f5456c8b9e825b00940988235026204cc0798bcb01fa2f4401280f501ee04b40da8d4901c22bdc5ef823b17ba3cec1c58bd30c521a7427a8b1684772f2c02b862b1bb62f4a096caf7046a2f7c2458bdd162e189c096423589e22c5a0dac131026603cc5e581b501fa2f4402b806f01ee03d40038af70e4e121c5ef848517ba13c47279110826304cc5f18235026203cc5e5806f000e06d407e8bd100ae08ec39587ab0e521f5401283b517be13cc2d88be1222210bc5ee84430a32115c5ed44f38dce001c88643b5804a38f211dc0f501e6123c2468bdf17ba3374888423597c603f45e8805701e608d434886c3091216bc5f18bcb036a0ed40378007004a005c01187290e4e1f546a4874d0cae1b9c5ef823b092644e431b86dd0c7e420c146423b836a038400e8011017615bc2b685170ae207bc0b38bcd0772078211ac0f701ea2bdc2c3869c81fb04bc6f2409f8b9e175434e4007800e2bdc07e8bdd046a2f8c168809f17b108d601280231da2174c313830b09e5027e0038023049a03f45ee849105962f4c31680070156029c04f80e1004a005c57b833106160d4c1aa88f10d3a2f2421584c51ab210d42b4873b161611ac86f40fd800e008c22a823b061615445ec8353046a03f45f182cb17a60a3431f8e65049d03f601285d3162e13042e680fc8aa30c2c003802515ee0b441648be317a6174c31484f391e22c5a11ac38704760cc400380a701c20d4c5e48235173e3564399873f09e6126424b8be317be0b2c79d8bd307322f2a279c007004a007400880bb038201a45f185d3085908d6053823b000e0d4c5e4833101c20d0c6ac8cd70e223bcc1aa830b08aa008c11a84299f022f8a11ac007002e008c32682cb1d022f4c14485bd046a282211dcde5000f2f441638bd3059a2f642148399004a007400b830d04760b3c5f1802300222bdc314800717be1544260900309e603f22a8cadf098a15ba003cbd1058e2f4c1678be30c562f741668bd908520e645e5838705822f54008801d04762b645cf8ee7179a02ac05380e1004a15cc28c8f3b0e821d1438787ab0fae11742aa800709b641bc21a915688532f4400882cd079a2f6211dcbd1059e12645f1420b80a6121c099823a8243048457b82090416078a090c0270866444458b842f092e2f745f1807308522f44223820717a60b2c0ff8bcf17be04cc5f08449173e09d40188121037606f45e48b1f17b110a6039849717be10d409981f300ae0b3c2238be10cc603ac5cf8157179a108e0d88ae081d716c4167826904861d7c3dc87990aa1007e2c585af0c9a009c011801900222bdc099801f179204fc79a84290d86108c77c82051a0a44745e98bcf17a21c845cf80eb15e9007e24481330b5e01543cb801f17a2081c2e48bd317c201c416586630ee1007e3cb813303e6007c00882cf0fe201c40398bd317ba08042488bcf15b22e7c12d80eb04851fc61678055091204cc0f980110e6a1d64124833b079e2f623cbc01f037606b40dc8bdf179a2f6424b8ee68eab015402b89c517911c960dc870f00aa04cc4a18bd30e16002c3d282cd17a2174c78040e98372015409987010b7a1c2c38787310252356426d800b0caa03a45f145bd82662bdc7118bdb07d2017421a843d17c216f42e481e3085d1c060dc80550266000400180311ab22f3c6aa8d170ba62f8c32ac48905a21cd2312c2611f9d13ae1eb8d38893f1264229c01109fa2b621e2c2c1019a06b40fa82430eae34943ce83c517be121c79c82370c490f1624c84e31d5e450c7e8842b0b822f745ed83db20b22f821d2c1bb03621d52142c2cb05090ace00880ba84bb091412e8be104e7006c3908bd507d62f7403984851366055c5e680cd1d5e0acc2e085c917c62f440ad866700ae2f5c3d283d904be35c212ec24507d60f8c5ed801b08f202b421b815b17ae32f45ea827911a5091624b84e30855070600882c5014b2b645ea403b84ba098c5e78df117a900460d4801117a204cc01d8435014a2e7c0ab8bcd03822f7c0e781d103962f245ec8bcb1d8a0b3419d806f0e06122424f848517c636145ee84eb0cb2107a0e0c0a5173e055c5e68573090e04cc0088bd100ae06a40e08bc9039a071c5ec8bcb059a01bc393874d03c20f5427741c1890e02945cf8157179a00ec21a813300222f4405c81c103922f64166833b074a16bc218841f09b62f740398d56838302945cf87f100222f4401d8435014a2e7c0e082c117aa37c45e781f51796055c5e68573090e06a405c83371c32096439c873b1a4a1f5c12285af0862107c26d8bdd0a3215520e0cbcb00de3b1424380a5173e04cc0088bd10352114c38140a5807610d4099801117a202e421c843d17b62f8471d8da91fa216bc2e084db09d22f7c5f18bc9078a0b3c5818d0b17b207245e5403b826600445e8803b0912121c2428be317be2f740e781d103960fac5e48bd917960cec0528b9f04e6351c1348cd717c21c4425f81359c462f6a052c03b090a2f742438bdf0892450a01dc1330076)) (q (ReplayFast.packedGroup 6 0x12640e0c4fd056500ee12e8be1007616c45e885af014b24b4127403b84ba2f8405280b309222f740e08bd5007610846f88d0d17b611e476b909322da10dc52c403b8c9a029412e8be10cc607045ea8279089200ec75b8bd084f3055c5e6849717be15cc12e8279122224048ad857a84f312445ee80b304ba2f842108df11a1a45b423c8ed72126239a0e0c0a509222f740398157179a125c5ef81b10ae609745f086630266120c059864d05a60b1433b81c11222206c21087091a1a3b5a0e0c2d3016609745f0826304de2f445e7834508423762052c25d17c213f40038af7014a114c5ea826304de09e45e88bcf17ae010c0ff802907c60fb41f7896b063e027c34e82510d8e3f2a052c4fd002202940e08bd1125a055c5e682e717b206bc1eb848904ba2f8433282d30c9a19dc40e881b1a410b9e12e8be10cca0b4c3268157179a093433b8afd06861d542448bd7103a0f6469041c183822f7c247825d17c213f40ab8bcd0022149c05241c184ba2f8427e81c102ae2f3417380a9035e06ac5ec8bcb0cc61482173c25d17c2114c5ea80d1091220ea139c0d102ae2f3417483d909dd09760998157179a051c5e481ad00aa0b9c5ea89b304ba2f8c22585c11f62107c1398bdd17be3bc42b989b084bb056c225848905ce2f544d9813302ae2f340a38bc9035a01545eb83d904ba2f7c2b983490e9e1d1c38387a51d6a01c4005825f17a636145e8833122250b9e0ab8bcd0266051c5e481ad00aa036c24f8be30912112c0ad8df100d62f5c5e7801b15b62f4419b82cf0eb60b9a1a4c0d1131105f65e68011036206ac5ef8bcb092605f42948566868b2f5433480d1049e07fc1038bcf17a609bc3ba424784162f7c0998af71a2e2f3c0188247093212445f18bdd02422f8421e82750cc6017c01e870b17b61cc41f18441085e136c27484e109ce2f2468281bb1f120942090c1211afd091e09d80111e61082e24b8fd10416138c7578bdb08664444223803300422f745f0824717aa09ec334803c848f004409d80ba847712245f18485090e2f745ef85d309c64442105c435087a082c5f0423584fa09c45f08bcf0b86345a105c5c91d5d04ee1298d17179e00c406e8bcd00a602f457e813517ae09c402d870f049e3c045768bd312862bac57d413586620d241a1834b06822f240748bd8826309840688d9c82572f240dc8594824f16042d540fd87c612fa033c24d06a62f241a18bd7069a093c36283310b5e001c57b8f811afe392404f8be317c2019c24484fd0cc62e7c014827d005604cc21e85bd1a5e1c4c38a8bcb0fda1ee430184ab0b2211ac07e8bdb015a1244295846881fb1104269841481c314a42b7400781fa2f2400380e117a20cec5ec833100220f3a070c131000d0286034825d013b121c5ef401d87322f4a003c01d092e2f7c07e8bc9090606ec09980e1000e12445ee80730e050076012801d085602742718bde813b04cc012801d085a16bc21584c109b603f45e4800701c22bdc0dd8487025601bc5808bcb17a203e404f401d886a027466b871108922e7c0508bd1003a2f540688e23225e2f6c07dd08d17c10076011813b003902862248b9f013a335c38887391a4a10d4003812701f62f54050801c81f710d400380fb04d22f84221813481f703ec02f412784c2189407dc0050481027621a80fd179208d404e80a9037606b40d9801d17be2f345e58bd502ae03e407d8b9f04162f44130823b01fa2f2407084db024d08ee00e8bd5000e00940088af7086616bc727824717c61d7c33387b915f108d607e8bc901c2356200ec0fd1792001c0708025003a004457b80bb15b202f406e8b9f179a06b46ac870319ae01bc00087111796017407c80fb086a10f466a8be08417007400880bb01fa2f240118af7037606b40d98bdf179a2f2c72e80f9013e093a09dc489085104c60118dae825b125c2488bdf0a322f7207ec0f3179603dc07a8025003a004457b80fd17a204c405d80bd047608d45f1812d17ba04ec5e68b1117aa082c0db8bdf09e210cc21584350e86334c5f0420b803a004409880bb02762f3411a8be316222f543338489017a03f45e880f3179601bc105878c827708d45f1848901e62f2c0d5820b046a2f8c00e8011026202ec05e80fd17a2015c03780070e521f5409d8656841704b45ee823517c604c407e8bd101e62f2c03780f5000e00942d785b1222210b45f08cdd1c76112c5ef8bdb04162e7a09dc0f3179606ac0378007003a004409880bb017a03f45e880570e561ee40968bdd046a2f8c07a8025027616bc3279111085a337421a87f717bd04ee07e8bd100ae03cc5e5806f000e00740088131017602f439487d5025a2f7411a8be3047603dc07a802515ee08dc5e9862d0ca21a7433184f517c21714219412d846a2f8c246801d002204c405d80bd025a2f6407e8bd100ae03cc5e5806f01ea001c0708345027633741e88bdf070e06dc6a18f3a868b08d45f1848d08aa08ec00e8011026202ec05e812d17b203f45e880f3179603dc00380e1004a10cc2d7838b0a622f7a11ac011025a2f6407b80f5004a2bdc11a869d079e04ec1a24235802204b411a8bd88717015c03781b7100e1c9c1988d4907a20d5e1c38f3a868b161c58b423b803a004409880bb025a2f6407e8bd101ee03d40128af7036a2f8466a844b173e) (ReplayFast.packedGroup 6 0x2b602b801f00762e7c06e813502b90296030800b00020cc402b8bc90372007c05e803b173e10e477e805c80c3015c5e481b9003e02f401d8b9f00a61e9438580a5015a2f545ed80611cce09b45f08d81179d02b602b8bc9037200ec5cf801f017a0cc405980af000e2bdc0528bd50dfe2f5c1a0834b015a2f3c018826d1b6a10f407d40ad83fe27e2052c01f017a00ec5cf805300ae2f240dc87351aaa0cc4003801101ba04ec5e686c5026a351c0748bd717960c1c54a8d3a813b0cc402b8bc917b206e400f80bd016600ec5cf80531eee39041348261179e2f845ea800f80f21e9439a87030e161d640078e2304922f6c2d78e3a80f3007c02b8bc9017a00ec5cf807100162f4c6ac8fbf19ae2f6c3888e2280af13a40038011027e0514198801f017a02cc01d8b9f00a6050c6d48149179a2f6c5eb80df0872388c52a870b0e1e2f743c98d45222233340be85af088e2f8413e805717b20f545f583c317a219543ca8be280af001c008814917ae00ec5cf813f028a007c0598da90286037c52a8bdd199a111c5f0827d02fa2f6c05e8e230e16351421c833106a62f4469182ab17a618ac5f1401f803e070424b83a517bd007e0528bd300f2027400f805717a20b0401d8b9f01a2014c00880ad0e6a01cc5ee8491017502b60528bd300f2004405d875900762e7c029801f01a2027402b8bd1058212445ee80730e461cfc13080a517a600440568bd9079e0f341988387073209045e5800f025a059a056c01f00ae2f4416080d100762e7c029849117ba098424b8bdf1de21dcc24c8be30cce0f4c3fa815917ad029604e801f00ae2f44160803b173e09840688053002201c40fe82371dee1cd42d7876b0faa1c3c0308bdb07c602947a28be30cce348414386530772368c5ec40a580762e7c00f805717a210d40984061806610e403040a1835a2f3204ec48717be007c02b8bd10582034401d8b9f04c202740958bd9091212145f18bdd00f6389204ec0070022051409f84f10139015e00f82d30022015c5f084fd01760d1401d8b9f17c210f400f866904f60b4c2e984210cee237202bc5c90241007e01d8b9f17aa007c5f0805717a2172412340578022028402b84850271015e5ea801f17c2015c6cb8be280af2f5402b80a517a60b1c099803b173e014c07581fd015903ae0528bd303fa2f5402b801f17c202a46cb82f505da2f8c330828f0ed902860528bd303fa0b1c01d8b9f014209945eb813317aa015c0298483092e12645ef8be3015a05240dd8bc8815b01c439587290f321dac32882850cc20a3c17840a580762e7c050825b179e3d5c5ea40a197aa015c00880a5179e02b45e987050eae35a405080eb02732f7403d80ba81d702945e780ad17a62f5402b87050eae35a4050801f17c2004422a80bb103216ec2e08636814307f45ea8499014102b65ea801f17c200ec5cf80111b96074c7df84910cc22f6c5ee803d806610e401e40a597aa015c01d8b9f002202943858d4515ea3d245e98be30932372a052c03b173e04cc6d540a197c6366c1424057803e2f846cb8be300ae2f442d780a1083e2f742468073059e00ec5cf8053002204cc0528dcb05da125c14d8bdf179e096c01883a51a990296099801f17c2365c5f1805717a216bc050841f17ba123403982cf00762e7c5e981fd014a2f6c1f18e3b085e42ac6e18bdf051e0a143b58f39027102962468033087202b41ee879f0962164470540a1803e111c5f040578b5e028200fc03b173e007c2d7805701d5028601d8247173d015e00f84fd002216c46ea8be2803f13f401d8b9f000e004457b8279003e09a413a827d00ae2f445e78bd7017634640ff834b1a960d044fc8bdb08762f6c5ec8be3092e12442108bdf08f202b452e401f84f22f8c27e8011003e2f4405080ba803f029413c8be309fa004405d8483000e125c248842508422f7c5ee825d0056333c125801e84bb01cc01d8b9f002210f4331813300a62bdc030803d0e261c543878bdb0fda1ee430187f7095616445e6846b082a134c04f8143179206ec6da865505962f645e9834d072a0f22052c03b173e0294075c24717a1029613c8be3002202846e58bd302661c146a2870b00762e7c583803b0b710286167803b173e04cc24b849117be2f74331843d0bce03ac0db81bd03fa2f2c5ec8bd307323b7c0fa8bce80af00ec5cf826904ea2f4468b8bce8077028401d80a517a100ee12e8be100762f8c24f8bd5056619a402b8bcf04de055c5e682e50f6e1c1c3fa8bd90f661d6416081f515e2090202bc0a104ba2f8401d8be3093e2f54159866901a212640ab8bcd1a2e2f4402b82c104c60b943db870704e62f240d68069083e10c45ee84db090a2b72172c0a104ba2f8401d8be3093e2f54159866901a2126417280690859028612e8be100762f8c24f8bd50cd2034427e80070b5e174c5e882c104c602843bb877d0eb21ee412181f303ea2f3c021802905cb0f8c1f58bdb17ba10dc72240a181422f4c01d8be3093e2f5412e8be10ba62f4413182c10ba216bc159866901a213f40ab8bcd000e2bdc174827305ca0f645e4828f15ca2f5c17383c5179d0b9e02182011b2a00a418f8e48814300ec5f1849f17aa09745f085d317a2098c16085af056619a40688157179a1c143ac877704e62f240d680a1046d0ace01d8be304f3))))) (q (q (q (ReplayFast.packedGroup 6 0x5660ac85db0bca23620b1ccdb04ce2eda0acc8db0be224220a4ccdb176e099412c8bb0828b18f47b9413b804e0a3209cc219015a0c7209acbb90872323a01cc0390182060c7678164826718fc14483a9057504c63218cb0825b19647dd412b9d4a1d82094c3ad1a3a0cb2090c3fd0b2d03ee32c883481d70bfc1be8115065503a617f837d1d0902b6787859a81530bfc1be8d02814b1b2c80d40a399a2344a050c6450cf1027603d84931dc501e60e590a680cf1a4c34d835c80af1a847b0403b8d4a317a018c6490b5500ae31f82890c69007e014858f051600762318e328023192c78a400f8d321a441ad400d890e06f43d24007819e38e2002c65f092a18d2001c0050662003c5e880571792000c00f8d19179e2c542c940058076001400f80df001e2f4400180571792007c03c8bd9000e2f4c58a801c800f01e45ec800f17a2003402b8bc900762e7c002801f017a001c008820700ce2f2c697802b00622f3c6a5829b210901e600f800f17a2003402b8bc900762e7c00180ab014e02f4168870117c6016c38587251ee9019e1cc8ee91d52342429d849c801f000c00882cd058e2f645e9800f02c62f2a007c0571792003c5eb833700060b1c5e9801f05822f54006803b173e02f470c8d2f19ae00cc018871117b62f3c0318fbf087a2f82007c06700ae2f2401d8b9f000a007c05e800f179e36ac38687530062000c1668bd905822f541638bd3001a001c00882ef051e0a74776831300f202741988d2f17960e647748f4b1a110276368838480f300ec5cf801f017a003c5e78dab0e1a1d4c00182c117aa0b345ec806705de0a3c0fa800d0062087c5f0916d1c06015c5e4803b173e007c05e800f179e36ac3858d450e62000c1668bd9014e02cc57b8331068e0cfc094894707d2136c2d7843280cf00ec5cf8005179a007c05e800f179e36ac38a87b900060b1c5e982cd17b20b3c5f182c117aa02ac059801115ee19843368be10c5210f43fb84af17be15c47e9856b0ada0cfc783400f80060b345ec82c117aa0b1c5e982cf17c6007c0068057179200ec5cf80bd00223b7c14d839905de2f2c3368be1079e10f41988cb900c50036001801f016602bc01d8b9f001a2f4416082cf058e06d412d8bd517c62f4c5f08bcf0cda0a6c177400d800602ac01d8b9f001a2f6416182d117aa2f8c0528135046a2f5a006c03b00f22e7a002c003003e00ec5cf80dd17aa0b041618bd117b20034007826d000a2f3a006c01f01ba2f5400182c317b20afc5e982c517c60b045e880a7003e02f405980af00762e7c0038af70ba609541a683552146136c4fb8ae70e15000e00680030152015c5e4801f017a02cc057803b173e12245f18487090a08ec5ef8bdd17a20fac7e98bd91eee06d45f084471f61003600180a900ae2f2400f80bd016602bc01d8b9f066208ec5e88489090a2f8c5ee83eb0eba06d45f085c1097e10cc5ed84db1e9a388a002c1ff00762e7c1a18bd704ee019c5ea400380762e7c006800517a2000c03cc00f06862f5c13b827117aa00765e781ff00cd003e01d8b9f04a634645e782751641002e18090e68007015c5e480030142000c006800517a2002c1a6801f00ae2f240dd8bdf03662f2c01d8b9f15ee082c72e809e8017000c056870b0eca015c5e481b3179600340028bd1001601e45ea80111aea2f4c04e81f71251000e006800517a2002c02b8bc9003e02f401d8b9f00a6353400180310e062f3c1988d188017015c5e4801f017a00ec5cf801100e201bc051800100162f4c5e5805b07321c2c3988d3f1ab10016007800d00ae2f2400880e9000a06cc0dd8bcb17be02b43858d451fa60cc41e68d23003902b600f8057179206ec5ef80bd00762e7c7118fd117b500160568bd5001e015c5e4801f017a02cc01d8b9f00a61e9439a8d4d1efe1c2c3ac800509b6018c12184350b5e10c2074c0571792007c05e803b173e01c403780a317a62f2c7ca875c815b003c00680571792007c05e803b173e03745e681ad0eba0cc403c807100de20f203cc0571792007c06e8bcd035a02f4059803b173e014c6a680030066354c5ed806189b636a2007c00d00ae2f2400f80bd016602bc01d8b9f00a609840da825b17aa2f845e780dd179a06b403087a50e16003a030c0571792007c06e8bcd035a01c4037885700f1003e00f80bd016600ec5cf8e2317b6168c0288db109f236a2006c0571792007c05e80b300762e7c0298bd9037200345ea806117a20cec7bb82691c822f840078bce80c3015c5e4803b173e007c0068bd501ba2f340308bd91a322f3c40180a580762e7c68c8bcf0062007c09d8057179206e405e805304ea09348898be104122f4c2e389430e1e16f2006c06100762e7c006826d04c202b45e781ff17a1003600f80bd00762e7c02b8bc917b206e40068f7717a10036030803b173e0034018809d9a322f3a006c05717922f640dc803b173e014c00f80bd1a9a01845ec8057179201c4000800d17a602745e78201015a02943858d4501d234645e840e986760902056c03b173e09841268bd0814b007c05e803b00b62e7a04ec06100ae2f245ec803b173e09b404e8bd10676204a04ecb2300c32f6404e8bd100c202945ed800700e22f4c103807317ba007c8778bcf00160cc402b8bc9037202f401d8b9f015a2f546ac8d2d2235) (q (ReplayFast.packedGroup 6 0x1b0e1449067005505ce53090bd14dd007e20c910b02e6007a35ccdeb0d391ab629c819e8733190c65f4179873205e20c8c119032119ae11386490fdd0aee1fd857d057519962f08f5e8caf17847b246378a6a3a6a2ffc0e70bfd180628b84688bff145c0b245fb8762024c32582bc8be7044c77945e5836207722eac5350af5097e12f8bac866b191401d4333866a0ccc6184337866e320a2e7c3a70261170e34e839b224116d62da85c3159617e453845c38bda178453745b591be24342ef89128b2f448431a44798afa17e42da434d8bc232aa192c46f0fbd000e00185d30b2e19dc06d916a862b23fc48f42099cc2350429f8d8a82c701dc7f740039bba055c1928209069a056c0218151065608241928f3302b6041c2cb804306a6174c1a683310b9e170c0b18003192230246118c3518a20a5c737400382c6000c18a8c4d183a30cc64a84711f71058e5b7834502c50c5613583150baa2cfc61d8c39068a11c4333847911d10c561358c1718ae199c18a889c8bab015414b826b00da0f640d68e6f184e122469040039802000c5f78bf717ca0f640d6826b0e6d170e8499041043d0c9610485c3199a174c2ea85cf02b60c940a3835d060e32cc31b43259e66010c192863f0579170e28184ff0de91566604818718a1082612685970086041c84985590856140c10f91770b9e08240f1455981662352192c6dd0ba612fc6668e64843f087c86b85ff14da1804485421f843e29d48988916843f17ec2ff85f311bd041e222804507c6165c0218107064a30ac21680b704a213e410f429185222fc2192c445008a165c021892b07c607fc27c842a83ff106c20b86471ef1041e022844500d60f8c2228045229a02bc0598309085a10ac12585cf0279010e02181ff020e1794035824d015e02cc68b85970b9e0c941f18309027a10aa192c6c5015e010c2ac85c305fe0c9472482788b870df42e18f708ca7194c50b86f31431194e37b86fb14e9182e30584ac8c9f190c33a44938a4a124c87a462d816a3a441e641d78912075a314c3a90739189e5178a530aa628d2312c2db05c2254224fc6ad093d182e6c18084827b04f44bf436f8c160dbc517837111850dbe1b7836d11f1185637988cc8c1722a44ec83791379179668b81ff089e182c2ac804302a2056c2f282ff0499182e0348d62898b0bfc1be835c89871a7426284c30051156602182330afe25aa1f8c3f10ab117962f283290dba3c72301c84710860dcc43145f1a1d2268a2f3c80d144117960ff8ddf04660eb419445db949e1bb452942df922e221416f88ce8b9b29148698a4e8b8f122433384ae8b8733ec36e85a48b7b037417945b989aa331a2dac7e10f461fac2cd843f04b616da24ac02b092a39ea2d8c441083d169e1d482891aa1165e56d85c9004e093a2b1c06f1a9d13c60e4839720bd12e627884b910b115362be82190ac5152e2a6854b14c516563518dee8b2706c40dd8c28866f0cdc61b458f874a228410b82191245162e2c381e28adb01c415f87348ad711f47cf84768ac717842cd456186e63daa157c22907620a9c1578ebb1d3238ca2a8c0371abe3592298c0d91bb114ae3058f7889df03142774527804a006c08f4521850230f227ac0510b4636c2279c9cb0dd62722278c4b910910b8e06682e30ef2078225cc4b909e221920cbc6eb032d13c61e0884a89df11bc2428808898316ec71d44bf89fe140c80944b987720edc42a44b18dde288a1c4cc8d0cce326a166c375204d0b2616682c918e10dee1bd838881eb03d43bd449f8d5e1aa44ed449d8a0e142c809449b825e416a19fc1ab067d12660d588c488bb1a8c25c445380e244d2064c0c9225d112e2448dce887718e47fe438b84c20e2a219c46d16190c46345831083ef19040fb4429853e421a212c60d21e1108605f911887a700b45f3411b8d96046a0e0c64319e906260c481c0878b18ec71843c38c7244ca0ebc0cd03ad0c2e1858de6876b120c65243a58626221a1c5c2d31ddd046e354811a870f17d480f434b9f0644121a4cccd08f90d1e6ea862e83e302e40f843458922107c66684e1013e335488e40798a5201e21a1c04d19ed0cfe0609168836706cc895433b8d263f1218fc1bd0dce3c2a188c6910d3206d213dc57d0bba09ea174c5f90d7615f4173c23d0b6d0b9635c9136859f16142d342858c820a1213dc27b19c10b1e1d88dfc857709ec7f842b3999a362a0f6c64b03d90aae2be85b485370ff413d9024850f1a8c75042858c2a19e213ec53f0af509ee60a87c084f30df487f811519f509d6514810110c9048e2b084650176158c0914273809e459a137c3111c9109b67d1835e84d324fc49742678c7a3cf2093c63b024d098e10d87dd0f0245642cc401d803a1a5c885425d839e15b212ac22f046619146cc42499bd6384a0b1cc1918922fdc6168c6f08de3ee20a4c1630291090e227841483471bac48c416d848607440d183cd02da126c2b784ff0ad5091e0d681dc83473db40d142438a7615042b542418cd61b8211dc5c304a5082e2ee8e9483fb07f410588e6846f01f41498bfc846b3924215421f8046009c8478e7f0835082e47181fd07ee2362103c04f1c3507f67e088e283ef18542d341f581e240220e9c0ed02ed070607681bf02ed06e60238096836b3924217417d9d260cb20b3c9ad1379) (ReplayFast.packedGroup 6 0x16ac1288ad51e4608f45fd42119092084482e892f04750d2e31c8659207908ee375849f0d8e123c3b98fe70dee24b2108c117123a049c7e385d910920fd4375849f0d9a20043de8fe70dee33845184117822e008c31283c11db9083e0dd834a822f189449f9141022e0f2c14184d5041e24a447b8bf2841f21f45488953128a01fc5f94117822e24fc31281150b12083c375848f1dba18e432c8c3d07860a04889903d0e9e43842ec8790841f1a94093863b1f8e14ac11d908f07d208441cf85bf041d045e08b893e823b123c4dd811c927f189419583cb20ba135449f8283202624a4287841502e631aa494c9450de2233c494893a928b2b448628952927f0d94497cedd187a1d8c14085d90c1e1d3c3c8c49f0dd61b344008791195a3cac3b9492d8e0a288a495c28d1e191b26378891a8c4b404c36486a50a1e06d216fc62505bd248e058907e8c4b18945278625124524a610b8a46924b042c08a8028903b0ebc181881c92470b7449d491f84a23f2489f48fb82c223ea48ed15f077a049a3f8c2231cfa1fc2349c3af065a18f42a383af0d4a1a6c34a8699060a236c2cb808f08c643da208c6470d32347420885aa8a5f1a4c2974917a1a23f9a474c51114a105ce47481729227244c37d86fd1575244e51c86f91489244640580470265003e316800e8c63388431848bfa186253a297cd2b19f214ba2cac3fd1a510ede31e8594843b0edc4d7821c8423160410888be90bb14ec761481b94020bf44e5412187fa4014090439d873a0f3c1ce81c9074519c6770867088272fa442e43c1851a30f21dec41310350ee61dc83c1077a27c21dcc9a9077226e241dc4111075242e6448c6b052a302a09dc58d027623621dbca0714820edc4f2490992c625120b3ca0502ce0f044d689f491ff292c3788ad491db1bac86448e991d223b454d48f98ee6414247bd02d0de224ec03f8a2091e3280c4c183b9077a26aa476c3f707f62a22474c3f907f629ea252ca850949239e31e8cbe91b70c0468e813b11b5238e7a2841f0ed9236e34c8d1d11b3118471942bd9e660cbc15e80411979235635f86d28b7716ec0f148d3883e3d14740445d8b0e1172252ca7514b612945334885910a17e44a548c58ade15ea11dd11304763c32461cca108e2302245fc127073e385245dc0050c6118ce318863300f637aa45bc04f0835174e2e98ee08e8b1d1482948b5a16e106a450c5c5046909de7248ccf0469099613b827104ca31623fcc0c703c112de25b87f8911f223c21e84371781223e5e384391941221e3f387ba91071284546487390e61bb443a486d87f642847f848598dd623b242bcebf0b1226d2094c3ad02523c7c1138f51064e045441d42298d02133a094c2270c960cb4094869912a904a61138f1f065a04a434c822882fb33bc7cc80ff07ea05f2425c50f0219102e1138f1f075a3d44193840308163472424c6eb091d211e2878742907b141c80a483b880e3472361c793196e1b0a41ac219209119fe18b867f0d99208668e8326903b088c84d481b8812347219ac53506691dd61308c8c8b8f415c4458217123916d63758a22881b1a943ba410f9d0e10340878f8a870f0e1c2da40d181a2171a0efc0cf03bd1b0e3c98e7e82f307240bc45b987521b0a1f3c3e70b711e4e2c1879281eb0d3c07a434587d60d1240cc0531a991da60738768902701d47ee44bd84024212091c4bd024508de1698236901b033450540078362001a405c63f22b9077e0d881de900f42048454119917e04622f4c6eb0bd1200e3228286884f109c68e44d5a1223b721f4c69d07d21354507466b99c221b220ec3ad0cd50d8e1b1841c8ffb1a6418183050fe33c9c74645eb8bd617742fb88ca82330ebc723832f023234723f7c1910659123e83488d106e2272a18fc48f063d1ede259847e8f5b1bdc3d5c6eb139511ce3d684728f3f045c005477f81da24ca35ac77f0f121ad23ccc6f114c51e5e098901285732284377889682d30ea43228169056a0ae43478efb206d1e562c485d68f27101c8b0435d811a11f207bc0f706b91e36125835a8efb401c0d3477b8afe0f8c8384779829a15ea263c4c71db51dde2a98c6283471bcc0d1410f8b0616140874775875e438a2f4c6f720c23ffa263d0150a1e131a154c6a11fae14fc7e382a91d35131e26385d90ec5131e37585e9098d07c605981f08ee71bdc7f247718a6a1b8237fd04f113117ae52185eb11911b1e36386fe80cf019c7d146ff921e17ac56646c78bba17dc48a4387870e1bfc1c386c68edb083c31946978d2e14b23b5c0b121311d8e31c86590ce1157e365855e8ec3374c1ad475f8d9622ea33cc6d50cf11d76375811d8dee2342087c11d021d1d6e1f1906e8eb3190c338475783a202ea0bdc0ed02f5043e08780288eab0eb417f8f5306fa1ff4193475387523e3a3a7c74321951d163758d888e871bac37b8a1a807714fc01d473f8cba02ea024c2b9040a0124119473b9c92335239cc2f904151b1e3638a6a8e6f045c26f47358e6a11bc2368c048e6b32742388c068e533c3c2a6434d842e2fb416d87e50ec60d322e7c6a50b9d1c962a083ab1d3500ee325803a8d0f12cc35b857d0d0d1c8635283af1d351c1674790d48e031a9417f82348dff17dc2ee88da8d8f17ac46c440f88aa33aa202c0232149007e202840f003d))) (q (q (ReplayFast.packedGroup 6 0x1b2c2af8edb02061bac37b87431fce28c4526808d04f505ae085804d05fe1a9435381f51f6504ee799806b008a120204dc09b123104ae182837506f2226a081c3f10785024e68b835e811f0de444a408d87f60fe450e40118d960234081801f0762164400880150f2d0046008846108be01ec04983b10c7a151c2fd812b011e0952095c3b10442064419e408d811a17dc3ae408d8206007c2c890150256164436581030abe18f400f9015081a0e1409d83cb041608bc28386cd1002023413183610122319209dc13b0c7a118c1e188e2825742fc0f585070a1e3c4c31e854707560fcc0b5812b03421a3c345816f01160694710408f8a8e023c6104103803e040c04983b1111216440f585070a1e0682081c8890a1e16442838f1709fe007c0f5863d0206068c1d7812b11b622d41dc41a3803e18f4444850f0b2213fc081850704920eac0d1424983d604ac6c741a18c7a151c66284811cc6118445b4103999a040a0b5c16b021206820b7cfab1d8e0a2c014412b82223e6a061c5730629024637583a48057009c805401f90921b2c76e86cb003e1a9401580910dd61bdc3ae87ad202600ec098812b01f6030a095c93d042e29340a2857d047a1f6c095827f0fce0b4c155864d19d9051652688d117da24f2061cc3d0786161c32c86a50b9e0a341818344803f1b2c76e801f012317742fa802b0dd61bdc3a180fb1499007e00f8eda80eb0ea414480c302660ef403a8091061a201c80e832c803f1b2c809801f00561b2c2c8853f003a05140b79089049212fc28282570c9a406c37586f7149a206c518857d096d0926015801f02de0074365901b1fce403437586f70f5a12d44688665149905be31e8659187a19d400a829d026105161d4828920da1a3c1ce408d90021ef4046898520aa25f2046c98d0de225a200ecf130a7e18f4231814519c611f4025808d055a0a9c33a801d049205bc71042578c3e1d6200fc6cb003e404a105c6af0f59007e12b85050056095c1db83b31e2614fc31e8591003e1bac1908659078630f433a845f072634d4674845d1189007e25d801f19c50516325853908c61ab4346868b0a5a39cc0a281cb06ba3882015c5910055026e377890280571b2c809820b005617bc2fa85f7080d00ae28387ad0d5e1bac24786cb0e0a3f9a00bc0c3002e005431b4017802e202c34c801b0055002e0fb87730136002c2da837910b1002e80a86eb0136002c143873704e90a1e37b86eb01360d9400584c70d9609d471f84ff1fce28c446883ad07fa409465a893c84eb1b2c832409b8136082e37b85b4802f04cc4058e831cf2030c1968017039205dc67384950ab6119434b411780fe3c9204dc11700161bdc375875d06fa043407583ad013617a449e821717e1045e365905d098e1bac3658fa70dee3f9c13a83fd11a208647be400b8eba002c1b887ac80171bdc2da86f70f561d742fb86cb0dd6002c189821905f20fa41c28c6904161e0c3f0859f07f21d0c76e860f1499002e365875d0dd621943d586af12ea3b74809800b0a1e286a005c6390bee10d41fc800b075a0a1c3828a28801720c40fb86cb20c2045c49e800b0f3e085c8a0841517e9101e37b86cb0bd617341a588bc86431b2c37b87ad201a2934190893c8557178415543e986d220d21e0c36710690ef62c688d887730ebc84d4169816205a219ed07d0ef90abe2c082ae863f0b4418f4335819e108a166c2cd0bcd00e60d58038865b035c409432184361ce2015c02b092a11a218cc3fd0b3d0b9e16290da83ef0b9c2c086cb03ed0c16465837712dd0b3616686e485f70bec1bc837510210bee411837710290b9e41e82e7001e1d7a173c00f098e095e365900d1fce095c7ff42e38dee25c41bb861483471b2c37586f31fc224e432981a3155a283417d8cfe857b05444844257820219f418c86cc84230314305417d85860f5c171411d87722a3a08dcc6518ee095c646403183ce07bc710400f801e3c7c08d8699006204742038410823b046c17f800f1e3e1a6401883bd1db61ff489e86a121221a6c34a909d0c920eb40be832120720af4740866d0dd604720bec6cb2026003c1d6832f06ca3b6c19a86eb1db64244365811b05fe422426386cd10021ef40078f1f0d3200c41de8649075a08440be901a84231bdc514411b801e0eb41938153065904361be8e3e801f1b2c350800f075e044c8af800b065a207408d869b0d2a0c140938fc70c761a4c793810d0b2e1884370853b125619747a041f79dba04360fb810c82370ebc34c85830b0a1fba007c00f21223b6a007c2110d96046c00781f71db9046e37586cb04220df426f800f05ce38fc19e81e50d96404c08d83f50dbe1de42a486f71452318c518439f9b8619d2007c5850b060df426f89251f4a003a19ec73704210b9e2d485ab0c821882108c2110477002c0a98cd084231b2c8af8117021e131c09383f50dd61bdc3ae87ad1dba3f9c247881b0d5e42443668a4d100220143ff823d0f7a1fac3c4833d09961a041738362822f0794108823b022e417449488f70de20f0448b8a46822f045c34c8edd0ffa19048488c2b0b5508ee108887d1522254c03f823b15a225141cf8a9f07fa0f061e5828317e63c8c635439f94a6141c808423b8422045c181869910fa2a444a9807f123627bc1e5828314a61bec56b86412122) (ReplayFast.packedGroup 6 0x79651d86ef14990696394856082f717842be85b682631704770412b890a11b43fd410f872e3b0a07bc0b91b5103a67798cdf046502d605882f4811f228c452403f8dfa234201cd113073900c645e86f111c100160188039000a18b4074400580620014047851122be00fa047d013011e1b140188039016e0d947908700811f00c405b80b5007218b417f80af06ca3cc41ad86c1202500fe40b882b06f220da01cc031007e144417d827a806312fc08786c5007215fc04782ff0d4a00c4848906300a2088c26183651d7a27e41f3830b01ee3bcc021827e80730014047810f006242a4098403186ca043c362803100723b72018cedd0a2200c2087c08f02560794087822b034a05ea0c8c64103cd05ee0478365025605ec76e86410322079a0d2c17b0216143c3f886f4822b173c809410f834a143c0f28365011e04ac0c8810f02f638fc36e8737022a16b40f38620821f023c1b28e3f0dbe1b74095800f03ca05ec0878115021639f42d583f520261de42a480ff1fce07bc0fd87bb09a107ee3e386f1155e3d8c56a41ef854e28ba0f2c12b011e0bfc1b281a506521b740c8850f03ca079e2188ee1073d07960bd8edc834b05ec8094191875a089c71f417b8256023c8a388e8826304c40bd90508257001409588f882f70de47f24131921e1bac486412b8a2204c2047c03f0a1e001401f851102f6023c2bf81910c92069483186070552141c2a183c2811f00fc27f81a5007e144413881fb049e079409586b7000a05ec350819120ca023c83681e703de0b341fb8d1518c507be13886b703ca023c350827d0a923a6c157828b0731023e29f8535059a023c1fb877683cf00fc0f38191000a14440bd8649079a07bc1b2814311d60d647808630834b00fc28881a50dda4192127c507007d05ee1278274807f05ec01f890483f73cbc7ac41e5918223ca047c08f0dc504ae095899f1495069617185f081ef03dc34e41918ebe0642047c5b306ea023a0c8c191053a0794288884b1db906460f284ff034a079414e81910a1e07ea0d2c1e509fe06920c8c19103c906960f285110556143c1388f590c060ab428382cd11e6419484a87bb201a23fc0d287c721f215242ea90b2855b3d64301827d0a0e152447981a5896640340d288fe85570a740f285111dba07bc1768641050a3b8433a42a794be318a14ec1e5000a144413a428b87ea318a13ac90d13320dcc52342718aba237c4bd8373143109a62c088ba849f1bfc1bc837712d907ee36290630c0e42443bd8051220107960bd9012834b33f40808ce482f70d940988e9f14a104c60028ff8811b0c4461585a480731824369403192260016002808d007220e2002c26909fe001401c81311db9001600282690072023410985070a1e06947f3400584ea0d947448e3f075a1b7c6688eab04d200e4046859103f6001412780310a5e05041ac40318dbe05ec146802704e20794145865b00610a2e36e876d222e33b20f2c6df03ca1de445f90c305da33b2138c5e30c360b7c1778ad31886210c47d88b8849f0d9413a80eb1d12042c6f58e3f0dba444431a4031917e1de2002c27501d60d94744810b1bd638fc1d686dd0e6e3aac1348039011a16447808355049e18cc01380050062143c30f8387116e0a2c8a0817304e2322c6068c5519520a541ea893a85170e648358fd683f73a240858e3f01d61cdc17f86a50d7207ec6f586df0dba3c0412786330c6a10140028525006215ea143c6c9119d09fe1a986e884f7207c4128373105909d601c900d04d2143c01c9065011a09d4134803920ca023428388f30072023437888ed119e086443684ff132909d637888ed0bf2233a098c34b026109c60b9841518d909a680980398a2200e2049c09304bf246437888cc81271bb437d88d0807300e41b2825f16260eb40868a510d82410c0a082ff0125097e289825e84cb29041b9890684bf1b041b2850b14a2410c36985030bb2099412f826904e225dc1b98a1484e30fec13889871322081e7f886b7040d09c61fd8373147628ac135c54d099a3fc2134c90111ea0aec46b425f84be23ba132c54f04d245cc7f183650d821b4c2ec850306e6099413d42698a162a5a132c21910d9097e4c083731449082e10589028137092404d40398a2600e482085d90a16140c13f825f0a9e2a5c43686f1154d095e7f8820788f21f0201cc36504ae142c75582ff0d821a7c2c8821319a23a241038503029a05040a884c506be028c69b80951a562944821826d049e101428b9175042e09ac138826917422ea45dd8ba3174a0fe4073803884af095c285850306ca1b0436985d904ea099413fc54f0dfa2a5c436827b8dde28c213ad17311ae23bc43688f484cb097c1b98977130e21b44c0425f942a28944368a2a84b3186436942578b22040c37e831480cf1b0434f806706b1095612a826504be2eaa12ac26b04b209c45d942498df2082e376890683cb18f4059845f0ad5069647f81f503ca069447641f5911a28ba0f2ca79155e2b540d2c5df10d9068e1838e7883432a441fe8a9e8323144476e416f894a2b0c4418a74811b1b2c0f2808d098e1b2c37586f720261d74518893d042e141c7f3886d108d05ae3549030826333341e141038b22171a046cc11202a1d7c1d686a5011a04c476d408d8ebe0d9458983ad1c7e08840b58755107a)) (q (ReplayFast.packedGroup 6 0xf9415d8c41060a1fcc0c28c1b01de013c0148343041a316c75c8c70860b00f4057828f052e0a4c62d8c7104060144186828c806f0554210870d0e3200b401e86950d3602f40578b75077e00dc041828f0526074c62d817f18e2310410180511bfe0a340c2830d08120c042938c1a859b02bc0598ee518e602c46db8bf901b22ed401e86950d36055405e8b7508e20b346208e37077e061414782971836316c077804d068637fc1ed85911ecd0b3605880b31b6e2fe423880af1dca31cc06c8bb502aa074c1df42ab8a2e0aaa0e9c03d0d321a5434d8b75051e0a4c0e942ab88ae31ea0e9c5c318e105e65da81550842093c5fc80d7116103ce2428c7a81bf0cdc60d40c983a63102053cc4120e631ea02ac3d7104e203201ec05502aa02cc5ba8fd109c631e40648c7f014e2fe406980d7176a22c46398e670cd21c4c01e87ed18f644442d784c70c09029e5ba80b300aa032463f8fd118f2138c0aa80bd08e2037c63980db176a029c0bc8c8101e6444463d8e450cc2197a0bcc489055503ce63c847100fa01540aa80bd16ea393c0798c7b090a12a42b8876a81e7149424988e71245037e02a8fd118f211c403e8b750166032463f84e302aa0b4c334817908922ed406f88b101e615dc661803d091231ec64091110a4a393a0bccead046a29dc2e886768193138c22388a11d59015605980b116ea31f424380550ae6312c06c8db701ba2ed45fc8c73019203cc2238179114210c20bcc44709ce138439d40f382aa02f463f83090cd23b32064c055016202cc63e8573189636dc5fc8b7508de11c463d8c791b52162c2d840a78f66017e0aa82cc80ab31f402a80c918f6017c5fc80d7014d017e63e8055019231ec02f8bb501b6029e63982c5057e32043158c7080bf032463d80a7090e055405e80b301e61c2c38a87d10f7212a423584710ad2017c63c40f382aa1082064c48702aa03cc3d987b10e1e1e9c38c80c918e6035c06d832d17f103260aa8b7505860b1415f8c77190231c40648bf908de00dc62d820102f231e407e805106122ed406c8321060a312a0bcc4571c12145c28c817f02f23102190c0b3015e0f8c2228029085a33642e590ec86130e2c1e940c982aa034c5da8309019231fa184cc8101fa10cc63c40f382aa02f4254846f08da2fe463c80d718e60b14190405598fa121c0048bf901a6035c06a8c7300aa2ed46258155017a000602987b30f5e1c3c003800100b901560aa80bd095e03444938661190231fc2e089c2801331f42438155017a02cc0368009185e01540dd87a50e561ebc3eb84a908d611c42378c7918f615a402fc51700c21552004c06d18fa121c0aa80bd016602bc0048c4b01b22c445da8c7300a600b41848563001a310463b80f300be3d1c38a84710f7231e40688321924e3204181c0fd18fd03ce0798bb5005a31cc0aa80bd0716108438687150e321ee419080d106050c260168155017a1c2c3d7805f095203441c5830388e2320407e8c78801301b463e84870606136c184879b000e00241aa8c7b08de11621aac053176a01a4666430982aa02f438587af095211c42378c7918f63334222911917690c0e63e81b100da121c0aa80bd06061e943e987af0a2e12a4235846f06110c0e0aa8053176a01a4274883282ab10d405980af16ea055463f843d086e2ed463c80db01a6036402283e31b523f446398bf9189610b426d84e909c231f43348573036230bc02a835505860b1415f8c77190231c42e58e4f072a26d41814355890e01b405e87090fa611ac2378517061315a463d43038586346c63b4155886a02cc0aa80fd0b8231e4181841f01a6036463d873517f2312c1aa871704e71e6c2194155886a02f405980af16ea3204244835d18fa0d7c63c8e3b07c636a426085af0b76171426d84e9185e01540dd8273176a0dac63980d701ba2fe4625806d0ae60dd460d84d7009e43b4213830916d631dc0bf82d102a90dd60c38d3d1cd10c2605880af061a0c241e8436b80aa31f464080bd016202bc333836b17f2012c06a830d0612312c1e88c77105e0c7a1b5cc810cce0b1463e8489017a01b43b38f3884e7122405e80db01a603646398bf918960b140368d6704e50d7e1ae8c7d091202f421c8bb501b6034c06c8c7317f2312c333847106aa15cc867435d891210d405e8fd1228631e463d843900e611b45da815701b6034c0a38c4b18e62fe46178355058a01540d68d6686b3051c6174273808a0d54235846f18f60f94139841709ae306a1aacf8d06a7054460d427384e63cfc2d18c5a867b3ef4638433782fe060c62080ed07210cce6ae8c76865b10845da4321810a020c149817f1dd231c2139c41904e611ac182cf8d18350c0e5da84391c7631e217dc3671121003e65b800e833f151c1d886a1033d08a63e1822882ab031c6fd414b8a62052c0aa832e85c70c041ce42cd8e1e108215dc52921f90abe0388e2e855b4514199833682db33240b642ab8cc612aa154c5170ac90a9e1e28fbc853b2b2414e85fd188e248214ec90d0bfa252a145c57f0c121af468c907084ff03ac035427d8f32284a13dc0b30c820bb433a427587520a24714427181c6356a12ac00506d5081634e820501f243ba127c0c700c508ae0678db88207040c445896d042a24d2111c255137507ee18b900c83df2f0c5e28519174d) (ReplayFast.packedGroup 6 0x181c16f82ef18e5003602f804f07c6105c6c785471e12042402f804f1b1e0f8c0148e7d00be013c6c783e3082e067c0bf800d18822dd47e881510282053463e8bb5185e312c063876900da13d410181e31856145435e877a80db1c440048c5b024a0bb4639400d80be013c6c783e3082e191c5ba80ed001a01b408f400d80ee39f41f18d1d196e078c07b800c80db151c0c7405f8a1213e402f4069887201860a88bb480bf135c63c84c902a233345da8c7b087200cc8a7846d07ba0ffc3864055976a014c639806d01fa13d46408c5b044635b201ec4710e361ea43d987df08960a4c6408c710c562c3463d4037828630ba006ce4719a205d2004c05517f2034c5da805301ae31cc01b8c7d001a312c0d885730012121c01e8155017a02c40308c7100be0a3c1518223049e05f438587110e2a31dc3a687b9021e07843fb8c4105b2158a030c053036215cc2438071057e114c2b683350e9a1c3c0f082e1049d017e02a8bf901a62ed402980d718e600dc63e800d189606c42b98487007a1a6434a869b017a2dd4106828d0b860e546208c7700de13aa02ac03718fa003462581b10ae6121c0aa80bd00be12a43da874d03ba015460d800d18960024058817f0306032202fc47100be31e202ac03718fa00346258573090e055405e8035030e015463c805f215e020a02fc009016611ac2378f4118f5003601b8c7d007a02cc0588db701ba2fe4639800d1836017c3a08061051e0a4c0e98c71188206dc106828d030a03946fa406180be1c6c05880b31b6e2fe406c8bb5005a002405e8e53064a021463c8c7b08d63d0202fc0b1016636dc5fc80d900be2ed2006c0b1016636dc5fc80d9176a00b406e8009006e31f401e86950d3605540578b7501de062462081b7001a0184101832306860f6c03488b1046608b42c885a3051e31e42388e530f421002034c03d00c2080c05880b31b6e2fe403680d9176a00b406e8c73006e31f4243815507a62c7438682c3058a0afc38c8c77190231c41ca828d0c560a3c1928c7a80c302c40598db717f201b406c8bb5005a0374639803718fa121c0aa822318b60f4c58e82970e1a0b1415f8719190231c4192862b18f5003606e8c73016202cc6db8bf901b22ed40aa804d009e088c62d8c7907a60a5c5bd40098a2e00340048c4100c22fe40c28c1b030605346254061806e00f434d8517001214dc2998c41001a05fc05780d51896060460d80ef008e219c2338d1c801300340bf803718fa121c01e80b101f213c40ba8c77073606f4638800917f2034c06b80d5176a31cc62584530ae60f5c3a687f8801300f4006817f09e231dc07c80b102ea0e6c638803718fa06f424380bd001231cc06d8bb500a6017c4a14009807a00340bf80f9016205d41cd8c7100e213c463b82c9006e31f40de80bd05a60a4c0308bb501b2312c2b980091609018601b8c7d090e00f434c86950d36055405e8b7500b2014c0168b1d09de20241118c7b08e2081463c400d806e31f42438155017a00345fc80611896036406e8bb518e601a40a18c2f010244a40448c40810300b4029806d0e823524387871d0e4e0f4c16a80808113037463980d9176a05540e987f280d300dc63e803d036e06ec0de8c41185e31dc1a78eb280c300345fc803718fa121c0aa80bd0ae606c402a8c79011202cc030405588e242bc7044009806e31f40d88573090e055405e87470ea21f443dc855709521b9c2378c8118f618ac1648008801b00dc63e8487007a055405e80d301ae03545da8c731896014c2b9806901a231dc1eb82c303be1d1c02a800d0a1e20a2068c1b101ea136c044c5550fae1d440ee4069806e31f406a8c4b0ae6035c63980d3176a055405e80b3185e091c3a587510e1e1ee48a7817901a231e471d85c1190100de01e8155017a138c01b8c4b060a3f4463c8069176a453c019870b0e1a1c4439e87190e9a05b462080891c12076c0ee8bf90ae2035c4918c730a2e0f5c0b28c7701ce0b32044c4e32186037c5fc8037189605b462081811836011c01e80ef1fa231e40348bb5229e1c2c3cd8089015e145c22b8c7b07d6347424e886682db3f4463c8069176a453c385879b011200f405880f902ee3f5415540df9fa231e401b8069176a453c385879b0112312c01e80b10306037c6208c7b01f205dc045c51708ad01a601b8c4b01a62fe4034818706a501a67e88c7901a62fe4044803d09c600dc62583051c121c5c39e806901ea13c48618c2f0bfe3102034c0db011200dc0aa8069061102267e88c79006e312c0aa817f0112022c06d80d318e62fe479484711c12340438f87b9089632040b68c7707ae1124508408b811231040bf8fd118f200f4271803718960c140aa80bd176a453c0198e370e161c440ed8bf90e7a1d3406b81dd18e615c41eb892318ee145c07a816501ce30ba044c17f1fa231e401e84e3006e312c18286990d2a1a6c05e8b7506422ed4029914f1c6e1c3c5fc80d70112022c63985c31e6e31c463d84850ad90c860bf8fd118f200f4271803718960c140aa80bd01b6034c6398bf908e2382438e871f0e9a1ee42258c8102da0cca184cc731896216c63b4305835e06b463b82cd81ea30ba06fc18701bd00de1668c79015e02cc7728c73016236dc5fc80d9176a00f434a869b02aa2dd4210870b0eca00dc235846f18f6)))) (q (q (ReplayFast.packedGroup 6 0x134c24d402d808a003460d80af01c630bc0418013017e0a3c016843509d20f8c83d842a805b011405f828f176a020c0068c1b015e03946208013006a00cc235846f18f60f9415d8c7d005a16f462540798106029c0098079016a02fe5da800d183602bc0718c2f0106004c3f9843509d202f61f18dbd085502d6147800905e201e2057c083002603140068c1b006a01145da80af18f611bc76980330e3610d421e872f1aaa0f8c7e88c7f020a31f4264808109ea10ac6de8078815f016c04140458106055c6258147185e06b40068c1b1fa2011463e80950ae631ec2378e1c8107031463c8e371c122ed438e874d02ae051c6258c2f0aea091a009c013015e0116062800d183600d422484e309d231f4617808101c61ccc38c872d1c12020c0828c7908d613240228e00815f004c33080c5001a306c01a8449199a31ec237848501061c5c38f879b0f7212b405781571fa2312c2b98c7c815f15c42248ccd18f631e422b85170aca31f42b980ab82ae312a053c00910d1004e0068c1b006a2ed471b8c79002600cc2378c7b00b7016c04ac4411999004e5da8e3718f219840628435087a004c1f18fd118fe31ec1da8c7d1da611bc38d871f1aaa1ee42568571010230ac306808b893a1452040c00d1836136c2748f43185d01e65da8c5b18e6088c86e406980f6002423a8e71024615a202dc44107ca136c0068c1b0026450c2748c7d185e06ec882873319ae1c643888421176a01140ab8c4b09f23e4c7c6402d801a306c0c385730059004e02d8435001231f40348d0d002501a621a8491199a01e42b4851709b6003460d8009090e13a4617820f0ae612840348c4b17f2062c7384079886a333426d849108d611d45fc806900e313a46174069801a306c00481bb220a1ccc0b187191f1a312a009cbb500b610d466684db001a306c0178c4100d211ac23a84e917f2031461781850026020a034c41f07ca33342c3856909ca14dc74e8417082a1b6c02891151d2e07dc303816e80b710d48a14047819a3572014c009008e21a402383e30ae2003460d8bb5005e032c220842b0172120c0148c7f087a2bbc0344029808e0f8c2208ccd18f601b4215848318562ed4065800d183600bc2b8800909ea00a466087b30f621c3c38c805b044601c45fc804b05ea181c20d4071801a306c1088f8d051e33a46254029808e0f8c220906f190200243308667005101b6235846f082e012c5fc406989fa002425786631baa3202031c00d1836073c0e281cb185e312c6208181048d011e2b8800d183631e402381a900c62ed48a780cb00c21c4463d874d199a111c034848718fa15dc0e58c4b188206040ee406998fe2ed48a787150f7215c40658439095e249c33080b518e5018e0d48c790ae2003460d8449199a31ec23681571896051c0678e1d00c630ba023cc790ae201a42bb8c7d090e011c0ab8bb4808f002421c914f0196018438a8c7b0f7201ec6669111095e111c0238c7e80d331e42b88c4b00d22ed40308c7b0a1e3332034c449199a0d6463c8c7b08da033c2b8800d183606b470e806397f208240bf82470e921e9c2194061a29e36b4095404f892e0382023c6630e7e320201eccb7023d003601e800d16ea011c031806118f2013c26b83e300da363c50780ef0a7e191c1a491630afe4002030c06302a22ed40308487090a31f48a18c7a808f0034004803d037214fc04a80470a0a13dc26b82b2808f0034004803d037214fc04a8151176a011c63c8d8b00c2121c63e850f2285011e034803d008e0f8c220806d0836020403881fe80d30034004803d037214fc04a8b750561018e287800c80c300f4006857100d2453c6d687fa807b00342b8817f007a2fe40ca818d189631040d5806318f2033c0ee874b0e1e453c030406f88d611d407984a880c700f45fc819500de003201ec00d007a31e4031806e805b02fc210802d0e2231f43a685e480df3f44796406383d6003201ec15102fe38dc5da4033884202fc71a402d819e00b4210870d0e221c643a680831da60cfc23580a680530bd463940018362033c3d987b500021c3c3a6842100c644b43fc8bf905ae316c6b58c72802739b40d9400d801a10d40048501029a05440a08c4b176a30bc0298441088e31e463f914f09fa1c2c389870f0f361c1c0198c7d00523104037801318e622c4334803d0fea2fe463b804703ae38946404033a29e1c543dc87110e9a033c2b98487048e1fec0bf80688053125c03c81cb18f6022c2b34013a29e1c343ce870b0e6213f401981ad00a6033c0048b7500de039c0d98d470d7602ac00387a518fa12242428c8118f6389472883eb18ee0ce4057801303e600a4026811118b601a47d740af87be0f843e540aba29e1c2c3988d470e2a1ee4388874d006606b400480ab015e31dc115857318fa125c3ab40af80120eec164912702fe060c5fc829f012902265da870f0842018c5fc88b11afa0522034c00908d606e42388bf8801b01a42818151176a003463c914f0e161e6c666843318f501a60348744810b0c8c7e14069801a01a463c405f85f21ad4612400d809e017c5ba8d8f001a01b407780810afe400487686bd0a2902061f188d280e303c407783e316ea168466990ed09ce10ba036c4fd009e363c1f184170c8e00245b586c31a3a32dc0078129064e025436f91630c12) (q (ReplayFast.packedGroup 6 0xc6458888f0061035635b86bb115d00ce019899c81a708f41b4800081a32aac4f58a9d122a12cc1b48dd6819f21ec0808a9c80ef01dc43840cd87f6095a065c95b02022142064c6f11459031e1188ede818b0eb41138326817f08f44e740bb85c20b6c4a4408387621b6c0c9406f810601ba05ac57d07d208642f08f10815f247c00040ab8202029e10c831d027208a43c2409d84323212004d0630882002201ec03d1041017e1b3805e808f06bc0234099800a0dba042c0ef0109018e355806281030014247406d800a40ba004c6090c820204831806d0812002204ac6f1136d022e4e086f113c9022636986910d7e1694220808c81071b141e186590b0e1a7c212860d03821b4c1a0834480ab04b402a40818c1a42443c9828a80f718343b1407980f20014455909f112d01e6002884f13820dcc4ac407782022a5a039c3831e0501c61fc85f904323dec1f4406f98ba1092036c28b1ef101a629f81ec80c71ac435b8aae80bb0174142867309fe160421d843080bb143c27f8ccd0b02190427f83c31d02196c3368df90b49016e3ba8bbe80af412c5484055a21e19ca014c0291165014e08186f10b1e243c4a682151335013e3528f5a80970a7437b8102808b001486c4037800a1bbc4e5403392ba08f444e402f820221ba014c6ef1155004e4f7836d14a500361d38f5705c500267c2911500a23802003c443185500060038013176a000463d844118f2453c139870a800f003463e8009000e31e40098bb50102335c388914e801b138c004c00118f6001c63c8013176a10e48a780610e161c342b8879b008a115c2a58c7c800f0f8c00484db085641bc6158007189600dc0a1849718fa004c5da80cb1902120c2d7800d183600bc029800118f601cc61781bb006600a46398667058a0c7c40c870318ee22c411183311ade35d42d18051054203a2019c1bb00262ed40658c8100a6000463d8073001a306c63882af05961c3c79c872314e61f543d3910d0ca2154c251845a8053125c63e8c2f0376004c5da80cb190202e4029800118f601cc0068c1b00521c2c38787310e7a19541388c77066235d41e48357188100a624b8c7d185e06ec0098bb5019616bc0068c1b005e014c0008c7b00e629cc0148c7705a20c7c33084a320f610a41478fb717f100a605c83cd208e4072004c00d1836004c5da8053000231ec004803301fa320424680cb00523f442748c7d185e020407181bb0e66355476582af0e320b146388c7305da0a3c14f832517f100a6014803307c6004c0038c4b185610ac24b8c7d01161834304850b1b1e050c0258c2f17f206ec6de8054805312fc2838028806731fc0098bb5087a09f40388013176a31fc21e800d183600bc065805d0e161cc488281bb1fa231f2009c0ab000f00cc5fc806318f20024003846b1ce2012c04c83b100b6000463d83e300da10642a28056800f00cc5fc805b000e014c0274007802615cc067800118f6122c0d8807300d2001c38487470f1501a60198bf900c631e402d80130ae6033c0008c7b091606c40348c2f00de320416282cb18e631c403c8fa10cc205fc25690b503b901be1f184e920dd01a60098573019e06c40348c7300ee198403c8c8100de35543a5878a80df003460d806318f2016c037407980662fe400482cb18e20a7c1794077801a306c071806318f2004c2b980cf000231ec24581b1095a1ecc3da8d550e9a39a46ac81e109b60cc41dd8da9203a31da034c00d1836018c63c805b002615cc067800118f6122c0d8807305ce320403484ad0f663554037ce6909b61d6a034c06318f219a4181406380b600cc5fc80130ae6000463d8061009d016e0098573000231ec02d8c7900c211245da405b886a00cc5fc80130ae6033c0d88009089e1134044874b0f6607740bf806f1ce1004e0098c7c809f3ccc5da40458f4e0aa422b401383aa000463d8fd118f20f74242846d002611245da914f0e1600b63cd8458802700342718fd1092e10ac1f6801309b200a2009c4e3092e10ac00d800d001201ac12e815c8003003460d8063189600040098bf88003018c625802d18fa06c4016805b02fe12fc0228063189600b463e8573090e033c235889f199a12a42248001176900b60318c4b019e003460d914309c6013c21a844918822ed424c85171b4a00b202dc0631896033c63e805b1b65013e27181cb009d011602284e3008a018c625800d1836227c2b48ccd1e6e145c2248c4109322ed2022c0631896033c0228c7918fa06c42b9805b03ba07840bf8e61176a10e4000823e80b7011463c874b0e8e1c3c02d914f176a11246664063808a31e403d800902ae2ed402980cb229e1c2c24880bb013a058c0e18c7d188231dc243856305a20b243158c80806f003460d80e3006d016e39884e3010231f2022c04500b62fe2022c069012900d61d890ea8067003460d8013830e004a016c4970ad211ac0068c1b199a10d42b78063039607140e887470ea231046258c770f7206047168c710c5612a42448c808027003460d8013010602bc0728c4100ee01e40288045176a00b4639803318fe22c421e8669101e210446e828f05263954638840302323652019c02d18e601145da808300f201440068c1b015e039462080e3185e168c01987f3051e0a4c19e403380a201dc5ba843509d20f8c27a842f1d62) (ReplayFast.packedGroup 6 0x175c0018af3043e131c00a822f053a2b8a001c0db00d6006c0014059931e038466686d70daa0164067834880b30164071898f01c2333402986a10d3e1a8c20a85150ae2018410f8015126101865ce806117310166071898f01c23334350869f0d4611ac20a8059002a087c5ce846d17310166351898f01c21a7c01180e300b21a8423584150a2a1a9411780d100fa07e414e875f0016037406c40e3931e038466686a10d3e188c1e1861e81bb1b640f581531cc5014e35086a5051e08bc02940cfa1f611da029c053051e038436b86a10db21a7c35180cf01c6036c72c8f3301ba2c240b982bd0015038e147805301a21a8434f86a50097012c57140d181c2008c4c786d70d421a8c36a8d930872038c58440cf81c2008c0688b0f1e662bcc87d80ce81a3038401186a10d3e1a94263829d15fe3ccc86340538d420a3c03e86a501ca034402940e581c21a7c35186d70d421b643528ce902a6069c072841500160a740b98b6881cb03844c786d70daa0d22071c34908290206375808081c3143c8a440dd8dae1b5409d40d9971e10f457440d18d3e1a9412a40cf88722e62029c05316c903260a881571e6611ea011c0230e9d02a666683470b0e0c42016c15b0059011e5fe804705222ffa051c91b042e2b4204ac05d2026002630990410c26140c00485130129027e01f89068133004c8b9807880a301444d0408981922aaa028c0cf01a100f67ae8619001d00de7f48511152d009e02e8eda8043131c00286cd0dee1bac3658edd20260174524816b0042403481a80dc804313ec007c021001e008e288854e8043003c8658743001f003c1f189790042009c011803706fa131431689250dd100de011800f07c625e417f86a5026e04bc13b805101d5008e007802300420f8c4bc82ff06fa04dc6d38c2b1a0e1e32013c02107c625e417f80e1020e344c3b0402387c6008c01083e312f2341c2624023885a10ac12580a880433a441d383e304f20f8c01180191d220e9c1be8eab19e23bcc01e841a801f1a9400783ef00360bfc0108027027a00941f68857086202cc0708e490d8200141be888f006e187c0628190801f0df400740438eba0a1a007c979001e0384059842d0856022405180430151022617f86a51d16027c1ad400f85fe1a94002888f001e026466985c913e60cec0e680890799026604c8fb105fe187c21680c504f502664bc82ff0d4a42a421784e909c209b2007c8e9000a223c4bc82ff0d4a1884311857f1d7a1724062830b13e60bbc3168135001e0b7a01bc6c10b8a1882009c01306da0dc404c80370bb5026601b88e8811b02c475185f310ba07a2044c1411de501c602283ad1042088487f4045875a08947754037806e143c0714037811a4174022801306e20db40468a47143200dc3528a2701b203940388637201d01c60468099008a004c1b8836d148e0fec03886271f3202243dd88ff0f9a0f0c22a851a81cb13fc071c08d202503662fc801306e20db452983af075a0e9c431893b13fe085c85d886d0fb628bc809878f071e057c0b084e500e102562188ee10ce202cc858408d808a14447fc83650a224114009836d03ca140c288801306da3fcc00985110a160db456280130a22144c2a7808985d2221c7f84037811200dc30c8254806f004c01b804506e20db41b2896d12e62584822850312de259c17487e90f7a3fc4285896481130d94044904504a90226044851304a9022631c8013006e0dc41b6836512e62354338404580260dc41b6803706ca19040228973208a184c0444045808a01b602e9012808b19041b290450c26235420e851303cd004e036804506f2004c002855f136d01b62898013000a02544e64013802601b4375804480db1444036401380da00140408511002501b607180d900da10d4002836513da4114046800501b2038c28589d506ca01b44f6904513d627a428183fb040e276a071c0d900da10d400283650a161bbc4f18a97208a278435880e313be140c1fd825713ad038e1b29045011b190430988d50119036602286eb01020112036c0050df241e201bc06d01b20da41b9803681b30c4c2888078819b1bbc4f44071800a03344df837312ae1bc403840cd86e20db4037ca350a2201943778a3280cb28dc0528ab900de01945324071946e029455c80710d8201bc532837f04b24302038c8fd13ba01c40528ab900de29941c18f21156a08f4060c253000101c61b68a3680df406403886bd0a06142c54980c1208618340048fad00de2aca060cab70a220302038cab500e22acc2818aa10a161adc47e80cd152501c621a8071156e190430985030119030637c8ab080e31bec51b40658a1a0192037c98d203623f42898a6507f601bc4ee90430a062ad41358aa080df23f41f480710f0629fc3f0806f0a9a2ad2032c6fd1561011e5fe8237052a3182016c151005a019406c8c5101b632447998c09184603042ac8e6b0e3a1d340238c99028e30d45788e6e813f13b404f40c1992230241478297190e12f4634402d81c6329c03580411846343400d8f331812051c0ab8c350b2631442ac80c1005a10aa060c0c109b615cc1ba40e380d6006c122402d8906328460484911946230c1ee8e09005a1c5a070cdd904fd037e144826880730c0401c40dd898e0014366867f0cf63c42024c0490569035e55f823d13c5))) (q (q (ReplayFast.packedGroup 6 0x3fd400b80ed02560204081401da026017447c85610085006e0058003006e037c7ec801b022212fc094901309661acc02e88f900421eec3e2878f1f6a1e1c2be812f187a0a04706801d023d008625f8ce10251007602e88f9003604440018fd9000a01246bb401b806e005c25f80f9096603c40018fd90016404c02e88f901da086c08c90330142133a005cfe72026017447c850f00d1000e00580171fce0074091801b1fea404c02e88f9075a005c001401b80163f9c00e81232026017447c83ad002e0444001c0e90036000c031902d07860584207401d8076404a005c053003a04ac02186f120263f9c29f85cf1fea1c84826805d001623e402b812f069a0194048401d8212015401b80530c8600742069012803b04440788021042e037c0138057025e2fb480987db0f121e3c00e84f300cb143c00740578786115403281610a3e1f3c07d87d900d204ec2cf4055822a014e021805500da23e402b805300ea043c0788027097e04a4259807f07fa0214097857d0bc20a6a042c3c30696115423980a280eb1bc402bc0550086343c826805700fe265c06f82db0dfa032c02e88f9001604b408b82990ede1a043df4055a1e61c8200ec331032e0444082838d0a4204ba00dc10d01d1005e76e801722ca007408383a901ca0a240d185b90ea639e41d0865b0d361a541878085003601540df81c7026e01d41de80dd20ed01d6015860080ab1d4c32d91651c42371c02a85a68037196c14483a9056e01d409982eb01ce006c09240859dba005c0d18e79020e0ea404280751221021604288032025006e04b801b0c0101561448629061e0ea41d085b90162021c89181350619007676e8055003904260aa901281ff183452840a3806e04242654063a1e604bc051815b02c6057c02183fd096a15f436f85e10cae04843ed902d097e04a407f87cd02c2018c28e85950aa60bdc17e832906fa02420b1d0130a7e048a0afd0130a7a3f9a0adc10d202503b680980ed1db9041e083901282ab017447c415380d21a1a040c081020241320a7c6f101f105360a6801f027a22b20a6c8af0276279a011c43f0045051621c8022828310f4011413d8bda008a09dc5f9004504e6253802280cb118c032413782e2019209ac46700c904962918064823714ec032410d8a6a0192082c01305c9016e009805a81e7004c08d40e5802e3e4203bc0771fc50146377805081b722a41b3889281b3112475740c78dfa03e2051cff5022102862ce87c50d060c6a030c4a10045012610c8020802f404c287801700c202841d4864501b603cc02e82890cea028c34d869506020122051c3a3195e039430f4061802e01841448168802f19141d480f300ca200c06d806100ba028c06380b9078e07340e481d101b209541c28017021a04146f18b6b04860572086c50f0249005e32283a901e6036c030805d08d200ac00b40d9818e0f1c175800d0475031e32283a901e6036c02e83cf01b20ea4086837d1ea6031c81140d98c8a0ea407980db00c2017413a8fcd002d028e8098d330af20362005c00b014504be00588fe825b002c0d0412b80164332094c00b03e9049600581728247002c815411f80160a0a08cc00b029d044600589fe821f002c51040f1801624ea06fc00b14a5032e0058ac68123002c4f740818016269a013c00b10c5008600588ce803f177c011401d8c7e01b406f40118cd621aa005c6cb2026009c3b980810016001400f400b8102007c00e80110042002c2a280350101008601088010fba131c048801d0426167c1fc850900450076040801d003f4054001801e803b3b6c3658fe7098e008440087dd003a084c18c80918dee00442da401d804220043de855f0046024400e806481230204008800b076203c2008c6cb00223b7200ed05520750046365905d0abe008c008802110021ef404086cb202a007403290551fcd02060488d1101023aac0658081000a131c1318fa68103164404040cb8b22200401080818abe0202048c10f0122032c7d3410f8196007c01088010f021f7426380050d96166434181fa8197032c00f802110021f7437b8edb06961bac0a2410987ee008a083c54101b23b72067c643019d03c632280f0820b327c64e85191889040e10d831c81fb325c64983d918a503e67f985111c0e28ba065c00f0195000e001895e8093000c02440f7800609ba01ac003006903d600181b481e7000c3b840f180063d52077c00304ed03b6001872481d7000c11a40e980063a6a073c0030481039600184dc81c7000c51f40e18006066206ec00319e5036e00183f281b3000c83640d180063922067c0030dc1032e3758081012a3b62040c6f7202a141c04080230ee600dc06585f500221c142da40cb8d521abc4e540a58006099a03ec003215901be251802280cb0194052806e80bf08f402f406987f6008a032c6f100c9018603480039ff6000c36a86750cf21a8434f84470b82187a02cc0cb13a5014e3788036802b2a6408088768007000c02980e100461a8434f821f002a131c442400381c2263c00185d300b203844c7868b0d120184071907115e6006c65e4061800603844c78ee080070164070898f0d421a7c001861f070e2bcc06d804b80d6006c217400381c21a84001869f0c4600547cb86a10d4a08bc02c869f0095000e02c80e10d421a2c344869f0d4a) (ReplayFast.packedGroup 6 0x318405d8a3c8033003403c82ef045e0c544408c608013231c3788008802b01a475383c0801f1bf40074013809a0122007c00f093a00da007c00100c6006c009809b0042003c25f80f900c6176402786f9148a01a410c802280270054000c021003645d400d802d002602540068001005600ca000c01b005a004c04a8001093a1052000c01b002200640168013004e094c111814900ae19b43378001005e370c02d8031006712fc217403182363abc20f800d01ee0344018825b03de0e6c041402f883e10b41f7862e8027009c00980c0805b006c0178033005a082a017c0110a8e11ac00d8019004e003433080950c86033c02d80a5045e094c0178dc300d900be00083cb0022088c0478c8d18ca0b042a88c0301c200ba019c06b005b004400c8253005900be0cd815c805b151c07182ef1162088c30e80670b46262a013c00d0131006601084bf009602cc21840138026009c00c8139017e2a0a013c25f151608f44e8401380c201bc06b825e802312740088029002202540169017001a12fc00d80270026094c000803301ae00bc0a881570072040460981d901f23c144e3402f897e006c010803d005e057201ec00d007900b625f801100420034014802d007b149c217402d8022009c009801b004200b401484bf027200bc0ae80d908623b84004901d183d00be0f88430805b0044014802700360084009800d04a6000409c8fe3152e040441f402780220254049401180360034008801300f200f40388021097e01a40228ce109661eec3e3824904be018c02180d508fd004600d8011004212fc016917500a22a5c0138f050112016409e802f1551016607c805f011101468ba800d202e05347f1802f00e900b60108011003600341298001005a405c028810105710146422883e805b000425f800d00e6014480b8059029a01a40168ca112820522039c00d0bb2014480b80591fc601a4080809d107e213442a87c90d661eda028c23d00a201da008c06300a6006c02485d9009a12fc008809b004e01cc80b807580ea277c7828aa280eb033478280c680e700bc80b4027801a3f8a00ac00d00c62692008c01b00c6026c00d806300a60124026800d1326006c008802702720052008c01b097e01cc80b80690202004443088530f8a1e1c1e0407382722a5c0808872807b00f401b40718026232444c8367115901b620f8dbb08ed011602280f880d704e412f40678c86191c30e4003a082000a032c07b0005018e822800280bb019c001405b858e000a02bc6cf00050156360800280a71af4001404f8c12000a026c611000501263698002808f0e0400140458026001406d403d8026001401e40438036027a020c50d000500fe37e8009800629440048abd007e04ec483403f8006142c001803b1fc609945288009157a2a5c034803f120e0864055887500fa2a1c18c87e30fca1f0c3c383170d0a132a01fc00314a2002455e8a9700d200ec7f18fed120e000c0048abd1482069403d8ac0807b0bec453403b80060e0c006403990a6034c43c403198ce05145d7402f802601a40534027805e2a5a011d0a119c100761178c67189e030c64f4019827201bc472400f9e32000a006c00300360074007800d0dde004c01f400f801a004c00d8a68801b000c2898003004e1af400685c90da5003600184bf004e41140068019001e00040118c97006202f402d4023801a006401140318006411412f8019001e2efc0a08c99026236a46de8388804f000c00c800d001e2efc2818c2b028a325a006c00d0795008e0078145177d006600180190036007601e8a508033000c01190750006008c004801922de0bbc03883e31ea1006600e808f004600c401c8019004e094c0098001044609842d18145191d009e00980268073000c00480130816185c79082ef004f009c45840318006144c0074029a0ea000a013c239015e3f2412886dd059d006601180191ea2102c0628f1f1076009a00cc0030046002400e808f00260bbc1b080191771009e00180230012007400d80270439008e001801d0036008c1b1904514a1009e03081390239008e00185030006008400e837b011e142c0b386b70afa04ec47880690966132c3e087e10f461fac2cd802304b605ea010c5130005007600185130019006616e82db13f9003e00783830005003e0018f33001e0ebc039811302963764046819c801f000c2858f33001e00341e5801d00423764035845100320104022832f06561b7436f8699090216ac0ab802720be34d4126828d0052023c1b08013008d00a607981fd121603f443f402780060084035804102ae1444799800d001e0f2c01384128043000c2818003003a14440104027801a003c04784b900260322010c003016603fc218401d8006054484b800311aa0cac6ec86d301661af4218401b8a22000a006c0030706000c00e88d500060c041d383271de6013400e800f00723a4401086bd086210bc6158ee1016602e480e8025073a376400689331c3e0a9c45880310cee0314152825f009e056467382ad0035008606880f501d641bc05c877f0f29007600183a70602003c36886cf064e3bcc0268503021603bc100839c8037004c0078028802f3f8c37786f11476270405a88c6801702545284003a026141c76e801b0016000c80690131fce1bc4010805d20ca1f1447c8787003a)) (q (ReplayFast.packedGroup 4 0x1274000903f000e003410c8009006e151c05289fb000a1e0c3f0801100d204ec78d8035126d00460088a4c80070004526800300231bbc0208a3a801b0034007c0650025003600088ca8013008400d80088007127401b8069000240fc465885f0276000a004c0130012018425840098002019451d40079492006c7fb40018002002c00d8ff8800300240008007001a272c37e801b011500362d7801b002d001e010903f001a001c25f814e800f01a400f857d00860864003400da07e0be40a9400b812a004a004c49d202d001e05680068007000c055400780064122002c0031aed0006023800080070d94000c01b001212fc00080210022000c0058055002a050c2188007026203d475780b706a2049c30e80050cde003a002c00100421274002800d0c9e19d4111864503fa007200ac021002a10c40008d0700b90056000802100aa0052008c021000201540088015860e03d2008c001028e01740108d070861002e0058021001a00ac21740018042004c031800109d20042009c01b14a100462178431004a02e409f400f886202cc05c80a88013018c52840018002014c009800f0002018c008801b001200a424e8a97097e00347f1801901c6008c0378a7d143e273c00a8a808047278c51e8abb002a2a9200cc00d00f20bbc11783150032) (ReplayFast.packedGroup 0 0x10803b0016006c00086f1007d000600780070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26170 : (runProg 6 (evenMask 217) (s26170,get4 s26170 0) p26170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  intro h40 h64 h76 h84 h87 h96 h99 h104 h108 h117 h127
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26170 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z5520 u96 96) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z6990,Z1735,Z1735⟩,Z2686⟩,⟨⟨Z268,(R Z5066 u84 84),Z268,Z268⟩,⟨Z1023,Z5732,Z1023,Z1023⟩,⟨(R Z1976 u104 104),Z7596,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z2945 57)⟩,⟨⟨Z459,(R Z5173 u84 84),Z459,Z459⟩,⟨(R u121 Z1268 121),Z6050,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u108 (R u76 Z2277 76) 108),Z3319⟩,⟨⟨Z653,Z5375,Z653,Z653⟩,⟨(R u76 Z1430 76),Z6462,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u121 (R u117 Z2538 117) 121),Z3564⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4187 u84 84) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z895,(R Z5606 u96 96),Z895,Z895⟩,⟨(R u99 Z1797 99),Z7134,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R Z2717 u84 84)⟩,⟨⟨(R u7 Z306 7),(R (R Z5087 u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1107,(R Z5795 u127 127),Z1107,Z1107⟩,⟨(R u40 Z2041 40),Z7746,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z493,Z5206,Z493,Z493⟩,⟨Z1317,Z6138,Z1317,Z1317⟩,Z2325,Z3382⟩,⟨⟨Z701,(R Z5411 u127 127),Z701,Z701⟩,⟨(R Z1497 u125 125),Z6720,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2589,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4918 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z938,(R (R Z5637 u96 96) u127 127),Z938,Z938⟩,⟨(R u108 (R u99 Z1846 99) 108),Z7322,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z5117 u84 84) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5846 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2125 121),(R u121 Z3048 121)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5267 u127 127),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1369,Z6230,Z1369,Z1369⟩,(R u126 Z2390 126),Z3445⟩,⟨⟨(R u71 Z736 71),(R Z5436 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1566,Z6840,Z1566,Z1566⟩,(R u99 Z2645 99),Z3712⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4988 u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z976,Z5670,Z976,Z976⟩,⟨(R u117 Z1903 117),Z7512,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2878⟩,⟨⟨Z387,(R (R Z5137 u84 84) u127 127),Z387,Z387⟩,⟨Z1200,Z5970,Z1200,Z1200⟩,(R u108 (R u99 Z2217 99) 108),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z609,(R Z5340 u96 96),Z609,Z609⟩,⟨Z1392,Z6350,Z1392,Z1392⟩,Z2438,Z3509⟩,⟨⟨(R Z783 u12 12),Z5489,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1669 1),Z6899,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2670,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z5576 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,Z6999,Z1746,Z1746⟩,Z2694⟩,⟨⟨Z287,(R Z5073 u84 84),Z287,Z287⟩,⟨(R u117 Z1058 117),Z5741,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z7652,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u76 Z467 76),(R Z5178 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),Z6070,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 (R u76 Z2283 76) 108),Z3328⟩,⟨⟨Z679,Z5388,Z679,Z679⟩,⟨Z1458,Z6538,Z1458,Z1458⟩,(R u121 Z2547 121),Z3572⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4443 u96 96),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z909,(R (R Z5616 u96 96) u127 127),Z909,Z909⟩,⟨(R u99 Z1808 99),Z7200,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u117 Z2758 117)⟩,⟨⟨(R u7 Z315 7),(R Z5093 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1113,(R Z5806 u127 127),Z1113,Z1113⟩,⟨(R u40 Z2052 40),Z7774,(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z518 u12 12),(R Z5221 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1337,Z6166,Z1337,Z1337⟩,Z2336,Z3388⟩,⟨⟨Z705,Z5420,Z705,Z705⟩,⟨(R u126 Z1535 126),Z6782,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2610,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4952,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R (R Z5642 u96 96) u127 127),Z943,Z943⟩,⟨(R u108 (R u99 Z1853 99) 108),Z7409,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5121 u84 84) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5854,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2136,(R Z3069 u127 127)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5295,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1375,Z6254,Z1375,Z1375⟩,Z2401,Z3470⟩,⟨⟨(R u71 Z745 71),(R Z5441 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1600 u87 87) u96 96),Z6884,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,(R u99 Z2649 99),Z3718⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5000,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z980,(R Z5692 u127 127),Z980,Z980⟩,⟨Z1919,Z7529,Z1919,Z1919⟩,(R u40 Z2897 40)⟩,⟨⟨(R u1 Z402 1),(R Z5145 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1207,Z5990,Z1207,Z1207⟩,(R u108 (R u99 Z2224 99) 108),(R Z3237 u61 61)⟩,⟨⟨Z629,(R Z5344 u96 96),Z629,Z629⟩,⟨Z1396,Z6370,Z1396,Z1396⟩,(R Z2450 u127 127),Z3522⟩,⟨⟨(R u76 Z795 76),(R Z5498 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1695 65),Z6923,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2674,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4128 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R Z5587 u96 96),Z859,Z859⟩,⟨Z1757,Z7059,Z1757,Z1757⟩,Z2700⟩,⟨⟨Z292,(R Z5078 u84 84),Z292,Z292⟩,⟨Z1077,(R Z5752 u127 127),Z1077,Z1077⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7695,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z477 76),(R Z5184 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1282,Z6098,Z1282,Z1282⟩,(R u108 (R u76 Z2287 76) 108),Z3355⟩,⟨⟨Z686,Z5398,Z686,Z686⟩,⟨Z1475,Z6566,Z1475,Z1475⟩,Z2560,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4468 u96 96) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R (R Z5624 u96 96) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z7225,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u71 Z320 71),(R Z5100 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,(R Z5822 u127 127),Z1121,Z1121⟩,(R u40 Z2056 40),(R u57 Z3029 57)⟩,⟨⟨(R u76 Z523 76),(R Z5236 u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1341,Z6182,Z1341,Z1341⟩,(R Z2346 u125 125),Z3422⟩,⟨⟨(R u7 Z714 7),Z5425,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),Z6804,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2620,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4960,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5651 u96 96) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1860,Z7451,Z1860,Z1860⟩,(R Z2848 u53 53)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z5126 u84 84) u96 96) u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1149 7),(R Z5862 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),(R u108 Z3117 108)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z5310,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1381,Z6302,Z1381,Z1381⟩,Z2411,Z3475⟩,⟨⟨(R u71 Z751 71),Z5461,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1605 u87 87) u127 127),Z6888,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,(R u99 Z2656 99),Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5037,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z984,Z5700,Z984,Z984⟩,⟨(R u40 Z1937 40),Z7568,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R (R Z2925 u104 104) u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z5151 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u87 87),Z6018,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,(R u99 Z2233 99),(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z641,(R Z5349 u96 96),Z641,Z641⟩,⟨Z1403,Z6398,Z1403,Z1403⟩,Z2454,Z3534⟩,⟨⟨(R Z808 u96 96),(R Z5510 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1703 65),Z6949,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2678,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4172 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,(R Z5596 u96 96),Z879,Z879⟩,⟨Z1761,Z7093,Z1761,Z1761⟩,Z2709⟩,⟨⟨Z296,(R Z5082 u84 84),Z296,Z296⟩,⟨(R (R Z1102 u30 30) u54 54),Z5776,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7739,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z2962 121)⟩,⟨⟨Z483,(R (R Z5191 u84 84) u127 127),Z483,Z483⟩,⟨(R (R Z1311 u30 30) u58 58),Z6118,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2310,Z3373⟩,⟨⟨Z693,Z5406,Z693,Z693⟩,⟨Z1487,Z6622,Z1487,Z1487⟩,(R (R Z2582 u54 54) u58 58),Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4732 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R Z5632 u96 96),Z917,Z917⟩,⟨(R u40 Z1831 40),Z7270,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u71 Z331 71),(R Z5113 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1126,(R Z5837 u127 127),Z1126,Z1126⟩,(R u121 Z2112 121),(R u57 Z3033 57)⟩,⟨⟨Z531,(R Z5244 u96 96),Z531,Z531⟩,⟨Z1353,Z6202,Z1353,Z1353⟩,(R u126 Z2382 126),Z3428⟩,⟨⟨(R u7 Z722 7),(R Z5432 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1557,Z6829,Z1557,Z1557⟩,Z2640,Z3696⟩⟩,⟨⟨⟨Z141,(R Z4978 u127 127),Z141,Z141⟩,⟨Z972,Z5657,Z972,Z972⟩,⟨(R Z1894 u53 53),Z7490,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2852 117)⟩,⟨⟨(R u71 Z365 71),(R Z5132 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1191,Z5954,Z1191,Z1191⟩,Z2187,(R u126 Z3206 126)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5320,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1388,Z6326,Z1388,Z1388⟩,Z2428,Z3501⟩,⟨⟨Z774,Z5479,Z774,Z774⟩,⟨Z1623,Z6892,Z1623,Z1623⟩,Z2666,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5048,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z988,(R Z5707 u127 127),Z988,Z988⟩,⟨(R Z1972 u104 104),Z7589,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2930 u104 104) u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z5163 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z6034,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u108 (R u76 Z2272 76) 108),(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z649,Z5357,Z649,Z649⟩,⟨Z1412,Z6426,Z1412,Z1412⟩,(R u108 Z2493 108),Z3548⟩,⟨⟨(R u1 Z819 1),(R Z5515 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1724,Z6961,Z1724,Z1724⟩,Z2682,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z5550 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,Z6992,Z1741,Z1741⟩,Z2689⟩,⟨⟨Z269,(R Z5067 u84 84),Z269,Z269⟩,⟨Z1044,Z5733,Z1044,Z1044⟩,⟨Z1977,Z7603,Z1977,Z1977⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z461 u12 12),(R Z5175 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1270 121),Z6054,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u108 (R u76 Z2278 76) 108),Z3322⟩,⟨⟨Z654,Z5380,Z654,Z654⟩,⟨(R u76 Z1436 76),Z6486,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u121 Z2541 121),Z3568⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4264 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R (R Z5607 u96 96) u127 127),Z899,Z899⟩,⟨(R u99 Z1799 99),Z7135,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R Z2718 u84 84)⟩,⟨⟨(R u7 Z308 7),(R Z5088 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,Z5796,Z1108,Z1108⟩,⟨(R u40 Z2042 40),Z7757,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z514 u12 12),(R Z5207 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1322,Z6146,Z1322,Z1322⟩,Z2330,Z3384⟩,⟨⟨Z702,Z5415,Z702,Z702⟩,⟨(R Z1498 u125 125),Z6753,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2602,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4919 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,(R Z5638 u96 96),Z940,Z940⟩,⟨(R u99 Z1847 99),Z7351,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z5118 u84 84) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5850,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2126 121),(R u121 Z3058 121)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5276 u127 127),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1372,Z6234,Z1372,Z1372⟩,(R u126 Z2391 126),Z3446⟩,⟨⟨(R u71 Z739 71),(R Z5437 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1574,Z6842,Z1574,Z1574⟩,Z2646,Z3713⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4989 u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z977,(R Z5679 u127 127),Z977,Z977⟩,⟨(R u117 Z1905 117),Z7520,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u40 Z2884 40)⟩,⟨⟨(R u1 Z389 1),(R Z5138 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,Z5974,Z1203,Z1203⟩,(R u108 (R u99 Z2220 99) 108),(R u64 Z3220 64)⟩,⟨⟨Z620,(R Z5341 u96 96),Z620,Z620⟩,⟨Z1393,Z6354,Z1393,Z1393⟩,Z2440,Z3515⟩,⟨⟨(R u76 Z785 76),Z5491,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6900,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2671,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5580 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1754,Z7001,Z1754,Z1754⟩,Z2695⟩,⟨⟨Z288,(R (R Z5075 u84 84) u96 96),Z288,Z288⟩,⟨(R u117 Z1067 117),Z5744,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1992 7),Z7665,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u76 Z469 76),(R Z5180 u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1277 121),Z6078,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 (R u76 Z2284 76) 108),Z3351⟩,⟨⟨Z680,Z5395,Z680,Z680⟩,⟨Z1461,Z6546,Z1461,Z1461⟩,(R u121 Z2548 121),Z3581⟩⟩,⟨⟨⟨Z35,(R Z4448 u96 96),Z35,Z35⟩,⟨Z910,(R Z5618 u96 96),Z910,Z910⟩,⟨(R u99 (R Z1813 u67 67) 99),Z7205,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u117 Z2761 117)⟩,⟨⟨(R u7 Z316 7),(R Z5095 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5810 u127 127),Z1114,Z1114⟩,(R u40 Z2053 40),(R u57 Z3020 57)⟩,⟨⟨Z519,(R Z5222 u96 96),Z519,Z519⟩,⟨Z1338,Z6170,Z1338,Z1338⟩,Z2339,Z3390⟩,⟨⟨(R u7 Z707 7),Z5421,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1536 126),Z6793,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2611,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4953 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R Z5645 u96 96),Z958,Z958⟩,⟨(R u99 Z1854 99),Z7413,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5122 u84 84) u96 96),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1145 7),Z5855,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3071⟩,⟨⟨(R u76 Z583 76),Z5301,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1376,Z6262,Z1376,Z1376⟩,Z2402,Z3471⟩,⟨⟨(R u71 Z746 71),(R (R Z5442 u96 96) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z6885,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,(R u99 Z2651 99),Z3722⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5018,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z981,Z5693,Z981,Z981⟩,⟨Z1924,Z7531,Z1924,Z1924⟩,Z2908⟩,⟨⟨(R u65 Z415 65),(R Z5146 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,Z5994,Z1224,Z1224⟩,(R u99 Z2226 99),(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z631,(R Z5345 u96 96),Z631,Z631⟩,⟨Z1398,Z6378,Z1398,Z1398⟩,(R Z2451 u127 127),Z3524⟩,⟨⟨(R u76 Z797 76),(R Z5502 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6936,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2675,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4131 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z5589 u96 96),Z864,Z864⟩,⟨Z1758,Z7072,Z1758,Z1758⟩,Z2703⟩,⟨⟨Z293,(R Z5079 u84 84),Z293,Z293⟩,⟨Z1079,(R Z5767 u127 127),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z7697,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z478 76),(R Z5185 u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1288,Z6106,Z1288,Z1288⟩,(R u108 (R u76 Z2288 76) 108),Z3357⟩,⟨⟨Z687,Z5400,Z687,Z687⟩,⟨Z1478,Z6598,Z1478,Z1478⟩,Z2564,Z3606⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4477,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z914 u84 84),(R Z5625 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z7246,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 Z322 71),(R (R Z5101 u84 84) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1123,(R Z5827 u127 127),Z1123,Z1123⟩,(R u57 Z2086 57),(R u57 Z3030 57)⟩,⟨⟨(R u76 Z525 76),(R Z5240 u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1346,Z6186,Z1346,Z1346⟩,(R Z2347 u125 125),Z3424⟩,⟨⟨(R u7 Z716 7),Z5426,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1547 u96 96),Z6807,(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R Z2634 u35 35),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4963,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5652 u96 96) u127 127),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u108 Z1864 108),Z7453,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z2849 u53 53)⟩,⟨⟨(R u71 Z361 71),(R Z5127 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,Z5866,Z1182,Z1182⟩,(R u108 Z2164 108),(R Z3119 u128 128)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5312 u127 127),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1384,Z6310,Z1384,Z1384⟩,Z2413,Z3489⟩,⟨⟨Z754,Z5467,Z754,Z754⟩,⟨Z1611,Z6889,Z1611,Z1611⟩,(R u99 Z2658 99),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5039,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z985,(R Z5701 u127 127),Z985,Z985⟩,⟨(R (R Z1949 u46 46) u54 54),Z7578,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z2926 u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z5155 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1232 u87 87) u96 96),Z6022,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,Z2234,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z644,(R Z5350 u96 96),Z644,Z644⟩,⟨Z1405,Z6402,Z1405,Z1405⟩,(R u40 Z2463 40),Z3545⟩,⟨⟨Z811,(R Z5511 u96 96),Z811,Z811⟩,⟨(R u65 Z1704 65),Z6950,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2679,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4177 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R (R Z5597 u96 96) u127 127),Z882,Z882⟩,⟨Z1762,Z7097,Z1762,Z1762⟩,(R Z2714 u84 84)⟩,⟨⟨Z298,(R Z5083 u84 84),Z298,Z298⟩,⟨Z1103,Z5777,Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z7740,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z485,(R (R Z5192 u84 84) u127 127),Z485,Z485⟩,⟨(R (R Z1313 u30 30) u58 58),Z6122,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2316 u46 46) u61 61),Z3375⟩,⟨⟨Z695,(R Z5407 u127 127),Z695,Z695⟩,⟨Z1490,Z6626,Z1490,Z1490⟩,(R Z2584 u58 58),Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4905 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z924,(R Z5633 u96 96),Z924,Z924⟩,⟨Z1834,Z7292,Z1834,Z1834⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R Z5114 u84 84) u127 127),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1127,Z5840,Z1127,Z1127⟩,(R u121 Z2115 121),(R u57 Z3034 57)⟩,⟨⟨Z535,(R Z5245 u96 96),Z535,Z535⟩,⟨Z1358,Z6210,Z1358,Z1358⟩,(R u126 Z2384 126),Z3430⟩,⟨⟨(R u7 Z723 7),(R Z5433 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1558,Z6831,Z1558,Z1558⟩,(R u99 Z2642 99),Z3707⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4979 u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z973,Z5661,Z973,Z973⟩,⟨(R Z1895 u53 53),Z7491,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u71 Z366 71),(R Z5133 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1193,Z5958,Z1193,Z1193⟩,Z2189,(R u126 Z3207 126)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z5321,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1389,Z6338,Z1389,Z1389⟩,Z2429,Z3503⟩,⟨⟨(R Z779 u12 12),(R Z5480 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,Z6893,Z1659,Z1659⟩,Z2667,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5050 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z989,Z5715,Z989,Z989⟩,⟨(R Z1973 u104 104),Z7591,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z431 65),(R Z5170 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z6038,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u108 Z2273 108),(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z650,Z5361,Z650,Z650⟩,⟨(R Z1415 u12 12),Z6438,(R Z1415 u12 12),(R Z1415 u12 12)⟩,(R (R Z2504 u104 104) u128 128),Z3550⟩,⟨⟨(R u1 Z821 1),(R Z5516 u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1726,Z6962,Z1726,Z1726⟩,Z2683,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z5558 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,Z6993,Z1743,Z1743⟩,Z2691⟩,⟨⟨Z270,(R Z5071 u84 84),Z270,Z270⟩,⟨(R Z1046 u53 53),Z5736,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z7633,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z462 u12 12),(R Z5176 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1271 121),Z6062,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u108 Z2279 108),Z3324⟩,⟨⟨Z657,(R Z5381 u127 127),Z657,Z657⟩,⟨(R (R Z1442 u84 84) u96 96),Z6490,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R u121 Z2542 121),Z3569⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4308,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R Z5610 u96 96),Z907,Z907⟩,⟨(R u99 Z1803 99),Z7136,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u117 Z2755 117)⟩,⟨⟨(R u7 Z309 7),(R (R Z5089 u84 84) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1109,Z5799,Z1109,Z1109⟩,⟨(R u40 Z2044 40),Z7758,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z515 u12 12),Z5208,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1331,Z6158,Z1331,Z1331⟩,Z2332,Z3385⟩,⟨⟨Z703,(R Z5416 u127 127),Z703,Z703⟩,⟨(R Z1499 u125 125),Z6768,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2607,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4920 u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,(R Z5640 u96 96),Z941,Z941⟩,⟨(R u99 Z1848 99),Z7354,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z5119 u84 84) u96 96),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u7 Z1139 7),(R Z5851 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2128 121),(R u121 Z3059 121)⟩,⟨⟨(R u76 Z580 76),(R Z5284 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1373,Z6238,Z1373,Z1373⟩,(R u126 Z2393 126),Z3449⟩,⟨⟨(R u71 Z740 71),(R Z5438 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1578,Z6845,Z1578,Z1578⟩,(R u99 Z2647 99),Z3715⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4990 u96 96) u127 127),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z978,(R Z5686 u127 127),Z978,Z978⟩,⟨(R u117 Z1911 117),Z7522,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2885⟩,⟨⟨(R u1 Z392 1),(R Z5141 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1205,Z5978,Z1205,Z1205⟩,(R u108 Z2222 108),(R u64 Z3221 64)⟩,⟨⟨Z621,(R Z5342 u96 96),Z621,Z621⟩,⟨Z1394,Z6362,Z1394,Z1394⟩,(R Z2448 u127 127),Z3517⟩,⟨⟨Z788,(R Z5493 u127 127),Z788,Z788⟩,⟨(R u65 Z1692 65),Z6915,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2672,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z5585 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z7014,Z1755,Z1755⟩,Z2697⟩,⟨⟨Z289,(R Z5076 u84 84),Z289,Z289⟩,⟨(R Z1070 u87 87),Z5750,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u7 Z1993 7),Z7688,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2952 121)⟩,⟨⟨Z472,(R Z5181 u84 84),Z472,Z472⟩,⟨(R u121 Z1279 121),Z6090,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u108 Z2285 108),Z3352⟩,⟨⟨Z683,(R Z5396 u127 127),Z683,Z683⟩,⟨(R (R Z1469 u30 30) u61 61),Z6558,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 (R u117 Z2550 117) 121),Z3585⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4464 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z911 u84 84),(R Z5620 u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z7213,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u117 Z2764 117)⟩,⟨⟨(R u7 Z317 7),(R Z5096 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,(R Z5815 u127 127),Z1116,Z1116⟩,(R u40 Z2054 40),(R u57 Z3021 57)⟩,⟨⟨(R u76 Z520 76),(R Z5234 u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1339,Z6174,Z1339,Z1339⟩,(R Z2342 u125 125),Z3413⟩,⟨⟨(R u7 Z710 7),Z5422,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),Z6795,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2612,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4957,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5646 u96 96) u127 127),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u108 Z1858 108),Z7442,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2825⟩,⟨⟨(R u7 Z342 7),(R (R Z5124 u84 84) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5856 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5302 u127 127),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1378,Z6294,Z1378,Z1378⟩,Z2404,Z3472⟩,⟨⟨(R u71 Z748 71),(R Z5453 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z6886,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,Z2652,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5026,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,Z5695,Z982,Z982⟩,⟨(R u40 Z1925 40),Z7544,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2911⟩,⟨⟨(R u65 Z418 65),(R (R Z5147 u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5998,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,(R u99 Z2230 99),(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z635,(R Z5346 u96 96),Z635,Z635⟩,⟨Z1399,Z6390,Z1399,Z1399⟩,(R Z2452 u127 127),Z3525⟩,⟨⟨Z799,(R Z5507 u127 127),Z799,Z799⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6937,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2676,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4140 u84 84) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,(R Z5591 u96 96),Z875,Z875⟩,⟨Z1759,Z7073,Z1759,Z1759⟩,Z2704⟩,⟨⟨Z294,(R Z5080 u84 84),Z294,Z294⟩,⟨Z1082,Z5768,Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z7710,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 Z480 76),(R (R Z5186 u84 84) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1302,Z6110,Z1302,Z1302⟩,(R u108 Z2289 108),Z3359⟩,⟨⟨Z689,Z5401,Z689,Z689⟩,⟨Z1484,Z6606,Z1484,Z1484⟩,Z2576,Z3610⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4668,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z915,(R Z5630 u96 96),Z915,Z915⟩,⟨Z1818,Z7255,Z1818,Z1818⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u71 Z324 71),(R (R Z5102 u84 84) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1124,(R Z5831 u127 127),Z1124,Z1124⟩,(R u57 Z2089 57),(R u57 Z3031 57)⟩,⟨⟨(R u76 Z526 76),(R Z5241 u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1347,Z6194,Z1347,Z1347⟩,(R u126 Z2377 126),Z3425⟩,⟨⟨(R u7 Z719 7),Z5429,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z6808,Z1553,Z1553⟩,Z2635,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4965 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z969 u67 67) u87 87),Z5654,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1871,Z7466,Z1871,Z1871⟩,Z2850⟩,⟨⟨(R u71 Z362 71),(R Z5128 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1183,(R Z5868 u127 127),Z1183,Z1183⟩,Z2171,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z589 76),(R Z5314 u96 96),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1385,Z6314,Z1385,Z1385⟩,Z2423,Z3498⟩,⟨⟨Z758,(R Z5472 u127 127),Z758,Z758⟩,⟨Z1612,Z6890,Z1612,Z1612⟩,(R u99 Z2659 99),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5041 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z986,Z5705,Z986,Z986⟩,⟨Z1957,Z7586,Z1957,Z1957⟩,(R (R Z2928 u104 104) u128 128)⟩,⟨⟨(R u65 Z427 65),(R Z5158 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z6026,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,(R u99 Z2235 99),(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z646,(R (R Z5351 u96 96) u127 127),Z646,Z646⟩,⟨Z1407,Z6410,Z1407,Z1407⟩,(R u64 (R u40 Z2474 40) 64),Z3546⟩,⟨⟨(R u1 Z814 1),(R Z5512 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z6951,Z1712,Z1712⟩,Z2680,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4179 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z885,(R Z5598 u96 96),Z885,Z885⟩,⟨Z1763,Z7126,Z1763,Z1763⟩,(R Z2715 u84 84)⟩,⟨⟨(R u7 Z304 7),(R Z5085 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1104,(R Z5782 u127 127),Z1104,Z1104⟩,⟨(R u40 Z2031 40),Z7742,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z486,(R Z5195 u96 96),Z486,Z486⟩,⟨(R (R Z1314 u30 30) u58 58),Z6130,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R (R Z2318 u46 46) u61 61),Z3376⟩,⟨⟨Z699,Z5409,Z699,Z699⟩,⟨(R Z1495 u125 125),Z6666,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R Z2585 u54 54) u58 58),Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4909 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R Z5635 u96 96),Z926,Z926⟩,⟨(R u40 Z1837 40),Z7297,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨Z334,(R (R Z5115 u84 84) u96 96),Z334,Z334⟩,⟨Z1128,(R Z5842 u127 127),Z1128,Z1128⟩,(R u121 Z2121 121),(R u121 Z3046 121)⟩,⟨⟨Z538,(R (R Z5246 u96 96) u127 127),Z538,Z538⟩,⟨Z1363,Z6222,Z1363,Z1363⟩,(R u126 Z2386 126),Z3441⟩,⟨⟨(R u7 Z725 7),(R Z5434 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1560,Z6837,Z1560,Z1560⟩,Z2643,Z3708⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4984 u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z974,(R Z5662 u127 127),Z974,Z974⟩,⟨(R Z1897 u53 53),Z7499,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z368 71),(R Z5135 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1195,Z5962,Z1195,Z1195⟩,Z2208,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z593 76),Z5324,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1390,Z6342,Z1390,Z1390⟩,Z2431,Z3505⟩,⟨⟨(R Z780 u12 12),(R Z5487 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1666 1),Z6895,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2668,Z3776⟩⟩,⟨⟨⟨Z247,(R Z5056 u127 127),Z247,Z247⟩,⟨Z990,Z5718,Z990,Z990⟩,⟨(R Z1974 u104 104),Z7594,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z2940 57)⟩,⟨⟨Z436,(R (R Z5171 u84 84) u127 127),Z436,Z436⟩,⟨(R u57 Z1248 57),Z6042,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u108 Z2274 108),(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z651,(R Z5362 u127 127),Z651,Z651⟩,⟨(R u76 Z1423 76),Z6446,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u57 Z2509 57),Z3551⟩,⟨⟨(R u1 Z823 1),(R Z5518 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z6972,Z1729,Z1729⟩,Z2684,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5571 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z6995,Z1744,Z1744⟩,Z2693⟩,⟨⟨Z285,(R (R Z5072 u84 84) u127 127),Z285,Z285⟩,⟨(R Z1049 u53 53),(R Z5737 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z7650,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z464 u12 12),(R (R Z5177 u84 84) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1274 121),Z6066,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 (R u76 Z2281 76) 108),Z3326⟩,⟨⟨Z663,Z5383,Z663,Z663⟩,⟨Z1447,Z6534,Z1447,Z1447⟩,(R u121 (R u117 Z2544 117) 121),Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4423 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,(R Z5615 u96 96),Z908,Z908⟩,⟨(R u99 Z1805 99),Z7172,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u117 Z2757 117)⟩,⟨⟨(R u7 Z314 7),(R Z5092 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1110,(R Z5801 u127 127),Z1110,Z1110⟩,⟨(R u40 Z2047 40),Z7766,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3018⟩,⟨⟨(R Z517 u12 12),(R Z5209 u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1336,Z6162,Z1336,Z1336⟩,Z2334,Z3386⟩,⟨⟨Z704,(R Z5417 u127 127),Z704,Z704⟩,⟨(R u126 Z1533 126),Z6769,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2608,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4950,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,(R Z5641 u96 96),Z942,Z942⟩,⟨(R u108 (R u99 Z1852 99) 108),Z7401,(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z5120 u84 84) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5852 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2131,(R u121 Z3060 121)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5292,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1374,Z6242,Z1374,Z1374⟩,(R u126 Z2394 126),Z3469⟩,⟨⟨(R u71 Z742 71),(R Z5440 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1591,Z6846,Z1591,Z1591⟩,Z2648,Z3716⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4996,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z979,Z5691,Z979,Z979⟩,⟨(R u117 Z1914 117),Z7523,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u40 Z2888 40)⟩,⟨⟨(R u1 Z398 1),(R Z5142 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1206,Z5982,Z1206,Z1206⟩,(R u108 (R u99 Z2223 99) 108),Z3231⟩,⟨⟨Z625,(R Z5343 u96 96),Z625,Z625⟩,⟨Z1395,Z6366,Z1395,Z1395⟩,Z2449,Z3519⟩,⟨⟨(R u76 Z791 76),Z5494,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1694 65),Z6922,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2673,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z5586 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z7058,Z1756,Z1756⟩,Z2698⟩,⟨⟨Z291,(R Z5077 u84 84),Z291,Z291⟩,⟨Z1076,(R Z5751 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z7689,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z476,(R (R Z5182 u84 84) u127 127),Z476,Z476⟩,⟨(R u121 Z1280 121),Z6094,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 (R u76 Z2286 76) 108),Z3353⟩,⟨⟨Z684,Z5397,Z684,Z684⟩,⟨(R (R Z1470 u30 30) u61 61),Z6562,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 (R u117 Z2551 117) 121),Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4467 u96 96) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z912 u84 84),(R Z5623 u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z7217,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z5097 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1119,(R Z5816 u127 127),Z1119,Z1119⟩,(R u40 Z2055 40),(R u57 Z3022 57)⟩,⟨⟨(R u76 Z522 76),(R Z5235 u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1340,Z6178,Z1340,Z1340⟩,(R Z2344 u125 125),Z3415⟩,⟨⟨(R u7 Z713 7),Z5424,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1545 126),Z6796,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2613,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4959,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5650 u96 96),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u108 Z1859 108),Z7445,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2830⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z5125 u84 84) u96 96),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1148 7),Z5860,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2161 u46 46) u58 58),(R u108 Z3105 108)⟩,⟨⟨(R u76 Z586 76),(R Z5306 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1379,Z6298,Z1379,Z1379⟩,Z2407,Z3473⟩,⟨⟨(R u71 Z749 71),Z5457,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z6887,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,(R u99 Z2655 99),Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5036,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z983,Z5696,Z983,Z983⟩,⟨(R u40 Z1928 40),Z7555,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z2917⟩,⟨⟨(R u65 Z421 65),(R Z5150 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z6006,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,(R u99 Z2232 99),(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z638,(R Z5347 u96 96),Z638,Z638⟩,⟨Z1401,Z6394,Z1401,Z1401⟩,(R Z2453 u127 127),Z3530⟩,⟨⟨(R u76 Z802 76),(R Z5508 u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6944,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2677,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4168 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,(R Z5595 u96 96),Z877,Z877⟩,⟨Z1760,Z7080,Z1760,Z1760⟩,Z2706⟩,⟨⟨Z295,(R Z5081 u84 84),Z295,Z295⟩,⟨Z1088,(R Z5773 u127 127),Z1088,Z1088⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7733,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z482 76),(R Z5190 u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6114,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2295,Z3372⟩,⟨⟨Z692,(R Z5402 u127 127),Z692,Z692⟩,⟨Z1485,Z6618,Z1485,Z1485⟩,(R (R Z2581 u54 54) u58 58),Z3611⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z916 u84 84),(R (R Z5631 u96 96) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u40 Z1830 40),Z7263,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u71 Z326 71),(R Z5108 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1125,(R Z5836 u127 127),Z1125,Z1125⟩,(R u57 Z2095 57),(R u57 Z3032 57)⟩,⟨⟨(R u76 Z529 76),(R Z5242 u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1349,Z6198,Z1349,Z1349⟩,(R u126 Z2380 126),Z3427⟩,⟨⟨(R u7 Z720 7),(R Z5431 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,Z6816,Z1554,Z1554⟩,(R Z2637 u35 35),Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4966 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z5655,Z971,Z971⟩,⟨Z1893,Z7488,Z1893,Z1893⟩,(R Z2851 u53 53)⟩,⟨⟨(R u71 Z363 71),(R Z5131 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1187,(R Z5872 u127 127),Z1187,Z1187⟩,(R u108 Z2177 108),(R u126 Z3205 126)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5319,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1386,Z6318,Z1386,Z1386⟩,Z2425,Z3500⟩,⟨⟨Z768,Z5474,Z768,Z768⟩,⟨Z1614,Z6891,Z1614,Z1614⟩,Z2661,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5044,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z987,(R Z5706 u127 127),Z987,Z987⟩,⟨(R Z1971 u104 104),Z7588,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z2929 u104 104) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z5159 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,Z6030,Z1235,Z1235⟩,(R u108 Z2269 108),(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z647,Z5356,Z647,Z647⟩,⟨Z1409,Z6418,Z1409,Z1409⟩,(R u108 Z2487 108),Z3547⟩,⟨⟨(R u1 Z817 1),(R Z5514 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,Z6957,Z1723,Z1723⟩,Z2681,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4184 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z887,(R Z5601 u96 96),Z887,Z887⟩,⟨Z1764,Z7128,Z1764,Z1764⟩,(R Z2716 u84 84)⟩,⟨⟨(R u7 Z305 7),(R Z5086 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R Z5788 u127 127),Z1105,Z1105⟩,⟨(R u40 Z2035 40),Z7745,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z491,Z5201,Z491,Z491⟩,⟨Z1316,Z6134,Z1316,Z1316⟩,(R (R Z2320 u46 46) u61 61),Z3380⟩,⟨⟨Z700,Z5410,Z700,Z700⟩,⟨(R Z1496 u125 125),Z6713,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R Z2586 u54 54) u58 58),Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4914 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R Z5636 u96 96),Z935,Z935⟩,⟨(R (R Z1842 u35 35) u44 44),Z7298,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5116 u84 84) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5844,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2123 121),(R u121 Z3047 121)⟩,⟨⟨(R Z545 u67 67),(R Z5257 u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1368,Z6226,Z1368,Z1368⟩,(R u126 Z2388 126),Z3443⟩,⟨⟨(R u71 Z733 71),(R Z5435 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1564,Z6839,Z1564,Z1564⟩,Z2644,Z3710⟩⟩,⟨⟨⟨Z164,(R Z4986 u96 96),Z164,Z164⟩,⟨Z975,Z5666,Z975,Z975⟩,⟨(R u117 Z1900 117),Z7502,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R Z2876 u87 87) u127 127)⟩,⟨⟨(R Z386 u104 104),(R Z5136 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1197,Z5966,Z1197,Z1197⟩,(R (R Z2210 u35 35) u44 44),(R u126 Z3209 126)⟩,⟨⟨Z599,Z5325,Z599,Z599⟩,⟨Z1391,Z6346,Z1391,Z1391⟩,Z2434,Z3506⟩,⟨⟨Z782,Z5488,Z782,Z782⟩,⟨(R u1 Z1668 1),Z6898,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2669,Z3778⟩⟩,⟨⟨⟨Z267,(R (R Z5060 u84 84) u96 96),Z267,Z267⟩,⟨Z992,(R Z5731 u127 127),Z992,Z992⟩,⟨Z1975,Z7595,Z1975,Z1975⟩,(R u57 Z2941 57)⟩,⟨⟨Z440,(R Z5172 u84 84),Z440,Z440⟩,⟨(R u121 Z1265 121),Z6046,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u108 (R u76 Z2275 76) 108),Z3318⟩,⟨⟨Z652,Z5371,Z652,Z652⟩,⟨Z1424,Z6454,Z1424,Z1424⟩,(R u121 Z2535 121),Z3563⟩,⟨⟨(R u65 Z840 65),(R Z5519 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z6982,Z1734,Z1734⟩,Z2685,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26170 ok26170)
