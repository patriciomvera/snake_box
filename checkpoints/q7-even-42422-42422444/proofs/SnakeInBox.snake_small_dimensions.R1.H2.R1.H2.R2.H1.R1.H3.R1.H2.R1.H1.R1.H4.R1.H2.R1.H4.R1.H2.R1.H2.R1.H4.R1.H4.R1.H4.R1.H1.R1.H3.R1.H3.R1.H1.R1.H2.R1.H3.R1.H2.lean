import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s24225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109955995140103) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 1008918475173527628) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 855765300040679444) (lf 125907571876035) (lf 125907571876035)) (lf 69826572574767)) (node (node (lf 112709673787525) (lf 9150620974244193681436) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167038635) (lf 1103463281693196296) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793800333) (lf 7010591498306157215776) (lf 121509793800333) (lf 121509793800333)) (lf 16577781975)) (node (node (lf 10182981059645083369476) (lf 9150593965840568942644) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466419) (lf 1103483074513403936) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 96762929479728) (lf 66526426882121) (lf 66526426882121)) (lf 3293467)) (node (node (lf 18143888187405) (lf 1008916274136809536) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629418) (lf 8781397851398063046664) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15772475619) (lf 3211615))) (node (node (node (lf 1335435) (lf 1117015862219309152) (lf 1335435) (lf 1335435)) (node (lf 810742502000967812) (lf 1026937271729553492) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 7010510428015306260502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1080995317645164718)) (node (node (lf 1187979) (lf 1116987273641459756) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 1103466580496564236) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827023) (lf 7010555471708161441828) (lf 1827023) (lf 1827023)) (lf 16376365244)) (node (node (lf 10256632915856606773254) (lf 8855274924974350483510) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387139475112869908) (lf 134701180977188) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14161633435) (lf 1071957873766563896) (lf 14161633435) (lf 14161633435)) (lf 3244331)) (node (node (lf 8117414157133615939732) (lf 1117009263874179136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107357) (lf 1071931485487693832) (lf 12685107357) (lf 12685107357)) (lf 1099004218327990436) (lf 3228009))) (node (node (node (lf 9463472261) (lf 810733703289798684) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652258) (lf 9150666042126304673878) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874309) (lf 855766398478565398) (lf 57729796874309) (lf 57729796874309)) (lf 811059)) (node (node (lf 2214731785) (lf 819754092523339828) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 1103475377126588436) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 8191183122324250886182) (lf 14430134467) (lf 14430134467)) (lf 3350935)) (node (node (lf 10134659209) (lf 8265096208204882935862) (lf 10134659209) (lf 10134659209)) (node (lf 101717107957927) (lf 1103503966845255736) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1071964470836396100) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 10805829783) (lf 1053967664244621376) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 738667311682322444) (lf 105015911309471) (lf 105015911309471)) (lf 66527500755045) (lf 3449251))) (node (node (node (lf 13490004101) (lf 8265042150715703230492) (lf 13490004101) (lf 13490004101)) (node (lf 7046733833) (lf 9150621013826612281444) (lf 7046733833) (lf 7046733833)) (node (lf 13758980291) (lf 792718203792261146) (lf 13758980291) (lf 13758980291)) (lf 2007253)) (node (node (lf 1812127763) (lf 1080962874132135988) (lf 1812127763) (lf 1812127763)) (node (lf 3288719405) (lf 1103489670912180246) (lf 3288719405) (lf 3288719405)) (node (lf 9003002017000365523092) (lf 1071950177185366058) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260687)) (node (node (lf 85231410240267290920763402) (lf 1035930175722225722) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 134706147213416) (lf 1515577) (lf 1515577)) (lf 6510288977) (lf 3244369)) (node (node (lf 123705863954589) (lf 8412670170690432434248) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 675621314945531924) (lf 15235326147) (lf 15235326147)) (lf 1630363545429098570) (lf 1026919677798285323)))) (node (node (node (node (lf 548869) (lf 123151745286151) (lf 548869) (lf 548869)) (node (lf 3557072931) (lf 1117004866230616140) (lf 3557072931) (lf 3557072931)) (node (lf 117111747322053) (lf 5903651740395191353366) (lf 117111747322053) (lf 117111747322053)) (lf 110620845065368920025317422)) (node (node (lf 112710479093893) (lf 810742495222071340) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913990596238000266) (lf 1103472077786349576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 990904631520952460) (lf 855771895499833376) (lf 990904631520952460) (lf 990904631520952460)) (lf 2039929)) (node (node (lf 99516339626131) (lf 8855473082258443518004) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 134700912476192) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769417) (lf 1071953475720118320) (lf 66526963769417) (lf 66526963769417)) (lf 3211553)) (node (node (lf 1279039888305586188) (lf 1117002666804314176) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 103916399648923) (lf 8781442887394336833544) (lf 103916399648923) (lf 103916399648923)) (lf 15772442787) (lf 3342687))) (node (node (node (lf 1597603) (lf 1117018061242564708) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 8855491114249139077204) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794371) (lf 7010555464011580047382) (lf 15503794371) (lf 15503794371)) (lf 62129856913457)) (node (node (lf 1302667) (lf 954857687458938924) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 1103483073171226636) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 828752498369429540) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1040497)) (node (node (lf 10671546515) (lf 963870381587300406) (lf 10671546515) (lf 10671546515)) (node (lf 99517816152213) (lf 1103483074916057126) (lf 99517816152213) (lf 99517816152213)) (node (lf 120960373571738) (lf 104459510874174) (lf 120960373571738) (lf 120960373571738)) (lf 3506477)) (node (node (lf 1302559) (lf 1035945568885194816) (lf 1302559) (lf 1302559)) (node (lf 851282596235411612) (lf 6789077436038792790028) (lf 851282596235411612) (lf 851282596235411612)) (lf 108203214782563847118798886) (lf 3457387))) (node (node (node (lf 10000375941) (lf 819740902544556060) (lf 10000375941) (lf 10000375941)) (node (lf 7046750245) (lf 9150612004428334268512) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 8781532967083465801750) (lf 57729259970569) (lf 57729259970569)) (lf 2007267)) (node (node (lf 5436088337) (lf 9150404814656219037748) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 1103492969312894996) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 1071947978162110502) (lf 1744981) (lf 1744981)) (lf 3227913)) (node (node (lf 12416376969) (lf 963870384271835190) (lf 12416376969) (lf 12416376969)) (node (lf 101717107859607) (lf 134702925807678) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321431) (lf 1071967769371279434) (lf 15101321431) (lf 15101321431)) (lf 3309887)) (node (node (lf 12819095707) (lf 1053968763756265536) (lf 12819095707) (lf 12819095707)) (node (lf 105015844126878) (lf 8781442889593360089100) (lf 105015844126878) (lf 105015844126878)) (lf 8121032807) (lf 3219847))) (node (node (node (lf 221195) (lf 8265096193911231774748) (lf 221195) (lf 221195)) (node (lf 7046897673) (lf 9150666049822886068324) (lf 7046897673) (lf 7046897673)) (node (lf 15772278987) (lf 8781478926086960513050) (lf 15772278987) (lf 15772278987)) (lf 8121147495)) (node (node (lf 12013707411) (lf 8265042163909842763828) (lf 12013707411) (lf 12013707411)) (node (lf 7583703085) (lf 1103469879971020826) (lf 7583703085) (lf 7583703085)) (node (lf 14967038163) (lf 828759095439196208) (lf 14967038163) (lf 14967038163)) (lf 3195157)) (node (node (lf 10671595675) (lf 900822188511789114) (lf 10671595675) (lf 10671595675)) (node (lf 66524816023607) (lf 6051225685288554807304) (lf 66524816023607) (lf 66524816023607)) (lf 123709958095008) (lf 3375445)) (node (node (lf 15100813457) (lf 963880279876485192) (lf 15100813457) (lf 15100813457)) (node (lf 14161633475) (lf 7010456383720266088468) (lf 14161633475) (lf 14161633475)) (lf 131407411962059) (lf 100059853537291)))) (node (node (node (node (lf 286739) (lf 136347495432203) (lf 286739) (lf 286739)) (node (lf 6778429477) (lf 9150548947436481200212) (lf 6778429477) (lf 6778429477)) (node (lf 117111478853765) (lf 8781343815899115896854) (lf 117111478853765) (lf 117111478853765)) (lf 132507192058063)) (node (node (lf 7526974222789667537028) (lf 900814488306450476) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 1103486371437723656) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 87967910264864) (lf 6376005711) (lf 6376005711)) (lf 13872496543862660726840)) (node (node (lf 14295474325) (lf 9150666023434607001652) (lf 14295474325) (lf 14295474325)) (node (lf 12550856883) (lf 1103512761327796256) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449987481672) (lf 855785089639366712) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3326241)) (node (node (lf 103914386186389) (lf 1035940071326974016) (lf 103914386186389) (lf 103914386186389)) (node (lf 102816351084699) (lf 828737105206640648) (lf 102816351084699) (lf 102816351084699)) (lf 1603338648727339076) (lf 3424613))) (node (node (node (lf 1409359877) (lf 136348771008632) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 8412724221582542372950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909059) (lf 792716003695263766) (lf 15503909059) (lf 15503909059)) (lf 1974510)) (node (node (lf 1695903) (lf 1026915281496997932) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 134699570364428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 6789194543922755797030) (lf 1728595) (lf 1728595)) (lf 991329)) (node (node (lf 14429708439) (lf 1080963973643763766) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 1103483075184492586) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810637) (lf 104460584681534) (lf 1810637) (lf 1810637)) (lf 3391797)) (node (node (lf 6375612447) (lf 117656200593472) (lf 6375612447) (lf 6375612447)) (node (lf 35738356211759) (lf 7010456379322219577356) (lf 35738356211759) (lf 35738356211759)) (lf 131407143526567) (lf 3482023))) (node (node (node (lf 13221666949) (lf 954848888547180572) (lf 13221666949) (lf 13221666949)) (node (lf 3825524745) (lf 8855491120846208843872) (lf 3825524745) (lf 3825524745)) (node (lf 57730333745161) (lf 1071939182069088278) (lf 57730333745161) (lf 57730333745161)) (lf 2023635)) (node (node (lf 11879456909) (lf 900818886352961588) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 134700107366420) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522515988) (lf 8781442906086034505770) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195149)) (node (node (lf 12416458889) (lf 1035927978309894198) (lf 12416458889) (lf 12416458889)) (node (lf 105015642841239) (lf 134703731048522) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025162911) (lf 122052770775120) (lf 123710025162911) (lf 123710025162911)) (lf 3227973)) (node (node (lf 14966841503) (lf 1080992560946430016) (lf 14966841503) (lf 14966841503)) (node (lf 35738356228129) (lf 7231979437793722482700) (lf 35738356228129) (lf 35738356228129)) (lf 8121032805) (lf 85771235622940))) (node (node (node (lf 1269899) (lf 8265105201110486532124) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 9150666050922397696102) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 738678306798600224) (lf 44535388921925) (lf 44535388921925)) (lf 8523800663)) (node (node (lf 14161207443) (lf 918833288486420532) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 1103483074110750746) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653068439) (lf 855780693203468336) (lf 135804653068439) (lf 135804653068439)) (lf 3227927)) (node (node (lf 10671579283) (lf 1008908579568877626) (lf 10671579283) (lf 10671579283)) (node (lf 8120705081) (lf 6789140484234552836104) (lf 8120705081) (lf 8120705081)) (lf 1859683) (lf 3490133)) (node (node (lf 2886000675) (lf 1026930674659786824) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 6125057704176870785044) (lf 55531042054213) (lf 55531042054213)) (lf 130857656139946) (lf 1116992772475125814)))) (node (node (node (node (lf 1204357) (lf 1008916274136809479) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 1008922873220038740) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182341) (lf 720658409657204758) (lf 125908377182341) (lf 125908377182341)) (lf 1080995317913796814)) (node (node (lf 253969) (lf 1008900880973955116) (lf 253969) (lf 253969)) (node (lf 1351106279510458380) (lf 1103503963624030216) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449862223) (lf 6789149506826970382372) (lf 7449862223) (lf 7449862223)) (lf 16712106168)) (node (node (lf 99516339626117) (lf 7822257256844736544822) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 1103486373316771876) (lf 12550824083) (lf 12550824083)) (node (lf 14832722075) (lf 882806687403638840) (lf 14832722075) (lf 14832722075)) (lf 3457321)) (node (node (lf 103914386137229) (lf 1008922871206674496) (lf 103914386137229) (lf 103914386137229)) (node (lf 846779546229620890) (lf 882780300735184904) (lf 846779546229620890) (lf 846779546229620890)) (lf 1603338648727093284) (lf 3359079))) (node (node (node (lf 2483134469) (lf 8486276978811053899804) (lf 2483134469) (lf 2483134469)) (node (lf 100067236438178) (lf 8855464093750886432854) (lf 100067236438178) (lf 100067236438178)) (node (lf 126458200178888) (lf 828744800714293270) (lf 126458200178888) (lf 126458200178888)) (lf 1974448)) (node (node (lf 1140957193) (lf 8855491092258906521644) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1103466581033435156) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 7231952430489609371686) (lf 1745107) (lf 1745107)) (lf 794689)) (node (node (lf 118209782145171) (lf 8265042165009354391606) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 1103489673193881656) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 107758045757508) (lf 15101304989) (lf 15101304989)) (lf 3522869)) (node (node (lf 4228112407) (lf 1080987063388209216) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672799) (lf 720652912099065868) (lf 69823216672799) (lf 69823216672799)) (lf 16040911015) (lf 3539315))) (node (node (node (lf 319495) (lf 1035913683047809052) (lf 319495) (lf 319495)) (node (lf 3288637449) (lf 1080987064327864416) (lf 3288637449) (lf 3288637449)) (node (lf 12175202411205714526218) (lf 8781370839695903424538) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1728691)) (node (node (lf 792721505079361672) (lf 1008905279020466228) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819226791) (lf 1103473178237517846) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 909820589123387434) (lf 121510330671253) (lf 121510330671253)) (lf 3326221)) (node (node (lf 101165137297544) (lf 954865381221597242) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076653869361651925142) (lf 134706147213392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 130849266532440) (lf 1843297) (lf 1843297)) (lf 3244363)) (node (node (lf 10625756950164884652048) (lf 131949851967552) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 1071933684510949388) (lf 5033730115) (lf 5033730115)) (lf 8121032777) (lf 1116987274916986924))) (node (node (node (lf 42334217805837) (lf 9150593952646429409308) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 1080992561886003306) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 6789194540624220913696) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 7986667575)) (node (node (lf 1220629) (lf 954862085505450036) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 134700509888538) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106603593) (lf 8781532981377116962864) (lf 48934106603593) (lf 48934106603593)) (lf 3162395)) (node (node (lf 1286173) (lf 1080966173606936634) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 6494001586253917896712) (lf 16711622837) (lf 16711622837)) (lf 15504023779) (lf 3227993)) (node (node (lf 15235063971) (lf 1080973870188331080) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 7010555462912068419604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1957999) (lf 102263910039610))))) (node (node (node (node (node (lf 90117) (lf 116553870213127) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 1026932873683042380) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 1071938082557263892) (lf 117111747289283) (lf 117111747289283)) (lf 69826438324327)) (node (node (lf 95118293082253) (lf 1035913684658733084) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167022243) (lf 1103464381204840456) (lf 129205167022243) (lf 129205167022243)) (node (lf 120960038027460) (lf 828750298272432160) (lf 120960038027460) (lf 120960038027460)) (lf 16577781943)) (node (node (lf 10537312403) (lf 1008905281033994292) (lf 10537312403) (lf 10537312403)) (node (lf 3691421747) (lf 1103486373048336416) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 96764003221552) (lf 53332287332425) (lf 53332287332425)) (lf 3440925)) (node (node (lf 10477894764999764770828) (lf 1026930672914726976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1414164371814629402) (lf 6789194527430081380360) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15504007363) (lf 3244383))) (node (node (node (lf 1597579) (lf 123153758814219) (lf 1597579) (lf 1597579)) (node (lf 1026919682631049378) (lf 8855473099850629562452) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172895966150788) (lf 6494019608349008805910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1076488969238724782)) (node (node (lf 1302673) (lf 94566456229932) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 1103469879031496716) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958095) (lf 792723701350400036) (lf 1958095) (lf 1958095)) (lf 8523735103)) (node (node (lf 10256777031044682629126) (lf 9150422830154240180278) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387137825643986964) (lf 1103503965503078436) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060556353738) (lf 101162049798200) (lf 122060556353738) (lf 122060556353738)) (lf 3309867)) (node (node (lf 8117414157133615939724) (lf 116556688949312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058221) (lf 6051198665889813790732) (lf 12685058221) (lf 12685058221)) (lf 134155788124324) (lf 3359083))) (node (node (node (lf 10000343173) (lf 6863008536317934354460) (lf 10000343173) (lf 10000343173)) (node (lf 3288653861) (lf 1080981566769725526) (lf 3288653861) (lf 3288653861)) (node (lf 44535120437257) (lf 855766399552307222) (lf 44535120437257) (lf 44535120437257)) (lf 679987)) (node (node (lf 3288473609) (lf 8264961099116549947444) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1103483073708097556) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 828753597881057318) (lf 14430134419) (lf 14430134419)) (lf 3547567)) (node (node (lf 12416376981) (lf 9150539923744552026166) (lf 12416376981) (lf 12416376981)) (node (lf 101717107957911) (lf 134702523285560) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913153249393488019486) (lf 1071964470836527172) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3359035)) (node (node (lf 12819112095) (lf 1080989262411497536) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 6272640659568023879692) (lf 860289795624386718) (lf 860289795624386718)) (lf 57731273498697) (lf 3473785))) (node (node (node (lf 13490069641) (lf 8412616103305648078876) (lf 13490069641) (lf 13490069641)) (node (lf 3825606665) (lf 1035953267077333092) (lf 3825606665) (lf 3825606665)) (node (lf 129206375243971) (lf 8781442897289941483546) (lf 129206375243971) (lf 129206375243971)) (lf 2007221)) (node (node (lf 5570224147) (lf 1116991671687970868) (lf 5570224147) (lf 5570224147)) (node (lf 4362477615) (lf 134700241387542) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653250196) (lf 828759093828583472) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293455)) (node (node (lf 10404098780955983101962) (lf 1080966172667019322) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35737953558581) (lf 6051162634893771505672) (lf 35737953558581) (lf 35737953558581)) (lf 53332287299617) (lf 3260753)) (node (node (lf 15100813471) (lf 9150539933640156676168) (lf 15100813471) (lf 15100813471)) (node (lf 1663171) (lf 8781325800401094754324) (lf 1663171) (lf 1663171)) (lf 1630363545429098538) (lf 1080962874132037643)))) (node (node (node (node (lf 155655) (lf 123151745286155) (lf 155655) (lf 155655)) (node (lf 3557138469) (lf 8265105231896812109908) (lf 3557138469) (lf 3557138469)) (node (lf 125907840344261) (lf 6789095455934860443670) (lf 125907840344261) (lf 125907840344261)) (lf 132507192090855)) (node (node (lf 112711552835717) (lf 9150395803058917769260) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 1103473177297993736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120960037978252) (lf 855771896036704288) (lf 120960037978252) (lf 120960037978252)) (lf 8121032793)) (node (node (lf 117110136283283) (lf 9150620987438333214772) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 134700912541728) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210438565960) (lf 999895881279586352) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3244321)) (node (node (lf 88521223397525) (lf 109959619084352) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916399583387) (lf 7010591485112017682440) (lf 103916399583387) (lf 103916399583387)) (lf 8634112179769926238370) (lf 3514795))) (node (node (node (lf 873787397950750852) (lf 1117019160754192486) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1026919682631049348) (lf 9150666041026793046100) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14430101705) (lf 7231916392896497319958) (lf 14430101705) (lf 14430101705)) (lf 62129856716849)) (node (node (lf 1433739) (lf 1008900882987483180) (lf 1433739) (lf 1433739)) (node (lf 103915728511117) (lf 1103489670241091596) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553901350691461298487312) (lf 855774096133701668) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1040481)) (node (node (lf 12282159251) (lf 1008906378532094006) (lf 12282159251) (lf 12282159251)) (node (lf 103916265447589) (lf 134701315129382) (lf 103916265447589) (lf 103916265447589)) (node (lf 122059885199514) (lf 999903577189777470) (lf 122059885199514) (lf 122059885199514)) (lf 3522861)) (node (node (lf 2214846491) (lf 1053959967663112256) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 6051225687487578062860) (lf 1564735) (lf 1564735)) (lf 13208400238713586335782) (lf 3506539))) (node (node (node (lf 11074117765) (lf 837755296893321244) (lf 11074117765) (lf 11074117765)) (node (lf 3825606695) (lf 1026943868799320160) (lf 3825606695) (lf 3825606695)) (node (lf 57730333810761) (lf 82470352060438) (lf 57730333810761) (lf 57730333810761)) (lf 2007251)) (node (node (lf 5436219409) (lf 819754096684089396) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 134700107169812) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 7010555475006696325162) (lf 46734814781461) (lf 46734814781461)) (lf 3260681)) (node (node (lf 10805747849) (lf 9150593966940080570422) (lf 10805747849) (lf 10805747849)) (node (lf 135802102669479) (lf 134703328395332) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321423) (lf 1071967769371410506) (lf 15101321423) (lf 15101321423)) (lf 3350935)) (node (node (lf 14966579355) (lf 1080990361923141696) (lf 14966579355) (lf 14966579355)) (node (lf 105015575691422) (lf 7010591487311040937996) (lf 105015575691422) (lf 105015575691422)) (lf 7047274569) (lf 3416479))) (node (node (node (lf 352267) (lf 8412670146501176623132) (lf 352267) (lf 352267)) (node (lf 10920940896786848202788) (lf 1080989263351119972) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 15772246211) (lf 855768597501820954) (lf 15772246211) (lf 15772246211)) (lf 8121147479)) (node (node (lf 14161191059) (lf 8412616116499787612212) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 1103472078994309146) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134423) (lf 8781478938181588418608) (lf 14430134423) (lf 14430134423)) (lf 3227925)) (node (node (lf 10537361555) (lf 954865384040333370) (lf 10537361555) (lf 10537361555)) (node (lf 8120639543) (lf 720650713075810312) (lf 8120639543) (lf 8120639543)) (lf 123709958095008) (lf 3391829)) (node (node (lf 1008894837821505680) (lf 8412724213885960978504) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235375299) (lf 6051252713483388846100) (lf 15235375299) (lf 15235375299)) (lf 131407411962027) (lf 100064886784054)))) (node (node (node (node (lf 548883) (lf 136348770959424) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 8412724220483030745172) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 6789122477532624715798) (lf 125907571875973) (lf 125907571875973)) (lf 132507192058031)) (node (node (lf 7527046280383705464964) (lf 918828887084367916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 1103489669972656136) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 8781650066171335786528) (lf 7449747535) (lf 7449747535)) (lf 16712122612)) (node (node (lf 12147925125) (lf 1080962875072053300) (lf 12147925125) (lf 12147925125)) (node (lf 12282388643) (lf 1103473179177041956) (lf 12282388643) (lf 12282388643)) (node (lf 14967087307) (lf 855785090176237624) (lf 14967087307) (lf 14967087307)) (lf 3227943)) (node (node (lf 88521223348365) (lf 1117004865827602496) (lf 88521223348365) (lf 88521223348365)) (node (lf 855787295844221098) (lf 855758702970912776) (lf 855787295844221098) (lf 855787295844221098)) (lf 1603338648727339044) (lf 3457381))) (node (node (node (lf 2483101701) (lf 6641602571436743295004) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360931) (lf 8855446079352376918102) (lf 100617059360931) (lf 100617059360931)) (node (lf 117661570236610) (lf 792716004769005590) (lf 117661570236610) (lf 117661570236610)) (lf 16175186096)) (node (node (lf 1695919) (lf 8634112148975479734316) (lf 1695919) (lf 1695919)) (node (lf 846773498580123788) (lf 1103503963892465676) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5839167571) (lf 7010555472807673069606) (lf 5839167571) (lf 5839167571)) (lf 991297)) (node (node (lf 14429905047) (lf 1116992771199598646) (lf 14429905047) (lf 14429905047)) (node (lf 9002857885867424759956) (lf 134701583564842) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810589) (lf 1071961172301512766) (lf 1810589) (lf 1810589)) (lf 3424565)) (node (node (lf 2080595991) (lf 1026943867054456896) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956087) (lf 6051252709085342334988) (lf 69823350956087) (lf 69823350956087)) (lf 15504007335) (lf 3359091))) (node (node (node (lf 13221798021) (lf 963856087936139292) (lf 13221798021) (lf 13221798021)) (node (lf 7046897703) (lf 9150639026026098540640) (lf 7046897703) (lf 7046897703)) (node (lf 13490495625) (lf 6051252716781923729434) (lf 13490495625) (lf 13490495625)) (lf 2023603)) (node (node (lf 10805715081) (lf 918833285130879028) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 1103466581167652886) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 7010591503803715354666) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244301)) (node (node (lf 828750302433935496) (lf 1080963974583681078) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802505322663) (lf 16442392656) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038159) (lf 130849266532432) (lf 14967038159) (lf 14967038159)) (lf 3342661)) (node (node (lf 1318945) (lf 1117021358502264896) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 882782499758440460) (lf 35738356162593) (lf 35738356162593)) (lf 7047258185) (lf 1116978478823964700))) (node (node (node (lf 1400971) (lf 9150548916650155622428) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 1080990362862747750) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 6789149504627947126816) (lf 44535388921869) (lf 44535388921869)) (lf 8523800631)) (node (node (lf 12013756563) (lf 7896161325630509187124) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 1103486372645683226) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577650839) (lf 8781505959779352690736) (lf 16577650839) (lf 16577650839)) (lf 3277079)) (node (node (lf 12550660251) (lf 1026922978078392378) (lf 12550660251) (lf 12550660251)) (node (lf 12416639157) (lf 7010501413119470108680) (lf 12416639157) (lf 12416639157)) (lf 6913040483) (lf 3539285)) (node (node (lf 11208532131) (lf 9150620998433449492552) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 738671709728833556) (lf 55531042086981) (lf 55531042086981)) (lf 130857655943338) (lf 100064014286859)))) (node (node (node (node (lf 1335429) (lf 1117002668079775816) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 8486529211176512684116) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 720658410730946582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1080995317913796782)) (node (node (lf 385055) (lf 1026915279751872556) (lf 385055) (lf 385055)) (node (lf 1351104630041640972) (lf 134699302060040) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695947) (lf 747687705076613156) (lf 1695947) (lf 1695947)) (lf 2007261)) (node (node (lf 117110136283269) (lf 7896044233139708969014) (lf 117110136283269) (lf 117110136283269)) (node (lf 6863008549520194945170) (lf 1103489671851704356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14967005387) (lf 882806689014251576) (lf 14967005387) (lf 14967005387)) (lf 3522857)) (node (node (lf 121506572181645) (lf 1026937269984591936) (lf 121506572181645) (lf 121506572181645)) (node (lf 855786745484361882) (lf 74772696924168) (lf 855786745484361882) (lf 855786745484361882)) (lf 125909316706469) (lf 3408231))) (node (node (node (lf 4630618117) (lf 774704906270769180) (lf 4630618117) (lf 4630618117)) (node (lf 126455515504802) (lf 9150611998930776129622) (lf 126455515504802) (lf 126455515504802)) (node (lf 126458200178882) (lf 828744801788035094) (lf 126458200178882) (lf 126458200178882)) (lf 974947)) (node (node (lf 2214731789) (lf 9150666019036560490540) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1103469879568367636) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 7453313359374526644262) (lf 14295916739) (lf 14295916739)) (lf 3227907)) (node (node (lf 118209782210711) (lf 9150485880549023481910) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638441930775) (lf 1103492971728814136) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832804045) (lf 107759119499332) (lf 14832804045) (lf 14832804045)) (lf 3359031)) (node (node (lf 6375596055) (lf 1117015860944044096) (lf 6375596055) (lf 6375596055)) (node (lf 96111964126363120197550110) (lf 6125057699778824273932) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16577781927) (lf 3252619))) (node (node (node (lf 1122313) (lf 1080949679992602652) (lf 1122313) (lf 1122313)) (node (lf 7046832165) (lf 1117015861346893920) (lf 7046832165) (lf 7046832165)) (node (lf 99740291179273090748661770) (lf 6125057707475405668378) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1108019663920054450)) (node (node (lf 1204243) (lf 1026919677798383668) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 1103475377260806166) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364932) (lf 93465468338218) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162383)) (node (node (lf 101165808402568) (lf 963872580610555962) (lf 101165808402568) (lf 101165808402568)) (node (lf 9076626847213796245654) (lf 134705073340504) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018385) (lf 1071978764487688286) (lf 53332690018385) (lf 53332690018385)) (lf 3490125)) (node (node (lf 87046201075363972919820304) (lf 136347898544192) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1614019) (lf 5903633724897170210836) (lf 1614019) (lf 1614019)) (lf 108807751488355205487820872) (lf 94566456066059))) (node (node (node (lf 80999653353768227677749252) (lf 1008892086894460956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 1117021358905032810) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849541) (lf 792721501253402656) (lf 121509793849541) (lf 121509793849541)) (lf 16712130791)) (node (node (lf 46732801187861) (lf 8265105214304626065460) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 1103472079396962336) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882133) (lf 909823887658270768) (lf 66526426882133) (lf 66526426882133)) (lf 3195163)) (node (node (lf 18143888236565) (lf 1116994970625966138) (lf 18143888236565) (lf 18143888236565)) (node (lf 136351858475188) (lf 6789149491433807593480) (lf 136351858475188) (lf 136351858475188)) (lf 15772459235) (lf 3277145)) (node (node (lf 11476983971) (lf 1117002667207360584) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115943860034904068) (lf 792714905257377812) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 62129856929895) (lf 1116994971498381370))))) (node (node (node (node (node (lf 155653) (lf 116553870213131) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 1035940072937799756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 1071938082557329428) (lf 125907840311491) (lf 125907840311491)) (lf 69826438291535)) (node (node (lf 112710479126669) (lf 1080949680932519964) (lf 112710479126669) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 1103466580228128776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713499443340) (lf 828750299346173984) (lf 112713499443340) (lf 112713499443340)) (lf 16577650871)) (node (node (lf 12147925139) (lf 9150611980239078457396) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 1103489671583268896) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 1071953475720052784) (lf 66526963769429) (lf 66526963769429)) (lf 3490077)) (node (node (lf 1279039888305635340) (lf 1035937872303685696) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414162721943142426) (lf 7010555456314998652936) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15504007331) (lf 3277151))) (node (node (node (lf 1335443) (lf 123154631475296) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 9150621005030519259220) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167501956) (lf 765694407004733462) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1974385)) (node (node (lf 1433745) (lf 900814491930394668) (lf 1433745) (lf 1433745)) (node (lf 103915460059277) (lf 1103472078054785036) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040845519) (lf 8781442902787499622436) (lf 16040845519) (lf 16040845519)) (lf 69826438225983)) (node (node (lf 10256777044238822162438) (lf 900819985864589366) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1387139475112755220) (lf 134701181108260) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122060556353690) (lf 1071957873766629432) (lf 122060556353690) (lf 122060556353690)) (lf 3375405)) (node (node (lf 8117414155484147122316) (lf 1008923970718318656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 6124985642184786214924) (lf 12685058205) (lf 12685058205)) (lf 1892455) (lf 3391851))) (node (node (node (lf 11074084997) (lf 819740898383806492) (lf 11074084997) (lf 11074084997)) (node (lf 3825524773) (lf 1117010363788755030) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745221) (lf 8781505945485701529622) (lf 57730333745221) (lf 57730333745221)) (lf 1666396739890462770)) (node (node (lf 5435957257) (lf 8486322028001467220020) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 1103486372243030036) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 8781478932684030279718) (lf 1728707) (lf 1728707)) (lf 3178761)) (node (node (lf 10805764233) (lf 954863185017077814) (lf 10805764233) (lf 10805764233)) (node (lf 105015777091751) (lf 1103512762938409016) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288357932668928030) (lf 111057654382666) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3391803)) (node (node (lf 14966595743) (lf 1117018059967332416) (lf 14966595743) (lf 14966595743)) (node (lf 105015844192430) (lf 6789149493632830849036) (lf 105015844192430) (lf 105015844192430)) (lf 7047274597) (lf 3539321))) (node (node (node (lf 109960827576452) (lf 9150485866255372320796) (lf 109960827576452) (lf 109960827576452)) (node (lf 7046897713) (lf 8855491123045232099428) (lf 7046897713) (lf 7046897713)) (node (lf 15772262603) (lf 7010591495007622332442) (lf 15772262603) (lf 15772262603)) (lf 2023543)) (node (node (lf 10134659219) (lf 98964502741044) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 134700241453078) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 828759094365454384) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 10404224881745549475850) (lf 1116994970222854202) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 3825655861) (lf 6272523563778688778248) (lf 3825655861) (lf 3825655861)) (lf 123710025212065) (lf 3293521)) (node (node (lf 10805813393) (lf 8265105225299742343240) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 6051225691885624573972) (lf 1728707) (lf 1728707)) (lf 1630363545428901930) (lf 1116991672963498036)))) (node (node (node (node (lf 548871) (lf 123154631229504) (lf 548871) (lf 548871)) (node (lf 6778363941) (lf 8412679184486756958292) (lf 6778363941) (lf 6778363941)) (node (lf 112713432342661) (lf 7010456384819777716246) (lf 112713432342661) (lf 112713432342661)) (lf 132507192090831)) (node (node (lf 112711552966797) (lf 810742499382820908) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 1103475376321282056) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 8191210140623480274976) (lf 1695823) (lf 1695823)) (lf 8121032761)) (node (node (lf 10537312389) (lf 1035926878798266420) (lf 10537312389) (lf 10537312389)) (node (lf 12148170915) (lf 1103503965234642976) (lf 12148170915) (lf 12148170915)) (node (lf 12691900403601495457864) (lf 8781650074967428808752) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3277089)) (node (node (lf 88521223397517) (lf 963882476215304256) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 7231952413996934955016) (lf 105015911276699) (lf 105015911276699)) (lf 1876069) (lf 3375461))) (node (node (node (lf 1089541) (lf 1117021359777448042) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1080980467258097748) (lf 1368103) (lf 1368103)) (node (lf 15503843529) (lf 7453277321781414592534) (lf 15503843529) (lf 15503843529)) (lf 7584161873)) (node (node (lf 1695883) (lf 8855464070661142249516) (lf 1695883) (lf 1695883)) (node (lf 103915460010125) (lf 1103492968776024076) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461298454544) (lf 1071946878650482724) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1040449)) (node (node (lf 14429642899) (lf 1026920777310011446) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 134701315194918) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843421) (lf 104460584615998) (lf 1843421) (lf 1843421)) (lf 3309873)) (node (node (lf 2214846487) (lf 1080981565829988416) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244535) (lf 6125012663782550487052) (lf 35738356244535) (lf 35738356244535)) (lf 13208400242012188368934) (lf 3285391))) (node (node (node (lf 13221601413) (lf 837755301054070812) (lf 13221601413) (lf 13221601413)) (node (lf 3288653833) (lf 8855473106447699329120) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852041) (lf 82470352125974) (lf 48933703852041) (lf 48933703852041)) (lf 2007219)) (node (node (lf 9731940489) (lf 837768491032854580) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 134700107235348) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 792726998811541546) (lf 48933972254741) (lf 48933972254741)) (lf 3326217)) (node (node (lf 12416458901) (lf 1008906380545622070) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669463) (lf 134703328460868) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321375) (lf 6980042832) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 12819095703) (lf 1117019159478976576) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 828739304229896204) (lf 860289795624386718) (lf 860289795624386718)) (lf 7584161893) (lf 3383707))) (node (node (node (lf 614411) (lf 9150539909450900865052) (lf 614411) (lf 614411)) (node (lf 10920940896786177097736) (lf 1117018060370149476) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 8634004080183119200394) (lf 84669375315994) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121147447)) (node (node (lf 10403111059) (lf 9150485879449511854132) (lf 10403111059) (lf 10403111059)) (node (lf 7583834161) (lf 1103473178505953306) (lf 7583834161) (lf 7583834161)) (node (lf 16577716439) (lf 7231979457584931782704) (lf 16577716439) (lf 16577716439)) (lf 3162391)) (node (node (lf 12550643867) (lf 963872583295090746) (lf 12550643867) (lf 12550643867)) (node (lf 4362543157) (lf 6125057697579801018376) (lf 4362543157) (lf 4362543157)) (lf 15101313184) (lf 3424597)) (node (node (lf 1335331) (lf 9150593976835685220424) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 6125039689778361270292) (lf 1613893) (lf 1613893)) (lf 131407411765419) (lf 954863182198259723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456241163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 8855446078252865290324) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289221) (lf 7010483406417541988374) (lf 117111747289221) (lf 117111747289221)) (lf 131407411994831)) (node (node (lf 7527046286980976582794) (lf 954857684640202796) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068262641749675245580) (lf 134699301863432) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 1071944679627227168) (lf 6375989323) (lf 6375989323)) (lf 136905708437688)) (node (node (lf 14295408773) (lf 1116991672091082804) (lf 14295408773) (lf 14295408773)) (node (lf 12282388627) (lf 1103475378200330276) (lf 12282388627) (lf 12282388627)) (node (lf 14967087259) (lf 8191210153817619808312) (lf 14967087259) (lf 14967087259)) (lf 3375401)) (node (node (lf 103914654638221) (lf 112158642372672) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844221082) (lf 882780299124572168) (lf 855787295844221082) (lf 855787295844221082)) (lf 13134550210374361710628) (lf 3506533))) (node (node (node (lf 4630585349) (lf 6715389547731715719196) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 9150593984532266614870) (lf 127005875298467) (lf 127005875298467)) (node (lf 126457663258818) (lf 8781442895090918227990) (lf 126457663258818) (lf 126457663258818)) (lf 16175186096)) (node (node (lf 927837191354318986) (lf 8855473077860397006892) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 846771849111306380) (lf 134699570495500) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839151171) (lf 792724800862027814) (lf 5839151171) (lf 5839151171)) (lf 925793)) (node (node (lf 100615985488019) (lf 100064014368822) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 134701583630378) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305045) (lf 8781650082664010203198) (lf 15101305045) (lf 15101305045)) (lf 3473717)) (node (node (lf 4228112411) (lf 1035951066443415616) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148527) (lf 6125039685380314759180) (lf 34638576148527) (lf 34638576148527)) (lf 16577847527) (lf 3391859))) (node (node (node (lf 73735) (lf 1008892084880932892) (lf 73735) (lf 73735)) (node (lf 7046750217) (lf 1053965466563592288) (lf 7046750217) (lf 7046750217)) (node (lf 13490487432) (lf 6125039693076896153626) (lf 13490487432) (lf 13490487432)) (lf 1859795)) (node (node (lf 11879456905) (lf 954862082686713908) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1103469879702585366) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522401300) (lf 828755795830571050) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260685)) (node (node (lf 87970997764232) (lf 1116992771602710582) (lf 87970997764232) (lf 87970997764232)) (node (lf 7010591510958326464662) (lf 134705073340496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038111) (lf 122052770775128) (lf 14967038111) (lf 14967038111)) (lf 3162443)) (node (node (lf 53330676293661) (lf 128651317035072) (lf 53330676293661) (lf 53330676293661)) (node (lf 35737953509409) (lf 76972793921548) (lf 35737953509409) (lf 35737953509409)) (lf 8121098345) (lf 85770362912779))) (node (node (node (lf 1663115) (lf 963856090620674076) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 1117019159881777254) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 7010510433512864399392) (lf 42336231399437) (lf 42336231399437)) (lf 7986798679)) (node (node (lf 14161240211) (lf 8265096207105371308084) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409680) (lf 1103489671180615706) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568553951382) (lf 882802289893998640) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293463)) (node (node (lf 12550627475) (lf 8855473085556978401338) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297269) (lf 738665112659066888) (lf 136901614297269) (lf 136901614297269)) (lf 7181475939) (lf 3178841)) (node (node (lf 11476967587) (lf 1035937873914544200) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 6789149498030877360148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 129207784521898) (lf 100064887291958)))) (node (node (node (node (lf 1597573) (lf 1026938372113596502) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 8855464092651374805076) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 8781370837496880168982) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8855513644349823500462)) (node (node (lf 647199) (lf 1035922479140831276) (lf 647199) (lf 647199)) (node (lf 1351106279510409228) (lf 1103463281961631756) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 8781397866791225835556) (lf 14966972619) (lf 14966972619)) (lf 2007229)) (node (node (lf 7822230220957683957892) (lf 8264979114614571089974) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 1103492970386636836) (lf 1482805) (lf 1482805)) (node (lf 14967005339) (lf 8781532985775163473976) (lf 14967005339) (lf 14967005339)) (lf 3162411)) (node (node (lf 6936696433977169445004) (lf 1035944469373550656) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107381) (lf 74773770665992) (lf 12685107381) (lf 12685107381)) (lf 134155788370116) (lf 3457383))) (node (node (node (lf 4630683653) (lf 810733699129049116) (lf 4630683653) (lf 4630683653)) (node (lf 126456052375714) (lf 1026938371241181270) (lf 126456052375714) (lf 126456052375714)) (node (lf 1646665) (lf 8781478923887937257494) (lf 1646665) (lf 1646665)) (lf 974899)) (node (node (lf 3288473613) (lf 1080958477025542188) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 1103472078591655956) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 828753596270444582) (lf 14295916691) (lf 14295916691)) (lf 3285391)) (node (node (lf 963870386419851410) (lf 900819989488533558) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 34638307581975) (lf 134702523088952) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 1071964470836330564) (lf 14832803997) (lf 14832803997)) (lf 3408183)) (node (node (lf 6375858207) (lf 123153758814272) (lf 6375858207) (lf 6375858207)) (node (lf 96114251527134608588390430) (lf 6789140486433576091660) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1108016365720846502) (lf 3375481))) (node (node (node (lf 4899086345) (lf 1116978477548437532) (lf 4899086345) (lf 4899086345)) (node (lf 3825508361) (lf 8634112179761805312100) (lf 3825508361) (lf 3825508361)) (node (lf 12175328513094859710474) (lf 738675008263716890) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 2040053)) (node (node (lf 1543675923) (lf 1035926877187342388) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 1103483073842315286) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364884) (lf 93465468403754) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211535)) (node (node (lf 101165808386184) (lf 1008908577555349562) (lf 101165808386184) (lf 101165808386184)) (node (lf 9076653869361651826838) (lf 16442523736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332690018337) (lf 3178833)) (node (node (lf 10625756967207516225552) (lf 7896161336625625464904) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624713411) (lf 6493929535256949604372) (lf 13624713411) (lf 13624713411)) (lf 1925227) (lf 98960341893131))) (node (node (node (lf 81000833945388945089052676) (lf 9150611967044938924060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 1117024657439916144) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 792721502327144480) (lf 112713566560397) (lf 112713566560397)) (lf 16712130775)) (node (node (lf 10182836931262867980292) (lf 9150548929844295155764) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 131953275027600) (lf 1103473178908606496) (lf 131953275027600) (lf 131953275027600)) (node (lf 53332287348809) (lf 909823888732012592) (lf 53332287348809) (lf 53332287348809)) (lf 3244315)) (node (node (lf 18143888236557) (lf 954873077803057216) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 7010510420318724866056) (lf 1531963) (lf 1531963)) (lf 15369789635) (lf 3342681)) (node (node (lf 12013854883) (lf 9150539935839179931724) (lf 12013854883) (lf 12013854883)) (node (lf 112713432342723) (lf 8781442893991406600212) (lf 112713432342723) (lf 112713432342723)) (lf 69826572574827) (lf 102263037575179))))) (node (node (node (node (node (lf 286725) (lf 116557561364544) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 1080976069211586636) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 1071938082557460500) (lf 125908377182403) (lf 125908377182403)) (lf 69826438291503)) (node (node (lf 112711552868493) (lf 1116978477951549468) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 1103469878763061256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120960038027404) (lf 8781478929385495396384) (lf 120960038027404) (lf 120960038027404)) (lf 1117028512710705334)) (node (node (lf 14295408787) (lf 1026919679543509044) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 1103492970118201376) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 96764003287088) (lf 66526426865737) (lf 66526426865737)) (lf 3178785)) (node (node (lf 1279038238836817932) (lf 1080973869248479296) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399648939) (lf 792708308187611144) (lf 103916399648939) (lf 103916399648939)) (lf 15772442819) (lf 3318163))) (node (node (node (lf 1597587) (lf 1035953267949748324) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 1035944470984310868) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430052547) (lf 6789194535126662774806) (lf 14430052547) (lf 14430052547)) (lf 62129856913489)) (node (node (lf 1695889) (lf 9150539918246993887276) (lf 1695889) (lf 1695889)) (node (lf 103915728511141) (lf 1103473177566429196) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553310987325458780586000) (lf 7010591500505180471332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1040505)) (node (node (lf 10256777044239291965446) (lf 954863182198341686) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103915996995749) (lf 1103512761596231716) (lf 103915996995749) (lf 103915996995749)) (node (lf 122060556288154) (lf 1071957873766760504) (lf 122060556288154) (lf 122060556288154)) (lf 3457325)) (node (node (lf 8117414157133615890572) (lf 1026938369496236096) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12684992669) (lf 7010429357724455305228) (lf 12684992669) (lf 12684992669)) (lf 61029942616103) (lf 3441003))) (node (node (node (lf 13221568645) (lf 9150404801462079504412) (lf 13221568645) (lf 13221568645)) (node (lf 2617548809) (lf 8486529217773582450784) (lf 2617548809) (lf 2617548809)) (node (lf 48933166948361) (lf 882787997316579350) (lf 48933166948361) (lf 48933166948361)) (lf 2023669)) (node (node (lf 3288604689) (lf 8855256909476329340980) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 1103489670777962516) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 855775195645329446) (lf 1728659) (lf 1728659)) (lf 3211529)) (node (node (lf 12416458903) (lf 9150548930943806783542) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091735) (lf 134702925742142) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658228184424395685918) (lf 1071967769371213898) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3506491)) (node (node (lf 10671579287) (lf 125352782102592) (lf 10671579287) (lf 10671579287)) (node (lf 105015844192414) (lf 792710507210866700) (lf 105015844192414) (lf 105015844192414)) (lf 7584161895) (lf 3187075))) (node (node (node (lf 106507) (lf 7896161312436369653788) (lf 106507) (lf 106507)) (node (lf 7046832137) (lf 1053967665586847844) (lf 7046832137) (lf 7046832137)) (node (lf 13893198019) (lf 828746999737548826) (lf 13893198019) (lf 13893198019)) (lf 8523817079)) (node (node (lf 10403094675) (lf 7822320306140008218676) (lf 10403094675) (lf 10403094675)) (node (lf 4362477613) (lf 134700241584150) (lf 4362477613) (lf 4362477613)) (node (lf 52232775720983) (lf 8191183127821809025072) (lf 52232775720983) (lf 52232775720983)) (lf 3178773)) (node (node (lf 10404224882845061103626) (lf 102263037624378) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4362543159) (lf 6051198663690790535176) (lf 4362543159) (lf 4362543159)) (lf 15101313244) (lf 3342673)) (node (node (lf 15100813469) (lf 9150548940839411433544) (lf 15100813469) (lf 15100813469)) (node (lf 1859779) (lf 6125012668180596998164) (lf 1859779) (lf 1859779)) (lf 1630361895557480490) (lf 98964502642699)))) (node (node (node (node (lf 155659) (lf 125353654517824) (lf 155659) (lf 155659)) (node (lf 3557072901) (lf 8855401042256591503444) (lf 3557072901) (lf 3557072901)) (node (lf 125908377215173) (lf 693636812966674454) (lf 125908377215173) (lf 125908377215173)) (lf 132507192090799)) (node (node (lf 6346382602072256233604) (lf 819749698637578284) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 1103483072902791176) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 87967910199328) (lf 5436465227) (lf 5436465227)) (lf 66527500640313)) (node (node (lf 12147990677) (lf 1053941277307781172) (lf 12147990677) (lf 12147990677)) (node (lf 12148170899) (lf 134700912672800) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987498056) (lf 1071953475720249392) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3293473)) (node (node (lf 86322065875085) (lf 1026932871938015296) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 828737103596027912) (lf 105015911211163) (lf 105015911211163)) (lf 57731139018789) (lf 3391845))) (node (node (node (lf 872488965) (lf 136347898544139) (lf 872488965) (lf 872488965)) (node (lf 6912663591) (lf 1117009264277127252) (lf 6912663591) (lf 6912663591)) (node (lf 15503909065) (lf 792716003158392854) (lf 15503909065) (lf 15503909065)) (lf 62129454063665)) (node (node (lf 1433759) (lf 9150611975841031946284) (lf 1433759) (lf 1433759)) (node (lf 846773498580123812) (lf 134699570298892) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 101553901350691461164236816) (lf 6789167522324991524902) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 991345)) (node (node (lf 12282224791) (lf 1035927976698970166) (lf 12282224791) (lf 12282224791)) (node (lf 103915996881045) (lf 1103503965637296166) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810645) (lf 999903577189843006) (lf 1810645) (lf 1810645)) (lf 3375413)) (node (node (lf 4228128799) (lf 1117010363385823296) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956091) (lf 6272586616372495335436) (lf 69823350956091) (lf 69823350956091)) (lf 16040911075) (lf 3309935))) (node (node (node (lf 11074183301) (lf 900805692213428252) (lf 11074183301) (lf 11074183301)) (node (lf 7046832167) (lf 1035951068054077536) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874249) (lf 1071939182068957206) (lf 57729796874249) (lf 57729796874249)) (lf 2023651)) (node (node (lf 10805715085) (lf 837768495193604148) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 1103503964429336596) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522516036) (lf 792726999885283370) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178765)) (node (node (lf 12416360585) (lf 1026920779055136822) (lf 12416360585) (lf 12416360585)) (node (lf 105015642841255) (lf 134703328591940) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025162959) (lf 130849266401360) (lf 123710025162959) (lf 123710025162959)) (lf 3195205)) (node (node (lf 14966579351) (lf 126452293746752) (lf 14966579351) (lf 14966579351)) (node (lf 35738356228145) (lf 8781478918390379118604) (lf 35738356228145) (lf 35738356228145)) (lf 66527500738633) (lf 85766202163211))) (node (node (node (lf 1155211) (lf 954848891365916700) (lf 1155211) (lf 1155211)) (node (lf 10920940896786848186376) (lf 9150639029324633423974) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1679437) (lf 1071941381092343834) (lf 1679437) (lf 1679437)) (lf 8523800679)) (node (node (lf 12013723795) (lf 900818889976905780) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 1103475377529241626) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14967038103) (lf 855780692129726512) (lf 14967038103) (lf 14967038103)) (lf 3211543)) (node (node (lf 102815008776339) (lf 8412724206189379584058) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639541) (lf 6493992579054663139336) (lf 8120639541) (lf 8120639541)) (lf 15101296800) (lf 3473749)) (node (node (lf 2885984291) (lf 1008916276150272072) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 7010483405318030360596) (lf 46734412161093) (lf 46734412161093)) (lf 130857656139978) (lf 1008906378532012043)))) (node (node (node (node (lf 1138821) (lf 9329164352) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 9150593983432754987092) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 7231844335302459260950) (lf 125907840311429) (lf 125907840311429)) (lf 131407411994799)) (node (node (lf 7527046286980775231620) (lf 963864884029161516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510458404) (lf 134699301928968) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 6494001601647080685604) (lf 7449731147) (lf 7449731147)) (lf 136905708437688)) (node (node (lf 14295670933) (lf 7379535399074901999670) (lf 14295670933) (lf 14295670933)) (node (lf 12550824099) (lf 1103483074781839396) (lf 12550824099) (lf 12550824099)) (node (lf 14832787659) (lf 8781505964177399201848) (lf 14832787659) (lf 14832787659)) (lf 3408169)) (node (node (lf 121506840682637) (lf 963886874261880896) (lf 121506840682637) (lf 121506840682637)) (node (lf 855787295844155546) (lf 882780299661443080) (lf 855787295844155546) (lf 855787295844155546)) (lf 1603336999258325028) (lf 3539301))) (node (node (node (lf 1409392645) (lf 8412490002516081475612) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 1008923972731666518) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200129730) (lf 7010591492808599076886) (lf 126458200129730) (lf 126458200129730)) (lf 16175186096)) (node (node (lf 1187857) (lf 1035922480751755308) (lf 1187857) (lf 1187857)) (node (lf 846773498580074636) (lf 1103464382010146836) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430150867) (lf 7010591501604692099110) (lf 14430150867) (lf 14430150867)) (lf 925761)) (node (node (lf 118208171532435) (lf 7822320307239519846454) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 1103486374658949176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305037) (lf 1071961172301643838) (lf 15101305037) (lf 15101305037)) (lf 3506485)) (node (node (lf 6375596059) (lf 1053965465221333056) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705591) (lf 7010483400919983849484) (lf 69823216705591) (lf 69823216705591)) (lf 135805726941351) (lf 3506547))) (node (node (node (lf 188423) (lf 1026906483658850332) (lf 188423) (lf 188423)) (node (lf 3825606693) (lf 9150666047623862812768) (lf 3825606693) (lf 3825606693)) (node (lf 1663051) (lf 7010483408616565243930) (lf 1663051) (lf 1663051)) (lf 1859763)) (node (node (lf 11879587985) (lf 963869282075672628) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 1103472078725873686) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 8781478934883053535274) (lf 117112149942421) (lf 117112149942421)) (lf 3293453)) (node (node (lf 101165808402580) (lf 900822184887844922) (lf 101165808402580) (lf 101165808402580)) (node (lf 9076653869361651925158) (lf 16442523728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926440472734) (lf 1071978764487606360) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195211)) (node (node (lf 10625612834976808796176) (lf 1117024657037197376) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 76972793987084) (lf 1597507) (lf 1597507)) (lf 7584161865) (lf 94562295316491))) (node (node (node (lf 1155085) (lf 8412724189696705167388) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 9150666053121420951658) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 747685504442744864) (lf 44535388872717) (lf 44535388872717)) (lf 7986798647)) (node (node (lf 7748434236364146507923) (lf 9150539922645040398388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131953275027628) (lf 134700509823002) (lf 131953275027628) (lf 131953275027628)) (node (lf 53332287348821) (lf 882802290967740464) (lf 53332287348821) (lf 53332287348821)) (lf 3326231)) (node (node (lf 6862900449933387776138) (lf 9150666026733141884986) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622839) (lf 8781388844198808289288) (lf 16711622839) (lf 16711622839)) (lf 7181492323) (lf 3211609)) (node (node (lf 12013838499) (lf 9150666034429723279432) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 747678908983590932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1071985919098699946) (lf 102258876825611)))) (node (node (node (node (lf 1204363) (lf 1117010364661170262) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 9150611997831264501844) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 6789149499130388987926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1080995317913600174)) (node (node (lf 81605370723245044590002182) (lf 1080958476085624876) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1103464381473275916) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 6789194542823244169252) (lf 16040714443) (lf 16040714443)) (lf 1810621)) (node (node (lf 1237015) (lf 8412553067204515938358) (lf 1237015) (lf 1237015)) (node (lf 1387139475112869924) (lf 134701180911652) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14966939803) (lf 101162049732664) (lf 14966939803) (lf 14966939803)) (lf 3195179)) (node (node (lf 8117288054694580748428) (lf 1080980466318344256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107373) (lf 74773770731528) (lf 12685107373) (lf 12685107373)) (lf 134155788370084) (lf 3539303))) (node (node (node (lf 4630814725) (lf 8412526031313100505116) (lf 4630814725) (lf 4630814725)) (node (lf 126456052433063) (lf 1035945570495938646) (lf 126456052433063) (lf 126456052433063)) (node (lf 48933703852101) (lf 7231979443291280621590) (lf 48933703852101) (lf 48933703852101)) (lf 811091)) (node (node (lf 5435957261) (lf 1116987274044571692) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 1103473178103300116) (lf 7449485359) (lf 7449485359)) (node (lf 1761491) (lf 828753596807315494) (lf 1761491) (lf 1761491)) (lf 3318163)) (node (node (lf 10805764245) (lf 8265060179407863906358) (lf 10805764245) (lf 10805764245)) (node (lf 93696104730989123407855654) (lf 134702523154488) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832738461) (lf 107759119564868) (lf 14832738461) (lf 14832738461)) (lf 3473719)) (node (node (lf 10805829787) (lf 1035953265466703936) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309487) (lf 7010501415318493364236) (lf 105015911309487) (lf 105015911309487)) (lf 62129454243941) (lf 3408249))) (node (node (node (lf 9740205138888510980100) (lf 85770363207708) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7046897701) (lf 8855473108646722584676) (lf 7046897701) (lf 7046897701)) (node (lf 13893214411) (lf 6789149501329412243482) (lf 13893214411) (lf 13893214411)) (lf 2007269)) (node (node (lf 1812111379) (lf 1053941275965259828) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 1103486372377247766) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 1071950177185234986) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244303)) (node (node (lf 1269787) (lf 1026922976333267002) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 134705073422430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332689952801) (lf 3211601)) (node (node (lf 10805829789) (lf 8265096218100487585864) (lf 10805829789) (lf 10805829789)) (node (lf 14161584323) (lf 7010438369321756573716) (lf 14161584323) (lf 14161584323)) (lf 61030076604459) (lf 98965375156276))) (node (node (node (lf 81000834017446539126980612) (lf 1026906485403975708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 1103458883646619656) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793849485) (lf 8781442900588476366880) (lf 121509793849485) (lf 121509793849485)) (lf 16712130743)) (node (node (lf 10182981046450943836164) (lf 963869284760207412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 131953275011216) (lf 1103475377931894816) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526963769431) (lf 8781560002974881234992) (lf 66526963769431) (lf 66526963769431)) (lf 3277083)) (node (node (lf 15944730714125) (lf 963880277192015936) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 747672311913824264) (lf 34638576050203) (lf 34638576050203)) (lf 15369789603) (lf 3162463)) (node (node (lf 15235080355) (lf 954875279644983372) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853827) (lf 8781478922788425629716) (lf 117111478853827) (lf 117111478853827)) (lf 69826572574823) (lf 102263910547514))))))
set_option maxRecDepth 524288 in
private def p24225 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e8632e8d7a824306b4090479180ce38b222dc04f1bb9017e02a805e82c301a40b0407f80ce01fa13bc06b04ed058e034816282cf01a40b3407b80ce01ea118c06d08b5016602c82308247015c091412580ae0492093c057024d1166036845888bb01b422e407d80ce01f20b2c06902c91a4e32e86928f171f043c840158f7600523bcc7bb0f411d563dd87788dd71eec37546db8f8e1b6a3a6c7c70ea91ce63a687388e571d34395471b8e9a1c6a3b8c78b0ee11d6e3c5875a8e0b1e2c38247a38f621ea23cec7b10f391e4e3d887928d771f3435d47998f9a1e8a3c4c7cd0f311d2e3a587888efb1d2c3be47678e961d9a3a9c74b0ea51e1e3c387ae8f0b1eb43c2477b8f5a1dea386c7ad0e191d3e3e4874e8c8b1ee432247b38f6e191235dc7b30c89005635d80149bc3038402b8de09b530e746d44d9980e636626cbc0731b2d1a5e32e8696812f01bc04b409380de024a2cfc65f0b3d0cd63318334866f198c19b446d80ea11b2145c07305150a160398284850f01cc1434a3380e628ca144c0730511137633084dc812301bc048408f80de023a04ac06f0129168e32f85a28b43197c2d044e38cc2138a26fc66109bd136e33084da89c3198427043338cc60cca198c66306611a5632e869482ef01c40bb4e618cf6368a6c1c6631b0535f61f18d7c9ad701146b54e5f894210ca156c2ad0d4139762c3802a9cb70a6c393c735033f1ec4393419d833e1a7c0ce46938cfa1a4a70ace0f03ad1bc639087bb0de206d402c833d1c2939662ab8e57897e14a23a4c7870e91395636786f98f8e1be2090c0dd0241394e01384229c7f0b4471f4e518d6e0772727c1c10169393601484229c9707cc1124e49808a0192723c96313b20edc49846e18d56217a04fc6e1013d37ce0a4835e909737cc03f484390860ecc4254e458c5612a2721c3d303ad390605a80d101ae069a71fc4a3016938f63da879a9c77383c0ee47578f921d5a71cc073059602d271bc2f30169379e04f8de7024538d616680b49c67110c2534e31814e02cc17a484f87a6213a717c0a705f938b6017807e9c571d7425446e58dca027a714c0a3015e0bd23e5c6c90ec11b6e36d809e8f6b1f2c3da86449c4f0f6c2194e258abe12b26ebc09f1bae077237ecdeb0df91c8e3c387229c470b4431147518f761d426f9cdf3013d38860fa82208dbb1b7404f4e1f85a218c245cc1f3117138763538a6a9c3707cc1104e1980aa02e403d805f1c2f1b243694e1581c2048213ac37f04e9384e35889ee9c2301ac13a47318f961cc2487c6110c61237e48786ad11bd1d163e587449c1f37ac3854e0d8ece1d2c36c46d78e461e1c36b4e0b81a20aa417a4df780de03441548df68d831b043b34dab875e36aa704c7350e331ec438c4e07859a371a702c1e70add295635c8a548dc71b8c04f476b8f961daa701c30506413806182838294f31abc53c4dff860a0c7a6fec6b314f51ba637487c90d8d37c60668df09bbb0cb41104dab860a36aa38fc277013e377438f471d8f8e1c726dfcdbf117d1c4e3dd87129bf71c2c364c7bb0d9136ae18f8dab07051d0e3e687429bf3274c35389d48e631cc418f46d18f921b423d2c6450f4a1e326fbc04b011d37d63e4871e9be71b6c3e386ce9be301bc020808e916b17f445a46c1813e1b0437246df8dbe027a35ec0570d791cb6396809e9bdf015c0904ded9bce027a35ec6bd013d37ae3dd86f09bd327644e886031395379e37887bb0dbd1af635e86e08e5b1b8c17786bf8d7e1cb2376c7c70dd93796214802a9b97027c6e586c491730b641a282388dff1eb437f48b3917217fc4594de383920f22379c21114611af635e86f3024137860d981209bbf0b641ad46fb8f921bea6eec7c90db9376e16783c89bb31c1c0ec4dd79b961c1a6eac0a305e9374e0e183c89ba31bb43e386c49b9f1c246e6c7c90dd11e963e687b284571f2c3d242238446006c1154dcb8f8e1b6a1e6c0a3014a0f326e4c2d91b8f07cc11c4dc585b2370e0f9823a9b83028c05283c89b7f1acc4514dbd808e01926ddc01d005208826dcc4a109e90f1e2508566878b0f1c05783c49b6f02c41e447418cc2102429d84da8d871b0c3a04dab9b561d0a0ffc1fd03fe196a6dac13306b536ce3e587309b63198c18483329b5f07441e480b30aad36b66bf802a915b0bb4456473b8f9a1cea6d5c7cd0e5d36a6330830b022e0cca6d3c303045e0cfa381c7030edb1f043b64da581ae0bd26d1c65d0d2536860f4856e9b3f0e541cb8317050d367644d86ad1161366e38187338f821cca6ccc20305ae0a1a6cbc2d3050d365629884650905167632f859c9b2719cc1d9833e9b2313e46c7c4b3099d36361ca839900e607d416a82869b170e7c1cc4d8989ea196c2d9843a9b0f10d434084329b0b1eb43794d83873a0c2c1984d81815a00aa6bfc1f703f2196a6bec49b086535ee349867b0cfa10ea6bcc6310c7235de1688d75894a02d26b9c537090d35c6327865509e91a5e33d86968eff1f1c3bf4d6f8a6e122a6b6c8a3073e259a34cc65d0d3135ae06a8064842b041410a802a9ad30b443104d67843e08640154d658a7e358e1d386a09ac314fc3504a3383f60a123c7c7cb0f1d285629b86a0941f283c50a84fb1465283e27f8505141d12ee25d84bd0055357e0fd82d304813576117836704d5) (q (ReplayFast.packedGroup 6 0x23c0498d618742358236bc2bb0dad3e1e0dc80dd1d493e1605083dd00a200aa02cc2c100b13e0e06680649f03064478645e9893e17a41f5846c9eff115c2f0470380f21c0a7bec6850cb53dee2ba85909e430dcc7904f7983863cb2244c46509113dde2bc859c9e03167c2ce80531e013dd6187810b066d3dce200841300551c0e0c4870309a5394e00c8e529ee3013404b4f6f995e32ec2ef8cc49edb15d42c98efd9dfa1e5a7b5c06f00e63da610d82b49ecb0fb426f4eaf841a166270bc5371795329e653873698d7164c632c7930e692fbe181832097472fac0be8ba2904f17242e8882697d302b4054807500e220842ab8526979701d40378486976f0834412c5750b251ffe35886a710491fae2e685928fa715d413985e287870c841b4c7390ee506763f58369033a007c054813d01560f0c5db87ff0d261f4a5dbcf671763204c35688308fff051c0a18bb08ff33abc15a47f5841a3c721b4c3690fd71fe470b87f5075e1faa1b4cbe9033a2f2c05480ab07862edc0ce801f027a028403a806f1d3a14bc0f58bb102861ffc7b2836903f11ffe0388c6b18ca0da43ff4bb180de01c45d3cba717612ede054801f104204f25d3cba717de05fc5db4e578e8a1cf270bc3ad076e205a5d8cbb118ad329e3b884d097d31acc3f54bcb8d661f42410c07500e2395a406c02f00be385c3c8419d8fe206723ffc8070a0a20323f8c6b303f31a9c40b419d803e02a40ce87f9027a02ac3ff83a7074a0f0c0fc419d80de01c40a38143033907e603a806f002e01cc7b387f110261f643f283ad06c6334c5e58273052220b40fc8ca68fff007c054813d0ffe051c0f38f6710261ae441047ff80de01c429981a28ff31ffc3fc4bb197d206045d84ba782f605f45d347ff8d5a1ffa7b3c67d0d293d965e5817d19013d8e16981fb04753d861668dc29ebf01340494f5d8402080c32d4f5b8cb6080c1cc46e380d60aec3714f5981c2379a7abc06d092a1b6a7aac2671e8a330a7a9c0d10542024a7a8c1c9071e05da7a7c0d7038602d27a6c0d71e97071405a4f49894610e27a3c2cb053e07d41424f459e8a2e1c1288cb49e8b0994125826316fd3d0e35989ce9e731abc79c4f41859e3cfe31b8f3d9e763cf435486ad13ad3cf653e86b713b53cee35786a71e731acc4ec4f37884e00aa79ac4bf1db13cce2ba85969e633cb405a807107313cbe017847300f91b5e147807b0dae3842425c03d10953cb603982d501691ba622384cd0dd2017a795c38d07893ca616783ca8dd31ba407f4de780ae379a37ec1b302c21bf40914f2780a600aa792c5831e471a0c32d461f814e029430f4f0389363c0a6f6c1ad1bda049a790c309074a0cca1bac67f06ea1a5217fc0d101250bde17f80a505ed3c7e29a856e9e3b15cc2c94f1b896613dc2684f198f121e3278bc78f0b253c5629a86a09e2714d426d4f118cfe1a52787c4bf0a493c3607381769e1719542ce4f0989721d02783c2d507953c1625c84da9e070f8c21a44258f161e9a20dc41b003a1092780c3dd08393bfe6d1864f0b3d3bf639c831e9df7195c2d04ef98a92159a77bc3790d293bd63278da29de714bc25c84dc9de30c2c1cc44cf8ed61e3c2c8863f099d3bbe10d83369ddb1a141ac4eeb81ae159c0e28d789dd312dc26e4ee786120cd2772c7990e493b8e342813306b13b862bd85ee9dbf14c423285229dbb14cc76c4edb8d0a04cc27a4ed982da149276bc40f0b393b562bf802a9da715fc2be802a9da312e42914e3785e238da767c39f0d413b3608884dc9d9703ec0c34ec9850217c2763c57b0b3d3b161408392870b0c141c24ec383ea0a1a760c06900ce07540c245e78aea179a75fc06d092e1b6a75ec06f019e02d275dc01904413ae634f84829d6f14c42944e3d9c7a16a2733c1d71cce01ea75ac04d01210cb6196804f044d3ace01b805701763ac409086ed0d9d3ac60c0807a87770af41e983ba9d5f198c32f82269d5b16042f74eab8a72069a754c04101213a9e0e380ed02ed3a9619d8dee9d4701ec73381d89d4303cc18581769d3f196c6bf802b0afa08a274ec4bf0a5a15242914e5f87b613bc72f4197858207c40cb4e9b817e00ec23b807e9cbb162472e4e99804e03a4075843b0b6b16bc2da865a9d2f0f9c1f2865a9d2b14dc2414199855606646f84e93859e3692748c30906613a3e250843a9d1b124436d4e8b839a02d2744c02f088611dc02f8e879c2e01f2742c4ef0aad37663768dd89d0715ec2ce4e7987920f2c1d08e789d030b4417a4e7f858a1b7a73ec4930db539ee1bf81b502c139e618883989cef0e9c15a4e7583a235d2739c6210c3e16042fa4e71896e1d02737c60d016939b6072813c9cd7169421a4e6983b201f4733c6d10e1135d616e8d749ccb15ec2fa4e638dd61b4a719c6f902c538b618283809c5711dc03e4e258ac6076270cc0a501460f2a707c65d0d4137762ae84e703b2383c0914dd18db637626bdc6db1c55212e26680fe86bb0a341ae47cd87b610ea3e4c4ef02791f1e25183db086907e611081f90be91f063ae84a68f770b741e543e187b610820cbc07b0dae09da0cac195032e1a821efc3e107be196a3dccdd11bc11ede39d872e86bb05e4047435586aa194c1ae47b180ce212a10ac113042909d603582748f5f031471947ad892238923d4c0671c31) (ReplayFast.packedGroup 6 0x1ce4191500394da1aac524475b804a009c801466b8096024223cc39f20a640c423c875b1c1e14641cb83990cae0c5c188905d0cd60f2a82ec0a3016211b400e83dd01220ad481dc59d044d1d6e80d90531bf240c43ad47b7867e1edc5f7475ba09a4124831865f0eb640ce07d87aba0d61db635990328eb71db483487ab0d5a1d6c4e247ab8eb629b23b6c6b30d4e26544e3875b87e608447f086438f2a1e5c39c87710c860c8a335c0a501660bc423682b3003a0242321c64309a5162e2fc86308ac319ac4d8447988f2406c32e9063133111e68299031073e417432e8e0f20c6145c28c9067136e09c422b89031366179c3d387ab0eda1d6c23c856110f61ab442a45619cc203ec22b82711366179c3d3873304fa15842c58f9512560d945f74f958d5a40bc4a6458b84fa09e41888f95078240ea2b0c3eb0b1511e635c86ab10be265407d83f309aa158423c505da0ba4132835c8870d5a2172834c9930d5a2822833c639053e41962cf85e90c61418e2968ecea0c3131c0ba8524a0bf084478e505d8a5a159a82dc3f31b1d40061f19000a06314cc0b69030a0a70e7c298905290e313ec438505985ba18d282bc6b90d56205282ac0b10795414e350865d20a3159c826501ba0a21ab480d505193461acc51746b58d6a1adc35986b914ad1ad635a86b10d5e26e235ac9d70d6a26ea6fec5370acd37e66fc86ad1bf94136826904f8d621acc35389bca09b413435686b914b541364ed86ab13754126824904b8d66401a824c9150d5a238a823c2cb051541160ef80b4a0871dc43ca504187d60f742ce503f840607d42cf503d88163dda81dc65d0cb63e4c33f83ca99cf1ccc1924c7999c631e42af8ce6a07317f43018a4c93bb13fc28489dca06f00ac18c90358986196a819c6a710bd35ee0658d7aa05b197479e4e6d9cda056a4d9c9b30d5a1ae452549b3938e1aac4d950238d5a1acc4bd4a199432268c354899e94331ab435b8a2c9333266435686b9143126664cc86ab1345405e80b86b70d72408a80bd0170d561aa44dc501793b21ad44de4a5593621aac4d24903a02e240c35688d8936f26dc3568a54936f40b44db50318a4a192c767502f86c62fba816c6ab13a929e653c86a90d4e29da53cca7914f540a6814902b8d521adc472502992261ab44705027837e02d2812c9710d5a2572811ca590d5a26e26f6c0571bd94086281850510c9366e6cd83249f7f3efc26a501f8d7240764d1901b8d4e268280cc6a7138d405e35c86ab11c940560fd82d30515404e073811c93cf140c28284f713cd4036806855b0ac62c32808c50509ee23f2807c1bf03d54036585855f16b5402e281850511d9402647190078d4e23922dfc5bf1df91b5e15e86d69eab016c7aa4ea381763a8a6eec1b11bb9040601e81009fb303147ec4e15818238527c7c3d91f1d3ffe06081d89d33128c74c4ff181ae07aa6bac06f1ae93f0e01c8fc29f3309447cc44898a621222715c0bf1c553d3e1678f4e8dfb038437e4eb1806e3ac2744c0bf1d1109d616182748f5b03243d647a9805e1ea21a0c5331ffd07f60fe834088b3123c22c4fcd81a23f327e3c0371f8d1eee0e887ba9e6b14cc79a412180ae04823c8c0b90f213e0e1858ff09ed70e8c7b54f21821e3c826ccc0411f0517ae2f58d9894670b4c5194ff99ff240140494ed9850e0b5c165863687d311b401483e91db20a22802c01b003a400e14380b308d9400624d846c9fff05b42934ffd82da3fee292865907310e16034806b07093fe605280a7050e00a42364ff7894a3fd616b80b48fd708443f54ff38ca2368a7f8c39d07251fd62e287f49fdf0b3411f4fed8b8a08341368f1d1fd71e3c38b4101899a04027f4c0250032089a1a0c34104793f9e0f9823c9fcb19641ad4e1b808a386a736ce6d02b901660f880589fc7013c08e4fe187e63cca7efc53509b93f7606b856c9fb71a14341843691d7035417e486391d6278407d88629aeb03346ba4fd9889a158c256483f81c205f405d883e9d5303347544fd783ea08927eac4b90a493f4e0e58f0c9df7196c1ef8ea58b0a00aa22cc3d908e211626cbc1fb1b2d38560d98dd91bc120fe0d683d11c2a3a9241bc3a31df520ce41f8833042220da41fc20b041a20fa30dc5391ac5186630c80b30c353f4614082ae9f9f0b3411d4fcd85423846026808e8e47063404846e39c221c8c3714e678176399a7e5cef308393f2629884869f8f060405d807c9f8b1a141af4e63806e02ec7314fc3852601fa7e0c5430e961bda360c6c109553efe3b9873906493ef61098fbb864a31942cc4fb9835a07727dbc5790b3d2e1e5c38b7e9f6b36cc1924fb38a763ba2731c1811cc53ec623285ee9f5f0e841e44f5983663d627d6c2111bfd3eae10985989cc701f473180fe9f3f0e847cf4fa988de108a7d3c5730b213e9633f83770d293bf677e8f1c9f470c0c10885731e3a19dc3d24fa18e9e0fd25c3c243170d3e7e299816d03413e761ce86a09f3714cc3504f99849a091c64f4efb84363bec19847f98d3a1fe21ddc1af07753e5e32a865904093e56145828706223e4e1cf83949f23007401180290976137a7c7c48f08e21d6622c83f50ea21d627c6c4a308693e2e05380a50c451c060ff82388daf0dfc147870102c2001400886d68e031c0437f87230daa09d4003807a9f13))) (q (ReplayFast.packedGroup 6 0x1a146da491b875e0ecc48d4943942e250a672c5051231320e6898ce507a6320a1e7c3cf07a231ea5c1ccb11f322e0a4acc959076e249a856c36d11ed248e1d983af12453d167a2826904ca094c5bc50ab81d203ac32d50a9838a155a822c1e520893fee7fd8cb104aa2e0a697cd2f1229429e1d3865f1f3525e64a983ad12f142961b6836f1375428e480837111b1428626385249ff7093c1338b7a9cf323041db88cc9193324446449e7874e15ec14085f102da14cc7fd839705ba074473c48c993ce23241b388e2a13f238c1768910a13b14e4350509b8e3a1c1a648c36f1921426616582f8932f25f42808996a12f425c35686a9113d425e45e86b7114542560f38568a1271a042de509182da14a283fc5390add41de31586c0a0c724cc3568954a0730f6c21b4c9f96e232641268c9e94f31a2453c4ffd8f7e1a424fdc3032121261e4fc86ad130d22fe45086ad117d26264fd86ad13113d6e29c8e049d4b1d5c3af45838b063a9279ac58500553b761f690629cb31d9c388408981124132371c2bb0dc520863c7876b104a3b7426843e986d2134a044c089074214fc707408981120fa22a9c09f0f0a150a044cf3502da154c29985551cb20e8432e84bf02da19f47ad853310424004299816d07421184044831694b340e483f8a589e0f08444464edd81f2081c19b49dd8dba1d5c22c45e38aea178a45ac60311690fa6299816d07423b7432886591ffa0e6400d8d9720ee0fa44ee85571e0e029c1bb809306b604fc0d14f5b9eb63ff21f4c53302da0fa42934edd8a6605b41d08edd0a52277427e41a58536043639587968113043404481a4a123084c7b64feb9fd609ba7f6c22f1fd9423e11785a88b87170c78e508d84261b82845ce970875410e8218598a11316740298220a10f029c2ab44c18982196a51bc303041628da842cf730b393c1e1cc8f070729420e826837721033c44826507f8bf6293a6c8c49d08d90fbe1f78d90a0ef06840d280cf01253f160998fc4a017006c014841c9e4704cc27c4d9f8cbe15e47914c9186d60dc44604a179296140c49d48e791ce23b4480850311ed239e50b900b0a12239a50bc8e90a0e23d24a0c9410a0e24e24f3c36520ed27760548d9e89fb12742ab44f989f2279c4ee84fc93db3534648855f1aa9279618b839289f327b44f284f893db282c50b850113bd279627d850713c913e64f684f9146913f650884fd13c534be1b888e49a570e541cb8073062d32360388073072d32266448d2b0ac63232644c55d0ab63222694cc8b1a52157c6974317862e0c64015507d80e201bc0d2507b83ca069c0668154a0f302cc05382f8a0ef0db449945eb872617ac32d50758cbe1a82831c4b109b5414e2de9051894610ca6cfc0af03a2367a6b0c65f1ac140166bf82209df700ac18b8efa9f2b0124047474198ca3c7220ad00106463e5425c852f0a4a1984350838920c201d43a0867b09b6105477d4741864612e43a08f029e0b14bc78245858d06161432d4ffd87320e5416a82869f2b0c8c8268ed58a6a159a74fc6570725061e07c81869d03265403c88a29c471a0432d447988f23cca70fcc6b064935b618883bf0725138629784b900a6013c2704ce79fd609aa653c3110735269635886b309f6269251bc365063d27be4fd86ab13d926de53686ad138926060298420899f0fcc2674887893e18c23c5c3610d3113563b6888687870f0c26a475b8d662652399c5a30b3e105c76a432386464004298856713311b86181831e88f331941924323a00214c423c873306461d6c370856b0f161e9a44cce1f0c711ece71186388eb70e84298845f02da3ff429286550cb236341ca85a108fa068c3ad8f7886474004298856706451e9e31887a39d0218e23c5c0d70c7119e6341835a864701d423c90010a624184399878b0cbe118422b8903209a26dc35080fb0f4619e43558323097e19f4787869507120d8432d857f0af200ac4da8417200a168c3d3820719cd0c8e3558981209a29547d284b30ce213e449584d106061da43b986bb0e720c8a33cc7a3209a240c07d8693137a413452a8fa509663c6c49a87730ee20c0c33c87390f660c8e1918571040e167a3d1d04d12061a4c35686b913de03ec51b8fa5096613e46538f948f17102c2ce86570cbe102c245859d0b461954327804b1d3d1cce80085310e661e2c2b386e18f461b8442a47a38d5a1ae443d478b874205b4831475b810a07940d14733a0021ccc2988567136d1cce23c900120ea14c422b87330f161e8c3ad88990426159c07d845720a60c8c18189350d5624aa3adc5670d7215d407d875b1f291e8e2ba80fb08ae1e8c44c821320a219fc3ad8d6ca0a715d43ad4d6d864a0d8434a489986fa22847078d6d0d56159c44c47a388ae1ab435c9053042615d41b683250eb71cd43d1875aa0a7159c455478b8a62414a399c0fb08ae1acc35389c70aea228c10986310bf217843d387330f160c943468592a0eb14c42b38902a0e70b7c838c5f90c6941be0258096a0db1a2480d4ffd8a660e847fe506b8a5a383a833c6891bf1414e2b389b2a00b15dc30185e09ff3236c35689068eb7162c2f0446785be18d21f4c75b200a3fe46cb807507d20e840b681a3016602c42338d810a4a06946cf82010ca204fc0a69052a0c7149482ec64b0d41414e1ad83caa063) (q (ReplayFast.packedGroup 6 0x77e28189e10b8a17442e985cd103603e432e8663104e226431c842f1056242c07d888103be10ac34d869d1c81209e32f865d085e29820efc6470c9604c40ef882709e9206e07c865d0cc623b440d89f313ee03ec43289eb113218c4308904493d71a6c34e865d0cc6069c6cc815d02aa18ce099837a8aa3184c319450393c21a6c32f865d0cc615442838503120a292407d8e0510f915464f0865f0cba198c2a8890501f621f432e865f0d36381480148278d361a7483d81a1039635e22a8c9e101f21a6c32f869d0cc2198c28285c9143613bc2a889eb10c6079c0d38d9902a915462e4865f0cba19842178a4714c2209c8b885511af1286e34d865f0cba198450d842f0ace291a50dc69b0cbe198433189eb212a218a4f0c65f0cba198450d8a1f0b9217644f04a1b8cba19842e285d10ba6289421789e293c3197c33089e1085e286a506c65f0cc2174450651718d3636828b7c68306bd423e33b908e9fdf452c7f786328bd73824864451d872214742f5516d8092025a8b5c30d066145a610d8fb6a18f431c0155113894a444a1a0c465068143a60e590e8a2cf08bc183833e913b22744e4827312c1459632f8194970f45945c38b74a2cb459412682471945459664d82591969076e2af81da813f015406182bb013d0cb60f9832ca2c7198429786a0a2c31a7c1594c8b8082322a1c0c3b7060e0e02876c58121d903ae07380eb0a49457e3058eac83431a7434d81a0975b06040bd8baca2bb0b6411c500585ae0a2a5f6c53b09c52f9e5f38ae903022a825f3c17f02f62a8a5d2cba517ce05f45f64a61a00a29828adc20b041a2412802c5c90ba2175452f4a69808a4012530d15b14d2171c530515b8b8a173453851598066017a8abc02f00f545560708122a2a703840b151519eba0a12606c1af1819453e017805ea26744cc0ee4383860e0e0a88ac1cb02ed2ebe0358069175d38ee0d68e3b1bdd1d4e3a986d8a077011481d48d986ce0d9446c4e2581923892694c149027a44547f44c89991234a2169c1fb05a608e2523ca47143614145304d6989360f8c21d44b585a238bc6b443eb87d614a429285a107ba364200acdeb002a12d47c5514d88ca3ada8a5c2db047d393607d8bee8453014c7268228a293123c2545147a17e00ac0828332a28b0e7419b50fb86e60c2487d90d487d71954292852907d6364287cc66321f1450e2358522a283014c86c50d586e6435273dc1bf02ed0d7673d835d04e939160658e44a21700c406f817b0182058c885805ea11707f421d908b00520d2c11e513f8376139c7c5513d81be06ac0b1513b8aba06c47ff46e980621ba289cc4cd07e93f562bd85f09e3714bc7ea436997de0da478d45bf842216fa89bc5811d910e561d08394a26b17b423641d78182075c899cdfb00bd44c62e08f1ca25f0c1435d4f199e3216aa180c3010d7544b63c7822b1e3a178c1038271055d3b161cf8ec4a2573b241408e9ea2531b2402f5127881e3dda892c5b92169448e113822522430e8c18483730665424629b856e9fa314cc8484ecd8a7a3b326bac1d11ae93f0e1cf8fd0817b02f47e14eb181763ac287ac52d21e905ae299816aa1b70e7486d4d899d2e362288fc1ad1f154476221803500bd3d660348f589b5b01146d6511ba1e60222757c76f0f263aba88cc78f0b31445e1d186a0a22b050409e830f0665444e1688f4c8f671ecc31842f9a1c60be20f0c5670ade07846bc511180e201d4294510f82720d6a863d0b9218d33be328865301ed322e0668092880f15f4203859c879f0f3c67783d51915443632b864f06b1442e37d86c6a21316dc32d493b8af63c0449d510783a20f224a1cdd302a514262848942a20b15fc10b859ea02b405488185bca07f40fc14551038c16184c145510192f6276a87fc57f0b3d130634284c0a1fb1a9c69750fb83e6285a87cc3091e4943de30790e30c690a5e1398296932f265c27d850712fd43d62a48f0ea1e70e8484e50f182223bca877c7390f8a1a42107c20f1bfd43b630585f0a06b1a0481a493b92763b1a875c07100e60e6286cc07521b143a60e883949efb42e47be50e7814202ac17a50a1875a232a849d0931af905ae0b590a09efb12fc7be50e5a12610ca871c2cb05a217c2870c57b1f6e182c7a385f0a18315ec2cf90c121bf014c2ce4e2b807638aa144c1f50511437632b81f72111436e18583329d77009475d50d987ba00aa7c5c0dd024525060688f8a926f177c13b45099282142449b50d789661ed286ac133142e3bb4869c2d9047513f627e8528a1a30b7431150cf894210d2861c35f06f525ee4bd83ad12a924ee2bd8ee10bea07d486149399eb641320b4c1690a4924de49b89390a0a24ea859c6832172196a491c9232165245e1d78916a19b00c402f4c9f8b9227d25c1cb83193d432e1b689aea193082c13550c78d0a40d2862c59f0cae0cc2861c5f50c1e0a12084c109005543062bd85f51c42167a85fc30d061e00aa85cc31321713e2e7c58634a17b073c0ad50bb86f604ac0aa50b18aa215aa5c1d0b1170535566ac8d310d4a355285cc315005542de6788b93049a331a85ac2db047542ce4b283b7126542960b585289eeb3dd419b830d0055428e85290a2a16309641218b7a9a5f34bc1b7836d13b542be5c88ce9049a330a856c53920993e6685689a0942f) (ReplayFast.packedGroup 6 0x23ea19ec6630cbe3fa432e833d0de62c7c57d8563214642ec58b46f38cba198433186f311ea13dc27f88f691eb1bcc32e8663120223d2379c65f0cba1bcc47a84fb04222922379c65f0cba198427b84ff13490cf632f88fb11ce2af45658abb0ac61bca098c2f322f6198c32f8fe9003e197417886310262184405a81291216282c19e837b1192460458b4a0b8b7218c240ec65d0cc2282c40e8a3496bf19743318b53167e4034851490ba2fe16e419ec6470c9a192c8b7835b0392053c07b413185e20bcc8bd8631003e0094323864d047604c48bf812b06be0d6c5738e75029e2d7c5688b5d09ce23ea098c2f1004a08ec17986310cc6197c7f480db004e007c323864d0d3a192c5bf8b1f1626128c21d80b50a062c84098890b09ea074456b8afb21d23f1458c80c90ac60cf471d8c4b12992dfe17882f322f6009411d8631004e007c323864d0cba198c32584a3087602d409884f503a22dfc7e2814f119246061248b28a2f7198c32f8fe91512009454d86310492449454550158cba198c1bd88c9151d240627d890096ff007c326864b1af2073c0e580f6960f38342544a9388e6060458349818cbe1a7433082b522fa26024f0cf631ec20ad220dd18118a645ec5bf8a93087a1a6c32f869d0cc20bcc1788631152a2d2c4f0841b22f20ad480a8486a3032a4c5ab517f8cba198c1bd88c9168545f6014801d0ff145ee549843d05e601940238b4b16ff2a4c5ab844516a52a4e5498441087e2d72549c43d16fe36648bc8b4f089e2a4a8bcc04d13d52dfe318843d0d36197c326869d0cc2198c17982f122f2106c5bf8487056a17b41ee849f1c72108400d917b051540562f686490c8e193434e866309460f6c4f580b51f1a006c80a917ba1d210528bccb4f08962d325bfc69b0cbe198420d8053090e0f742104b71818a456488e8b1a84d309a46548cc3048e2e42134c26904aa09245b84269993209845bd425f84be326c1348b6c84bf097412f8b7ea1bb362c0e48392a15f078c2b64f459e8a3fec85750b1a1ba088a636c24904aa2dda625c3af076624725c3cbe9016925b6079817691df2e1c62590b111de2e1c62590b116dd245e1d9891692d725144b583ad134525264b68949075a26c2625cb8704b609841248b7891df093c5b648d191de1ab44684bd598da34b468f8c4b191e20fc5ea4c538fe2314a8bbc4b71c4545d61b98ee6a2e701d403985f4a22b2c3c875c0ad0156188a268c4b309f61342789c07500e601c41cb839b0d3e19642944f0b881e3c2c7894e7780de01cc73b50cb802e008411350c385861af2739c06f003e005c038811d029a068a629c0ad00461e845d84beb9ce617ca5f2c06f00e60aca5d1cba317c92ece5d98c5302fe2faa858c25504ce098464b5095862243aa83ec07300e20c446c54bb582fe2ed283dc0a9079541162968528a06705f40ec502180e601c41cf83968daf05f436b4ef180e601c41ce8ef0a03f1a7c205848b0b4640466fb8638a007009c2628eb71e6344542914eeb873e390413e89e49c8300ac0ba8d2a9b6b0a0418c81751b152c3e03980751cc9291e15a80d1012118ce27f8632948b1abc4d64a31854237c2086c29d021a165a4f0c449089e28c45a548f38d4e26c22a7c36f2195079632e86630c9a0d844648ee30a9e079448583610cba198c46481eb0266034c0ac41e586c21a6c323864d0d3a1974331864b20fa07944648ee31b6a3b6c16c84a113c1239e32e86610cc6239c47948fb91f6220251dc6470c9a19743318f4f1c6a430a51cce350b79077e319814703be2d0a47dc8fb0cba198480d49a58422287a47dc8fb0c66079c32e903291f7198c32e904891cf404447d488b920a0834445463381f2239c0ae865d0cc60dec07c88e702aa04cc319865d134a141435c89ae934b03e44738155026618cc34d856f0cba269451a4a0d8c820c7a319c0f911ce055432e815d11fa18cc330901e8c67197433086630c66282a398c7310e79277e060805e91cf077c58788e70d361974331856f16ae158c85148e783be1a6c50684cd161e2d0c5a7814915ce15bc5ab911f035a37ac3858e2502f2114c32e86610cc6239c07d902110f2141c4ef4a0d83be2c3c47e8a0d11ea158c0ef8b56941b077c5878a0d162e052456b80dd223e1bbc37b8dcd0efa28e46cc8aa5006e060407f4a39887a142c509c563163d28360ef8a13087a2d0c0a48ae7223e1bdc3be8a0c9427198c32f8045044e07d4111869d1b3235ac15948f58cbe19843318a13042223d23d2c7a50b2128c602989ea944b111c2268b4a94371b447e349df93be03ec4304a0d8a161ac4286487d88fa108a415c65f0cba20ac43e49f783723e2a35ac65d0d6927ce062911c93c711bc72948ed83c642c2432c65d0cc2198c4f188ed01f621922a7c9f30c8e193434e864b1db636d42a782d91e620f224f9c69b03c607442b449eb8cbe19841f049e1a08a02d40e581a09217191c32581c5038213d247ec69b0add220632e904c90ef191c325813109ea07140aa482b8cbe1984435850510ed209e3568a44903f128c31845038d36206a0f0d1130c61077e0ef85030cbe1974331881d11fa207c51d80fb0b9a21cc5208a4503c21aac51a41e18d3645c40f0481d8d36197c28285d50ba228c451c881d103718e4775856e8a0719743308a0d1421)))) (q (q (ReplayFast.packedGroup 6 0x192c59c8b3b07ba0c8c211828100a22b0c0bf815d1cf62bc219ec41b0d3a023410382b50262198433182f3051a0cf44318a49023a00740288aaf017220343d4914f0d8a12647a88b0902fa2bda24cc46f0172019c02a869b0cc2198c3258b4716122a940d7817d06462bdc2f6851f16b22d5416484990db5218e0a6813f1302218c524c1790f522aba431c6610cc6047402888629303191c326865d0cc60d6446482d31491218e34d81c31e5a07ac55785670172203424e8aa4867b2b2c20d869d011a081c15a813105e60a3419e43b59e9e0d6219ec073155e1ea40bc818102fe2c2457b8f51037e403c0b0825d1679058634d86470c9a1974331837b028e0d7c1e38e34811b106c1da80c5011a058414f917d0cbe198c865833d05e218944318981156a2aac88e86cd0ece12a424684911e9a2aca55ac863011a058432f866300a6089c0f98ab49303197c330846f13022ab60298422930311bc02d8aab08e22ab44c0849f08aa11b48768f8c930319242f8900090c70ed40468161053e45f4331805b02621984146898115ce11dc3d481791fc62b1c5a7845510c52b9e062880c9303031432f866100a62b9a1dac08d02c20a7c8be865f0cc20a341da898100a610f4211846f155e21f605c880c876b106c0468aaf051a02e4406808d155e11bc0468161053e45f4098828d076a21f4552cb5108ea2d2a43ec69b0cc2198c325832302f21ea21dac29f21da3d84595825516ad0c8e2368d9101620c8c0bb852482c32c7c0468aa5005e1a7415a8073067a18943188b2122262c8c248855b11ed02361548b7f011a10f4221887c811b2dfc5b882a905422c54035833d05e60bc40468179031a064c5758abd0062037c03780550c62128c889805f1d7a393c7a78b230d8a06a456b8b1909221bb437c86db02c20ed46f7408d96fe2dc415482a1162a01ac037833d00aa04c4330866305e218944328abd0062023400d808b009a2c6c58e84a32226449475e8b231626017c0d484910582372a58ecb150c9217c4593900109262c741ec8db8811b0bcc0488b7f16e20aa4037833d0262189404686310922444c591486580920472431c65f0cc2198c43285d110c50236330866308de0234254811d0ec22af436490cc9b7311c451285df0ebe1d5c1184b7f85522c7a5b8c2a9018a2c7a19ec2f1067a030405c8afb1c162a8a19ec41b067921f68bc8b1a867b0cf432f866105e20a3443e8b1f1696382c14f8053155e45f4573cfa9101921f619e81310cc2198c146887d15ce2dc45828aab0f5205e40c08fe3158d2dc614f917d0cbe19841468053084611bc5b8880d15452dc632f866300a6089c0f98661053e45f4211846f02620a343128b7f1fc6203454e803100be1b343b384a916e202748858aa096ff0a340bc87a9156b2a9c12a8ab496e318943d684a915662bd624681cb13492b9e330866315f62c6c55287a902f2060455e89e380a2047243ec33d0cbe19841548b1b009a278c1ee887c93c70cf41548b1b009a2bec098869b0cc2198c3258625163a278c02f8031157a04740c7852893c7123c36687671fb22c8219ec2f1051a189401a89e3067a0aa458f844300be1b24366876115ce289458e4ae785522c7c09886250ece1eb4591851f15d606ac330866300be442c3658abd0e1a012408e81791c4a2c8219ec28d05e2278c01a81310d361a7433086630c4a0cf45578aa50886017c36687670f5a2acc5128aad0a3e2a840d181ab22163f8c54e4a2588e2452219ec131051a106c01a8a25067a2c7a512c0350cc2198c02f87a90d8e05e40c086d11fc63a6c56549e3806a2bec5848e0b08862a8c19ec33d1d35269632f869d0cc60bcc71b8e390f7301bc86582b4867b44a436941318cbe197433186251fd204c419e80e501ce2dfc1bd814d06721ee45908ad715d62bec6f086f71b0a1d9c3658b1f0182197c330844d0ac62dc44f184ae8f730cf45bf814d02622b9c330865f134a394c00c802708421a6c19e86630cba2dfc0a6856f087a11bc1bd833901ca04c406d86250f72456437986c50d9a1bb43b3812515aa2b8c2b184ae934b04c4331865d16fe0dec19c833d029a039c0728ae70f72269457a8ae11bc236143658a2522b12b9e06280c116112696331865d16fe0dec19c833d029a039409880db0d361ee422391590d8a1bb42b786f3024a098457347b98cc619745bf837b06720cf407380e502622be44d28ae50f7245625bfc33d01ca198c01286470c9a19745bf88c9146a0d6a5bfc33d01ca04c417986630cbe3fa458b803316fe007c71b8db9201b016c0ad4db9891a189408181eb167e156447b8b3c96ff02c419e80e50cc6197c7f48b170262016c00f802505e22dfc7a7815a96ff191c3268359047229261238b28946b4494318433d867a04c402d86630cbe3fa406d8b21006621dc19c812b02b22b944858def1b0a1b2c4d2805f018a2d4a4d2c131004e006432f8661087a10845a6844316a5242e0dc824716920d1459648778cba198c1bd88c9167d0cf6098805b003e191c325833d10ee04b46dc8e36867b04c417982f1003e1a6c146833d0ade159c2508f4c91ef031422684ad0f96017a19ec05b0cba198427c843d067a198c32f8fe90c9a197432588f701ee04ac0a388c912032c5c47a8ac291ef403c0bc818d0f522a7455288f58de6) (q (ReplayFast.packedGroup 6 0x7ec31842058cba198c85181bf142507ee73a8edb011905860cb869b0c8e193434e89e1056a068c0fd82d30c620d641c791028287074c0a1815a824301640e980330262197c34e865d0cc60dec1a4834502422a0c0aa8a91065a2a240b089e1038708d451a41618cc2198c14682a110ca2a340c781ef09322a12090c14f00b2198c32e837b0692048455b81ad068a2b1456681d30262191c32582f31596068427284f5024e12843778deb134a37d437d870b0396389455c817d01c22a74150804102c22b040f6835c8243053c331865d00b20dec1a28349051a18940d38ae506462d240d680dd02420a841548d990dde1bdc59a8b21087a37d43b381ef04ea2be45a980c90f5a1bf457a8b5a834f23ec27281a18c620236251808c832f197c33181f3044d023689285b9005210ea02cc1d30066191c326865d0cc60a3402c8a8b165a02341bd814f02920d7c55f8ad911f63acc2738aa7165e35d4318408d80662a2c59686470c9a19743318b2911920d6c0a088fd157e065c8514059811a01640a1c033202a04bc4d2848d0266074c32e86610cc60a343128a9711fa13e421e8a950192158c85184ad151e1d7c0a186d115023ac447a8a7f05522a2202cc08d03a619743318141029223f402c8acd1586428c2b18aca80b3074c046814111fa0524019865d0cc60bc402c90a30cba198c3558d2e832f1974330866311f618cc27b8f9880b32cfc0e9869b0d3a0b7c14688f5162e382c14f81a715522cc405d81811d6200dc0cb882b0da61c4c02c85c51fd62092046c08d03a600cc34d86470c9a1a7432e86610cc60bcc14681a106f60d7c1028a8314fe3acc5408e73152e15bc54a8563152e192c3188a9b1cea3b6c0e18a98840b193432386630cba02340d0837b06be053c146832303a61a6c34e81a70cba19842b782490ac6081454f8ab7030223ec43484fb10f108162b180c903a61a6c2b7864b05e60a3431884a318a6269473a81c91db60812191cab115ca3acc5664249955e2b2c7598ae2840b074c10280dd1d662f9c6ee8ab2840b2b4456781c389ce20720d0c1d300661a6c323864d0cba198c179828d06b6232480a8aa915ba3acc561804300ca2cfc2b78453167a122c59c856308ee24fa046c1d30c8e193432e8663055202341ad88c922fe092458b408d8c9a192415482a1040a191c32e866306f60d7c31882f300660aa40468131094626940e4816104922a6a0b0c06f0d3601046cc814f08a600ac0d083e309063aa2046c06f15122b5c0a78b21157a18c447d84e71cea2c8a019c1c301820c8c331865d06f600cc1a383450672058404681310836456436286ed048e19843318ad90242378455f8aed031e21920e1c3230cc619741bd8033068a070c046824715f900ce0e186630cba0c8c1bd833902c20a84046805b0262198419e854f02aa21940bc818f00662bbc56d8b3515fe38542b18b328067058402d86630cba0c8c0e1808d06f60cf42a781550cc204c4432818f06720a340f786f3018200ca379cb0315aa1264574403382c2016c331865d0646070c046837b067a153c0aa8661026221940c78179067200cc56f8af3169238542b18b46806702340f7816100b6198c32e832303860554330813110ca063c1bd8339051a00cc5728af9093312646f04033811a07bc0b0805b0cc6070c0aa8661026221940c78033051a1bcc56982750e421b2420d805e8de706bc0b0805b0cc6197419181c302aa19840988865031e05e41bd8339011a1a6c4068fff0e1637ac093856f0de520360d7808d03de198c32e832306f60ce414685590ac61bcc09386ef1bea09d457b454f82860d242a7433d8386198c32e832306f6023402d869b01f205541a4833d0ade23d219ec2471659070e191816100de0bcc0a381c303c60cf237ec06b21850cf634d83c71475070e19186630cba051c0a6837b06720584150808d05e60a3419e8acd15822adc37981ef038605e40c68ab90dfa0dfc56283450a9f091c55f41c39fe2403c0d481c31572049c56284998dde37d413a433d8646198c32e814706f60ce40b082a1011a0bcc14688f5166a2b940f780dd121637bc3778df5067a3fc480781c315f209d45a4433d85422cd432682f1051a06346c58af904ea374c5a4419383262192191c323011a09845a1432384ba02320dfc65d0de6153c4734161811a00cc10381310d3a0bcc15a841b067a031402f86c50dda06fc1918499153a1a6c55888fb0de615bc0f386630cba0dec19c814702c22a7c6f08aa08933198c32e837b06721a6c0a1814d15622a7c2b7898115450c8e12e8aa8837f0cf4062841b011a00cc02f86c70da21a7410382b500b604c4146880d0f523a6c2378473037e097424c41bf85e6106c14687a902f20cf4062808d0066017c36386d11d36203436286ed0d3a081c15a805502621a6c32e86610cc60dec19c81bf064604740a1814d00a215bc5828b4d15c226063798863835a049a191c41b051a1ea40bc833d018a2034239846f011a00cc02f86c70da23a6c34e8207056a04c434d86610cc6192c5638ac907ba0c8c2f68630837f05e423780670d361984331864b030205fc0df8a9317ce2c1428f8f5107ba2c345818323092206f42f686db05922c420dfc07302c22be447d85030de505860398f51037e0584807449982f21a6c32f86610cc6) (ReplayFast.packedGroup 6 0x1ac04f4aa789263912126c24d16110f7e23883de8b73192455343cf8b720f3a58cc0451c9520ae03a882a962b02e48a74b1182f644f2586c52f1da12c2e0338bae96130b7c7aa458586261612582cfc11f152c0e2f785f509463fd2580c223044e07d48b04aff816207aa57ec0cf1d691c8e067872295f702ec8194af98366455235ec23d04760ce415c86bc95ef1254238855f08b23a943d74af5851e455a579d0e508690b5e16b85ed1d852bc63288fe4954f193c32b8aa695df0b6411f4aed845e16aa575c67722cd2ba611d8f6121fd2b9e0cf829c95cb1f3422a4a77822a104426f4a7187fe136a529c573211d27263308f14916b0dc452942eb916617f42ff82eb139122ce45a88b294df29bc538860314ed29be2fe85ff14dd29ee53a8a7d0bf629ea571c373228e044c6d84ae1934603ec42f4adf8cba19f425f865a95bb03bc18d4adb881616720f0c1e10c7114ee29d84da8e3f01ac38f4ad99d763f8a56bc5791c451d063a0832495ab0cc4329869495a715cc5484ad18e2e09b2567c3070f692b366d88e910226392a3a9c03b07ea1d4c03e459384261e3c6d98a0d0b252b2e49b865522992b261bb8f66958f39742fa4aa18d260dea129c2531541068e29982dd03a2068c0b683c8903b06b40ec41a39f5e068a33ac657062a0c4c84246458ae619d432242878af624dc40e848903ea012c1518286958b102c2d14ac38b823bf2560c12f02723cda55fce9708652af6012802920161ccc2104abb819e025255cc0fb1f7d2ade1d683b713152ad6223913b1bf6277a559ce251b9e212a378c0df0dd109d60f886f104e92ac605080a903d52abe18490f91e692aae1d1821b1ee92aa60248090954f3a5c21b4aa58422174470f4aa3898e13146b342698cc642fc32d425f923624a2129c26904a6097a550c26904be09441228b74953f08442ca8324953b162449b4a9b804a00641124a99a0e609aa54bca97199232b41238ba0952f31b45c0826119392a5630591368c1f183c7374a939e2e1c5a548c3f30b212a3e3058630866b0c241b9811306692a3618483731dc516566328594846f04cc50b8235046e23b42188a8c91db0c241b98ee31d22360c1e4869f11d92a361b98a8d009e01140ac4a8d805604148914a1786120dcc50b4a8b84223db2543cd831b812a161d18eee950707a42b64a8180ea12747a54a7f8c4e18ac6854a498d060d6251dc6510cb20d62512c53114251c9e14a8727063d284e331911694171bac07f43eb9d8e0faa4f0c2831ee63a0a4d2c2730701260627d905a92e719ec826495d83a2155a49fc2810be924de23285f4850f023c0528d95050d247e32b864f06ad247624881bd0db5242e605817d175124060648e8c91f714c424546218c32188424f85f491eb0c2c8a248e7814a08e2471c1f30679151e2af854690ef07fc11d482b893e0b441a4481d8af61682406c1b11ead1c4e23685310a491bce2d985bb0cb516c62d891088c673e4c6cb839a8a9f0b1449b4509894610ea0e6c1cd027913d60dc834489330e8c6d8441b81ae393a1efc48f07b208c21e7c2db094618721e3c62f14490ed61e981dc86bb18ac6bd434981aa02d21a3c1af057a1b6a1a2c06b05861b7a19ec3df1e4d0cb61d08eaa86470294053862085e7029c03242498efa143a102c0cb0c5e12b20fdc4531b7907964a789c7075a25ca0efc1df125a0edc4af41df87660ebc48f41c3924644020dfc923037e0ebc62583b319c906fe4ac8505034f24ac1db895c8323268c4de850513b505a60c886a082c30e7c86e414d806638a20a1c9a110ba03ec471413ba1723bb2098c13b025f1a1427a41218a6605a202cc3cf190500ce019805902422a1c097814d028e2a0454b8a8311f6139c0a18a98825f00cc090901500b22a1c323864d151e04bc1ad81c1134a128454a8a970d36197433185671532156c851412f80b200cc0908a87202a04c417982f103862a5c547869b0d3a198433189e11ec201bc0c98a8902b207940df83c71c9d048609788770cc6197409788c906f60164580814515ba048456188fb09ce2d040a1c1c503f504be09080590c8e1934097815102922aec5858ad5034e23ec273835f161a07440fd412f8242191c326863109462694054812f076a055a090c0590d36191c326865d0cc6192c179814f0086052c0a080650ade2c0458588c906b60d640908afb037e13d421581d11349016601981310cba198433182f30c4a016419c837b119240540a180430282019408e8add087a05e443b81ad167a03242b18e250e221d9c3d684ad095e2d042468493091e11bc4d28b45167640041f1860b0aaa10ea0a1c6630cba016419c88c906f62b0c146814315523ac436a870d030200cc80a81d30d36197c34e8b3d02c22b7443b856f03be240471284e5035234a20b0ceb10daa1c340c081ad1c4a21da0a1c6630cba016419c88c906f62b0c0e9869b05522c5c2b788f510ed0486022819680b3074c34d856f0242050c02c81610282092432e8663064601840cb8901119204cc10243238cba198479185088493074c34d856f10ee2d7c09781fb894226920b0c1d30d3615bc090814300b204c4323864d0cba198433182f305e2055c021811d032e39dc0b082a1031e362c0fd8359119221dc59e8b3115e22cdc2b1837f123907ee3258a0b047e))) (q (ReplayFast.packedGroup 6 0x448c87d822109ca42d47b180ab0672434c7e7819d08a634246998d41180a27dc37b876720762cdc6ac8d4f0fa22d141e3851f1a9125860f982db1fce011411d91230166434c0ce811f08a6065c8458c1484db09b41b88de88fa3353c6848d33180a337c6ab80cb01ba12441fb43278c6e29fc6868c931ab61f4469a42db864e07cc2298c0912c226ec11c82db06f23cfa4ddc32703e6114c60488b9033a047c4dd48bb85ce0bb445d496186e6381a03fc48f08e6129c706807e928f02fc0648bb889830edc4b143d594860bb44d8437f8982431a1a5c34b06ce0dac4d7434b928e0dc4494432788a607cc0228c09169a0c2411c80ab1821067622981f3008a0d2c0a0814906fe30245a690db01de0c241938239033a451c057843102790dfe0a081f3008a3f9c11d812b224602ac1a7ced30b390d2e22981f313720d3c7e78fe71ec608ec86990b5175e3e94057834b0296053c886903b1e423c341bf8c51187a099461a437f87aa310c6128c0f14520dfc4b089630bfe259a1eaca611d0629bc1ea8c1918621a3c61343d587aa01643478c1286970d3c7f38fa503e642d48698fcf1372114c02291231d0630540a883732076195426f8be313a628a41a58bdd17be0f4c5ed4a299836310c1e98c328697016c22989b9069e07cc7e78fe71f4a01148918e8321a630541b9903b0caa137c85a815117c6274c0fe823b0156088459b80f7069602cc7b18197145218a45f08b33099a2c8460b4b33980e2cca5f0ca230b9228aa514cc31185613346c48c2f0a3e189c6058a2893a72f8460c8c2b13a62f725f0cc4713a62f8260cc629139617244eb49d393a626744e689cb099a175462649d39832275c2fd89d2983317243578c4d099a267a5f1cc4f1892314460e8c45186a2f8c1e984cd133a17244d049758d5e24264e58a7312ea36ac4844c15a21a1672608c429217d0d3e0f9845318120d3c4dd8045047202ac0cb85bb0b6610a485f84c6869f07cc2298c09008a22e46e4834f169a0cbc2148c53228d30360f98a359f9e42d431b49bb8d060d624dcc1f314691d2608a84de86b30c241b983588e1f26c435489ac877b26e435789ba8777031c0d781dd04da1c3c38b87491b660eec1de8dff0d4e427a1eac3d507a20f4c61343d5986e0f546144c0b984630d42ef8c2c898f196c262c4c7098a00aa604c045044e15e481d4b4d9eee2d323e8c62f07a61f425d7c1f321a63d8c0228f83175e0882603c3d318812f9e035806d19b12f5e3568a42969b07cc725822707460cca58cc6971f4a3f9a551cd011a0a1a3c53747d1938617444eb46fd99d2349c691862b148113d6249862b09590fde0dc86fc8677015c6838cdd1a62032c27a42c3858622e43e842c38676052c1618c94867734dc70d8c071546054464a8373035e2c640f9804505a6381c4738fe719c2343c81e83d319162f640c08037051e399a161c1f308b6349c69b83d1035e2c642c68e1b16c22d3421e84531aa6350c7418d5901920b0c6cb856319c20774035870b0e0e1d440a08c51067638ec002800b00261b6c1fb848f08de40046a54aa39a6e349c5518c9507a206bc70d831d163216345b08c07169a10f42298d531a863564064803d0ac613340ee870b0dd61d44080801307f12d360f9804500ca239c05280a706122a346e18683157d2a8e6938e1b063a05145a6814b18a2301c6ac80dd1f0e1bbc6e6810108a6350a3e8cb1903e6434c2bc87d1192a2d34229859c8fa337241a78b1903e6434c6cf8d271c362a8c038806f21ce31bc5ec8d0f02fa3c841ea87d094933d840a08a48975f07cc0229021073e3e0c4f28393044e009c2be8311166a239a163c0d705f50b0e16382c31992365c6704ba98ade07142b34b819fc6278c2d04645842240c43224a5789023ad206cc1e901b129065078a57148213dc5154b7f8b1209fc2f84b7596ea06cc0d681b918ad2dd65ba81ab036a30525bacc0d18112dc65b88c1d035630425b8c1b3035a3162528ca5914a12c9e24f9134878f032c22083c6940301cc7fb48ab89ce2be2406c48f019220343e0484d83920e344b6484390862c9c426487b9aaa2f5c4f688ab10f601e4500455d8aba323c2ad89ec91cf239c032455d8aba27b25b5c20d1e0d2d7e023842286bb124c1ae4a7b80d60aec36f4a6f94de29ea5adc5370c72121c0688b5696b32cdc8828f7296af121c708848296ab0a9c31c4b538d3e206a5a8c36d1f592d3e8778e0292d3245c4b44b4d81a63922597c0bf165d215642a850510a12d2e2b985aa968f2d1c0aa4b4987920b3c82c4b37966e16725a3c027003a04725a2c6570caa04e407b4b4383a615ba5a0c27121d92cfe2e885d913052cf609f856e967738dc31c4b39938e1aa44e14b379da608742d14b35a20a4212598cb310e15092612486f695e30bc431a41f983f2204a51dca3b05b22bc209dc0ab217204ea499c9350d4e24ca421cb2710852cc66f58af8964f2c9c598885e96672dac0a48c1882771a146ef813a92471a9c4914b31876e2112597c473091e1ec2596c69f1df22cae349904c919f42844674383875a0e0a593c3af075a2122591c30515152c861e98c3e83cb0b1c1618cae83bf077c0f241cd81de073258fcf310a510456083811500552bee0d58afa963b06ac8854ab5806a2ad258dc66122ed2c262309002813f) (q (ReplayFast.packedGroup 6 0x27de71887b293db3d8c85a85f093d7314c4e9cf73069d21c64388868937719ac15949b98d4e176464f4977814e2bfa4abc63112ae2d6a4b4c6b32031255e2fc8f7e8e2b1314295461198a62cea214c029003a0892030c0610ba21a9c2e48a62834312e42978b1f01ce14a208dc0a3210d018608d871518a610bc030895703a225da030c11b00c21c542178c5312ae18c4308861312d2073c214808d22de196453b90b880c3046c38a842f12ae01840d081d118a625de3188611137106861b983090d0606841ab406180c2046c217808d0c621c52030c9570e2a046c2178c53085a01840e889771373184c4b4497792ae01840e88715023610b42178c530c6e0b3c4b440618e2a046c2168957085e1a2462986310c2625a40e781c522de0c5421490b900c241347ad845512eb278c0aa49698aae258605a81e90fa1255e38a8689209a243e487883a928f37cc1ab49178d1243f241dcc53150618c4857883a87830efc1e080b492230d5c1ad83bf1d152426046916e91cf1a9c35985d1138d046e3598b3e8217046c08548b587b64142459c557039614a2113c2af044e0aca42acc5310a921ee6d2856e90ab37f441fc1e1212120ee30980b48e2b174438a410b821600aa406c14f08a91f46296856e8b7b19542de47158d5e387210ac3a3061244841b9821506611bf61cf912a8deb1afc4c446d78d4e384a35fc6a70d66262a35ec1171de5185e29b8a128c2b185430b80b48d1f1a3c492868f156e255a347c969075a245c49e4629856635fc113c04b044d17de1818ac28bcf045c8ba45df84e6179a158c2fd056116ee29e8e0485b708343fa82e70f2e1c6c16d42f38cc60bca2d9c1d30311157633183a50d41133e2678ffc882f3e9449242878cbe105c3288286882f11942bd85f50506453429d8d950716105c2028e408a7745340ba8edf08ca0e3c56385f31cea13ce0408fc8870f0a0474f893e850f12ec587857b07f20e1c14344bb87423e6a1c3c937082e0a0c1c384c6892f13148a1802a8807397432d43f98a621a821fbc06f10ca00ac25d84030a75046627986830875042608c810887bf0b7c14ec07905390f562e28fa287a317147d343c98cb23f7a1e3c52d0d410ef63c78db3141a1faa19dc1b103b1092e1258b6e864f13ec6c742f3873a2852175c65b0722454216dc5c51ab90b0e0698dbd09c509963278ed68483010c03241ff83fe2e8a116c071204d07fe5d9818102f62eaa087c6a71075041e229804707b601640878107219e10d478180ad016609045868abc820f114c023805905e60f6c0cb85bb13d610cc25b819d020e07fc629802a833b065c7d98fb7083d065e7db8420821f011c229806507b6114c02389eb0142029c85c8435086608d42d9837e80b301140f9819700b2019447380a1014a029c6e185b3021e0f6c85c837f0865043e34180a1008a30240878309065e3a5c571410f8b3a448a02cc22d029e052c0ce811f00ae114c21e81f316320cec7e78fe71ec608ec86990b5175e02bc05982b91476443481d8117020a043c19490d502ee26e46b485f7208a155c02c8df11d52086c2378a6104ca0b0c4f6855d14820c9c6a842c394de1abc52842659aa6352c64a8d5b0abe203202cc22d029e0cec7f3819d023e07cc11d8a3b08a6434c886903b020a02bc5d7810f02ee0ca486a8d690166052c8228557216a3d8c2fb89b916ea02ac022802b07ae045c7e782b9163210f458582eb0586016416d82651a2e2f3c66b8c69190e02ec36b405980b20ef46718c790c4e29421deca6f15461a3c249862719f6333467a89471b710b0e0ce822d0296053c58c833b03e63f3c86990b504760ae42298fe7023e443481d8117021e0ca486a8105015e2ebc0bb89b91ec635a42fb8a3b0166411458582eb090a155c1618bd510f61bf45208a7f0ab60ef452c88b485d7047c5ba8057051a086c53083c717aa29bc37e83c919e2341c63e82eb07a221521e4c4930c56032c1b8872c85b733cc6318ceb18fe20fc5e4405994de0b6c3148c1917c213ec02c43c79a6e349c64a8c6f107e2f6219dc22d08a607cc0228c09020a0cec0548de48677011411681f308a630240828de5045a011419d8e4b029e07cc2298c09065e0ca40558ef117ca371c6ed8a48877702a477883c88677114c7bb42ef917a0b9c4ec42eb98fa2f1c0be8c6085b70f5417588b305ce26b2136c39f072508b64b0833b03e60b6c85a8f631fce011411d91231faa163415c80ab0672434c7e7819d023e114c21e8207045a016c27290fb04420a345d78fa5182a40ec59b8c0d06c205442b88b451ae2036c0af851f024a1bbc37a87570e9e1afc13683bb078e0bbc6798c7f19a233fc0dc80c900d6123c35e43c79a7a300c6a3803d099a0f641fc42ef819618bc17789090b9224444bb8dab14f90eee6a98c951a6e343c2b183d3077509b653783c707be09b43158c8f1a8a34b466d80c7092e0fda136c26d12121c5433487890b550f7e6678d0319fa33dc2ef83de878f17244ba433b92c20f1c16d8fe7008a07cc11d912321f6088427290b51ec63f5415c80ab0672434c7e7819d023e114c1038baf1f4a305481d8b37181a0d840a88b451ae2036c537815f0a3e04945f38deb06761f446808c7b092603246f6433b9a9a124c19d47d18c52172448443c785b63f9c02281f30476) (ReplayFast.packedGroup 6 0x113c2208b8c8b072e442218d1a890b01bc03a84848a3b0b4430e44e394de27aa268cd1f171e112468c44bd8622101485c44b19e4a160c859418983120f0a1f7c06f014202ac17e82b2866f18fc2694189a0ce3cec0c48855209d08ae344822b20990c9e03987b88313062482790011d390626359818885870a8c242422b83ce42420c4cf3b0d4e1a3435384b1209e06241618337132e0a24336810f0d220c9c4d887bf04561dac353866d021e1a2480d84b31b1e13441f680f91eee1afc25e83ef05e635bc74a8df708ae18d42fc85e10bca15dc44e43ef8f7e1dac1f787c30f3a29644c8864115d912f62d088f50ae22b3c4b3432784363edc4d8821b0f861e743df876b0cda28a419384d107da03e453b85a0866f0cdc51d44b18d7a0b0e34488c90312413c087868905860dec31c88991c52439c7188da5069239b2161c68906f60b0c3538d23060312f483642c38d120dec353866d1e16292416180f920960c8439c87c50d2226c478585010d7d0b0e29a84b1058615ba0c4c18905ff1a9c346418992d20bfc0c4866d021e15d435784e3133e26b452884b309f61efc3de8acf10ea0c02271c289209e062417f89ff0d4e19b4087906d09c615d43c7822b104a2a444ab898d09f6224a271c7bf0d2212f627d89b085ff1af40c4c6891192062414484e311b6215c4cd84bd01f61cdc3b882fe89c7043c344904906062a2a25ec8db10ae39344cd41898d1223240c444b19fbe05740ac84bd03c604f20c4d04f0cda043c34481890d7e12c44fd85010d221efc6d984e301f21474538896889c71a2453f44b18a6a19b452485b301f23f7c27184b107da1e922d9ca490a6a198433687950b6620f44d388db0a023b3c5a7895e907b15d42c88edd0d7516ce33687970f261ce43e185b28f2b19b439787bd0b672fbc348850111ad0626144904f0a6a19b40878689150606247ef84e309620fb43d2851d860641220c4c53501f216cc42b889b0a3a15bc53e873703a61024382818900f2263a2d9c0f90a6a2a1453e87950f2e1024382873917de20f444488d30ade01e42d94a838a6a19b45418fdf09c612c41f68a490f4b25a42ba87a4949314d43308ecf14912a0e34480f9150625a4542cf7b07da29f2541c7970e7229fe5f7904894fb14d42b7814b08a929de32b8a84945328a44ce43379ed60cda538c5750f1e1ed47bd84b11ec914765f788da871f0e3c6b3851c94b31dac25987b50aee26141f7899094a31a4427d8a4493f7235c44b89fb134d292618183068c7b0844370431f863e18f43484331a17e0cc215ac2b5208e0ada514c57715d9287611788dc93ff14b45094893841a2254267889293ef0844106888893d718646924307860e23324f2c6a7132913d63318a5088333dac20391050b461064514416f803e05ba065c0cb09e91cce05c8af48a8f12442a341db8192076a28ec38f0e650e1e1cf8386858f0b3c16344058a622c221c7c57d080907361a881cc81c70e3c28e401581c600524f0c48f1b7124061b78aa491ff198c557435d857e0d72478c2cd15d1239e03989e0868f031c1a348a9836224022a3c1b10a8d21c67898e4083b706c40ed486786124352410d0211dd51db664689e489ff1a9c3b6440f90e2141427f8866860315d4259830110410eee05583ba85ff269c268899a821f043c79d42a985520bfa085c40f09be3b5c2be810a911f174450e4875873a258a41dc14b0add17f62fe8a628bb313745388114821f1764087842d149114a60b985290a4e1964874452982e614a23b7ce37053e0582087c10f0f6505be1cf802700322794695827902de02d219bcb5907460cda087c5d9021e239c6298b590cbe01843b7868922d20dec82786390c6220ec71b81c5039e3a640ab486f882a149a19bc21b061e041419b476f8bb210bc3d945bd974a2eb45da8c54861f195c186830f2109043e08789f70c7108e68008238821f043c144cf5b209d042608483368473148c32885bc821f314c473810f0bb23ddc2098401217e3edc10c89eb04720e740ba8d8c84731764473903d18a61a9c030810f1f6e08647bb8f71085a0a2431c8239113238a41a486890d6637e43b68967114609cc5b2825517851a361b8836b12690f7e027802a87871acc3538934821f17644739127207a3ddc7db83ed040e10bc03083df0d1a0dac08786a71119043e08786a71151043e087830307851a36353888e87bf1a341b586a70d160f7c42088f111f223fc31c80791b1e0b7c573876e87bf28dc39a8737033e1dc41ef886f1b1e21d21efcab913fe0f7c31c468d80c21a9c346868b128a212455c88ca87871a2c1e149bb93760aba1e1c0fb078506860d08ef2949b04547744a418e5e1cec6c945d98bb21afa4f4c6ad13d1154626281711d6d08e670385510471288e1d39074880b10142ce49099ec62422507c087090d26e611a8356921f15e41ed905280c3018479d45c98baa172452685051445242611d82cd055d04d62ea8a0e80c32924030904f137229046298b590c6219d42168611026a10bc48781d1121129461d2909c94931a9c2e48f428edb1acc740876c9483413c51dc8990c7236943e84a2982162aaa506c4a50acd26e60308a0d13723ddc1ed8f771f6e014c2bc86830cbe314c82990b9046a131a506c061137210c47db8f7700a615e432f8c531ef9))))) (q (q (q (ReplayFast.packedGroup 6 0xb5612883611dce3a4434f8d832106100c2b582d5167a0d522b5c251066a0d8477381051cba3a4434f90831ec627b42f2823314ee1882201cee7020a3a4434f83350612198c201856b167a0d6a2b5ce5d0d3e3d8c4f685e50bea08cc310851b03d215aa281ca6111760bdc12ec61914de343a128cfa5044a094412bc7e506da204a128d0831f4a3cf45a98503078d092e2f78f1e848b0914128824b16d9091612b824504ba2de218ac315221d170e3c785c28bdf078476a45c1904e26ba2c0ca0907e628ba29dcf9709b5118e76f8fb1126e453408d81cb140108962318017004214ec2c682250b020dbc03a806f1e4235cc04b45818ffe118e344858d08c6245c5468a17209a0b6447682371b85118e3448463209a215479e45618a6e1f0a27ec6670ac1118e030868908c6245c7908097040e1a9c359901b132a26c41f990431301118e35e904f0a7616342dd8223012d0b0e27e8463058514ee48b89ff209d125e05780b10c4508ae11582a4880b183c31840859ae617bc2fa808514010f0e29f83a120ba0bfa182c53302d6125a17fc4651fa10a9617f86891e7a1a241528189060a101435386b30786413430b853b114608344e785510ae608bc3c68a9304d61e2416f907114a515464e787f5114514ee2c0860b0a6e27ec31a44058b82062435386b313990a9679d8689209a101418282a5031113fe14081c8854b385c29b846509fe3654243804d010e0aac152863515962b1c0b8860e880b06243448a8f0d4e17da045c5810a6214ec0458465080a3ab449b827f0056154450786148a7714c45f4838689ff14c423283f90c9619242918eb71f62072c507860e89131d343e0408b81161034244438788ca24fc1c386550a750c162c68689209a259c2e886891e7a06243448305012e081c27f83a313921acc35383c320361a341f985990f1a1e5c54787890e36205c4e744ff860a025c83784290d4e13fc3468a9913920cac5e64a998d12406c55683f317a5205e11787499532294a182c6b319221a9c04b8207200e088c0c4868907863cf41828303152a2b0c4e740978f72025c4b445e78e920ad204bc0970bce0dc44f245e7a09e1a9c04b8817155e179c5514aaf8d661a9c04b8361102e01843448aa31d2223b480d89b107460fcc4c08eaf11452a8e3448d2e91db2a3447682d9142d025e04b89678d66279204bc967102e1acc35383730afe0cd41d1809709fe228c1068bbc92cf205c4b380610d121a9c551866120961acc82685351d9e228c5528fbd155703e47794aa587da3c12551c81700c21a9c344904b0d66406c57083f304223eea4b3c6b3102e2a8c82580610d4e259c59189d495471acc35388e504220c16353868912ce3cf41828ac3139b2a3c4e7481785fe1acc2e88689102e0c74108837b1951205e34486a711ca205c4e645f78d660f0c82489cf0bee228a143cb0f050d25ae2b9896a94a71714529463d86ca18f22c3c3630c79154600c85508833086c20c44fd8b0e13f2132c2651b45038e1c580e2802b015c00a43f780920fda4f0c3d913c115460548550892f149c24b45f7842617da398c3050e622baa548d0e90aad2a2e6328faa950b0fcc2cc4a83857e41da53fc2110bed29f657788ee81b3018c06c446988d21052293c07100ea149a538c52d1df11ee67db8a7080ff02fc03f436f86e20dbc3ef474980921ee225bc4b70e9129de0f4856e94eb1a9c359830094e31a2479e8ec70c62128c3d94a5995c22392528c0b31b6d292634f856e948f155c252863487d303ec1f48e4c94771a7c15b4a298d0240da4fec63503d3078c0f4860e93f7438c43d4687825a1a1a4fcc15d02b2070409e47b98f722aa4052828a8aff0dcc74843a5859e0bf2084c3a50cae15f42bf810893e338c431a49ef96920d524f5cb0f0311229e4fe8079114d274e0dd8b04939b3cf4331904d133f2d4c1e3499785ce332a47fc4c511fd0ac6039806f014202ac158498f957615ba4c6c1510add25667818f8d0be522ee45d89d7117625624c1c105022600aa4b8ca1f0b9a28aa154c04b055125ae33b822f0b8a3c643fa495985d222824abc23d1fce45aa43cc1050432274a439c87910da13dc43946af95361aba4a4c6b714d5246e2508ae485ab193c32882d51235248603a80a116ad246e6f191070a4923d647a9172923300ac2358ac685ab0b7416a85f091eb195488847c39ad2120a0d3c7c31896069a44ec3af076624821e5cced099a2fe20e4c39307960e4c0e4839891273d2431848878d5a26d243ac69f1b4120f685e8e6c8f8b02cc82a47c392e226f41d6894c84bf252412f83b71236256a3dec9cd0d5a29d23dcca47055d1e964b489b68f2b25ac4ac83af076624621e4c11707911dae4f886ad13051c4e3ec82730ff51c0629588870e251b5e35b86ad13f117f649a86a912610f261e4833289fb118c2fa44518bf617f2222c4fd0a49110e16687008883110c2208451088a112c5ca45e19cea18d2224cf031f1a3b82221c4410886111c21f8b9c88872e642268d3a88831784224844108862e7a224cb9b08923532123ccab198e091c5c946af9fae179230ec6210be117962f885f300ea39722f0cd3f1a72113c5cb45b38dae27ba2d0c0bb1bad0a4664c8bc5052232ba131ce971b022afa128c26304ba094464b458381820772268c4d10b06) (q (ReplayFast.packedGroup 6 0x114c01584351b0e16bc855471f819a1b965bd8267198519e63118cbd016e129c2398bc501a219e465846d7997a3304248800d178a033406880cf1962154c5bd8c73197a188c05b868780aa1d843ae86c91152000c02f45538c4619e465e400d997a330424880b700ce003460f805703761b943a585430837139c65f400d814e0294050800d18e6034c20d85528cf30814661455396f60934658400d80ce32f466084910c4602942a984e50cf21d344548055000200345bd80d519621a1c65d847300fe08c41468293051e177464c8ec3195d1a1e02a8b7b00c635f233cc623197a02dc362875d094e11dc2398cb9197635f4229914f16f5154e66081b100ce32f424880b70aa6074c311805516f6018c2b688188c4732f465f844b8896330a305c5e9197517ae0c08dd9223d17a60be85198a3e317a28bc87d017a0a341478c9905ae32ba282ce43196d13c658a8b7a83bb3f1c5fa41098212167a061c75d0e0e030c2b181dd05da3f62270cce70fe90f0e26290a5005502261e1808888d3088c17b8ca2881f197c6b243eba1c626ea1dbc17512310cde3b88336875303046e843a58d922c521b8c4a31c6d0d3631c82d10ada128c85786111b4903de32a865701ed0cce0358e7e834735d40d1432f8c4e12a2195c7090df6454a187c223164a0c16182915b115d0c16108888a85ab1b5c4c386a9131509d61178363146e0b9c2f54239866a019210cc5c705d208bc2f58a36842f0edc57541bf93d225fa0b8c67b1ded05ae70c83a482a70b544e182e9113504a610e8820824318e482080750cbe04a428f85210a3241940908f770af2014c8598e0702a6182c87090ed21264184473415388da127c11c412182a6419409485190a42147c82080750cbe06fc0b5816d0242359c0f88e3108da15ec74190e31276014c6d283490d423e040b841f1843a085c01541bfa0ca04a428c856b037e0a9c707904c837f41940948519037e38a482082191d4e05dc78681f084333a0c718846c83e33aec2cd90410cbe38c423690e30d4236941958156837f054c83281290a32147c820807520c205cc6b38fe3082a11a42bd8e8321c60d2478080531b4a05c62bd80750cbe2b940ae8f7d1541054e83281290a32147c820807509c2054c8308ed31ace00ac76b841503ea25620a9d06502521464290851f00ea06fc3188899093e17a43118ed71ad622641538f4709c207c448c830501d605c407683a9016a0cac06b815283e30a9c10c8ecd075106fe094851920e9064608988c8825306442cf8191208204a434f8631065e127c787846d151e35a20d4c40f10e5064682086550af6364438041298c62410424f846d151e3d848b18f010bba197c35085170ad60cbc2ce80531a563d1c03a830f051a2cd410d8e370252114c0c881a90f9a04c43498aa1119230dc5c58d1519a632dc6888057018a12440f841918f9a04c43498aa1034e1e544648275037e14144bd819084eb319c65f8cd504ea30e2187c6312082127c2368a8f22c63c0432f86a10a2e3e6c2b582d10b3a014c03a82f51b4a38a406a8371004a3aec134830f0666260c677433381ca0ccc1a683790d0d0dc602980750cbe359c01589e31afe25d41b8813d15420572197c51f0a36144c1f5889920ea18c42f482a705ae01d42b5859d07ba014c1978dd50cf10cbe1538269065e359c17a8cef09e2046a389c317073519e6153849d0ad6155c858862115be24e22b5c0750ad518861d490b1073518760fb8adc8bef196c6bf80f32281093e85b824f04ce0954659424f970a093c5be45ef919e23922f2c9f711b6082c44d4245848a2e0a2f1c053009a0ad21a0cf8d0c610bfe35589ce852f09cc14b8ee50bc502161d0853308ca0bfc1a085290caa02122c6c5c5169513b627684e91afd140e2018ea508b1100e24784710f5d0ebe01a805f13e6030463b40af815e028c17e436f86de32ac678825917250dbe1b78b8504c232821b7c25b04ce2dca12bc0b31c5d087e11788388227095c10f8ef102263e941dd836f161e3dac3f882c1a1ce01cc40988310ff61f6416083af132d0dc633f904c86df203c1b8882884af087c7d2825685831c4c416425786de095a10fc2c1043e100c87d88ed1592413210fc21f05831a0c160857908060c243318fb71eee014c10c84c68583044c201837505810b5617388ac843f100c28185ef05aa087c43c840306c2140c7d28f3d0b1a17922fac2f320990b562018fa506c20b5474845ef88063e941b0830906660b5616a90828bcb10e47a489f08b1b0e8c10d8e9085830b044db450382263e943d242c186e2406209dc413080204ec7b941f183e20b0438f43939ec6434c1c9413b82720c5409d823a862b1a1418a4403922e100c2818fa51e7a15ae32f899e8a07044c7d2890506da271224cc57b0c39100e82683611e2109462dc90390b3908de24d8b02846716742cf805306fd08962ff8a668227044c1128fa51761044e128858d2106044c476823721f5044e12883610466100c24c8215020a044c01488fe880708cc841825106123e942c6836105aa36c45668679027e1f4216acb531e7908ce128908313fe08cc841858d085214b474785668467420c7d28251044a16341b08e911b063b9c34f83a305aa140c20180af046615bc09f89ee846708cc51a44038d3e21ec31a8a0d0c45) (ReplayFast.packedGroup 6 0x33c5bd8cb118e601542af8003007232dc1e982bd03b61c1c48e856d101500e60d881cd09ca001e2a1874b0e220762001ccbd000233040678c730abe033405b8c1f103a1c2c36480d8800302743118cbd00060a146398293000232e40038b7b075e00d436286c70df21b4403f8c5f007238ac0eb8083178900e60218bc5050a31cc03f8c5f02f62fd4024809d01d2000465c80070c462dec1d786c50e9a00e465e80a108b232ec1f190bf1e0a219203fc0011972188c142800716f60ebc362874d024e32f2021c0011972188c142800716f60ebc362874d18e632f42f480e2800f00e4000828518e6027405180cd178a001c0be818118be2fd40798ea100863c1408e4007800232e465e80cd178a00e404e8003050a31cc1498e2b0d9e1be400381cd109a307c8a98c5e800f035401c82850c46018c0034039800232e404e8003050a31cc1498623197a02dc0bc803900fe317c0bc800119720274001828518e60a4c3118cbd16f60ebc01a8e890d8a075c5e286f90107034465883d3196e07340b180e1183d01fe0bc800119720274001828518e60a4c32b86530cb2188c65e80b7014a2ca403f8b7b00aa0ebc74486c9178a03440418cb105d6147c6578cbb091e29ea03fc179000232e404e8003050a31cc1498623197a02dc01cc0d5019a32c45e284771c561b5436c870d0ece2a9c66281a30a0900060008cbe800f32c4639884f196d000609e8b7b019a2f1406a8cb1013a000c1428c730526188c65e80b70146158c01c817902fa17a462f8cbb018625b4247807f06fa0e4400080070dc632ba01cc13d16f606e41ed8038837332f41428c73013a000c1498e250e121b442b1813d16f603345e280d5196202dc751807d037211cc1ee8cba852706bc0d68cb7039a307a01cc0cd178a0274329865901422ca401c803719322fd40748dac827b0a1402d813d02b5068658e8c5e827b016c142815d013a000c05180ef027a0c241898311039a32dc1428c73197a3e1465f8cbb00da123c14981790342278a149c1af197a389405e870b196207740688bc4850b028405380a51e9a32c406986e48373027405280a1051a0a4c1478c99195e07dc02983170509030e04e86570ca619640528b29051a0a3c0dc4003997a13940018cb901862dec4f986c50dda1d342778c1f15f2317c093c51f01c7116465d40c3800632e4272809d0c4632f405b80a301aa03340698cb1178a31cc033847709de32fc60f856300ae06b42f5835d17ea331402180c30da61b546f587550e1a2be4285881d18be13240bc8ea12025030e04e8653197a2ca47158e9b02f205f4146828f18be32bc0718fd28007139465e8003091e32ec2778c1f01860d540938cb707b6027431180a1008e114c18b868e83730bac657412781b21b143768af90a3103665bd8623162a0b82061ccbd000613bc60f8cbf0926331466184e50c4606e45bd80d9024e31cc37b85630efa143c03087ba800732fc00180c303730274050804707b60c5c85c83cc8187000c04e8b7b0372030c60f41b9997a03646398563016e06b409386f71bd61d9c3858e511fb1049e06c8c7309ca02744318af906723cac62f40d989ca027431180a70146029475e8bc5162a1b1437680d9183e2be462f838d1bc5036604e80c386a23862001c0a7014a028465b8003178a036463980d31e9a32c415e80eb0372030a075cb7b00aa019c31180b70db603aa06cccb7197e049c5bd80d519620f4c15e81af00062f143118cbd0ac6019c2d0880901b22002093c1af00062f1403384e5013a188c65e80b700aa00bc65f85630912277c36286cb0dda1b6c38681e507622bec7ff812718be05e460f83911d4d000e3118cbd016e033406880cf16f632c463983d3035e32fc2448003017912262b19132868f18bc66140c389de307a05ec055035e0d1c061409d813a02f4170cbc501a23d1205ec0a1014e02f405282e118e63d34658809d0dc90e962478cba85c302745bd802f197e02f43118cbd0ac6277c36386cb0d9a1b44386876715f6317c1d2847305c10e963118cbd016e01f4253848f0c15027665f80bd0c4632f405b80cd01a62f146398563074a32e423b809d0bd20f7e65d848f0912116204ec0cd178a32f41d28cb908ee32fc0698c730ac6188c05b8e2b0daa1b643868767094e027471243a581aa32c405e8623197a029c59483db08a6433c21984e9198616d43178637130d0cbe62f82e18a3e32ea16bc493065d02f665e8cc1017a0aee2ad8cbe849b04fc60f41dd8c460e92075c6c5162902f666086d703ba32ec1f180bd178a03340688cb1057e0aec6628caf164e021c16b8244817b330465e84910c4602f436986d90d921d9c2a98cb101aa13c205eccc10dae077465d83e3014209345bd80d501a632c463982bf057633146578b2708de02f47e3853119322fd407581f507bd09360ee8cbb05c232c406b824c85c30f8c15f82bb198a32bc593846f05c21e42126c1dd1976026c65e84910c4602dc5948c73049a1b1436586cd0efe1c343b384ad0a86151427286011ad233142da8cbf0a4244ec0be8c5e849b188c58a41dd997a124431186790ec21d7c36487570da2077465880d101aa13c45e241dd997a2ca415f82bb198a32bc38f8bc508e602f464c81f508b232e4029824d16f6034c3e081dd18e51f0605380a107b6))) (q (ReplayFast.packedGroup 6 0x38665e8491197e156c04d80eb16f6038c07040eb80fe32e4229809a81b332f42488cbf0ab6026c06c8c73027e307c07180cf01c3139c21e80e11985038e27381bb0efe150a070c0c50922156c3ae8775095a175428740d980fe32e404d80d903a6114c0ad40d9836232f40648491197e156c03f8cb9013610f4000814116f6015406c87ad094e18942378eb5178a019c0178b1509121b1445482b905ca0bf465840d9836203243b087630d0e1b243868b1522b2160c5e282e3193237dc658407f997e32f404d843d00fe33042ad849101c231cc06c8c1f02822dec4f98ab50d9a05e43b380d30f5d03660d884910ab6139c2a180c90f0a1d2c3b18711094e036440e40e1997a01fc6608491197e156c09f8c1f09ce06ec2a1814b0f062dec36489f2819f052c5bd407f80fe31cc0a5807f18e604fc60f8cbd16f627cc36286ed0e9a049c62f8af909ca033a03fc07f183e073c2508e8480ff32f465f85630192026c21e80e301a601fc62f851f07bd01fe65e80e301a6026c65f8563019210f403f80e109ca2be437b87670efa10bc257850f198618942e440e181d632f465f856315f62f140af80c91f72038c069809b01c22dec08f843d00fe04443b084a7095e124c2478625198a32ec6618d751ad204d41aa80f30d2e252a088c0e301d632f465f856315f62f140af80c91f7203845bd8deb1bc212844ae80f399860fb465b83ad07a632c46fb8a31033232642d183970b1e25ba075ccbd01c6034c04d80e116f632fc2b180c9087a1c443b384a7095e124c2478625198a32ec661862f196202bc41540e3835a32f465f81791c4a1c243688e2b178a063c1958c5e81c3047c0e9900c81b305e406940d79c16094a069c00108de11dc5548bc4813f0ca47f1409d86062904817409b813a32e465f809b16f6111c2d9809d1972000404f8f67197a0904067cb7b13e61b143a684591976127485490bd0aad027e6608f67197e027465c80cf013e31ca067c14b027e2dec60f844709ce06fa04fc09d197235f465d809f16f62bdc65e409f813a32e40a08c1f197a139c21f81be813b014403f8b2907c20f6c20e846f013a317c04f80cf004a036c07480e5183e034c2bc9035215619ec27c8cbe81a706cc1ed8f03086e10d43e3844919761394059848d15f21bbc37d875702ce11741be828b1edd033e629805107c20f6c20e838f13c5027e03f805107b6107429f8bcb020601fc02883e107b61074769840f07b600046de8f4505ea02cc1688af2813b000403f805107c20f6c03880e71da6020c04e809f17023a9c6b38d82813f01fc02883db083a2ca429f8168813b36f40ad40838316403a03fc0f9099232f465f807f0106307c032809d16f6031478283db013e045c088815b11d221840e980c30a161dd43bd86ed0d962be458a91591b36060a061c4e509ce10cc2508cc0813f3c141ed84d909ae32f404e8b7b018a32fc03f8083183e019459485630ab631cc66084a1219e10cc6c384e5013e317c57c8d850d962c548ac8bc5193201bc2768a4c813f0144038818b01ce3bec7e9407b93e61b343b386cb0ef6142c20184e500f5027603f809b80020902032c001087e113465c8b7b00a20192041c07f013605045868b7b010635f204dce5f1e09020e65f8cbd089a132427284ef1982156c285813f0eea1d54639877f0e1606c42a386ad0b0501fe21e8cbf197a13240008c53022201fc7388aa9178a109c08a80830ef61b2c58a8b7b08a63c12041c4e51652142c286855b012e13b4660407f9e0a0444661843d197a000420484d709b20ffc75a8453178a2dec05f8b150d9a1d9c03f8d690a1232ec662847305ad01fe21e8b7b162a1b2c3bd8c530bb232fc2648b29085a161403f8cc10ab61a2c288407fa15220f203dcd7d1975013e4f9847107b23e84363404385a2127c7274039817e2c1c03e400d8926124466291131981001e23b8752800711cc25340018006001c62f800d178a05f40bf8c7317ea034c06b8001009e0912000c09d0006001c62f800d178a05fc5fa80e902fa31cc06b80d300023c6c0bc811d06520912006c001013a196400385250a621a7c78d852b18be000c0bc80a1019e31cc0bd8bf501d201248b6886506520c2c85f830d08d6179a003c00302f232f40008cc10922027405180f3109a05dc65b8391037a32bc0038bc5019a03440678b7b196231cc04f855f07a61c342c14007813a000c0bc884d196e03cc0518177072232bc0008cc1037a32f424880b7000e32c406a8b7b00aa07741a24007813a000c0bc80f3014605dc1c88caf109a32dc0f28001198206f465e80b705be0a3c0038b7b01a631cc2af80430769001e65e80011982124404e86570ca6196405b8b2900b601540178b2f0f62091465d84770bee32e2001ccbd0002330415d8003178a0004003809b0019001e05b8cbd0c460004660849100062f140038c7301a62dec06b8cb1007202742a184e50106307c0e68cb7057a03aa01cc02f0f021e14368876300f60ba42564007997a00046608491013a02dc2af81b100fe32dc01c8c1f000e020e000841b198101fe0008cc1036232f42af8003178a02dc0ec8043800233040d88cbd0abe124431180b70e0e1c443bf87670a8a1eb425386a50c4a11cc662861f197617b40f2800c800732f40008cc10922027405b80cd01a2) (q (ReplayFast.packedGroup 6 0xe447b846f16f6011c2298fca817b031c65f8cbd0006034c639856301c22dec22980bd02ad034e0638001010607ec5bd408380ea2c5428f808318bd033e0018bf50302157c07040c7887a00046de809a8187019c0018bf5000203740dd8de71f160ae4377822d0da23f1c63940bd89de35f2041c00317ea05fc06f86c50d8e1be4368816300062fd40bf8001036e06d46608cb7093a3de47a780d880f70b4416e8cb1196e00ee0638e42801b000400681fb0076003202bc46f08e610740268bc480770f6c01d8433094212346be8cbb197a2dec062800317ea00c42ac8001197e15b4226805f0d9a1d9c253846f08e6079c75a8bc4807732f45bd80c500062fd40188559000210f402f8cc30d8a1b2c3668c530dda1c343b3803b007e123424980b5198a0b447a2403f98a6000425682050c4e32c471f8cc4807732fc2ac800317ea00bc660856d227e070460f402f80062fd40e781c50396307c6398c5f02f62072006c7d103c6000c006815918a6079c0068c1f197232f465f800317ea13346618699005e043c50884e71982128401d862d145500ee43688550c223aa44538bc4805f330c65e80011d0610140008971111e29843138615198900360068145197232f465f843f00062fd4266855916f6115403d400da0fe15b46398cb9197e000c5fa84cd02ba0034661869910da17440878e8310d500360018bf5000206040bd8bc518be0104048852d0a3e120a001c001000602f40178cb90076307c0728cbd01a600fc0a08b7b001a03ac5e28491091e01bc7ca8865198232ec09f84ef07c6085441e403f8a6a2cf201dccbd007e2dec01d80e718be00bc65c8b2901d627cc24986c5198a1bb474c84e515f100fe01d805701ce317c001802f004e009465c8cbf017a2ca40a5810518e632f42b680d30192330c0418e991d1e33142d28c090c4e0b5c64c8761007e163c6f587510ef20fec57c84fb0bb5020e01d8001000602f40a58c7301ce317c2ac84e50106033c5e24057805e32e465f843f197900ee0178cb9197e000401d843d088e09045bd403b80ae317c0d980c318e600bc65c80bd000615640008cbd01a603240678bc5007605f473440cfa1222aa2061c02f197202f400180011652030c66081c50aca32f4069814b16f600340758bc509263e545548cc50c2e0ab450081930a760fda061c05718be32fc001855909ce22ac37b8d850efa1b2c28584c9019e02f40018001162a2f147ca80c31551015e0178cb900ae3304088814b16f632f424880ea8223015c2b6800280af01c402b802f1972000425081cb0a3e02d465d82b900da044463981ad197a123c06489dc822300bc65c80030ab2052c65e850316f500d601a89de8187185c432408396622bea017c003005e14dc26c869f00a202f41ed80830846278c8628c5300cb359c08e402f997e000c1ed802f16f6114c0a58141183e030c65e856d00ca15240df402f997a04445e2802f07b632fc0018559089a2c543668767001a11bc2398cbb00ea126c800811511ee189408b8127998a189c66141178ab20004661820519620b4405780b4822b00042488493198233142a4854d0c2a10ea006ccbf089a2c5436687670d961c3436386d10172000c2ac84a70922124c2478cc1198a32ec28f80750a2e317c6588afb001a31ca088ccbf017a32f408a8b7b018a113408887610d92456464c8df71e89045641d800281070f6c65f80bd0006156400080db01ca039c60f8c5f00ae01a40d98083178a2aa465e80d70186048c37b8767022236f45bd4111817a32f40008aa9197e000c2ac80c5089a038a06bc47d1976123c21e845316f6330c06280e30eba1b6c15c80d71ff5020e0728c1f01ce317c0d9806900ae007c1ed8cbf00022ca4088843d08a62dec6618cbd01722c5404186c502fa1bb463988ab15f2330427281c509423a6405a8cc5057239f2088c0e5183e039c62f81b301b632fc00185590186048c6f58d850e161b2c57d8c7302962dec58a844d197903ce59482ac81d702f4001855901a627cc3e587ae81c711bc23e83a5094d02f600180bd20fd038605c8b1501c21b2c660870d067503666578733196102f60f38002813732f45bd844d197d020e0d9844f162a1b1437c915280ff2c5405c8e86801326a42e289a6800b0ae405a4003997a32fc001856318e604fc6298c1f013632f403f8cb9000632fc2b18c730012036466084a1000a13948544009801a114c7a2400380fe32e465e809b000604fc60f8009091e32ec2298075001a3d12004c0d91982000c00484e5094242a2004c003000b036466081c500fe32e465e809b0002114c2508b7b18a6031405a82b91eb2020c62f400380fe32e404d8453197a31cc06480d9198201fc65c8cbf013610f45bd800500122f1458a80e10d9a1d9c2f48cbb091e000a004c0c9000201bc7ca8aa908de11f465d806d091e129c3b0875f0d921d5c4ef9159001232641188df705463dbc6588e75017a32da002cb7b197a31cc06c8cc1013610f40bc80e1000a2f12070c0c9162a1b1c36586d10e1a3cbc57d832e800b05e45bd8cbf197a026c21e818f18be06ac712870b0e121b2437d89df000a058a06cccbf197a026c21e855b092203640bc80e1183e05045bd80c501c631cc89d870b0e221b243b38b1522b2129c5e28c9908de0aa47a240e3849a) (ReplayFast.packedGroup 6 0x3a008c00b197a157c0648005197612540018bf5087a004465c803d07b211c425387610ea244e465f4011887a01fc5e2800b197a157c0d88005197601b40018bf50002114c5bd80550022035c0bc8eb4802300c44ef8dfb1ffd002e0028cbb0016123c65e400b9982074c01b800b198a004c65b81af197e33040028cbb00da000c5fa800100222dec01880c113be00d436581e50e1a280401c802e802332fc66081d3000a32ec0018bf5197a004465c84cd08e2012a01cc563197900d602a8034801733040e9800b006f00e465e400b802632dc16481af000a32ec036800317ea002c5bd80550062030401acdcb13bd002e0058cb91982074c001801188a600da005c013196e0b240d78cbf000a32ec036800317ea133401a8b7b0022002c0218bc50076012c2388cbc8097001465d83d900062fd401e8758808711d47314011800a32ec0368cbf002632dc0d782c9006a2dec0018bf5002200ec5e280bb08ea286c36e403b887a3662008ccbf002632dc00880c9197900460028cbb00da06bc164803516f60f640018bf5099a00f436f86dd1d7e1bac3a88df50e0e0fd42378475178a01047548c8b02f20a3401d884b196200447a9854f195d00d602a84470182372c01a4013997e33040028cbb00062fd40008cbd00fe03242b18bc500de39d4662801316f600c4281844d13be23dc65c86c50d9a18ac026871d0ece32c407180931ea60aa41468caf193207bc2a7401380fe2f1465f8cbd0ac6032466081d3007200040378e75198a07440028cbb0942004c05a8f2d05720b3c6578cb1019618ac3b289e10f0e32e430483db08a639aa01cccbf000610f421f8cb9006f397c0ab4013800a00046ba81d11e5a3dba007cd9916f5003662980010c5e189c6588d771989001e03481ab02f60ea2002c003000e2f140098041000a32e423e845301b1001600681790026001462f800f198206dc0018bf501be32fc42586e70dda44fc60f8cbd1566034a006c007178a004c020800f1982001462f8cbf00062fd4000809108fa2fb465e8cb9087e156c26680370a16144427284e70d12003460f81a9028a05ec639403780062fd406f87770eea3734376884b227e05ec01b4013801e33040098cbc806f034c60f400f801e001c5e2847d006e000c5fa8c99197e32e42668bed1986168c34c858f143e36540874037801e001c5e2803708fe03ca01bc00317ea001c5e2800f08fa32e465e846f000a317c06f8001165200dc047817900860654639403780062fd465f84cd007a10fc020804b16f632644f986c70e9e37341fd82110201003e0018bf5000a317c06f8007178a32fc00080391972003c04a8c8b02f22dec42586f10dce0264719400f80062fd401c8cb9000a317c0038bc5197e0004146800f003a01040258d9116f632642ee8447163a31cc54082b904f632bc0f782770e421b2401b400f807232e40018bf5000a317c06f8007178a32fc000809102f2212c37386f9008631cc0b1809903661ba4007404380062fd465f800518be037c0d58ab3197900e60038bc500022ca47af85131ac63ad201bc9f31979003e60f814516f5001605f8cbd000e2f1465f845700062fd42ad8013008601ec0c68c7303620f8c06481d90e161c446f58767227e307c0e380ed000a32e423e80c70f5a00dc03a8001016a00e423640058192156c0d881d90e221d9c38586eb0e0e01d422b800317ea000421f884b0f5a002c0078037000a22a203dc043000e2f1465e8013197e156c2a0800317ea3aa423e847f19722fb4266856710d1010e0038bc5197a004c0208cbf0ab6124403a800317ea00040bc8ea908de11f465c803d099a10fc02184a70ec237ac3a88755227e0fd41fd8511183e0f5c152849b1d4e046485c8910808732f465f801300062fd42ad8491019231cc0a28c1f09ce274a009cb7b018a004a01cc5dd05720104645802b051a09ec0f68b7f195e09dc84d807a800f000c5fa8007008631ca003c007007233045bd8cbf0a3202e40018bf502fe1bc404180c71971001e05e8cb9093632fc0018bf5197a001c23b817f18be051460f809b017f147c660409b817e124427380c280ff000c5fa80438302001a01ccb7b0172004a01bccbb093e049a009cb7b197e32f4226800317ea00c402f86c50dda44fc60f80130d9a1d9c2ad8491007e330a009c00317ea07040e381a118e5001e0708f4501c2026c07080eb051a2dec00380e500a6000c5fa801301be317c03880dd183e002c06d8039197a02fc01b800100fe2c5423986c91976436428f81f5198232bc24880cf18e6010c1638cc5196e06f419940e5800e02f401c80e501d72dec04d87a88027000c5fa8037000e004c06380e116f62c543638dcd01fa0c7407f84c90f520a3403f846f0072400407280530452166c0758cb1051e388465740eb80020be2072c28d00ee000412290990521038605e800681b30f747e540d3828a31ca009c00700062fd401b8cbd197e32ec239801316f602f600081fa8027113403f4007997a32e4003843f197d001e65e8cb900062fd465f8e2b0da61bac05f84cd1096004c0034039997a02fc0018bf5006e32fc01c8cb9087e133471580070da6004c5054039997e189465e800317ea00dc05e8cbb08e6123c2258038817b0f6c65f8625197a000c5fa8037018e02f4660855b0922)))) (q (q (ReplayFast.packedGroup 6 0x241a00cc531007e015c01e804d082a147c021851b08be006418886310b6a1eca00cc01900da14c401f8057007a013420a84610a3e00dc025805f06fa11bc24586310f761c4c0168051008e07846bc81ff016e00e403d804917e209545b3407b98b609545b4404981be059437f86d500fa2eec12a8b6280732fcc6388c5d17822c4472a8fc6803301b4298803f00ae00f402684150a3e010c01b8039009201ec31a80d11f1200643e4407b8f760e6c18c87c8807300f4298803f00ae013420a851f08be00dc025805f194e00e41e04049806e00fc02b804b007a01b4298804d082a017c02480d11af1012601b803f00ae012c6f8803d08fa01b4298804d082a118428f845f00be18d43dd87130102012405a861302aa07ac87a856080db00dc714863880bf14c4490403d8a62121c01f803700ae012c01e40578a62119447a8acb153a17cc1db817309e6183a027c48712822d5a025c16d2236010e34e864d073100fe298803f08ca012c021404d8cc63e72025c38b0a3e1a843318414808700fc232846100e614c4021883f006e00fc232853108c2010c28d8ed90402117c31c87b3009610bc22290e90d3a25cc7ae404b8406080400d80371b2e14c40258e390aae034458d81970915012e2aa897320a5010e38084150c963e7201fcfc90a6200dc01f84bb007900fe7e4864b1fa200dc298803d96ae00e60688638806f14c41cf8039006e14a43508033007a0adc1578087140218d201ec0370a620e7c3509075144a00e401e82a31f9100f6019864d073e0c9c159826d010e178201dc35310ed00de01c839f0a62147c22f803b0d420e7c326803321d23e4c1cc8f2d010e00da01dc03908c2117c28f8075073e009400c831910e243a41cc8f2d1c6e021c15b853120ea28947f440398a62149c01c8531073e41742914039870e289420a4037873e0acc15b848b04fa450201ac11320c500c605880a7016602b46bc82fc805f1ab4489402b8d6e254a009c3610d320642008cfef1935003e099800f18a61a1433a835a801f10bc0068fe71b8602ac0f9813b0b3a00347f38dc50cae3b8a006c00d1d8e3edc21587b2801b10bc3dc8ec70d2629bc763800b001a23bc1e7800e801b3b1c006800b20f214744788a96801f003c0088ba104b232b2008c26704b62dda007cd0f17120984652400d8d26002c8828b2d0b3e15e448487b91d8e29bc30c8a968017002c22985a2801710bc0079115001a002c06a86388017003400580451da62cd43d1800f8c6200362298693001a3a0c022805900e6003c59683ee801f00841108ef1142e0f144f582c0801b01141a7800b88a6009c00f802500b210bc349843d1d06002c18a84b7025a018c0c487bd001a16746b8842b0022055c073810313062b640c8862500b20c5406d84e5001e004c2d3802f006200ac69087bb02de070c68840319a4a1eec0b781c31a2500be64387bb02de070c640402b8192158c28787750eaa1bb43b084af045e11bc42381250cd6242a009cd231a3e30ec6428563035a004a008c01f03c100363498059085e002c18a8e8303121ef40968027004a007c25b80db008a139421e861914de00440c884e31a4e347461e800d1a4213345ff814b01ce321c5b885630027092409140119d06062453786190f7a009c00f8025106e451c4c182f711760e7412e8d09078a070c1e5800c80173a0c2618027003e009402c842f008a1a4c21580110d0a04e485c8ac106be074400580631e8202d2008c42b1d0610bc3d986930022086c1bd4011885e3a0c30c84c3003e00943498ebb08b6042c0c487bd14de0bdc45d825d1a1233e45fe84cd001b171c51540058152072c07b802a800702941688a3880030004639800d08de004c65c8011197a001465d8473178a2bf41ed804d001e2dec21e800317ea00c4062805f0d8e37340bc872318be037c07f84c922ca108a006c00f16f6004421e800317ea00c465e80c500be1b343b380051976123c6618cbf000231cc25384a90ab633040e2800c802732fc008843d00062fd40078b7b0062001465d84cd009e32f2008ccbd000a32ec0088cb9001e2dec4f986c50e9a1162008ccbd1986000c5fa800f16f600c40008c73000a32ec24780c5089e017c36687670022307c0e08e5f007e0aec6604011801e000c08f8158801f02f465f8cbd000a32ec0018bf5197200f421f84cd1f1d002e25290d0800332f403f8bc5002632e4000800b08de3ad40268093074e00440028cbb07b6015c20f853d20e9002e03f8bc50022002c02a800e8017002c65e855f0192001465d8495036201b401788a90d821c1c728402f80fe2f140098cb9009a0044037800b197a157c0648005197612540d885410006000459482b9005e307c01a8cc5057e0b146588caf00723f343128179095639640ec403587b61f1c25190510d0216bc05a84eb04d2196c0988137033a0c5c0fb831a805f002c65e855f019206c40178cb1006e189401c8cc5006a37ac3858e50806b000c5fa80131972004401a4039857201fc5e28001058a32bc15082fa806f000c5fa800b197a157c06480051976125425587611bd644fc65f402f80062fd40098cb90022002c65e855f0192001465d8495036201b45418cc5005e12ac3b08deb006b447c27288b4805f0d1c65e4013802201fc5e2800b197a157c0028cbb0a06) (q (ReplayFast.packedGroup 6 0xce415284f514fe2352008c013012a00f44cd80db133a201c2e28fa5124e08bc00088d504221a64024897d0d2618e440d86311eb60d3448d8fef002207840a78df710a214542de4049807a266c06d809500263e944ce8927045e000446a82110cee171414685730c4a200c06880491346017438b873d0f3609ac067908f057e0ee43028064812b00f44cd8895012a235483689a101b626743fa87970e7228dc7d28926812b00f444a899b01b6267404a801d12d6249a04ac013007a41b44d088951336036c4ce86931f4a249c01f80951235036e730901c819f004c6d340c7943a2302034c03d1e75019e35386b30d6226f479d80610226019c01e86b30d4e1fc44d884fd0d22027418085010b76198429a86bf0d4215bc7828f0903d2104404b8635054e1aba033cf3b007a1acc35389c700ce03044d185070d7e10bc4e7857300d243ec47640678d66018408986a70d2219a44e78f3b007a271c344806680d31a248268f3d1eb61acc01e89c720922964480406780ce412410880c680cf10bc00e401580ce0052032c0670e59014e17782e905da228a00ec375003a262400e86be804f086c2d1401d861200741ed8fdb004e01a4032805306e60d641ad83bb05b2260c4a1405380ca00741ed8fdb0612198c099812b04c6014c19a4065803a019401383db1fb60c241b981331c4e40e452889b880d3009c1ed8fdb061201a40838dc1128d01961ed8065004e0f6c7ed8a5106b1019621a8433046a285a013cef1073a0f6c57183db004a006c778839d06e63c846d490db00ca108200ec0cf07ce0f9400e8027004600a4184866302260dcc1bf84b10872029c03484d0819f0dcc06740d98a6e4132067cfdb01b201a405384350866033c5438059142d033e18486631dda033c1ab40d98226134203ec4a5215100d626089d880271e2c79e80130cc600d41b583670f16204c06d80d9134201f41ce83c681b30d845a983c880fb00d41b580130f16036c06e811303860f147ad80d90a5a27fc2b781d310aa00d41b58367138a2284106807d0966132442e811306c2264c4c783f30e0601e45df80f917a210a454d8b5f13f1037653880db8f16413206cc78b01af00f482640358f1600d4353806d0069034e882903f200a2bc2068c22f0b9601241088ad080030e8c1bc8000819f13ac37940cb8b8a417a04dc1a51fc101a6724823880cf019c359806880d70a041c3809a80d3019c353881480cf038403487dd01ba1fa406b87d700ce01ac51b820b1cb501a606b80cb00ce01ac173806901ca0a62034c0d303aa034406c8069040e082c0e9820d01b6033c3f040db86f2292456a406985ce0374069806900ce01ac14a87290e0a3b0407281d301c63b2c06d87ef1e3e1fb2072c0d30e521c1403480670309038e07086ad0fcd038606c80df86f21a6206ecfa501b1036e1b1830300ce01ac173820b0e4d034e06987cf0d5a1f5206bc0db01ae037406d87fd073e41ac06c40dd81b6034c3ea80dd01b601a403388230a5a037c3a387051686061206fc0d901b6205403483831f4a1fca06ec0db0d72205206dd05701b21974069806900ce1ab43e7880b0a5a3b3c50987f70fba0e143a387051d9620140c38ef281b32044356882e81a73d6c82b80d281af415c41140d3901603463568822819f00f435b87e281971ab43ed40c98d52272a063c06102261a4418f863b18d503160398075015602b45f540c38c520aba060cb2d22c502fe11f80b3211502f625087a081772a2c84640b99abe07f4577826c816f10dc81c8f90814b40e42204045856e0114580409986ca026204fc6ad1351027604e86b311e5027653a86bd0a0206240898a75209e1a2435f8f091bf23cf48248f05007a16ec1f68969012e081c5558478811f08bc047409b8af617c424c832307d5026618187b6812b016c7f640938ae618f410885c518d5023e2e282e7041a1382000c957000102261088325153e0cdc39b408788ca22cc76f408584224462041c53914450196032833081030d8c04e407f86ca086203ec113069501ee074809e80db044c34640578af2197c8828043086228a2027c04f204a240c6d1864f0cf6167c0d3820700ae1cc402fc92b0d5a253202bc887149d01461cf84fe809f044c46c892b06da230a026c21105da09bc1de871680973bd456d40498422170a023c5371d9d00f6296803d0add010e86f859e807b00f432f803f0aca078431c86a1054e439a01fc34d0c6100f6318834d1f6e00f431890eb03c100f62b5857b14e2457c770860d0f9a167201dc52d009900de3ad8a08803300dc298804d003200f41118ebb0cbe41d4143901f0076149c20a886f0a463ae41c48651097e238c487804e807714c400c8037007a00ec31c8df7090d00ee01f8531003200dc026803d044641d4143845f0a3e146c11190b1007618844ae87b30cbe2b5a01fc037003200f4298804d04460a1c5ad803f0a3e105201fc037003200f4298804d044641d480f82871b7621bc87a854b086500f6298808902da0e8404286a10c9a363201dc1f51db1006600c82870a6200646b08fb7006e013c00c8ac51f6e3c0a00cc531009a00fc02b803d082a147c28d80430032011c1888ca7077e00ec2d88630808f010c20a851b1fde18e422185b70c61006601b80190a62013401cc5e50d5a00b65b588b10416) (ReplayFast.packedGroup 6 0x6421780750042219a03ac3fd04290066825801d07fa103404f83a31e7601c411580190a6211940508be90786022c29884bd098a453476f8463010e3a9c6d7864f016601d41af40a184fe2a7204fc289054a019c3df878f00c2027c35986a711462edc4ea409f854a019c3df878f0d663cec54786a70aa102763568a62811f0eac76281de811b11947d885f31466247a040c88d11962394047890c8063084c192400980120b9c174885a8013087c41a40018026295404f8081135a02344d3809d11ae0dd40b88929009200241178001112e083401887170f361d22000c09f013a235c1ba892902e201241178000813b023404e8e61013d0236046809f91e626ba018c78f041a1fd404f8048803b0074018409f813e1e3c41289ab151e1c3a04fc09f11ae17440b889ae813f027c73089ae813f004c6d982111bfe256c3c785d1104a164c4d58897152a291204ec9a70422004c024809d135e2b0c181892900ce1efc3c780ca813b002402489a70422004c04e801301f23bcc00880fb10a6079c7d28f9f1252097c398895a813b1d0402440959cc20122046c0050e1d020635489b08007000c05f407d8006030a03dc0031ac501d6001887680e7000c30d407180062852036c00314d101ae0018d6480cb000c879405d80061a8202cc0031d9d00c6353803100163ce2018c6b312d20a948788031003e25a4008850700b2173c11584cf13c90166333866d126901362e6804c80af08bc040404f87e2007a023c003008d012e2c48283126d00ce2299038800740b40018638802f1ab40084003800601bc00b807300421fe487340318d4e01b2001c6490006438c02b805d016a45c444040038062016400180d522e200c432f865d0cc61ad4019863104460c14027808d16260954544400380ba015c32f86490c8e197405a80030f662984025405d903e095a02cc09d021e2d7202bc14d015d013e32f865d0cc60c3a018c65d00623cf2025c65d0c3229bc5b040398072180c2fd8a6a808729742288a5e807308945324031806200cc32f865d0cc6088c1bd819100722c5a018c031006619347e28e9311fa2202018c2cd00661a6c6d2856f1101009e826881313b61aa412589d6803f00c40218027003d010e01389f500631bd433d8da30de9009e37a8027000a0b52013c76b004e004c00e85a50dea00c44c5893d011e08bc00088a480631dac01385c5002600742d286a90d5a261c492822f00623c743c687970f121c6c3a440318026007437a820d00022242013c76b0dea234401386ad0126105a013c8d10ed61bd40498fa51279008e062839f13ce01aa00fc6ad1309003e35b8010801b0834536400b807a4134002cfa50d2639844498e610c7200147148f291c62012c34c812106f243043d940059dea167c5aa8fa50cbe0fe401e800f214e00342cf821b002616741f6820700161a4c6d183c50cf6048431c8f471cca00143d989771912210c12f879509ee1aac55c85ee801f383c2ce82650d26136473080b6801b197c767852f0019002e01e800f001a007c2cf821b0015007e007800d0af615e4069801f00463dac1d1821b0212009c0328f688047193c34a803d001e0034011401f801e00342bd80d30c9e1a5401e801f00470ddc027401f8746009c50984811ed1003632f8ecf003e193c2bd869506f2003200fc59f0b3a086c0068b0f00ba11ec49f400f801e0e7c8b1400f883200f4005cfa5009d00160069105003e02c4054800f0016035c7078005043a1ecc32f85790cf6131a00fc03d012a155c2528630800b073c05191050b3e168c15a857d0bc6295c0cd8004801f00f45968b551f6e1ecc0588031148d002e32b80430b3a167c32c800d220a00f402b8071003e008c03a80a1015202ac05680db06362e1c0608eb70a661074558807b001e002c1a1815480af025403e803d0236195c2cf859d001a015c02c8dbd02b6420430e405996b203a4077815680af194c02b8da30cea0dea02bc6570b3a194c6de8da30cae010c49c837b068642e42038b46801b00340688057013e195c02c409f873e00f42508a9080af197c01e9105073e027c02b86570af20e4a02bc39f220a167c02b8f63047635b47f3409f80e6005c01180ab212a027c06d407d807a01f431840db815202b42ab40d1801a02541cf803d0942155c54880a90ca6195c18c8b590b3a243c1284095807a2caa006d1050cbe0254068907d062208cc32a857d001a07c409c812e801b441432f80d10622025483e82330af215f4006834081a302540688fb7001a167c2be834081a3025431c821d073e441432f82f1053e072432b859d07b6027e0e486570ca640dc83d876c812b0e7c04a859f0b3a027c02c80d1121e194c34183db086641440598637053e0722068c09f04a101661cf910500b208f4188839280b3010c2ce839f220a01648ae82d307b61db202cc59f00b21674882865f20fa0c443418d9f067a42ac07a80f10c6622e40ac409f813e398406b409f812a1674200809f01a21f1421d40d1812a010c20a910520fa2d640ba8714813f167420081290b3d025640f85790f6501964a08eb480bb15ec6da82811cca2cd47804049813e28fa008ca19133200f44cd8095002208444ff88d4802300444d08049124e019c3df878f007a266c06d91311339012600889a1002600f44cd80db133a))) (q (ReplayFast.packedGroup 6 0x221a011c4390b72029a010c6ad000d005e0348930800f01a400385ff0bf218c44984007806e1ab400385ff11c2180c46f85f90016236c3ef83390cde1694063896b111201f400b88cd01a21cfc3ce858c802b165405e4007845e1ab400a80070ae60c0c30185ff0bf2008c01a86310041015600084b300e2004201ac66f013e1cfc3ce85aa8047171400340218756274444f86fd0069005600383030cde02d410987350e5e1e4c39d8f1d0b4e1a8c04f40078bfe17e435680070c62270a003c6ad0bfe180c00589d10bf2001c7ea8271146e1cbc3a1838112c600842bd828d063a422476340078c0618142ff86070bf21ab42d280070016274444f8fd5004609c401a89631c5a395c0674007863a0ce411783030cde16944e1880f1382226c5bf823d00fa257c0ef80d101321cf46d98745017a015400383811c0208241388277036617c43908571002a1ed203ec6fd1d920e7c14080bb0f8a195432b864f0ede01f2003c89b13820ce418180a3017a081c05d83c512be077c6108e01016202cc3558c75000e2df205dcfc30dfa3b241408f290cae0582009c013017502060098080807b004c1b44003800600f205cc0b9007903360098fb48183004c1f440bf931a00f205ec0130dc102de0098e4c816b004c84640b3829200f2058c147007902ae0a7803c8153054401e40a380260c82050c0130649027e009833e8137002c81440198d5a0062048c6ad129101ee299807a80af000402b8048806700cc26e4041819a01047ad8090812f273c04ac6b714e5009600b85ee80430094010801b1cba0a0c2f8402b805624d2006cff30019024e77f800c811b19fc006408b8cfa0032044c67b0019021e6d1800c810b0034349891a80f317345314077801a1a4c04a407581b2007c5394071801a14bc25c84db07fe039c73080bd00df35a458640678f36163200bc6ad1cf1003e730800c800b00340348017128a00dc47c800f145a00147308067144101a67d2800c80cf024c51340638026013c044405d8cde19c4024404582da0e5201ec699001900de06f800c806700340738da30cf6194401b80330079010e03187a6807b003401e8da30cf60394073863109462b9201ec00d1b46039433d80e7112500ee48186ab0d5a26d4049892a806f003426f80e70d32368c33d880d029e029200cc21110ad003600c86ad001a413479e808d0495006600c800c806312cc33886ba801b3cf401d8037001a4124826901b0d5a011401e8d2f0ee61e9439c8043204603ac05880a900d200c2021d04d007a2d443d2403b806e00340088075201200ec04580b5014641342598671007a1e9402287690ee61d0c89787390ae615d40598df921da09c47168043013d011682680b5014602b40224043807a1e9401d808b001a40240898fac8077004407580b5000212cc042800d201200dc826803d0f4a02c410980970c8602dc2694037a036413401e87a507e62154050400d801a0e8c071805c801b00dc01d80a90d5a4134173803d05e61e94006902300ce010c6fc40678b160a5a021c03d0f4a2a3c05982db00ce01ba01dc0e1010a00dc106803b011601c46fc804300ee41346b78d7307da115c05f8f3280e300ec01b808500ea2a3c05987f5209a1e3439d874301da019c4994043810a083401d808b04e60a6c39287990b161f4a01dc5f5006f03bc06b87a5006e005c0388087010a010c826803b041a01e41f981f90116026c6fc8a8f0166038c1e887970e5629dc074409b84e6026a038c6ad006f03bc6df84d5006e01e403a82e70d7201c401e87a5001a02ac08685730aea030405940efa15a1572076c3391246022c04280d1134a0e040598b411bf102b607d80ac81d7413402cc52d00b10386070904c81d3119c14e40e78d2602d2072c535202d038e296904c8163019482640ad8966134a053c0b1014e02b411b40e1807a1e92034c06901f6135206ec6ad1105007e2e5801e81b7174c00f40d98bae007a06ac0132191033e33b80ce809b004c02640d38026085a068c01315d50316009826a80ab004c107400780aa001a061c0130b7d03065478df8817f10942ef40a5814a007a00ec455003902de2cb87730c8240c205aca71209901167ad87aa804f3aa402240198032009a006c019001902ce00c87bc815700642c040a9803222fa051c0190b81028600c9068813f00640e140978032050a046c0191061022e00c8964810f00644c940858032228203ac01913b501c600c8a5a80df00644aa406980322452021c01910b900e601c804280cf01c41d182f31c2e14dc1b988751752183c5a4808c80c31ab44a740198d120064826401d8882007a00cc06912d2027c037801d0032018404b853d00f6027a030c0670f7e1e3c030801d040e2a942cc401d813e0074037d04f00e60a9200ec6892036018403387bf0f1e00741038a850d6600644f2401d80320a2404b40199e76006404f801d00de021403a904e810b0aac038904e80eb14dc4fe856e8033006411580670f7e1e3c030882520cd00661088018803b007434480d8803b006411580670f7e018424583ed01090066825809f0456006410a8e170ffd0066115806100ce1efc3c7809f20960e8c2bf8207104a006453c83a30afe3c84808801d07fa23ea00cc09f20960e8c1158019090a15fc16182148033412c00e809f0456) (q (ReplayFast.packedGroup 6 0x272000c00f0006000400289cb000a273c35588551369000e312800280030024005800d00220014003800f1322039c03483f3000224bc25980c11eb62162005c0050016003c4da400b801e001417f4009800a003c4df4005802a01ec00b800d00120014003800b0022215c07d80150cee08bc04c80b70e5e00341818339002216944e3808701ce194c02b808f006215dc4e0400b800a002400d8005001601a42fe4005802e1ab400c800500123d6c43f4019801226ca002c003001a001400380fb002a002400586ad00d2253c33b822f0132077c00c8059149500660068005001603ec01e80e71479005600180090016367400480190016001c034801500c20b9c105800b146e1ab439a887f033e1ae414e8a4b10aa280a00ac00d002a039c00c8069000e00240058005125a215c00084b301820fb40218454802b01a4004800b000e007c00e866f0042008c173892d045e0052011c01f00d2002c0048007004624b41178a371c120352011c007001201a400f86ad003b002c4e38275129d006e034892c8033002400b8f5b1365005651b87350f3a16b2004c03300d2001c00a80fb0012006442486ad108900660048019126a1ae47ad805e803316947ad803a802b001c065800704221e5c39c80a08013001c2b985c5042200541ea822f042219dc26580cd00cd001e003902b0012002c01740099ff240a4006800f003224342b9800911f2013c06d8591001e0064486800900d2232c33b822f0ae6036c78c40198d5a001a004c0070d5a0024007806901010026073800f000e240c034863110aa00fc7ad891b0f7601c4054804100b215bc01285150d5a2e9c4204007801e005c46d8009111223742b985c50fea1e343c480e711ca017400385a900d2031a00bc00b0005002604d80092052005c54780870116008a00bc8db001240a454788dd0b8a15cc47280210cde021c073808d0ca6193c87b88c1018e015402883071c79002646d80090fbe01a4814800f0b1623747f780c70b8a332465a849706e10026472809b0032003446d82df002200842e280691182294c3cd879f0f1e1b0c56980d311a623341cf8009225a237a001c02b0d52000a004c39f0502012c11340038012405c0068069000600dc111800f1fce021c327801705ee00ac2ce83ed0146006c00284b30d5a003400288e10182216a00dc0690a72019405f83c50122093a00bc017005500260158009002f1ab400b4009801e00240348003040e02f4397873b003a272c067809100b2405a001c02b0d52006c001800f0b8a00ac35689ca8037003c013807d001a00dc00d802b00d23b1c00e801111c224c44e589d1060619cc067857701ce1cf486b80008037000c015801d00521aa400d40278d5200aa00dc01b075601a404889c3004e003403489310022314c00f80e70b46104c200800107da0c5c25980c1008900a600e800300561aa42e28027801e272a00ec6ad0055006e0158069006e006c1d988c70b8e003c462401b806e23842e38019801e2372001c037000640a2004c0372051000e013802b00d2000c35480908007009c1d59017010e194c044806900060ac40238f9304da02e413c8f5b001200644778fdd05f900660548ea911d628ec2b44009839612844b040038126405c043808900d20bdc0018019015202ac645832d0011006600688ef047a006c0148423003900260498027010e022403480ab0012452c0164009801a0bdc043808900120064002400385ee021c044806900a6039c00188ee803303ec5fb8bf304862fea004c02b00d200dc00c806f0012326a013c093202e021c0448069004e00e40b5804900a702a48484039810e193c044802b1956014c108806b00e600cc00c824701f602ac60040278126405c043864f011201b41588027195608440398247198e090c6788257015e12d41a48d37059617c401c407380d20b4c8a585f1007234da013c037010e022403483c502d60e7c02480a90ade14e4013406d810e022403482f7009214b405f405385ee32ac678821102a5012653e836e805b00ac84b86a3041632b2015c0372052405c024802b006e039c043808900da0bdc0298223005a328c03a8097010601fc03c406d80e601b2041ca4314e629ac25983d480db0034043808901ce01240158303000a01b405b80fb0e6a1e4c041809f148629cc3228a6a813f0224181809f0d6e271a04fc6b70186273a041c63f096628f43f58a4280db21fc44280c311050126006802b00da405c0738087001e024c32782070106167400283ed017a1cd439b87190ee2027c0528049045e03141768001015a217a024c049015a220a04fc7370ee2027c35b80a5948602b4442409f93b2171c4e74097801a28b42e38a2680db405c052800f00ea082c0364075917a171c45b406d805602f4397873b006e021c3328303001e029403a806d012e027c0538a050b8e281a053c02b017a1cd40cf805300d2425c053829d012201944424097845e025a052c00f00560294053c6b7212e01fc4e740a593b229cc13a88bc80db2b6c562840b0caa193c036801c805701a40154045808a216a051c0e701460002048c0911c8d028e0738bd6812322744bc406381b6018a037c83308d100ce002800d801e003403780ab006501be073806f01ce246c07380a480fb024459c4071801e02ac04240358d56) (ReplayFast.packedGroup 3 0xdc00180170001000e00780050d5a005c00480030016298c5278037000e0034034807710aa25442598a0507e603047ad88828013005c35c80088007016c00780150006001400880130191005600280350021004e3568011800a00dc00b8001012a005c00086b90006293a006c01714c6013453940038006003c042803e801300dc0004005806e0012001c037002e003c000800500061ab400540038006001c000800500d200245318951009e161c10880db0e6a004c3c988b7150a01ac50240098d5a0002001c0070002000c019800f0012001406e400b801a289a004c0fb00c5000e0008005001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24225 : (runProg 6 (evenMask 217) (s24225,get4 s24225 0) p24225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h96 h99 h104 h108 h109 h116 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u45 := (R u109 Z2295 109)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4421 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R Z5737 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,(R Z7143 u116 116),Z1741,Z1741⟩,Z2834⟩,⟨⟨Z286,Z5049,Z286,Z286⟩,⟨Z1058,Z5958,Z1058,Z1058⟩,⟨Z1968,Z7444,Z1968,Z1968⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z464 u12 12),Z5401,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1235,Z6310,Z1235,Z1235⟩,⟨Z2250,(R (R Z7723 u104 104) u108 108),Z2250,Z2250⟩,Z3447⟩,⟨⟨Z663,(R Z5591 u96 96),Z663,Z663⟩,⟨(R (R Z1469 u30 30) u61 61),Z6817,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2544 121),Z3752⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4668,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z911 u84 84),(R Z5778 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1762,Z7218,Z1762,Z1762⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z318 71),(R Z5245 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z6038,Z1105,Z1105⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7513,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R Z514 u12 12),Z5428,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6386 u108 108),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u109 Z2339 109),(R Z7762 u104 104),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3521⟩,⟨⟨Z701,(R Z5615 u96 96),Z701,Z701⟩,⟨(R u126 Z1536 126),(R Z6883 u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2611 u118 118),Z3795⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4951 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u67 67),Z5814,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1830,(R Z7261 u108 108),Z1830,Z1830⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z339 7),(R Z5314 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z6122,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z7594,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3328⟩,⟨⟨(R u76 Z574 76),Z5466,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1369,Z6558,Z1369,Z1369⟩,⟨Z2401,(R Z7814 u108 108),Z2401,Z2401⟩,Z3579⟩,⟨⟨(R u71 Z736 71),(R Z5639 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,(R Z6957 u116 116),Z1591,Z1591⟩,Z2668,Z3861⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4995,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u20 Z986 20),Z5855,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u109 Z1902 109),(R Z7351 u116 116),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z398 1),(R Z5349 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1183 20),Z6202,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2187,(R Z7687 u116 116),Z2187,Z2187⟩,Z3386⟩,⟨⟨Z620,(R Z5516 u96 96),Z620,Z620⟩,⟨Z1394,(R Z6710 u116 116),Z1394,Z1394⟩,(R u64 Z2471 64),Z3691⟩,⟨⟨Z788,Z5666,Z788,Z788⟩,⟨(R u65 Z1695 65),(R Z7051 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2740 u54 54) u61 61),Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4441 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z866 20),(R Z5752 u127 127),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1749,Z7173,Z1749,Z1749⟩,Z2848⟩,⟨⟨Z291,(R Z5195 u96 96),Z291,Z291⟩,⟨Z1074,Z5974,Z1074,Z1074⟩,⟨(R Z1975 u118 118),(R Z7456 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3071⟩,⟨⟨Z472,Z5409,Z472,Z472⟩,⟨(R u121 Z1265 121),(R Z6330 u104 104),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2259,(R Z7729 u108 108),Z2259,Z2259⟩,Z3470⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5596 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1479,Z6838,Z1479,Z1479⟩,(R u121 Z2551 121),Z3757⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4688,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,Z5783,Z915,Z915⟩,⟨(R u99 Z1794 99),Z7239,(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z2885⟩,⟨⟨(R u71 Z324 71),(R Z5276 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,Z6062,Z1114,Z1114⟩,⟨Z2053,(R Z7529 u116 116),Z2053,Z2053⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u76 Z520 76),(R Z5434 u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1322,Z6410,Z1322,Z1322⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7787 u104 104) u108 108),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3533⟩,⟨⟨Z705,(R Z5620 u96 96),Z705,Z705⟩,⟨(R Z1547 u96 96),Z6907,(R Z1547 u96 96),(R Z1547 u96 96)⟩,Z2635,Z3806⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4965 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z974 20),Z5841,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1834,Z7271,Z1834,Z1834⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z343 7),Z5325,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z6146,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z7632 u116 116),Z2136,Z2136⟩,Z3353⟩,⟨⟨(R u76 Z580 76),(R Z5480 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1375,(R Z6586 u108 108),Z1375,Z1375⟩,⟨(R u109 Z2428 109),(R Z7839 u108 108),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3611⟩,⟨⟨(R u71 Z745 71),(R Z5643 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6991,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u20 Z2675 20),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5014,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z990 20),Z5860,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u109 Z1911 109),Z7361,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z421 65),Z5356,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1195 20),Z6234,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u99 Z2226 99),(R Z7695 u116 116),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3413⟩,⟨⟨(R u109 Z629 109),(R Z5531 u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1401,Z6765,Z1401,Z1401⟩,(R (R Z2503 u108 108) u128 128),Z3707⟩,⟨⟨(R u76 Z802 76),(R Z5679 u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1703 65),Z7059,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2757,(R Z4319 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4463 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z879 20),Z5759,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1753,Z7187,Z1753,Z1753⟩,Z2857⟩,⟨⟨Z295,(R Z5235 u96 96),Z295,Z295⟩,⟨Z1082,Z5994,Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R (R Z7484 u108 108) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u76 Z479 76),Z5415,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1274 121),Z6346,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2268 u12 12),(R Z7736 u104 104),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3475⟩,⟨⟨Z684,(R Z5603 u96 96),Z684,Z684⟩,⟨Z1490,(R Z6846 u116 116),Z1490,Z1490⟩,(R (R Z2581 u54 54) u58 58),Z3778⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4732 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,Z5796,Z943,Z943⟩,⟨(R u99 Z1805 99),(R Z7244 u108 108),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z331 71),(R Z5302 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1125 u118 118),(R Z6086 u108 108),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2083,Z7578,Z2083,Z2083⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u76 Z526 76),(R Z5440 u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1336,Z6454,Z1336,Z1336⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z7792 u108 108) u116 116),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3564⟩,⟨⟨(R u7 Z714 7),(R (R Z5624 u96 96) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1558,Z6923,Z1558,Z1558⟩,Z2652,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4981 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z978 20),Z5847,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1838,(R Z7292 u116 116),Z1838,Z1838⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z363 71),(R Z5340 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z6162 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7642,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u76 Z589 76),(R Z5502 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1379,(R Z6654 u104 104),Z1379,Z1379⟩,⟨Z2434,(R (R Z7846 u104 104) u116 116),Z2434,Z2434⟩,Z3635⟩,⟨⟨(R u71 Z751 71),(R Z5647 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1612,Z7001,Z1612,Z1612⟩,(R u20 Z2681 20),(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5022,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5866,Z1023,Z1023⟩,⟨Z1925,(R Z7409 u116 116),Z1925,Z1925⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z428 65),(R Z5372 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z6254,Z1212,Z1212⟩,⟨Z2234,(R Z7703 u116 116),Z2234,Z2234⟩,Z3425⟩,⟨⟨(R u109 Z638 109),(R Z5571 u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u20 Z1412 20),Z6796,(R u20 Z1412 20),(R u20 Z1412 20)⟩,Z2507,Z3713⟩,⟨⟨(R u1 Z823 1),(R Z5697 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z7082,Z1726,Z1726⟩,(R (R Z2767 u118 118) u125 125),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4485,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R Z5773 u127 127),Z899,Z899⟩,⟨Z1758,(R Z7198 u108 108),Z1758,Z1758⟩,(R Z2872 u127 127)⟩,⟨⟨(R u7 Z304 7),(R Z5240 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6018,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z7491,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3123 u108 108) u116 116) u128 128)⟩,⟨⟨Z483,Z5421,Z483,Z483⟩,⟨(R u121 Z1280 121),Z6366,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2330 109),(R Z7743 u104 104),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3512⟩,⟨⟨Z695,(R Z5610 u96 96),Z695,Z695⟩,⟨(R Z1498 u125 125),(R Z6861 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2586 u54 54) u58 58),Z3784⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4932,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z5804,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z7253 u108 108),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z335 7),Z5307,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z6106,Z1129,Z1129⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7589,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z535,Z5447,Z535,Z535⟩,⟨Z1341,Z6538,Z1341,Z1341⟩,⟨(R u126 Z2390 126),(R (R Z7808 u104 104) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3570⟩,⟨⟨(R u7 Z722 7),(R Z5635 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1572,(R Z6942 u108 108),Z1572,Z1572⟩,(R u99 Z2658 99),Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4986 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z982 20),(R Z5851 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1893 u45 45),Z7306,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z386 u104 104),(R Z5345 u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1172 71),Z6182,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,(R Z7674 u108 108),Z2180,Z2180⟩,Z3380⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5511 u96 96),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1390,(R Z6686 u104 104),Z1390,Z1390⟩,⟨Z2454,(R (R Z7851 u108 108) u116 116),Z2454,Z2454⟩,Z3665⟩,⟨⟨(R Z780 u12 12),(R (R Z5651 u96 96) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1666 1),(R Z7036 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u20 Z2686 20),Z4248⟩⟩,⟨⟨⟨Z267,Z5040,Z267,Z267⟩,⟨Z1051,(R Z5870 u127 127),Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),Z7434,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3034 57)⟩,⟨⟨Z440,(R Z5381 u127 127),Z440,Z440⟩,⟨(R Z1231 u84 84),(R Z6278 u108 108),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2244,Z7711,Z2244,Z2244⟩,Z3441⟩,⟨⟨Z652,(R Z5585 u127 127),Z652,Z652⟩,⟨(R u76 Z1436 76),Z6807,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u121 Z2535 121),Z3727⟩,⟨⟨(R u65 Z847 65),(R Z5706 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1736,Z7119,Z1736,Z1736⟩,Z2825,(R Z4372 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4429 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z5742 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R Z7166 u104 104),Z1743,Z1743⟩,Z2836⟩,⟨⟨Z287,(R Z5050 u127 127),Z287,Z287⟩,⟨Z1067,Z5962,Z1067,Z1067⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7449 u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z467 76),(R Z5402 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1239 57),Z6314,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,(R (R Z7725 u104 104) u116 116),Z2253,Z2253⟩,Z3454⟩,⟨⟨(R Z673 u30 30),(R Z5592 u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6829,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2547 121),Z3753⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4671 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z912 u84 84),Z5780,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1763,Z7227,Z1763,Z1763⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z320 71),(R (R Z5246 u96 96) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z6042,Z1108,Z1108⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7520 u116 116),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z515 u12 12),Z5429,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6390,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z7764 u108 108) u116 116),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3524⟩,⟨⟨Z702,(R (R Z5616 u96 96) u127 127),Z702,Z702⟩,⟨(R u126 Z1544 126),Z6887,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R Z2612 u116 116) u118 118),Z3801⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4952,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z971 20),(R Z5815 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1831,(R Z7263 u116 116),Z1831,Z1831⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z340 7),Z5320,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z6130,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z7595 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3339⟩,⟨⟨(R u76 Z575 76),Z5471,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1370,(R Z6562 u116 116),Z1370,Z1370⟩,⟨(R Z2423 u45 45),(R Z7817 u116 116),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3589⟩,⟨⟨(R u71 Z739 71),(R Z5640 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u96 96),Z6959,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2669,Z3862⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4996,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u20 Z987 20),(R Z5856 u127 127),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1903,Z7352,Z1903,Z1903⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z402 1),(R Z5350 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u20 Z1187 20),(R Z6214 u104 104),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2188 u108 108),(R Z7692 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3388⟩,⟨⟨(R Z621 u45 45),(R Z5518 u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1395,Z6717,Z1395,Z1395⟩,Z2472,Z3692⟩,⟨⟨(R u76 Z791 76),Z5670,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z7052,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R (R Z2741 u54 54) u61 61),Z4303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4443 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z875 20),Z5754,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1750,Z7178,Z1750,Z1750⟩,Z2852⟩,⟨⟨Z292,Z5206,Z292,Z292⟩,⟨Z1075,Z5978,Z1075,Z1075⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7457 u108 108),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u64 Z3088 64)⟩,⟨⟨Z476,Z5410,Z476,Z476⟩,⟨(R u121 Z1268 121),(R Z6334 u108 108),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2264 u12 12),(R Z7730 u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3471⟩,⟨⟨Z679,(R (R Z5597 u96 96) u127 127),Z679,Z679⟩,⟨Z1481,Z6839,Z1481,Z1481⟩,Z2556,Z3763⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4704,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z916 u84 84),Z5786,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u99 Z1796 99),Z7240,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2888⟩,⟨⟨(R u71 Z325 71),(R Z5297 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1116,Z6070,Z1116,Z1116⟩,⟨Z2054,(R Z7537 u116 116),Z2054,Z2054⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u76 Z522 76),(R Z5436 u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1325,(R Z6430 u104 104),Z1325,Z1325⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7788 u104 104),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3534⟩,⟨⟨(R u7 Z707 7),(R Z5621 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z6918,Z1553,Z1553⟩,(R Z2637 u35 35),Z3808⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4966 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z975 20),(R Z5842 u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1835,(R (R Z7285 u104 104) u116 116),Z1835,Z1835⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z344 7),(R Z5326 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z6150 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,Z7634,Z2145,Z2145⟩,Z3355⟩,⟨⟨(R u76 Z583 76),Z5492,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1376,(R Z6610 u104 104),Z1376,Z1376⟩,⟨(R u109 Z2429 109),(R Z7842 u116 116),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3613⟩,⟨⟨(R u71 Z746 71),(R Z5644 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6992,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u20 Z2676 20),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5015,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z992 20),(R Z5861 u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u109 Z1914 109),(R Z7366 u108 108),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z422 65),Z5357,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z6238,Z1197,Z1197⟩,⟨(R u99 Z2230 99),Z7696,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3415⟩,⟨⟨(R u109 Z632 109),(R Z5550 u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u20 Z1403 20),(R Z6789 u108 108),(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R (R Z2504 u104 104) u128 128),Z3708⟩,⟨⟨(R Z808 u96 96),Z5687,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1704 65),Z7068,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2758,(R Z4320 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4464 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z5768,Z882,Z882⟩,⟨Z1754,Z7192,Z1754,Z1754⟩,Z2858⟩,⟨⟨Z296,(R Z5236 u96 96),Z296,Z296⟩,⟨Z1088,Z5998,Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z7487,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨(R u76 Z480 76),(R Z5416 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1276 121),Z6350,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u109 Z2323 109),(R Z7737 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3501⟩,⟨⟨Z689,(R Z5606 u96 96),Z689,Z689⟩,⟨(R Z1495 u125 125),(R Z6854 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R Z2582 u54 54) u58 58),Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4921,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,Z5799,Z954,Z954⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z7246 u116 116),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z332 71),Z5303,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1126 u118 118),Z6090,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2086 57),Z7579,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u76 Z529 76),(R Z5441 u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1337,(R Z6474 u104 104),Z1337,Z1337⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7793 u108 108),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3566⟩,⟨⟨(R u7 Z716 7),(R Z5632 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1560,Z6932,Z1560,Z1560⟩,(R u99 Z2655 99),Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4982 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z979 20),Z5848,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u99 Z1848 99),Z7293,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z365 71),(R Z5341 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z6170,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7643,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R u76 Z593 76),(R Z5507 u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1385,(R (R Z6674 u104 104) u108 108),Z1385,Z1385⟩,⟨(R u109 Z2438 109),(R (R Z7848 u104 104) u116 116),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3641⟩,⟨⟨Z758,(R Z5648 u96 96),Z758,Z758⟩,⟨Z1614,(R Z7014 u116 116),Z1614,Z1614⟩,(R u20 Z2682 20),Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5027,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R Z5867 u127 127),Z1032,Z1032⟩,⟨Z1928,Z7413,Z1928,Z1928⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z430 65),Z5373,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,Z6258,Z1224,Z1224⟩,⟨(R u99 Z2235 99),Z7704,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3427⟩,⟨⟨(R u109 Z641 109),(R Z5576 u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u76 Z1423 76),Z6797,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u57 Z2509 57),Z3715⟩,⟨⟨(R u65 Z840 65),Z5700,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z7093 u116 116),Z1729,Z1729⟩,(R (R Z2769 u118 118) u125 125),(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4508,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,Z5774,Z908,Z908⟩,⟨Z1759,(R Z7200 u116 116),Z1759,Z1759⟩,(R Z2873 u127 127)⟩,⟨⟨(R u7 Z314 7),(R Z5241 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6022 u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7499 u116 116),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 Z3205 126)⟩,⟨⟨Z486,Z5422,Z486,Z486⟩,⟨Z1282,Z6370,Z1282,Z1282⟩,⟨(R u109 Z2332 109),(R Z7746 u116 116),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3515⟩,⟨⟨Z696,(R Z5611 u96 96),Z696,Z696⟩,⟨(R Z1499 u125 125),(R (R Z6874 u104 104) u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2596,Z3786⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4936 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5805,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z7255 u116 116),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z336 7),Z5310,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z6110,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z7591,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3321⟩,⟨⟨Z538,Z5452,Z538,Z538⟩,⟨Z1347,Z6546,Z1347,Z1347⟩,⟨(R u126 Z2391 126),(R (R Z7810 u104 104) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3572⟩,⟨⟨(R u7 Z723 7),(R Z5636 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1574,Z6946,Z1574,Z1574⟩,(R u99 Z2659 99),Z3854⟩⟩,⟨⟨⟨Z141,(R Z4988 u96 96),Z141,Z141⟩,⟨(R u20 Z983 20),(R Z5852 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1894,Z7307,Z1894,Z1894⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z387,(R Z5346 u96 96),Z387,Z387⟩,⟨(R u71 Z1174 71),Z6186,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u108 108),(R (R Z7680 u104 104) u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3382⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5512 u96 96),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1391,(R Z6690 u108 108),Z1391,Z1391⟩,⟨Z2459,(R Z7852 u116 116),Z2459,Z2459⟩,Z3677⟩,⟨⟨Z782,(R (R Z5652 u96 96) u127 127),Z782,Z782⟩,⟨(R u99 (R u65 Z1689 65) 99),Z7038,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2687,(R Z4251 u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5041 u127 127),Z268,Z268⟩,⟨Z1053,(R Z5871 u127 127),Z1053,Z1053⟩,⟨Z1955,(R Z7440 u108 108),Z1955,Z1955⟩,(R u121 Z3046 121)⟩,⟨⟨Z459,Z5383,Z459,Z459⟩,⟨(R Z1232 u96 96),Z6294,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2245,(R Z7719 u108 108),Z2245,Z2245⟩,Z3443⟩,⟨⟨Z653,(R Z5586 u127 127),Z653,Z653⟩,⟨(R (R Z1442 u84 84) u96 96),Z6808,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R u121 Z2538 121),Z3729⟩,⟨⟨(R u65 Z849 65),(R Z5707 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1738,(R Z7126 u116 116),Z1738,Z1738⟩,Z2826,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4431 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z5746 u127 127),Z859,Z859⟩,⟨Z1744,(R Z7169 u108 108),Z1744,Z1744⟩,Z2842⟩,⟨⟨Z288,(R Z5055 u127 127),Z288,Z288⟩,⟨Z1070,Z5966,Z1070,Z1070⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7451 u116 116),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z469 76),Z5406,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1242 57),Z6318,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,(R Z7726 u104 104),Z2254,Z2254⟩,Z3456⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5593 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6830,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2548 121),Z3754⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4672 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),Z5781,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1764,(R Z7236 u116 116),Z1764,Z1764⟩,Z2878⟩,⟨⟨(R u71 Z321 71),(R Z5257 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1110,Z6046,Z1110,Z1110⟩,⟨(R u71 Z2023 71),Z7521,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3231⟩,⟨⟨(R Z517 u12 12),(R Z5431 u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6394 u116 116),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7765 u108 108),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3527⟩,⟨⟨Z703,(R Z5618 u96 96),Z703,Z703⟩,⟨(R u126 Z1545 126),Z6888,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2613,Z3803⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4953 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z972 20),(R Z5816 u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1832,Z7264,Z1832,Z1832⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z341 7),Z5322,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z6134,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7596,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3351⟩,⟨⟨(R u76 Z577 76),(R Z5472 u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1372,Z6566,Z1372,Z1372⟩,⟨(R Z2425 u45 45),(R (R Z7835 u104 104) u116 116),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3591⟩,⟨⟨(R u71 Z740 71),(R Z5641 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6961,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u20 Z2670 20),Z3864⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5000,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u20 Z988 20),Z5857,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u109 Z1905 109),Z7353,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3018⟩,⟨⟨(R u65 Z415 65),(R (R Z5351 u96 96) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1191,(R Z6218 u108 108),Z1191,Z1191⟩,⟨Z2189,(R Z7693 u108 108),Z2189,Z2189⟩,Z3390⟩,⟨⟨(R Z624 u45 45),(R Z5519 u96 96),(R Z624 u45 45),(R Z624 u45 45)⟩,⟨(R u20 Z1396 20),Z6719,(R u20 Z1396 20),(R u20 Z1396 20)⟩,Z2484,Z3694⟩,⟨⟨(R u76 Z795 76),Z5673,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z7054,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R (R Z2743 u54 54) u61 61),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4444 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z877 20),Z5755,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1751,Z7179,Z1751,Z1751⟩,Z2854⟩,⟨⟨Z293,(R Z5207 u127 127),Z293,Z293⟩,⟨Z1076,Z5982,Z1076,Z1076⟩,⟨Z1977,Z7458,Z1977,Z1977⟩,(R u64 Z3089 64)⟩,⟨⟨(R u76 Z477 76),(R Z5411 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1270 121),Z6338,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2266 u12 12),Z7731,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3472⟩,⟨⟨Z680,(R Z5599 u96 96),Z680,Z680⟩,⟨Z1485,Z6840,Z1485,Z1485⟩,Z2560,Z3775⟩⟩,⟨⟨⟨Z35,Z4716,Z35,Z35⟩,⟨Z917,(R Z5787 u127 127),Z917,Z917⟩,⟨(R u99 Z1797 99),Z7242,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u64 Z2895 64)⟩,⟨⟨(R u71 Z326 71),Z5300,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1119,Z6078,Z1119,Z1119⟩,⟨Z2055,(R Z7566 u116 116),Z2055,Z2055⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u76 Z523 76),(R Z5437 u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1328,(R Z6434 u108 108),Z1328,Z1328⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z7789 u104 104) u116 116),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3550⟩,⟨⟨(R u7 Z710 7),(R Z5622 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1554,Z6919,Z1554,Z1554⟩,(R Z2638 u35 35),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4978 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z976 20),Z5844,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1836,(R (R Z7288 u108 108) u116 116),Z1836,Z1836⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z361 71),(R Z5327 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z6154 u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R Z7639 u108 108),Z2151,Z2151⟩,Z3359⟩,⟨⟨(R u76 Z584 76),(R Z5493 u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1377,(R Z6614 u108 108),Z1377,Z1377⟩,⟨(R u109 Z2431 109),(R (R (R Z7844 u104 104) u108 108) u116 116),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3620⟩,⟨⟨(R u71 Z748 71),(R Z5645 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u127 127),(R Z6999 u116 116),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u20 Z2679 20),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5019,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z994 20),(R Z5862 u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1920,(R (R Z7390 u104 104) u116 116),Z1920,Z1920⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z424 65),Z5361,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u20 Z1200 20),Z6242,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u99 Z2232 99),Z7697,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3422⟩,⟨⟨(R u109 Z635 109),(R Z5558 u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u20 Z1405 20),Z6793,(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3710⟩,⟨⟨Z811,Z5691,Z811,Z811⟩,⟨Z1712,Z7069,Z1712,Z1712⟩,Z2761,Z4331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4467 u96 96) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,Z5771,Z895,Z895⟩,⟨Z1756,Z7193,Z1756,Z1756⟩,Z2863⟩,⟨⟨Z297,(R Z5237 u96 96),Z297,Z297⟩,⟨(R Z1097 u30 30),(R Z6010 u104 104),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1992 7),(R Z7488 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u76 Z481 76),(R Z5417 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1277 121),Z6354,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u109 Z2325 109),Z7738,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3508⟩,⟨⟨Z692,(R (R Z5607 u96 96) u127 127),Z692,Z692⟩,⟨(R Z1496 u125 125),(R Z6858 u104 104),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2584 u58 58),Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4922,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5800,Z958,Z958⟩,⟨(R u99 (R Z1814 u67 67) 99),Z7247,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5304,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1127 u118 118),(R Z6094 u116 116),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2097 57),(R Z7586 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z531,(R (R Z5442 u96 96) u127 127),Z531,Z531⟩,⟨Z1338,(R Z6478 u108 108),Z1338,Z1338⟩,⟨(R u126 Z2386 126),Z7795,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3568⟩,⟨⟨(R u7 Z719 7),(R Z5633 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1564,Z6933,Z1564,Z1564⟩,(R u99 Z2656 99),Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4984 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z980 20),(R Z5849 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z7294,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z366 71),(R Z5342 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z6174,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7648 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3376⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5508 u127 127),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1388,(R Z6678 u104 104),Z1388,Z1388⟩,⟨(R u109 Z2440 109),(R (R Z7849 u108 108) u116 116),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3661⟩,⟨⟨Z774,(R (R Z5649 u96 96) u127 127),Z774,Z774⟩,⟨Z1623,(R (R Z7029 u104 104) u116 116),Z1623,Z1623⟩,(R u20 Z2684 20),(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5028 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5868 u127 127),Z1044,Z1044⟩,⟨Z1931,Z7414,Z1931,Z1931⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z431 65),Z5375,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6262,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2238 u108 108),(R Z7708 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3428⟩,⟨⟨(R u109 Z644 109),Z5578,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1424,(R Z6804 u116 116),Z1424,Z1424⟩,(R u57 Z2512 57),Z3725⟩,⟨⟨(R u65 Z843 65),(R Z5701 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z7097,Z1734,Z1734⟩,(R (R Z2770 u118 118) u125 125),(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4600,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z5776,Z909,Z909⟩,⟨Z1760,Z7201,Z1760,Z1760⟩,Z2874⟩,⟨⟨(R u7 Z315 7),(R Z5242 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6030,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z7500,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3206 126)⟩,⟨⟨Z491,Z5424,Z491,Z491⟩,⟨Z1288,Z6378,Z1288,Z1288⟩,⟨(R u109 Z2334 109),Z7747,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3517⟩,⟨⟨Z699,(R Z5612 u96 96),Z699,Z699⟩,⟨(R u126 Z1533 126),(R (R Z6876 u104 104) u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z2607 u116 116) u118 118),Z3789⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4939 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5806 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1818,Z7256,Z1818,Z1818⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z337 7),(R Z5311 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z6114,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z7592 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3324⟩,⟨⟨(R Z545 u67 67),(R Z5453 u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1358,(R Z6550 u104 104),Z1358,Z1358⟩,⟨(R u126 Z2393 126),(R Z7811 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3574⟩,⟨⟨(R u7 Z725 7),(R (R Z5637 u96 96) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1578,Z6949,Z1578,Z1578⟩,(R Z2661 u116 116),Z3858⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4989 u96 96),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z984 20),Z5853,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1895 u45 45),(R Z7318 u116 116),(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u1 Z389 1),(R Z5347 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z6194,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2185 u108 108),(R (R Z7683 u108 108) u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3384⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5514 u96 96),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1392,(R (R Z6694 u108 108) u116 116),Z1392,Z1392⟩,Z2461,Z3689⟩,⟨⟨(R Z783 u12 12),Z5663,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1692 65),Z7042,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2719,(R Z4263 u96 96)⟩⟩,⟨⟨⟨Z269,Z5045,Z269,Z269⟩,⟨Z1054,(R Z5872 u127 127),Z1054,Z1054⟩,⟨Z1957,(R Z7442 u116 116),Z1957,Z1957⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z461 u12 12),Z5388,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6298,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2247,(R Z7721 u116 116),Z2247,Z2247⟩,Z3445⟩,⟨⟨Z654,(R Z5588 u96 96),Z654,Z654⟩,⟨Z1447,Z6809,Z1447,Z1447⟩,(R u121 Z2541 121),Z3732⟩,⟨⟨(R u65 Z851 65),Z5715,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1739,Z7127,Z1739,Z1739⟩,Z2827,(R Z4419 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4432 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5751 u127 127),Z864,Z864⟩,⟨Z1746,(R Z7172 u116 116),Z1746,Z1746⟩,Z2843⟩,⟨⟨Z289,(R Z5056 u127 127),Z289,Z289⟩,⟨Z1072,Z5970,Z1072,Z1072⟩,⟨(R (R Z1974 u104 104) u118 118),Z7452,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u76 Z470 76),(R Z5407 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1248 57),Z6326,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R (R Z7728 u108 108) u116 116),Z2256,Z2256⟩,Z3469⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5595 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1478,(R Z6837 u116 116),Z1478,Z1478⟩,(R u121 Z2550 121),Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4676,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z914 u84 84),(R Z5782 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u99 Z1793 99),Z7238,(R u99 Z1793 99),(R u99 Z1793 99)⟩,Z2884⟩,⟨⟨(R u71 Z322 71),Z5275,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1113,Z6050,Z1113,Z1113⟩,⟨Z2052,Z7522,Z2052,Z2052⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R Z518 u12 12),(R Z5433 u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1319,Z6398,Z1319,Z1319⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7768 u116 116),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3531⟩,⟨⟨Z704,(R Z5619 u96 96),Z704,Z704⟩,⟨(R u126 Z1546 126),Z6892,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2620,Z3805⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4964,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z973 20),Z5838,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1833,(R Z7270 u116 116),Z1833,Z1833⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z342 7),Z5324,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z6138,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7603 u116 116),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3352⟩,⟨⟨(R u76 Z578 76),Z5479,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1373,(R Z6582 u104 104),Z1373,Z1373⟩,⟨Z2426,(R Z7836 u104 104),Z2426,Z2426⟩,Z3595⟩,⟨⟨(R u71 Z742 71),(R (R Z5642 u96 96) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6990 u116 116),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u20 Z2673 20),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5012,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z989 20),(R Z5859 u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u109 Z1908 109),(R Z7358 u108 108),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z418 65),Z5353,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1193 20),(R Z6226 u116 116),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2196,Z7694,Z2196,Z2196⟩,Z3412⟩,⟨⟨(R Z625 u45 45),(R (R Z5520 u96 96) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u20 Z1399 20),Z6734,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3696⟩,⟨⟨(R u76 Z797 76),Z5678,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z7055,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R (R Z2744 u54 54) u61 61),(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4448 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z878 20),Z5758,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1752,(R Z7186 u116 116),Z1752,Z1752⟩,Z2855⟩,⟨⟨Z294,(R Z5221 u127 127),Z294,Z294⟩,⟨Z1079,Z5990,Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R (R Z7481 u104 104) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3091⟩,⟨⟨(R u76 Z478 76),(R Z5414 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1271 121),(R Z6342 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2267 u12 12),(R Z7732 u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3473⟩,⟨⟨Z683,(R Z5602 u96 96),Z683,Z683⟩,⟨Z1487,(R Z6843 u104 104),Z1487,Z1487⟩,Z2576,Z3776⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4731 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z926 20),(R Z5788 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u99 Z1799 99),(R Z7243 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2897⟩,⟨⟨(R u71 Z330 71),Z5301,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1124 u118 118),(R Z6082 u104 104),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2056,Z7568,Z2056,Z2056⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u76 Z525 76),(R Z5438 u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1331,Z6438,Z1331,Z1331⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7791 u108 108),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3563⟩,⟨⟨(R u7 Z713 7),(R Z5623 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1557,Z6920,Z1557,Z1557⟩,(R u99 Z2651 99),Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4979 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z977 20),(R Z5846 u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1837,(R Z7289 u108 108),Z1837,Z1837⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z362 71),(R Z5339 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z6158,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7641 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3372⟩,⟨⟨(R u76 Z586 76),(R Z5498 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1378,(R Z6622 u116 116),Z1378,Z1378⟩,⟨Z2432,(R (R Z7845 u104 104) u108 108),Z2432,Z2432⟩,Z3633⟩,⟨⟨(R u71 Z749 71),(R (R Z5646 u96 96) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1611,Z7000,Z1611,Z1611⟩,Z2680,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5020 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z996 20),Z5864,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1924,(R Z7397 u116 116),Z1924,Z1924⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z427 65),(R Z5362 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1206,Z6246,Z1206,Z1206⟩,⟨(R u99 Z2233 99),(R Z7701 u108 108),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3424⟩,⟨⟨Z637,Z5566,Z637,Z637⟩,⟨(R u20 Z1409 20),Z6795,(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R (R (R Z2506 u104 104) u108 108) u128 128),Z3712⟩,⟨⟨(R u1 Z817 1),(R Z5692 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,Z7073,Z1723,Z1723⟩,(R (R Z2766 u118 118) u125 125),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4468 u96 96) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,Z5772,Z897,Z897⟩,⟨Z1757,Z7194,Z1757,Z1757⟩,Z2864⟩,⟨⟨Z298,(R Z5238 u96 96),Z298,Z298⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6014 u108 108),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z7490,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u76 Z482 76),Z5419,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1279 121),Z6362,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2326 109),Z7740,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3509⟩,⟨⟨Z693,(R Z5608 u96 96),Z693,Z693⟩,⟨(R Z1497 u125 125),(R Z6859 u108 108),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2585 u54 54) u58 58),Z3783⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4931,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,(R Z5801 u127 127),Z961,Z961⟩,⟨(R u99 (R Z1815 u67 67) 99),Z7248,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨⟨Z334,(R Z5306 u127 127),Z334,Z334⟩,⟨(R Z1128 u118 118),Z6102,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2112 121),Z7588,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z532,Z5444,Z532,Z532⟩,⟨Z1339,Z6534,Z1339,Z1339⟩,⟨(R u126 Z2388 126),(R Z7796 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3569⟩,⟨⟨(R u7 Z720 7),(R Z5634 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1566,Z6937,Z1566,Z1566⟩,Z2657,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4985 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z981 20),Z5850,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1871,Z7298,Z1871,Z1871⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z368 71),(R Z5343 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),Z6178,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,Z7651,Z2171,Z2171⟩,Z3378⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5509 u96 96),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1389,(R (R Z6682 u104 104) u116 116),Z1389,Z1389⟩,⟨(R Z2452 u127 127),(R Z7850 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3663⟩,⟨⟨(R Z779 u12 12),(R Z5650 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,(R (R Z7032 u108 108) u116 116),Z1659,Z1659⟩,(R u20 Z2685 20),(R Z4203 u96 96)⟩⟩,⟨⟨⟨Z247,Z5036,Z247,Z247⟩,⟨Z1046,Z5869,Z1046,Z1046⟩,⟨Z1937,(R Z7418 u104 104),Z1937,Z1937⟩,(R u57 Z3033 57)⟩,⟨⟨Z436,Z5380,Z436,Z436⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z6274 u104 104),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2243,(R Z7710 u116 116),Z2243,Z2243⟩,Z3430⟩,⟨⟨Z646,Z5584,Z646,Z646⟩,⟨(R u76 Z1430 76),Z6805,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u57 Z2518 57),Z3726⟩,⟨⟨(R u65 Z845 65),Z5705,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z7105 u116 116),Z1735,Z1735⟩,(R Z2771 u125 125),(R Z4371 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z910,Z5777,Z910,Z910⟩,⟨Z1761,Z7217,Z1761,Z1761⟩,(R Z2875 u127 127)⟩,⟨⟨(R u7 Z317 7),(R Z5244 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,Z6034,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z7512,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3209 126)⟩,⟨⟨Z493,Z5425,Z493,Z493⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6382 u104 104),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u109 Z2336 109),(R (R Z7761 u104 104) u116 116),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3519⟩,⟨⟨Z700,(R Z5614 u96 96),Z700,Z700⟩,⟨(R u126 Z1535 126),(R (R Z6879 u108 108) u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2608 u116 116) u118 118),Z3792⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4946,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5810 u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1829,Z7257,Z1829,Z1829⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z338 7),(R Z5312 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z6118,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7593 u108 108),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3326⟩,⟨⟨(R u76 Z573 76),Z5457,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1363,(R Z6554 u108 108),Z1363,Z1363⟩,⟨(R u126 Z2394 126),(R (R Z7813 u108 108) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3577⟩,⟨⟨(R u71 Z733 71),(R Z5638 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1590,Z6950,Z1590,Z1590⟩,Z2667,Z3859⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4990 u96 96) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z985 20),Z5854,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u109 Z1899 109),Z7322,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z392 1),(R Z5348 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z6198,Z1182,Z1182⟩,⟨(R Z2186 u108 108),(R Z7684 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3385⟩,⟨⟨Z599,(R Z5515 u96 96),Z599,Z599⟩,⟨Z1393,(R Z6702 u116 116),Z1393,Z1393⟩,Z2463,Z3690⟩,⟨⟨(R u76 Z785 76),Z5665,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1694 65),Z7044,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2735,(R Z4264 u96 96)⟩⟩,⟨⟨⟨Z270,(R Z5046 u127 127),Z270,Z270⟩,⟨Z1056,Z5954,Z1056,Z1056⟩,⟨Z1959,Z7443,Z1959,Z1959⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z462 u12 12),(R Z5389 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1234 u84 84) u96 96),Z6302,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2248,Z7722,Z2248,Z2248⟩,Z3446⟩,⟨⟨Z657,(R Z5589 u96 96),Z657,Z657⟩,⟨Z1461,(R Z6816 u116 116),Z1461,Z1461⟩,(R u121 Z2542 121),Z3750⟩,⟨⟨(R u65 Z853 65),(R Z5716 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1740,Z7136,Z1740,Z1740⟩,Z2830,(R Z4420 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24225 ok24225)
