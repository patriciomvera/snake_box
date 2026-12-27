import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s29721 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178841) (lf 90117) (lf 90117)) (node (lf 10625756967207516225552) (lf 7527136372163099492404) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 869298094524989600) (lf 1103500666699710496) (lf 869298094524989600) (lf 869298094524989600)) (lf 9003074085041039229092)) (node (node (lf 221195) (lf 98965375418420) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 954865382027067450) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979639883) (lf 7969741112153366380552) (lf 58829979639883) (lf 58829979639883)) (lf 13503521126143666995246)) (node (node (lf 10182981059645083369476) (lf 963856088607408156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3691405347) (lf 1053954471044661324) (lf 3691405347) (lf 3691405347)) (node (lf 14430134419) (lf 8560118002699601379364) (lf 14430134419) (lf 14430134419)) (lf 991329)) (node (node (lf 120407060603027) (lf 116561923440716) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 1103503963624030216) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1558297154224275530) (lf 3244331))) (node (node (node (lf 1597573) (lf 3506533) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 954862085102796852) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021443) (lf 1103490771497566246) (lf 55531042021443) (lf 55531042021443)) (lf 127008828350631)) (node (node (lf 774704907278172292) (lf 9060679776) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 95119232770189) (lf 954868680561950784) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 6789068428839538032652) (lf 1679437) (lf 1679437)) (lf 811059)) (node (node (lf 10256777031044682629126) (lf 117659287601196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387139475112755220) (lf 981902372954128470) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311307415701) (lf 7453376409769309945894) (lf 119311307415701) (lf 119311307415701)) (lf 3227913)) (node (node (lf 1279039888305635340) (lf 15704342624) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559221) (lf 1103500665357533196) (lf 12953559221) (lf 12953559221)) (lf 14832853149) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 810742502000967812) (lf 837769594302578742) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284410613892) (lf 1103489673193881656) (lf 954875284410613892) (lf 954875284410613892)) (lf 66527500738633)) (node (node (lf 1695879) (lf 7084360458003596869660) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 8634103152771341254720) (lf 7449485359) (lf 7449485359)) (node (lf 15906480269) (lf 7305676342096147333132) (lf 15906480269) (lf 15906480269)) (lf 2007221)) (node (node (lf 12416376981) (lf 12080578612) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091751) (lf 1035947769116541018) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 8191246182614638837816) (lf 122610110881991) (lf 122610110881991)) (lf 3227925)) (node (node (lf 8117288054694580748428) (lf 819749698234925100) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691405471) (lf 1103509461987557396) (lf 106115691405471) (lf 106115691405471)) (lf 14967038111) (lf 3178821))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 963870383869182006) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 1103500669249847366) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 129758144512170)) (node (node (lf 5570224147) (lf 8412580074508629049372) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 125351037239368) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174932173) (lf 7305739397988488773654) (lf 16174932173) (lf 16174932173)) (lf 66527500640313)) (node (node (lf 14564139169) (lf 12885491776) (lf 14564139169) (lf 14564139169)) (node (lf 66524279136309) (lf 1080992561483350122) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 1044946171607187530) (lf 53332287348821) (lf 53332287348821)) (lf 3522845)) (node (node (lf 10805829787) (lf 8412670155297269645356) (lf 10805829787) (lf 10805829787)) (node (lf 35738356228129) (lf 1103469879971020826) (lf 35738356228129) (lf 35738356228129)) (lf 15772442819) (lf 3260747)))) (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 12953329821) (lf 8486367063997741006900) (lf 12953329821) (lf 12953329821)) (node (lf 5033746499) (lf 1103478676735262756) (lf 5033746499) (lf 5033746499)) (lf 1892455)) (node (node (lf 1269899) (lf 1053944576715079738) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 102262635233338) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291233317385788735498) (lf 7969876220142187741192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13503516619794991923246)) (node (node (lf 10537312389) (lf 1053928081825988636) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 963886876543598676) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 6789167522324991524902) (lf 1744981) (lf 1744981)) (lf 794689)) (node (node (lf 120409073901723) (lf 117661971955796) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276715) (lf 1103464381473275916) (lf 105015911276715) (lf 105015911276715)) (lf 122610379350171) (lf 3440941))) (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 981883682867068980) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1103483075184492586) (lf 55531042086981) (lf 55531042086981)) (lf 1044962122311188646)) (node (node (lf 7527046286980775231620) (lf 98966515908636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 954868682172563520) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495237412451287052) (lf 7453151215494289850380) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007267)) (node (node (lf 10671546515) (lf 128654404042796) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 1035945568885276758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9002984002601856041108) (lf 8560262118987189125158) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178765)) (node (node (lf 103914654638235) (lf 128658162139236) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685058205) (lf 1103464382010146836) (lf 12685058205) (lf 12685058205)) (lf 995415378645057692) (lf 3309881))) (node (node (node (lf 4630683653) (lf 3473779) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 8412580088802280210486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839556) (lf 1103503966845255736) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 132506789404901)) (node (node (lf 927837191354269830) (lf 7084369465202851627036) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 4228243495) (lf 1053947873974894656) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 7969822179145682452492) (lf 5302214727) (lf 5302214727)) (lf 8121147447)) (node (node (lf 14563942551) (lf 116560447045686) (lf 14563942551) (lf 14563942551)) (node (lf 105015642841255) (lf 1053967664244621408) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 972878681964478520) (lf 122609976631495) (lf 122609976631495)) (lf 3162391)) (node (node (lf 8117414157133615890572) (lf 7822284272944942678060) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953575599) (lf 1103472078725873686) (lf 12953575599) (lf 12953575599)) (lf 6510288929) (lf 3342661))) (node (node (node (lf 1122439) (lf 85771236081692) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 1035927976699232310) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259987013) (lf 1103503968053215306) (lf 57729259987013) (lf 57729259987013)) (lf 16175177963)) (node (node (lf 14161191059) (lf 1035913683047874588) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 8053850184) (lf 132503030849709) (lf 132503030849709)) (node (lf 1966286) (lf 6789149501329412243482) (lf 1966286) (lf 1966286)) (lf 2007229)) (node (node (lf 972878685320429716) (lf 125357211287616) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1405189058262908980) (lf 1103466580228128776) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 66526963769431) (lf 3277089)) (node (node (lf 10671579287) (lf 963864886311043116) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421881) (lf 1103483074110750746) (lf 106115691421881) (lf 106115691421881)) (lf 57731139264549) (lf 3440973)))) (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 98962489540660) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1103490771363348516) (lf 15235326147) (lf 15235326147)) (lf 57731273252903)) (node (node (lf 42334217805837) (lf 9328918600) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 1080969471201968192) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314784459) (lf 8560262102494514708488) (lf 129207314784459) (lf 129207314784459)) (lf 132507057856689)) (node (node (lf 14295408773) (lf 1026906485001322524) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 1035944469373648980) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522515988) (lf 7305739406784581795878) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227907)) (node (node (lf 8043618171440365453450) (lf 14228062292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855787295844221082) (lf 1103473177566429196) (lf 855787295844221082) (lf 855787295844221082)) (lf 122610245001371) (lf 3244337))) (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 1080962874132398132) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289283) (lf 134701583810602) (lf 117111747289283) (lf 117111747289283)) (lf 1908841)) (node (node (lf 385055) (lf 125354795368476) (lf 385055) (lf 385055)) (node (lf 8707655931444491223180) (lf 8855419045659984740416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906480331) (lf 666609718046916620) (lf 15906480331) (lf 15906480331)) (lf 2023635)) (node (node (lf 14429708439) (lf 105565196386356) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424645268) (lf 1026938370838528086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721031) (lf 7305793455477668479024) (lf 52232775721031) (lf 52232775721031)) (lf 3162383)) (node (node (lf 121506572230805) (lf 131957099724906) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356244535) (lf 1103473178103300116) (lf 35738356244535) (lf 35738356244535)) (lf 12913153249393756454942) (lf 3473723))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 100063611781174) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 1103500668712976446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16108036326)) (node (node (lf 2214731785) (lf 819740900531290140) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 116554675683400) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 6789095454835348815892) (lf 7449731143) (lf 7449731143)) (lf 2023655)) (node (node (lf 10805747849) (lf 126456051843126) (lf 10805747849) (lf 10805747849)) (node (lf 135802505322663) (lf 1080990361923141728) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 7969885260326791331908) (lf 122609976533143) (lf 122609976533143)) (lf 3293463)) (node (node (lf 4228128799) (lf 8633941012189639344172) (lf 4228128799) (lf 4228128799)) (node (lf 12819325111) (lf 1103483073842315286) (lf 12819325111) (lf 12819325111)) (lf 7181492323) (lf 3260743))) (node (node (node (lf 1122313) (lf 1138784) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1026920778652483638) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259986953) (lf 1103509466953613406) (lf 57729259986953) (lf 57729259986953)) (lf 16175177957)) (node (node (lf 12013756563) (lf 7896161312436369653788) (lf 12013756563) (lf 12013756563)) (node (lf 131953275027628) (lf 954875279242330188) (lf 131953275027628) (lf 131953275027628)) (node (lf 6107603027) (lf 8560118000500578123808) (lf 6107603027) (lf 6107603027)) (lf 134156258083004)) (node (node (lf 1269787) (lf 14227767368) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 1103475376321282056) (lf 12953526455) (lf 12953526455)) (lf 66526426865737) (lf 3162407)) (node (node (lf 14966579351) (lf 1080958476085887020) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 1103509462390210586) (lf 106115691323553) (lf 106115691323553)) (lf 1603336999258325028) (lf 3375445)))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 8633995059783214399540) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1103509463061299236) (lf 14161633475) (lf 14161633475)) (lf 128108608643239)) (node (node (lf 81000834017453136196747268) (lf 116557293224020) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390292645) (lf 8486421113790339317824) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 6051198665889813790732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 974947)) (node (node (lf 7822230220957683957892) (lf 102266124582956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638464533) (lf 1026937271326900308) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 8560118003799113007142) (lf 119311307530389) (lf 119311307530389)) (lf 3293443)) (node (node (lf 18143888236557) (lf 126458467762266) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559227) (lf 1103486371706159116) (lf 12953559227) (lf 12953559227)) (lf 990912328639266970) (lf 3424565))) (node (node (node (lf 872488965) (lf 3260783) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 8634112153373526245428) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 1103500667773452336) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642343)) (node (node (lf 1302667) (lf 7822194192156302082076) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 1053947873035288640) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 6789140486433576091660) (lf 14832738501) (lf 14832738501)) (lf 1728691)) (node (node (lf 118209782210711) (lf 12080382004) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772698647) (lf 1053962166686449754) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907479) (lf 7305766438277950718008) (lf 65427317907479) (lf 65427317907479)) (lf 3293455)) (node (node (lf 103914654638221) (lf 810742497369554988) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732417495893667069982) (lf 1103489670777962516) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 14967070935) (lf 3277119))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 954863183003811894) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486173379) (lf 1103500669115629636) (lf 127007486173379) (lf 127007486173379)) (lf 1630363545429098570)) (node (node (lf 1543675923) (lf 837755299040804892) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 1035945568885194824) (lf 12819226791) (lf 12819226791)) (node (lf 1827023) (lf 8560262109091584475156) (lf 1827023) (lf 1827023)) (lf 16577781943)) (node (node (lf 14563844233) (lf 12482838586) (lf 14563844233) (lf 14563844233)) (node (lf 9076626847213796245654) (lf 1035953266674679908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 909835983762571334) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244315)) (node (node (lf 6375596059) (lf 918828890037256236) (lf 6375596059) (lf 6375596059)) (node (lf 12819292319) (lf 1103500666028621846) (lf 12819292319) (lf 12819292319)) (lf 15369789603) (lf 3457353))) (node (node (node (lf 1188989884648439812) (lf 983051) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 129205167038635) (lf 954865381221662778) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333745161) (lf 7305586267904576503816) (lf 57730333745161) (lf 57730333745161)) (lf 15906676909)) (node (node (lf 46732801187861) (lf 8486457122796149047324) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 1053954470105055308) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 8560036937906308562980) (lf 14295916739) (lf 14295916739)) (lf 16510599358)) (node (node (lf 85232590831888008332066826) (lf 15435874376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115755) (lf 1103489669972656136) (lf 34638576115755) (lf 34638576115755)) (lf 14564384981) (lf 3309863)) (node (node (lf 53328528777233) (lf 1053936878858616876) (lf 53328528777233) (lf 53328528777233)) (node (lf 869299194305118384) (lf 1103478676466827296) (lf 869299194305118384) (lf 869299194305118384)) (lf 125909316706469) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 7822284277342989189172) (lf 10805829789) (lf 10805829789)) (node (lf 1597507) (lf 1103509462792863776) (lf 1597507) (lf 1597507)) (lf 9003056068993060733092)) (node (node (lf 352267) (lf 98964099989511) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 8634058113476532584506) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99739700883462732043010058) (lf 7969822176946659196936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 110620845065368920025317422)) (node (node (lf 10537312403) (lf 963856090218020892) (lf 10537312403) (lf 10537312403)) (node (lf 12282405043) (lf 1080976068808933452) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 8560181053094384680996) (lf 14698569923) (lf 14698569923)) (lf 991297)) (node (node (lf 120409073885339) (lf 13690994764) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559979) (lf 1103509461182251016) (lf 105016045559979) (lf 105016045559979)) (lf 1558297154224275482) (lf 3260715))) (node (node (node (lf 1204359) (lf 3539301) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 963869282746941492) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 1103500667102363686) (lf 46734412161093) (lf 46734412161093)) (lf 135805189808295)) (node (node (lf 918820095354028164) (lf 9329115232) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130303739125901) (lf 8412670166292385923136) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 7010429357724455305228) (lf 42336231399437) (lf 42336231399437)) (lf 679987)) (node (node (lf 10256777044238822162438) (lf 11543511084) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101716973740197) (lf 8486484176279750525014) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 7969885243834116915238) (lf 121510330671253) (lf 121510330671253)) (lf 3260681)) (node (node (lf 1279038238836817932) (lf 16107044960) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559213) (lf 1103503963892465676) (lf 12953559213) (lf 12953559213)) (lf 14832804045) (lf 3178809))) (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049378) (lf 7527136373262611120182) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026932878448541828) (lf 1103490772705525816) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 66528037642313)) (node (node (lf 1433759) (lf 7822230220953321111580) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1026926276210622528) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 7453250294686092181516) (lf 130305886822541) (lf 130305886822541)) (lf 2023543)) (node (node (lf 14563860629) (lf 102266795671606) (lf 14563860629) (lf 14563860629)) (node (lf 105015777091735) (lf 1053962167626055770) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881943) (lf 8560181064089500958776) (lf 122610110881943) (lf 122610110881943)) (lf 3277077)) (node (node (lf 8117414157133615939732) (lf 7822257251347178405932) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953575611) (lf 134700107415572) (lf 12953575611) (lf 12953575611)) (lf 1004422578034032798) (lf 3195205))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 981884780768084022) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575865442438) (lf 1103509465343000646) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 129758144315562)) (node (node (lf 10134659219) (lf 8633941003393546321948) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 126450683084872) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1687756) (lf 8560262110191096102934) (lf 1687756) (lf 1687756)) (lf 13872496543862660726840)) (node (node (lf 14564139145) (lf 116561118134336) (lf 14564139145) (lf 14564139145)) (node (lf 66524816023607) (lf 1103458883646619656) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106603593) (lf 1044953868188581976) (lf 48934106603593) (lf 48934106603593)) (lf 3178785)) (node (node (lf 10805829783) (lf 8486457131592242069548) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 1103472078994309146) (lf 35738356162593) (lf 35738356162593)) (lf 15772442787) (lf 3293515)))) (node (node (node (node (lf 155659) (lf 3473755) (lf 155659) (lf 155659)) (node (lf 105563922088092) (lf 864790092555223092) (lf 105563922088092) (lf 105563922088092)) (node (lf 13356277955) (lf 1103483074781839396) (lf 13356277955) (lf 13356277955)) (lf 57731273482279)) (node (node (lf 1400971) (lf 102263910498362) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 954868679756546112) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 8560172030501967134728) (lf 120410416455883) (lf 120410416455883)) (lf 1974385)) (node (node (lf 12147990677) (lf 1080949679992864796) (lf 12147990677) (lf 12147990677)) (node (lf 12550856883) (lf 981901273442500692) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369477) (lf 6789194543922755797030) (lf 48933972369477) (lf 48933972369477)) (lf 3162371)) (node (node (lf 6862900449933387776138) (lf 14227865684) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 1103466580496564236) (lf 105015911276699) (lf 105015911276699)) (lf 121510733373595) (lf 3457325))) (node (node (node (lf 1335435) (lf 3359083) (lf 1335435) (lf 1335435)) (node (lf 29140078338083) (lf 1026919677798645812) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042021381) (lf 1103489672254357546) (lf 55531042021381) (lf 55531042021381)) (lf 9076843046387410583718)) (node (node (lf 253969) (lf 100066027552796) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 963875879816708160) (lf 130303739076749) (lf 130303739076749)) (node (lf 182524098150412) (lf 7969660049559096819724) (lf 182524098150412) (lf 182524098150412)) (lf 2007251)) (node (node (lf 12282159251) (lf 131952938975276) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424759956) (lf 1053959967663194198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 7969786166841337839658) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149)) (node (node (lf 121506840682651) (lf 131956697071716) (lf 121506840682651) (lf 121506840682651)) (node (lf 12684992669) (lf 1103466581033435156) (lf 12684992669) (lf 12684992669)) (lf 1826911) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3506547) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631049348) (lf 864791192066850870) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630279) (lf 1103509464403476536) (lf 1630279) (lf 1630279)) (lf 131957033582820)) (node (node (lf 1140957193) (lf 819740898920677404) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1080969471739166784) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 8560117989505461846028) (lf 6375989323) (lf 6375989323)) (lf 7986798679)) (node (node (lf 12416376969) (lf 117659958689846) (lf 12416376969) (lf 12416376969)) (node (lf 105015642841239) (lf 1080989262411497568) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631447) (lf 8560289150480558047288) (lf 122609976631447) (lf 122609976631447)) (lf 3211543)) (node (node (lf 1302559) (lf 7896071249239915102252) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1103473178237517846) (lf 12953575583) (lf 12953575583)) (lf 1859683) (lf 3162439))) (node (node (node (lf 1237127) (lf 12885426187) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1053942375477149750) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 40136939708425) (lf 1103509465611436106) (lf 40136939708425) (lf 40136939708425)) (lf 15906726117)) (node (node (lf 10403111059) (lf 85769960620060) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 125352379449416) (lf 132504104607919) (lf 132504104607919)) (node (lf 1966284) (lf 8560262112390119358490) (lf 1966284) (lf 1966284)) (lf 1941725)) (node (node (lf 972878684649324680) (lf 126456722931776) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1405189058732695606) (lf 1103469878763061256) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 66526426882121) (lf 3195173)) (node (node (lf 12819095707) (lf 981879283209945132) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421857) (lf 1103486372645683226) (lf 106115691421857) (lf 106115691421857)) (lf 57731139018789) (lf 3457357)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 1053941275965325364) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1103492970386636836) (lf 13624729795) (lf 13624729795)) (lf 61029808136231)) (node (node (lf 80999653353768227677749252) (lf 112159515148364) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 105561169920064) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206509461699) (lf 5534689831825006821388) (lf 129206509461699) (lf 129206509461699)) (lf 16175177905)) (node (node (lf 14295670933) (lf 8634112140179386712092) (lf 14295670933) (lf 14295670933)) (node (lf 12550824083) (lf 1053958868151566420) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 7453313359374526644262) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3252619)) (node (node (lf 8043618172539877081226) (lf 14362083414) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844155546) (lf 1103475376589717516) (lf 855787295844155546) (lf 855787295844155546)) (lf 999920078253867210) (lf 3309873))) (node (node (node (lf 1597603) (lf 3506539) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 98964100350004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311491) (lf 1103483075587145776) (lf 125907840311491) (lf 125907840311491)) (lf 62129454243941)) (node (node (lf 647199) (lf 126454307012636) (lf 647199) (lf 647199)) (node (lf 8707709976289488486540) (lf 981890279936835648) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980237) (lf 6272586616372495335436) (lf 13758980237) (lf 13758980237)) (lf 2023603)) (node (node (lf 14429905047) (lf 12080185396) (lf 14429905047) (lf 14429905047)) (node (lf 1499191) (lf 1035945570093285462) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 7969876242132420296752) (lf 52232775720983) (lf 52232775720983)) (lf 3211535)) (node (node (lf 103914386186381) (lf 15704457322) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576148511) (lf 1103475377126588436) (lf 34638576148511) (lf 34638576148511)) (lf 12913153249393488019486) (lf 3506491))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 918834385984782390) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 1103509464806129726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16108036324)) (node (node (lf 3288473609) (lf 8486322014807327686684) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 1026937269984591944) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 6789122476433113088020) (lf 7449862223) (lf 7449862223)) (lf 2023639)) (node (node (lf 12416458901) (lf 128655075131446) (lf 12416458901) (lf 12416458901)) (node (lf 135801968320663) (lf 126451891093600) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 8560181070686570725444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326231)) (node (node (lf 6375612447) (lf 864785694508711980) (lf 6375612447) (lf 6375612447)) (node (lf 12819325103) (lf 1103486372377247766) (lf 12819325103) (lf 12819325103)) (lf 15504023779) (lf 3293511))) (node (node (node (lf 1188959098322862084) (lf 15436144742) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816082665643) (lf 1035927977907241014) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745221) (lf 134705744560232) (lf 57730333745221) (lf 57730333745221)) (lf 16175177933)) (node (node (lf 14161240211) (lf 8043735265026314502172) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564880044) (lf 981896877006602316) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107619411) (lf 8560262115688654241824) (lf 6107619411) (lf 6107619411)) (lf 16577716415)) (node (node (lf 50031738724379) (lf 14362001480) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 1103478674856214536) (lf 12953526453) (lf 12953526453)) (lf 66526963769417) (lf 3211559)) (node (node (lf 14966841503) (lf 94566053838892) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 1103472079396962336) (lf 106115557171377) (lf 106115557171377)) (lf 1603338648727093284) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 918833288083767348) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 134701181157412) (lf 15235375299) (lf 15235375299)) (lf 135805324288199)) (node (node (lf 95118293049477) (lf 117656804655190) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 8633995066380284166208) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478226456714) (lf 6124985642184786214924) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 974931)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 1387139475112869924) (lf 1035944470581657684) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510330785989) (lf 828753598283710502) (lf 121510330785989) (lf 121510330785989)) (lf 3318163)) (node (node (lf 15944730714125) (lf 14630715482) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 1103489670241091596) (lf 12685107381) (lf 12685107381)) (lf 999919527894007962) (lf 3473717))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 1053941276905127988) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 1103509463866605616) (lf 125907840311429) (lf 125907840311429)) (lf 66527500755017)) (node (node (lf 1433739) (lf 774704904257503260) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 1080969471202164800) (lf 3288719403) (lf 3288719403)) (node (lf 15906480325) (lf 7969732107153134878732) (lf 15906480325) (lf 15906480325)) (lf 1108019663920054450)) (node (node (lf 7896026205551422750854) (lf 125356405981236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 1080983764853325914) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 8560145035292481929272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326223)) (node (node (lf 121506840682637) (lf 8633886968994110799916) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732412989545260630046) (lf 1103492969312894996) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14967070927) (lf 3309887))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 954863184614424630) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 1103503967650562116) (lf 127008023109831) (lf 127008023109831)) (lf 1630361895557480490)) (node (node (lf 1812111379) (lf 7527136358968959959068) (lf 1812111379) (lf 1812111379)) (node (lf 855780697969082534) (lf 1053959967663112264) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 13893198023) (lf 8560009908611962896406) (lf 13893198023) (lf 13893198023)) (lf 16577650871)) (node (node (lf 14564139157) (lf 12483035194) (lf 14564139157) (lf 14564139157)) (node (lf 9076653868811560468630) (lf 1053967665184194660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 8560262136579375169606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277083)) (node (node (lf 4228112407) (lf 7896161321232462676012) (lf 4228112407) (lf 4228112407)) (node (lf 7084410014100092207262) (lf 1103503964563554326) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15772475619) (lf 3162443))) (node (node (node (lf 1188989885118226438) (lf 1138808) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 102816082649251) (lf 963872580610621498) (lf 102816082649251) (lf 102816082649251)) (node (lf 12101532535098123534404) (lf 7969669054559328321544) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 15906480301)) (node (node (lf 46732801122309) (lf 8634031075386093895708) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691421747) (lf 1080976068271931468) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 7969759141945038684196) (lf 14295916691) (lf 14295916691)) (lf 1818814)) (node (node (lf 85232590957989897410068490) (lf 15704342600) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 1103490769484300296) (lf 34638576050203) (lf 34638576050203)) (lf 14564376788) (lf 3326247)) (node (node (lf 53330676293661) (lf 819754094670823476) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194305118368) (lf 1103483074513403936) (lf 869299194305118368) (lf 869299194305118368)) (lf 128108474179749) (lf 3539285))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 864790090944610356) (lf 106113677910173) (lf 106113677910173)) (node (lf 4765294659) (lf 1103473179177041956) (lf 4765294659) (lf 4765294659)) (lf 9003074083391570215076)) (node (node (lf 614411) (lf 98965107179572) (lf 614411) (lf 614411)) (node (lf 8633913991695816810634) (lf 1053944574500405306) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291179273090748661770) (lf 8560117987306438590472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503521126143666798638)) (node (node (lf 12147925139) (lf 1026906483659112476) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 963886874932985940) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 8560262117887677497380) (lf 14698569875) (lf 14698569875)) (lf 925793)) (node (node (lf 102815008776339) (lf 125358016593996) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559963) (lf 134699302109192) (lf 105016045559963) (lf 105016045559963)) (lf 1558295504352788506) (lf 3309867))) (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 963869284357554228) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 1103509463195516966) (lf 55530505183301) (lf 55530505183301)) (lf 1108013067185963206)) (node (node (lf 918828891447050372) (lf 128652189565034) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 8486457142587358347328) (lf 97318390243469) (lf 97318390243469)) (node (lf 182524098199620) (lf 7231790286609372577804) (lf 182524098199620) (lf 182524098199620)) (lf 1666396739890462770)) (node (node (lf 10256777044239291965446) (lf 125355869110316) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 99517816152213) (lf 981902374564741206) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 8560199068592405823526) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293449)) (node (node (lf 88521223397525) (lf 983136) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559197) (lf 1103509461450686476) (lf 12953559197) (lf 12953559197)) (lf 14832803997) (lf 3227961))) (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 7822284278442500816950) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276495052932) (lf 1103492971728814136) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13282160193960349040712)) (node (node (lf 1695903) (lf 810733701276532764) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 8634112159970596012096) (lf 4228243499) (lf 4228243499)) (node (lf 8707854107422429315212) (lf 7969759128750899150860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147495)) (node (node (lf 10805764233) (lf 105565330604086) (lf 10805764233) (lf 10805764233)) (node (lf 101717107859607) (lf 1080983765390327898) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 891813888671662136) (lf 135804250415303) (lf 135804250415303)) (lf 3293461)) (node (node (lf 8117414157133615939724) (lf 837764095133827116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691372719) (lf 1103466581167652886) (lf 106115691372719) (lf 106115691372719)) (lf 53332690018337) (lf 3260741))) (node (node (node (lf 319495) (lf 85771235328007) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 981884782378696758) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 134703462858822) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1062978719843958954)) (node (node (lf 10403094675) (lf 864776898415689756) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 128649974775880) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16107815116) (lf 6789122479731647971354) (lf 16107815116) (lf 16107815116)) (lf 2007277)) (node (node (lf 828750302433935496) (lf 117660629778496) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 66524816023605) (lf 1103463281693196296) (lf 66524816023605) (lf 66524816023605)) (lf 66526426882133) (lf 3211553)) (node (node (lf 12819112095) (lf 954857687056285740) (lf 12819112095) (lf 12819112095)) (node (lf 4362592289) (lf 1103473178505953306) (lf 4362592289) (lf 4362592289)) (lf 1876069) (lf 3342667)))) (node (node (node (node (lf 286731) (lf 3490139) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 954862082686779444) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1103486373316771876) (lf 13624713411) (lf 13624713411)) (lf 61029942616135)) (node (node (lf 1663115) (lf 105562176749632) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 105559559307328) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 7969885227341442498568) (lf 120410282221763) (lf 120410282221763)) (lf 62129856913457)) (node (node (lf 14295474325) (lf 85769960816668) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 981901275053113428) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 7010591501604692099110) (lf 48933972254741) (lf 48933972254741)) (lf 3187075)) (node (node (lf 8043492070650799079562) (lf 125358553464916) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911211163) (lf 1103469879031496716) (lf 105015911211163) (lf 105015911211163)) (lf 122610245066955) (lf 3178801))) (node (node (node (lf 1597579) (lf 3391851) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 1035926877187604532) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 1103500667370799146) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1108013067185733798)) (node (node (lf 385041) (lf 10469572636) (lf 385041) (lf 385041)) (node (lf 6936768500368374268044) (lf 963875881427320896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980293) (lf 8191020978444014092300) (lf 13758980293) (lf 13758980293)) (lf 2007219)) (node (node (lf 14429642899) (lf 11543707692) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 1080981565830070358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834291348) (lf 8560262121186212380714) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244301)) (node (node (lf 86322065875085) (lf 15301804132) (lf 86322065875085) (lf 86322065875085)) (node (lf 7084401006900703232156) (lf 1103469879568367636) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332690034775) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 954863182198407222) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 134702523334712) (lf 56630151028807) (lf 56630151028807)) (lf 131957033582820)) (node (node (lf 2214731789) (lf 7527091322972686172188) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 112156629106760) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 7969876222341210996748) (lf 7449731147) (lf 7449731147)) (lf 7986798647)) (node (node (lf 14563860617) (lf 12214599734) (lf 14563860617) (lf 14563860617)) (node (lf 100617327796375) (lf 125352379449440) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 1044936276002537528) (lf 118211661586583) (lf 118211661586583)) (lf 3227927)) (node (node (lf 2214846491) (lf 864785692898099244) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309487) (lf 1103475377260806166) (lf 105015911309487) (lf 105015911309487)) (lf 6913040483) (lf 3211591))) (node (node (node (lf 1368199) (lf 1106016) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1080963973644025910) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745223) (lf 134703731294282) (lf 57730333745223) (lf 57730333745223)) (lf 15906726093)) (node (node (lf 12013723795) (lf 8633995046589074866204) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 1080990361923141704) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 6789140497428692369440) (lf 1728595) (lf 1728595)) (lf 1941693)) (node (node (lf 972878685320429704) (lf 12885884992) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115288719541) (lf 1103472077786349576) (lf 106115288719541) (lf 106115288719541)) (lf 53332287332425) (lf 3227941)) (node (node (lf 14966579355) (lf 981879284820557868) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 1103489671180615706) (lf 106115691389105) (lf 106115691389105)) (lf 1603338648727339076) (lf 3490125)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 98964100153396) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1103500666968145956) (lf 14161600707) (lf 14161600707)) (lf 108203214782563847118798886)) (node (node (lf 81000833945388945089052676) (lf 963886877550231636) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 918839883542921280) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314768067) (lf 5682263784414951669772) (lf 129207314768067) (lf 129207314768067)) (lf 16175145137)) (node (node (lf 99516339626117) (lf 1053928082765594652) (lf 99516339626117) (lf 99516339626117)) (node (lf 6863008549520194945170) (lf 1080980466318442580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531272257522401300) (lf 7969822193439333613606) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260675)) (node (node (lf 1286173) (lf 14362280022) (lf 1286173) (lf 1286173)) (node (lf 846779546229620890) (lf 1103478675124649996) (lf 846779546229620890) (lf 846779546229620890)) (lf 999920078253867162) (lf 3375413))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 8634103146174271488052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182403) (lf 1103489672657010736) (lf 125908377182403) (lf 125908377182403)) (lf 66527500755045)) (node (node (lf 647215) (lf 10469965852) (lf 647215) (lf 647215)) (node (lf 8707709974640019669132) (lf 1026926274868412480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849541) (lf 6789095450437302304780) (lf 121509793849541) (lf 121509793849541)) (lf 1859795)) (node (node (lf 100615985488019) (lf 116560312827956) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638441930791) (lf 1053959968602800214) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 7969885249331675054128) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 121506572230797) (lf 16107110512) (lf 121506572230797) (lf 121506572230797)) (node (lf 96111964126363120197550110) (lf 1103483073708097556) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 12913148743045081579550) (lf 3162431))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 918834387595395126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 1103490773510832196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1925227)) (node (node (lf 3288604689) (lf 8633895967397272535068) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 116556286296136) (lf 11745452199) (lf 11745452199)) (node (lf 1695947) (lf 6789149498030877360148) (lf 1695947) (lf 1695947)) (lf 2023607)) (node (node (lf 14563942549) (lf 12214796342) (lf 14563942549) (lf 14563942549)) (node (lf 9076653869361651925158) (lf 128650914381920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 8560262135479863541828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162395)) (node (node (lf 2080595991) (lf 94566053642284) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 1103489670912180246) (lf 12819325087) (lf 12819325087)) (lf 15772459235) (lf 3342663))) (node (node (node (lf 9740205138888510980100) (lf 15435874315) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 1053942376416755766) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166948361) (lf 5460866824533992112136) (lf 48933166948361) (lf 48933166948361)) (lf 16175177901)) (node (node (lf 7748434236364146507923) (lf 954848889352650780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131954281685166) (lf 1026932871938179148) (lf 131954281685166) (lf 131954281685166)) (node (lf 14430150867) (lf 6789149506826970382372) (lf 14430150867) (lf 14430150867)) (lf 2015454)) (node (node (lf 50031738740763) (lf 786504) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565532897460) (lf 1103483072902791176) (lf 105565532897460) (lf 105565532897460)) (lf 12691792317210438565960) (lf 3227943)) (node (node (lf 8191210140627843104918) (lf 1026915281094344748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 1103473178908606496) (lf 106115557105825) (lf 106115557105825)) (lf 128108474425541) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 7896161325630509187124) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1103483074916057126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805324288167)) (node (node (lf 112710479093893) (lf 117656804851798) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577771) (lf 8855355995265201438784) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634058123378647646346) (lf 6272559594774731063308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 974899)) (node (node (lf 47832446984211) (lf 11543314476) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387139475112869908) (lf 1053958869091172436) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 117112149942421) (lf 7305766428382346068006) (lf 117112149942421) (lf 117112149942421)) (lf 3178761)) (node (node (lf 18143888187405) (lf 15301640288) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107373) (lf 1103490769752735756) (lf 12685107373) (lf 12685107373)) (lf 14832853205) (lf 3506485))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 837769592691966006) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 134701986463792) (lf 125908377182341) (lf 125908377182341)) (lf 66528037642341)) (node (node (lf 1695883) (lf 8633850931400998748188) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 105561170116672) (lf 3288719399) (lf 3288719399)) (node (lf 13758931085) (lf 6789149493632830849036) (lf 13758931085) (lf 13758931085)) (lf 2007269)) (node (node (lf 10805764245) (lf 126455917625396) (lf 10805764245) (lf 10805764245)) (node (lf 93696104730989123407855654) (lf 119854821277786) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 7453376419664914595896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178773)) (node (node (lf 121506572181645) (lf 7896026213243641315372) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691405495) (lf 1103500665894404116) (lf 106115691405495) (lf 106115691405495)) (lf 14967070879) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 963870382258569270) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 963883583311200390) (lf 1103509465208782916) (lf 963883583311200390) (lf 963883583311200390)) (lf 129207851638955)) (node (node (lf 1812127763) (lf 7822284264148849655836) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 117655797940296) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 7231862349700968775702) (lf 14966972619) (lf 14966972619)) (lf 8121032793)) (node (node (lf 12416458889) (lf 128655343566906) (lf 12416458889) (lf 12416458889)) (node (lf 1515577) (lf 1080989262948466788) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 972886378545872966) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375389)) (node (node (lf 6375596055) (lf 8043735273822407524396) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 1103509462121775126) (lf 1581121) (lf 1581121)) (lf 15504007363) (lf 3195211))) (node (node (node (lf 9195012228) (lf 94567329103916) (lf 9195012228) (lf 9195012228)) (node (lf 129205167055019) (lf 102261024423994) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 6272586614173472079880) (lf 1663051) (lf 1663051)) (lf 62129856897071)) (node (node (lf 10182836931262867980292) (lf 954848890963263516) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 112158239883340) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 7969786163542802956324) (lf 14698602707) (lf 14698602707)) (lf 16510599358)) (node (node (lf 102815008792731) (lf 16107044936) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629418) (lf 1103492968507588616) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1794139) (lf 3162411)) (node (node (lf 10625612834976808796176) (lf 819754096281436212) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 869299194305052832) (lf 1103486373048336416) (lf 869299194305052832) (lf 869299194305052832)) (lf 130307497435301) (lf 3424599))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 12953329823) (lf 8412580087702768582708) (lf 12953329823) (lf 12953329823)) (node (lf 5033730115) (lf 1103475378200330276) (lf 5033730115) (lf 5033730115)) (lf 9003074085041038983332)) (node (node (lf 1155211) (lf 98964099989515) (lf 1155211) (lf 1155211)) (node (lf 8633913990596238000266) (lf 1080966172667281466) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291233317385855918090) (lf 7305793433487435923464) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 13503521126143398363182)) (node (node (lf 14295408787) (lf 1035913683048071196) (lf 14295408787) (lf 14295408787)) (node (lf 12148170915) (lf 8855401042256591503444) (lf 12148170915) (lf 12148170915)) (node (lf 8043744303020015894674) (lf 1044925280886259748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 925761)) (node (node (lf 120407194820755) (lf 13691191372) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399583387) (lf 1103463281961631756) (lf 103916399583387) (lf 103916399583387)) (lf 122610379350219) (lf 3326251))) (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 981883681256456244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 134701315375142) (lf 55531042054213) (lf 55531042054213)) (lf 1108013067185963174)) (node (node (lf 918828892453707914) (lf 94568469331996) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304007577765) (lf 8855392024062220468288) (lf 130304007577765) (lf 130304007577765)) (node (lf 182524098199564) (lf 7305577262904345001996) (lf 182524098199564) (lf 182524098199564)) (lf 2023669)) (node (node (lf 84023517546408279781031942) (lf 126455380754476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 1026938369496318038) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 909818391576526886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326217)) (node (node (lf 88521223397517) (lf 126459138850916) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058221) (lf 134699570544652) (lf 12685058221) (lf 12685058221)) (lf 14832738461) (lf 3277113))) (node (node (node (lf 2483200005) (lf 3424627) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682161262724) (lf 864791190456238134) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 1103500668310323256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282196222757368004680)) (node (node (lf 1695919) (lf 8633886960198017777692) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 8855491103254022799424) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 7969786150348663422988) (lf 1695823) (lf 1695823)) (lf 8121147479)) (node (node (lf 12416458903) (lf 12214403126) (lf 12416458903) (lf 12416458903)) (node (lf 135802102669479) (lf 1035953265466703968) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 8560262128882793775160) (lf 119311441649815) (lf 119311441649815)) (lf 3326229)) (node (node (lf 8117414155484147122316) (lf 7527136367765052981292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 1103469879702585366) (lf 12953575607) (lf 12953575607)) (lf 6510338081) (lf 3293509))) (node (node (node (lf 581639) (lf 963856091224653852) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1026920777310273590) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 1103500669518282826) (lf 48933166964805) (lf 48933166964805)) (lf 129207784521898)) (node (node (lf 12013707411) (lf 85768350007324) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 131948912312392) (lf 106114751783085) (lf 106114751783085)) (node (lf 16107815116) (lf 6789140494130157486106) (lf 16107815116) (lf 16107815116)) (lf 2007261)) (node (node (lf 972865490509791368) (lf 12885688384) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1405158271937331252) (lf 1103464381204840456) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 53332287348809) (lf 3244321)) (node (node (lf 14966595743) (lf 963864884700430380) (lf 14966595743) (lf 14966595743)) (node (lf 35737953509409) (lf 1103475377529241626) (lf 35737953509409) (lf 35737953509409)) (lf 57731139264581) (lf 3391821)))) (node (node (node (node (lf 548875) (lf 3162463) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 963869282075738164) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1103489671851704356) (lf 14161584323) (lf 14161584323)) (lf 61029942616103)) (node (node (lf 1155085) (lf 9060483144) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 1026926274868215872) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 8560181037701221892104) (lf 129206375243971) (lf 129206375243971)) (lf 16175177961)) (node (node (lf 12147925125) (lf 8634103132980131954716) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 1026937269984690260) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522516036) (lf 7231952430489609371686) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195139)) (node (node (lf 8043618172539944263818) (lf 126458065109076) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844221098) (lf 1103472078054785036) (lf 855787295844221098) (lf 855787295844221098)) (lf 122610245066907) (lf 3211569))) (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 1053941275965521972) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 1103509463463952426) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1108012517094375590)) (node (node (lf 647185) (lf 10469769244) (lf 647185) (lf 647185)) (node (lf 8707709976289488486564) (lf 981890278326222912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832738507) (lf 8559955859918876213260) (lf 14832738507) (lf 14832738507)) (lf 2023651)) (node (node (lf 12282224791) (lf 100067638165556) (lf 12282224791) (lf 12282224791)) (node (lf 9002857884217955877012) (lf 117655798022230) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 7969822198936891752496) (lf 1761367) (lf 1761367)) (lf 3260685)) (node (node (lf 103914386186389) (lf 15436021862) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 1103472078591655956) (lf 1564735) (lf 1564735)) (lf 105784551419033653416149022) (lf 3440955))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 100062001168438) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687899719) (lf 1103489673596534846) (lf 56630687899719) (lf 56630687899719)) (lf 15638249700)) (node (node (lf 3288473613) (lf 7822239228152575868956) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 963886874261880904) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 8560262104693537964044) (lf 6375989319) (lf 6375989319)) (lf 7986667575)) (node (node (lf 14564139159) (lf 125356540198966) (lf 14564139159) (lf 14564139159)) (node (lf 105015642742935) (lf 1053968763756265568) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 8560262132181328658494) (lf 135804653068487) (lf 135804653068487)) (lf 3277079)) (node (node (lf 2214846487) (lf 8412580083304722071596) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309471) (lf 1103478675795738646) (lf 105015911309471) (lf 105015911309471)) (lf 7181475939) (lf 3227975))) (node (node (node (lf 1630343) (lf 786443) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 100063611977782) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166964745) (lf 1103509466550960216) (lf 48933166964745) (lf 48933166964745)) (lf 15906726061)) (node (node (lf 14161207443) (lf 918820093944234012) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 126451891093576) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167571) (lf 6789149504627947126816) (lf 5839167571) (lf 5839167571)) (lf 1810621)) (node (node (lf 972878685320413320) (lf 13690830920) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12416639157) (lf 1103473177297993736) (lf 12416639157) (lf 12416639157)) (lf 66526963769429) (lf 3260709)) (node (node (lf 12819095703) (lf 1053936877919010860) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 1103500666297057306) (lf 106115691389089) (lf 106115691389089)) (lf 1603338648727339044) (lf 3539277)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 918833286473154612) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1103503965503078436) (lf 15235342531) (lf 15235342531)) (lf 128108608643271)) (node (node (lf 81000834017446539126980612) (lf 116557293027412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 8412634137495366893632) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8043708269824413548682) (lf 5903624713299868942348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132506990739632)) (node (node (lf 117110136348821) (lf 100067101294636) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 116556286394452) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 8191183122324250886182) (lf 119311307530437) (lf 119311307530437)) (lf 3285391)) (node (node (lf 18143888236565) (lf 14630518874) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 1103483073171226636) (lf 855786745484361882) (lf 855786745484361882)) (lf 999920078253801626) (lf 3391797))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 1026919679140855860) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 1103490772168654896) (lf 125908377247941) (lf 125908377247941)) (lf 57731273498697)) (node (node (lf 81605370723245044590002182) (lf 7084324429206577840156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488437388) (lf 1035933474257371200) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 6789122472035066576908) (lf 112713566560397) (lf 112713566560397)) (lf 1859763)) (node (node (lf 118209782145171) (lf 117659824472116) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930775) (lf 1026940568519573594) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641372183) (lf 8560262124484747264048) (lf 52232641372183) (lf 52232641372183)) (lf 3260687)) (node (node (lf 88521223348365) (lf 7084360466799689891884) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732417495893935505438) (lf 1103486372243030036) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 122610245099727) (lf 3244351))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (node (lf 127005338427555) (lf 7896161326730020814902) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768159698950) (lf 1103492972534120516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61030076604459)) (node (node (lf 1204243) (lf 819740902141902876) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 117654187327560) (lf 12819226795) (lf 12819226795)) (node (lf 1695943) (lf 7969822183543728963604) (lf 1695943) (lf 1695943)) (lf 16577781975)) (node (node (lf 12416360585) (lf 105565599039546) (lf 12416360585) (lf 12416360585)) (node (lf 9076653869361651925142) (lf 131949449314400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 8560199086184591867974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195163)) (node (node (lf 4228112411) (lf 918828888426643500) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 1103492969447112726) (lf 12819292335) (lf 12819292335)) (lf 15369789635) (lf 3408201))) (node (node (node (lf 9740205138888510980100) (lf 1106040) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 1080963974181027894) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729259970569) (lf 6272568599774962565128) (lf 57729259970569) (lf 57729259970569)) (lf 15906676941)) (node (node (lf 1220629) (lf 8412670146501176623132) (lf 1220629) (lf 1220629)) (node (lf 131954281685164) (lf 1035940071327137868) (lf 131954281685164) (lf 131954281685164)) (node (lf 14698586323) (lf 7231871364596804927524) (lf 14698586323) (lf 14698586323)) (lf 2015422)) (node (node (lf 85231410240267290920763402) (lf 15301640264) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 1103486371437723656) (lf 1531963) (lf 1531963)) (lf 12691900403601495457864) (lf 3260711)) (node (node (lf 1318945) (lf 1035922480349102124) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 1103475377931894816) (lf 106115288670369) (lf 106115288670369)) (lf 128108474425509) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 954862083492184116) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1103489671985922086) (lf 1613893) (lf 1613893)) (lf 128108608413863)) (node (node (lf 112711552966797) (lf 119856096542810) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059301) (lf 918839885153534016) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634058124478159274122) (lf 6493920523659648335884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 811091)) (node (node (lf 10256632915856606773254) (lf 116559775957036) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387137825643986964) (lf 1080980466855444564) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510599237829) (lf 7969876236634862157862) (lf 121510599237829) (lf 121510599237829)) (lf 3211529)) (node (node (lf 1279039888305635348) (lf 15435874400) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107357) (lf 1103492968776024076) (lf 12685107357) (lf 12685107357)) (lf 14832853197) (lf 3522869))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 8855274924974350483510) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839618) (lf 1103486374658949176) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129454227529)) (node (node (lf 1302663) (lf 774704905868115996) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 8486529200181396406336) (lf 4228259887) (lf 4228259887)) (node (lf 14832738445) (lf 7453232280287582666764) (lf 14832738445) (lf 14832738445)) (lf 2007253)) (node (node (lf 10134659209) (lf 128654940913716) (lf 10134659209) (lf 10134659209)) (node (lf 93696104730989123407855638) (lf 1026940569861783642) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 7969885253729721565240) (lf 119311441748167) (lf 119311441748167)) (lf 3195157)) (node (node (lf 6936696433977169445004) (lf 819749696624312364) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691405487) (lf 1103503964429336596) (lf 106115691405487) (lf 106115691405487)) (lf 14967038159) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 8486466144289054965814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035941177349128326) (lf 134703328641092) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 129758144512202)) (node (node (lf 3422740499) (lf 864776896805077020) (lf 3422740499) (lf 3422740499)) (node (lf 62125695672337) (lf 119854821228616) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966972615) (lf 6789149499130388987926) (lf 14966972615) (lf 14966972615)) (lf 8120901689)) (node (node (lf 14563942537) (lf 12483231802) (lf 14563942537) (lf 14563942537)) (node (lf 35737953558581) (lf 1080990362460094566) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 8560262138778398425162) (lf 1777753) (lf 1777753)) (lf 3490077)) (node (node (lf 6375858207) (lf 954857685445673004) (lf 6375858207) (lf 6375858207)) (node (lf 35738356228145) (lf 134700241633302) (lf 35738356228145) (lf 35738356228145)) (lf 15504007331) (lf 3244363))) (node (node (node (lf 106507) (lf 963869285364187188) (lf 106507) (lf 106507)) (node (lf 129205167022243) (lf 7896161328929044070458) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979623499) (lf 6789149491433807593480) (lf 58829979623499) (lf 58829979623499)) (lf 61030076833839)) (node (node (lf 10182981046450943836164) (lf 8043744272225569259548) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 1026932873280389196) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 7231952429390097743908) (lf 14430134467) (lf 14430134467)) (lf 991345)) (node (node (lf 102814874558611) (lf 983112) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629402) (lf 1103500665089097736) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 52232909840411) (lf 3195179)) (node (node (lf 10625756950164884652048) (lf 837768493180338228) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 869299194036617376) (lf 1103489671583268896) (lf 869299194036617376) (lf 869299194036617376)) (lf 9003074085041039229124) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p29721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b046cc4d938826364a6b4c06d1ad10aa615486f080e739ac0394eb58102036c0cb81769d67178401a47b590ba1ed41dc4eb18f361e2e420878a9c1b034c7064eaf87460aba0e0c6770de106fe0e086ef037d1d36040837b0592084c1388781109e1d347314ead809a35fa731c1d700ca0cec7314e5d8ea21eec1dd446580de11926face230f6d1d6e72e875a8f7720543dd477981a61de21dac2c900ca075c1da8df50eeb1dd442787b68fcb1ef43f2475590ba1d5208fc0d9023d3aae04481ed1c213aa60f180c89d4f00cc2234737842a091205bc737016d3a96012801f00f93a8e26b80c89c23136406447718ee2025a3a1c83b0e851cd603080b700c21cd4427874d1c213a861f181fc9d3f1f2c38e4e9d8eae1f3274dc06d0c3e118a74cc06100e5209642288249d0b10247424e9780c23a5a03dc06100f53a5e38e807a9c3b387405b4e95858637d2749c7cd0fbb217c3ee4e9181160b3c064449b811a126a70fc0b71c3e048224fc08d093d3a3e03682d101913a361ee83b89d170cec3bc4e898072025a39dc73b016d3a1e03081209d0b195c2444e8388e21c4e03087128e631cc405b4a8386f6195c2bf8a828497092c128484590c221143524e818d2a0bd273fc061007a01ca1dac37b076939f639087909cf7034415e87789cf3018401f847700e939de1f182e49c07072c061868707721a2c1ee82f48ef3018471988150ef2093c00880051c0538ce03087250ea238ca70ece1d04a51ee641d87b89ceb1a541784e739c461d623c2c8150f0938260458e089ce3085c15947d58f7a1f526eccdd91c9d1dc63b880b69cdf015c1508e6d842e0902399c733016d39ae72381fc9cd308547094e6780c2032c04980751ccb1c843964e6381ba047a135c37b04d5398627985ad0b0537a60368de89cbf020c13547ad90c21eb272ec83b0f05396e15282ee922b238c38189149c87021c1528e429cb30b4412e4def816e37bc03a4e57827a0fea6f4c2d11bd1395671187808e731ce405b47f390c21fca729c2fd0639394617e837e9c9f0bf418d473f8e7e217c38f4e2d85fa38b23bec85d0ef939360f980c89c97084c30982549c93213c3ba4e478ece1c8642787209c1b01947064e4580c602dc70f81269c5b0c6c423837e8f57218c3d5477f8efe38b4171472b90be1caa6f8cdf105c537ee2f786a51bf62062721c057014138e60418065042638e413687731c83217c3bf4e1d9c3a1dd271fc0651c71386e0e68199016e02543b8c73110ba1ca238dc0cf05260b8a386c087009a028203bc7710ef21c3438d871d0fa601da3e7c735016d1c4e05b87310e6a1c34389871d0f9e01de70d80769c7b213c3e74e3b8ef220543e94e398426094271bc4090a6e115a38bc0630e2d38d603180d3016e1cc439a870d0e261c743a68e3380e6000c08f4e3180a235fa717c72b1c5b217c3c74e2b80c6047a714c08d1c4f13540644e259c3e02da38bc717016d388e427874c9c4303541f38df29c3f1d3470ec84f0e691c5e38b87368f271c6c3c94e1b800e114a6f6c087036e37b23a4c85d0e913866031803d01a2385e0398e15816e37be6f7871c9c270b64036834104b91d3e41d875a8e2f1c5c3a7811e9c230974199811e9bff37fc3b84e0f83aa047a706c03b00e5382e42e87708eaf217c3ab4e09842e0a223e5c85d0f95381e3b181fe831f02240c74e058e9e20ec3bb4e03823e01cc700c7491bff217438e4dfd90be1cfa6fdc863108536460468d909bf30c6402382329bef1c6c3bc482d90c220b2125c779016e1c6c39c42438486007c12541938112064a6fac213049d064e07581929be70b846f8c0b70f1a37be42e87309bdb01540504deb80da0b646f4c21504b9379e03682d9042a097a6f2c021006609026f1c0531afd37860448192908f211c3d54ddf843e088435d4ddd82660d626edc173033d3766429879790c21e5a6eac6c11ba9375e365844f0a753756181832a9ba7365401a4dd180ae09123d0c8630f41357635f84f50af216940868526908f218c3ca480d8ace113c6ae4807908e1a923fac8550fe91d7640388630eb91ece40688170f65373e3f88dcd90c6201a6e5c173070137262c18dc78d4a202442a88468f3321543cc4dc587fa370e17580c89ae71aa46b94dc1874a1bc26dfc2d7050136f616a82829b77158c277850e9b73007401884409b6f0e441ca8db58116085c16b82829b67085c14f82809b630f0c1c84daf8aa2152407a455b8826156a6d6c08d09b6104c24f4dab85c61dc442e878c9b530e741ca4da789be07c42a885c29b4b21743da4da387461bc26d0c06f08be1b5c22e4d9f8fa2367641d874e9b37117c30bc6170c361aea6ccc39b060a0ca26cbc0bd018200d26cac21904361aea6c9c06f09b611726c8c4dd093d03a607485069b1f13646c6c1e70b85362e3698b2e901f21744074d8989b213a26c3c3f705e9361608282370069156e04684db092d15562ad86b10aa935ee046840d1af5360e26b806f0816117a6c0c4d709d135fe034807c9afb01a426b845e9af712b426a84969af3135c22e4d77847e08ec01a4d758b4e0eac3784d73874a35c62d386f09adf0874140481b90c2206a6b6c47f0b092c1e5838b150aca2cb2583c5690ade2c1a6b5c4f909f600d26b4c21d05aa09926b3c5ad09e616026b2c44f08f5) (ReplayFast.packedGroup 6 0x211c7294f9b8db604cc1ab4f998baa197a7cbc5a11f2b060c2ca4f938bb200d27c8c5d90bae00d27c7c4f70b253e3617480c89f170e743784f89821a149a0d1c0f903450e161c286f09f0f0bb41fe4f8584f219827c1c15b03853e0637983909eff173c32d4f7d8cea368a7bdc4f10b093de636986fc9eef01943e98e3d1bee1f3c00682509eeb021426687309ee7021c0644f71803a09027b7c5a7074a032404381c49dfb167c2cc48258816117230ac8250c2907f60fe8efd01253db602c80a2864f0c9c02d82469ed710242388d329ed3079c7084f6780c614dc4258d9f024d3d960208063019a3d8408f8f638e921ca27b0c19d01253d7e36086bd048d3d7601f80d308ee01d27adc5db0cbd34d601f846b1a67114c74f80749a6334cc69a84751a6134ce235846f1a653d6616983ed1d013d5e02680a29eab07a4075818a9ea71b4c37b4f5185a63c1c1784f4f81e20c140c54f4d8276150c0b74f4b81ca07840d2818a9e93090c1d48243048a0c1c1954f4788163bb62a88eec9deb19ac77a4f458316063c07985928eff0a34108877e9e87031c2724eb38bc63aca7a0c5a50de13cfe36a86f49e7b105c20a86ba9e770ea41944f398676398c702824e9e6f0fd43784f3589ae117a72ace5504e13cce2d681fe9e630f840394dff841e39fc6ff824e9e5f0c0c1944eb19d620a5277dc0db1df53cb626f84649e57102c2a38d789e5301ac0f780c89e4f0fcc3784f259cca0252791c3ed07b53c8600d8d7e9e3f17542ff4f1d8cd2198a78dc04f1afd3aa60358ea8876b0cd41da4f198d261bc2771c0cb1dc53c5e16387ce9e2b031c2714f138d2a13a2788c1f307b53c3e1bd81d702ed0f061e080c89e1b0b4c785c1f31c213c2620284509e0f19cc3784f0581c604ea781c03b1d313c06304845e9dff07fc04a8efd8e561d9277dc047063203f277cc7eb09493bde19c8e0e9de3137c7784ef58baa1992779c7410e593bc62a884629ddf102c2a08eed89be1172158c2b11d293bae3aa81789dd312842714e678e421d047118e6700e93b9e17e837c9dcb1c240fe4ee380723a62770c55108b90c8e19182469dbf048476ece0504a93b6e0908d9d0e293b6634784e89daf12f476ac4d709c51a3e34786f0837b06f425f80a29da700cc2214ed188f201ea767cd95048938b671680fc9b570af4307868d1b560942766c7490e793b2e29b81269c0f1cc47034ec98a1a03fa763c52f0b853b163a187149d87102c2324ec186ee0f6a75fc52f0c12119275ec5a30de13aee38c87949d731b4c37a42b18eee1e9c1b342ad85621bb4156477f85761dfc13647ff8ffe212275bc7491c1d3ad60498e899c3a1cb2743c40b08853a1625e80a49cf717ec73bc40b0889399e07f85630241392e0dc81bb0de10aae208840f0d750aa615582a89c773a647008e0e9c7307941054e379bee1c9474c4e1d8e423a6270dce950eee36747074e199c76114a1b5c6e106d51cd603687349c07134c701477180fe1dc2125c0650495366e0328e1c9b0b033470d486380de366a03bc06700ed21860e78e1890bf043c6c2426b810609aa42ec2bf1ced21560428e84909f134c2da484d80ce392a425c4cb1c6d210603f8e66823f073c08f407d80de01f241fc06f1d4520f60e78e869077073c73d483580fe3a2240ec2c31c7101e6030807880eb018403a4177810205da127c065049d025e03f8096813301fc04c426d810609b20bcc08102f105ee040817a88a7019c229409380fe024a242c08509091146033845088af019c22b445580ce115212ac06504a90946032825084a70194129412780c6049a090c0630241048e0318122824b018c0924483810a120a243c085090d025603f809484e3020c1384489810a1222137c08304dd201e42a88068ffb21543fe481790aa20723f3c8610fcd1c4642787109007213c40147a5909e1e923b6c84f0ed91d0642787408e632174398470b90ba1c2a3edc85d10691efe42e87da8f3f1efc3cf47618f7e1d823ffc8170ffd1fe640b87f88fdb205c3f6475f902e1d7a418c84110611fae42087ea8fb321043ec481f9082207a38cc8630e3120ae431882a8f7b1ef441f48298f7a20a23e4c7bd0f91205640a883c904f205441347a9902a1ea2409c83b1025201641d88048f4f20ec3d3476990761da2387c85f0e1d1f0e42f87c28ed7217c3b546a5909a1a92424c84b0d49210e42486a48e33210c35240178e32005a38ac715002d1c4638880168e1f1c3c00b470b8e16005a039c0d100c201ca74ac0651d29383e06e80631c1d3a6e0e68eb49cd7135c74d4e5980da39626dec08b1b7936fe0458dbe9b67022c6d94d7980de35e224bc08d092d02a604380a8814b021c05246018d7a1802196c6c106590cbe360832e84bb01b412e4499811a126224ec08d09390996036826484c301b4130425f80da097a131c06d04c50a2604582888503022c140428381160a0a142c08b050935be0458d6e850f022c14345278d7e149a22fc06f08bd04ee035813a8147021c05140a1810e0282053c087014d17fe35e85fe8c0f1af430346038d7a180a302c6bd0c0914b635f852c8a531afc29445258d7e1492295c6bf0a550cae360832a86631b0419843298d820ca20c6c0890319062e044818a832302240c8446180de1182231c06f08c51176037845c9b33)) (q (ReplayFast.packedGroup 6 0x4627f6c4291fd918fe31f9116a23325dc88bc643135925be214842712dd3ad601c8eb4a0d703cc83551159c0a0492889c20f0592093a888c2170489443e27b8594a21b07b47dc510b8bbe00d2884c40b1af136f610e8dbca20f0b2419a8d9a9d6b032c75a510581a23a6279fcf3f07b5123e33685e1091e197a453c8a7116208bc454510385de19d417a4f3183a23cc21a9c6290c4a0d4c36b813aa20344045508565157944062b08569155143fe168825ea1fb1dac3b9489b8042117244bc89b112e15a444a489b8ade159444d50778c2641da87dc5a7039143e615e8e168edb1cb43b68234a1ef168c29550f58d561a9c2ae50f3834e028a878c4f10a1d42fe02090bea1df083c84050ed8ee60942875c57d0b8543a62c8818c9b670e0c6d950e7839e035470f50e5848218120fec0cd03f9438e6cf8456a1c31a2c27450df8af614bc41e4cbf80fe021465f50dd897a138a86dc4ad09c543660ee90d78a6e048286ac4ad1af6434e2938440a1a301bc8558c63219f11dc62a50cd8a1203fa446c1cf00e521de43b888ca19701bc00c80251ebe3042863c19d218d432604182130e1d431e0668094a18b1b6c1ad50c38082066c07f50c18e821d6285fc19d1dfd42f602080cd1de542ee2ff90b98d6a14aa41dc33b107542de1498096a16b083c12750b39b921b8a858c0d3057a1cc470f871d00063a626a9c71d1d31321e2368473190d35468588d5108f2354a858c47508ee356a6aac46b08e211bc6aa50af8426092a744d03d0be538fe1618e3e991f3a2441a478f8ed61e3a645cc8f08ce322a856c01308ad42ae013801921531afc35e844490ef1c0c450486d90ee21b2853c6e30e322142852c6d10c5d428e3e88e3d1b3a1f3c0058120a14320543434d858102361284fc7dd0ee518b61648e8a8c5318b43578628a13b168c7d0509b8cf6368a43bc70110ed387670e87de9de7067477950998922197a84bc33b0592389284ac4090905424e3098686a00307548004ef3812a3bcc07f50918ce619a424c4d33802a0014699508f87460bb4200508d8cf21bc269ac4051a69422e75d831aa113208c7e04fc387563f0a843c39b0de142161e1839907f9375e2d086f08fff1b2c3ff8dd6a0531ba48145083803e0972840c2bd049501de03b8250a0ff0e741c8507d8b42072283dc40508ce114283cc20f20ef0b2c12850758c3e4022839c4b720e3103424b506f81b6066c0bc506d8daa1bda835c58f1bc13f6e1e18fdaa0d3377c12e4d71873e35c2833c57f02f541960ef82cd0775418e0ea80dd024d418620d86baa0bf0b0c12a505d81de153409d505b83b6049a16fc0850cae084c1258251103a1dec16f87bd0d05416621e805b0c09415e418880a905720ac3ca4dc98d921b0c38086ff0e0629b455d83c70ded179e3ca879f0e32216c2f386e28ebb0bfc0b98dc88343160c3ae81a0a0ab0e6437850538da21bd2828c5cf0bd91a6e34d869d2065413e27e859308921572826c1e51fc9412e3f688209f6718042ff805f1f6541261d5867b013e0aca823cc7f1a1e11ac68850459a12344c32b8d1a9f63173c2f788239f62208a67fc6d10ded33de1d786f686530e841944cdd99fe337419c8cf6a04b19a481250438852212642490418ff2143a669c6710de133466698cd10332328281fc5ef207b207c3cd503b8746021c04582ed204d40e617d831ca06f173c2f7502d811a02242ce902ca06b11fc32d50338a2240c618e902f8f3e1fea816c4f70b3121ee2c185ab0df121c6438887aa0570e8c043801b011600ac6d190299ebe0ad2813c67505653dae2648f6aa04b0234045866290e31c044385023811a022427e8598a04300e403a8e651069407e1d28ce784120fea65cccb90332339a80ec2d5043a097a80dc477203317ac4bb50179cf240567008e2aa0270b44804501180b202924c0c98d130210944b8500f8446089435d500d8d7608941ca500b81060aec39c5009842a097a803c0a50756028a749c4c90812115c7498488a00b1334204861308ad400e3098454a003037470f4fff8932127c2cf8fba9ffb021426587309ff70b240ef87ce9ff307ac1c6818a9fef07940644ff58d2a0fdc17b4ff383ce03227f8c2cf05323fbe10b828095db190431e8aec9f2b13f47ca4fed8b9e17c27f5cfe5019202241ca4fe98cce19b424b4fe78cae1212764c0491d911a1632b86849fcb022c7f1c2d701913f866d6855b1fbf19b43304fdd8d161a1a39fc4750a1a1cfc03a4fdb8b7237827ecc0d901ba325239fc73f01fd387e0318e1e9ce707540bb8e7302413f5e02f80349fab177436c86ba8eeb1dd41dc4fd385760844146826c9fa3134430684529c5f38bc1714fcf818e3a9412f4fcd83d203ac09d4fcb8a82137c231444989b61122712c1cf1c4a04927e4c1eb071a0b5c1ed4fc7871a36fa7e2c2d105e13f0e2d3809f03913f062e685ee9f7f13bc2b085109bf717346fd4fbd82160caa089c11306e60caa7ddc4fd0b293ee6072818a9f6f13dc2924fb58cd21bc2224c41308bd10fe21f802108913ece20684409f631e7c18d45278b3a13dc293469f8fe6206c2f6869f0a1d3ebe27b852a9f5b0dcc1984fab8306071a7d4c1330db615727d3c4f50a513e96418865a9f471ad430085ff00be103c2204fa189ea149a196c30306593e7e21b86049f3b) (ReplayFast.packedGroup 6 0x207c41887a120a20cf432c48f784ce3dfa476d0310a290e1600f8e58863f0c7c2cf838491c71ac437c48dd85f61b3438c43858df61bd435886a7070a165246dc6070c0210ec7c948cf85f60c6a460c5710ade239a45eca6f118227ca45cc6db0266155a45bc6b9072d22161488f7e863f2aec829918913762214421831f116e22e447d88f9119e237447b88c3045e174446a879b103e17bc31a88fc916f2aec421831f117a22da253c22f01222354253879a917b26ec4b1918908fa1c0c45e8af10e12277c1178091094e1e6c52c88d585f60d7c18d44a78fd6129a460c2fb06be08bc18d48bd8e122c3a45bcabb1376210c18f8a029087106c8d0431f957622144dd918920a60c7c460884311da22f448988d5121e238c214822f0b9a0bec1af88230be1210e44289bb231222dc472847d231226ec44288b70e12236c2e788ef08523be437a86c30da6235c48182fb09de210a46dc885120922de38188e1116e232646d91b31191230644289bb11821c2446248858b420e7c8bb431f9376414c55d847d110a0c7c4de8a9b13a22b045628429045e02442e684a9209617c24dec47d231203e43848b4915f210a44f7809109521fa4535879922c91d8621480910ec10c7e55d888501f226ec8c4919d08fa273c50389bd153e10a477c879b0fee1454289855f0d4613bc88e831f045e272a4ded189233a11f450484291df21e6c3fb85150a26157c35184ef223a0c7418f835f045e26f2504c9bb2351281e55d9189137622144e78a0195861c244ce49cfa0a62ada4e3ca991486271c31a9163045e40fa0d1c0f91492273c54b8abf05f61b248b180910ba21e543ce87190ebe068a442c9bb20a611f444289b693770e648d249b7943226ec51a8a39085202442e684a90fd2205c2f6863714252216829808d08fa26dc37d83d307aa135444280c8936f1c0c5008a07136e282404884290c6a12a48259050a36708bc17d836110463fb28d8c2fb06c20c6a830c41920c11fbe0e78e1e8ec303e425487e90fde1fd43b085130347068c27681710b29106e01980210835439604884a88837106c20690e4a35f085c8d5c4410c093e2e02b80a295770e7455d839d23560e747c59189234a28148d7883311bf1c0438188dea35f414c55b896d1b1703e43848b5314de174436682fb06be40e43ca871909de362c37a4ab781f21c043818a47156e0bec36491630ba21e5438c84ef1d722aaa55dd1a5157546b65108701143d46ae8d29191a322456638091589067243438488e4905720cc55e8a6f169a0bec1af8f7f10560c72419c70915863dfc21488330fda12928d4ca9f0e122bf219ec60f0679469e2e986490c0146961e191470df2162c8d1c6b31b61468626a8498a2c303e48b0519f86163f528cec41309b612627c5c5a103063e2a8cdc565120146662b28b2a9f0f0e8c7c351978da61aea8cac63b134d2d5e26a849e962b15cc2b58b2a95972b2c38286ff162d2b2e58a8701163d2aee8a9915a8e0f2aec38387030e122d5a55dcacb0e021bfc55d4acb95961c1455e51938ba245b28c8cac90e122d52502d1910e021c0c502519194661c24505518d8042091a013c0272319155609e8554a31f080c064518d8182127a8c4c3d12311462e35386f4a3131b5437e51878da2174c31751858ff220828c1c56f0ae22b9a8c0c1e901d606328bfc8530f2e1fcc18e86a30a2145f61e186fa959f15a42b98acea2f700d418991798a021aea6e7c4f11ef6373c2875177a2e61bd28bac5cd169d45ce35386f09f4b3e94405517183c20ff2699cd3302d945be7c682b69407280c3848a1ea2db201c417865aa2d7085c3025169a292288a7c5c5950d563e2a8b3c2fb100d45961af9038a2c70d8481c51618f3e40e28afc1e1019145762bd8d7f02cd456e58b8703154145663818ab89c4b018c71251578ada15bc47551558ada15bc575419f83f6067a8a9c7090e022aa28a8c21d05aa0a2256ec56d0ade158456e514f83c2082a8a6c6bd0de1452e2b78561144945262b6856f1429451e37886a70df13d360f88f4ca17f033485f50298dca40a27edc1ed1fb53fee0328ffaa19303440ff4f6783ba3d9a79cc2c91e711de615e8778a187036c86150b7808642da6aac065219135466aa8d50a0cf0764833500389a2400a576c63515d93fde1698ff69ce703747394f6180823d82135c2c504d5217606a885c90ab132442a484f83be213a426c2c71099212e033884a908300e442051358b3a44d2874c1ed21d13ef61d48fbca18f010486341138742044a7cac5a11f2945160f3820a823f018c08f4835819620d26d8c3991b6144ae182912a9f3319ac7cc506b83da41aa6d9c2d71b6506f602a81bc9adf0b546b7513f8cea19a4339913f014e029489c8021093944fe89f80a4a2871ac437b51418936126427b840d0a5544fe00f80210506031c24c513d8dd61bd437d86b1071a165289dc61300ed171e2e381fea2731bb437581830b2a1ae41ca51378e1201ca14bc22f052d44d60c1910ea267085412e513186160d52897c3c30ded44b61e3906ca2570e6c1c7512985a2098a893c02f003a091a892c3f70415448e10a8260a243175433586009fd33fa4330511f9c6e094a782c30507360e42699cf0502dd01de6998076a0bf084c82f511d8da613f42dc8552a23716e47dd511780b6))) (q (q (ReplayFast.packedGroup 6 0x2aa458f889907863b143388ef9225600cc8d74a9d873e26f452183051f7a2a440be81710e0a1c0454e83c31d8a44ac10b8267065e06c454c8b4516062d8254ecfbd0e121c04521919113ee46a48dc8a9295231c243828acd15b62b1c54e8ab1154e46e45484fbd873e0c140c18db702160cba7c1c0c509c53b161e1912b1b8a0a0a566c671159937160638b5f9ea6170c37d4b03960611fc5af8b1f20ae46925afc65b0ba233fc5af4ce789fe465a5a0c3731f792c6e27f86ba95e737f43e64115822a08fc1974aef90121fd48784ae382c23e0a18ec39f063a060c571870715b70f0c56d4ae38b420e7c54c4adf89ba1262566c39507220b5c8be430186023b1407e4aa382662a8a550c2fb073e235418d8ac906ba0f0c6734891842e2ada3f8c5d30c051fae33891a68b0b1acc37b431d948626f418e8a0d235a28143f587011436161450a47eb942e28445138a2f084613c423f87f08b0b28a451d84f1236d16062d586d3153512a62c090310b090c767ca8a4316360c7438084a915be29945a189f715e615b421182fb078633fc5a086cd0ba221242778f53164912a63848701137a12a43f58891159e15b4369912f1525224617d84f10e121c044d9847f236a2a4c1e18cff15de1b342e89138911f0c6c42cc35d203d1fae2788a7514a245248db44a98e02261a18ecb1b14863e544d289970dfe1c0c4de839f09e22b348dd82fb0d920d8418e8acf0ae2460c3698891111e2a3454d83c3041217042df8dc4863b13c437f8703237a11fc18e841f08462a34573913912221744571431d873e43c46e787f70ff61fe40b887eb0f3e216455084a9063a0c6c371808f01ee08a431881c70dd618028ded19115ca0f0c2118cff21e22d3c3fc863b10b21b8a8ddc4f115ba29ac5278a4708fe108c3f8c50f1b9e1fc40b88dcd158216ac2c04acd95f22b3454a8a530ae20f0c17d86c906c233fc57b863b0ba2429a58dca431f2a26f48dd870122a6296c5868b1d15e20f0c17d8cff16361b342e8913909e63d4c584513988fe201c4049138a37726f44c551b989e211fc2b691b5884646d289cd1391ad946de211847f236b143c25287eb0fed46ce2788582a18b04cc86251a589e235b28bec8bf050645de00f8033088145ae0998ace9f2b0f448364ef98bb2175c77c492f8b723e521b1c92f06c624c28a4ca6f0ada29424a4c361129144f61b0894c95431adc2ec89ce95172a2c5504ae9967a13c458b4a218a262c5a506ca0d142a28cc2b68a20941b2ba48a4857314192ba65088571143d2a2e2b98a8a95bb29642b88a4e86bf25541af896c95af0d941b0894492c70d944b14ab586ca2692522ca4515692b3e56b8add159e44f2189c313071d0096012822704f6032256bd16b15ae2ba28b5cb05162e15ac5684ad78aca15c456b515988ba18a289fc0890056273a574cae90ac62cba89ecb090ace2b52507c569141d44e62c0903182e240c288ec38f07fa412e16782f0a0830e441c9808b062540c62d58ac099a702240458392937b0e7c2d28a99137a10dc0868707073e08246694f9389ea465a77cc39f062600d40bf89ce9b1727b473089e899a740440e4431386220c4c01a4b578112021c0e34b01859237fa56dc391158b1acc8974ac3818e0bc2560d1a315352afe1e183fa95772d5c2624ab594de0d7c55e49bd8b4a2ad44de4ab7859e0a0a55ac39f0b4a2a648a183c30e0d2a9636386c914b92a8e18583d10daa27441ad4a9b87861be254cc6bd19a52a5e2068498918f04344634a4982e235b2522c36106ca291a521c6bd0cee35c251ccd95048128d6206849c8a7714ec3fec7fd1011208e34e8822943301540504a138ad215cc56d4a09845e248a503c2d10d2d272e37d83c31396280a45ec8bd1579280e489896c93ef2cf43848ab293b31b642ef86ba93a336f41c749cf872a0e4416b8282939745f44dd494f86c2253a4e4c6bf0ce6168c82a49c78b4a26f6086852a93771c0c4dbc70112cd210e3388842922b1c2448649138e122692488c6710ba619242ff490f8b3a13dc02f805b0a55106e338841a917f22fc141490589e6276a47dc22f131923e6185839691df0bec84548e5a0a2410441041a3845e246a013c1a309aa009c04686fb07a60f5406448e18e021c0c2b28aaa91af1c043818ab49193135424d48858fd620c47f688850951231e10481c89187097431748bf8bb245aa415c4f10ada109c287476180be111234fc4290d3d129e06382ee867b0d944b4431f8d4e1aa431241a388fa0c7c33a86710ce6068c8299189117e1bec1e184a711860cf447e44a7a0a6280c19e8a5b15e2279458c84a715510cf638189c915462a94522822f0c6a0bec1b0908883470c7c33986710cea1bac23e90530df60f0c45f81a3067a24548ac8b0116b61d844fc433d936e231a0d1c31f0ce622fc37d83c3231219c40d1833d1056232448888ef11ae23941178fed207a2352464c7031192238245fd13d227120ae8c486730ce244fc33a86ed0dd611f447c89d9117e44e40c181c704ce03dc41548f98cea1966381870113990cf637d83c31409068e18f86eb0df60f0c1d786732312414c338867508fa281419e81a30cb21d848d446599b162b0a0d1c0f90e06068c2e78761138d0cf607c8ab713ea27644e089f713a6173c21482fb22ca1b341af879b0f2a) (ReplayFast.packedGroup 6 0x2b1408e85cf0a260c2c35682f90e121c1c5568a4b168a46a43fa8b1f13ed1fd628986b90b4a0e7c89a81830b3216ec08685a50a56071c25b91408a27221429e880b0a261fdc4f7822f023a22143fa8b3916aa2cac27986c713a20f0c67f8a6b169e173418047f7823a35743fb86ff0b9e144c08e88850fea202c4e88aa510b2279c4f589bf13e213cc17d89c92272275a447cfa51ad9216644283c310b2202c117811d110a16941cf83c3071e099c8a183210f120a5416e888784120ff2442d191023a1fd440585130b9e221438186dd939a08bc6ae8703155e3e5455584f30db9208e41185ee910b04743fa880b0a26220e6ae8b3d0b9e2cbc7ca84f3153d20be36b86bb0bba442a405c11d0fee144c49c8513073e045c1978db702fa060c19787030bce259a404c03304891fde4d285138e02144a2f6c5690ade276a289c11d1aba144a190c8170f320c8418d80f70d42290c2954513905e274441787f70afa04742f68db102e2220c382851313f227044f48d8b0b9e13cc4e9451382e20e7c117880914c20f0c17d8513071d20261cf8e611012202c3cc8831110a2a8453a488589e6173c5668a77078627241c78a5504ce40d2441c39f147628942e78e610786202c1c788310412099c32d847f223a272450d482f9f2a17b43fb9191140a047435f85cf0e0e1c245a28aad149646a417d8b1e8fef1fdc2f6811d0fea27b41cf882f045e36c41e189d1071e299417d85138412144a417c11d0fea28a23fbc11d13ee1fd60c1839f07221afc27b91350de626f22f6c11d0e020e7c08b832b06e616022f3cec50786085c1c745818e1225b2289c267071a0fec1fe835d05ba3ac418d411d822a0e7c08e85130b022d2458785e7145617b456d817103062cdc3fa89d114cd1fd627883c3073e1b2417d86ff169633fc5a385d1100e44e44048af50b06169c33985ab228d17b608e811511ae144a2f3c3051682045446b45818e02144e08e8115073e2d3458c8b5b0bce28dc2898adb078605c40c18b3f09e21604404901f19fe0dc45ac8a710ba21b348b345819cc246cc2c08b308bcf0c145a08513822a280208ec11d0a2614f61e18f528a27179c29e85ed0a7a144c3fa85e7023a24bc1cf91910e0628142e78aaf045e13c455186dd948e291436488ee8bdb1c0c4e645138fea179c08e892f0a7a0c14360839f23221c1c38185cf168a2abc5588a9509e210a436e85130bda03dc40c832f1b9a29246db47f5823a1b4c897853d22b5179e08e86d30dee14f45aa85cf162e04744978ae913e6228c45083c307a22af453785e7146608bc45e82fb11aa1e6c3ca87190c62207c3668fed0e0e2d4c57e86730855179e1e1853d16aa173c58b811d125e2cf44f9839f0d821c1c5a28ab108fe10a42f381711ef6202440588171109179e1828ae916aa0e546db8267065e196c07b882f0fea288229ec701023a3d4c38483c312d910ae82984219e1a1a5a0d8c5bf0de904761cf81b115b6060c4e8811d084210ac5528ab90a7a2cac4f38a2314ba2c842e7822f05f60d84278908a8a7b2ae40d889d1023a10ac552842107861594277853d0fee29ac2f38cff22e91fde0d883c3023a10842158ab90a7a13bc2b289d1154a173c2f38cff14d218d44728427149d179e17d83610e3221242f38851063617ac371453d89de15945178cff145a18d44728427142110ae1cf81b115b6060c08e89d107862d544f98b2f15d229bc2e786cf02fe28cc11782fb0e321e544474421873e06c456d8183023a27445898b1713be2c145858a590b9e2a942798ab9143e08bc180c2fb06c2422a08ec1b113a20e7c56d818302e20f0c0ca870106022ae408e8421164a2cd44f48a6109e2173c11782fb19fe2ccc80f86cd06ba422a210c39f15b6060c0b8842113f22d0c53a822f1cc220243cc8aa0884313bc2b085cf133616b473087f71012109c5668a5086031c045848b1d161a296c2e784f31cc2202480f8acd06e646b208eca251452221c4418a3b13fa452c27785ad1cc2173c36787f70a7a2024210842b023a1fd440383011f7d2ae60bf81b093a30f0c1cf86d506e227424e9cacd101106c60d889d32322456c50285cf1f2a291455c8703154a27345558a47045e13bc4774ab9965e13bc54fca6f15de22f24e9c1b122a646443808709140a173c55689d309de08bc7ca8a4b05f61b3c352879f06be0c6a0d8c39f0d820c147de81b10e0e2d148ad8a9f0e06269254fcab91556440454a41b19f7a0c14360839f0e0e454c3808709168a2acc5568ac9153e44040d84b458ce635c258fc47f158d14f629e8582958f1b3c2798ac6960713642e149d1861627448984aef8d9e0bec75d4a95955e06c454a409d813a43ea566c2fb0d9e201a563cdc71acd290e20f85f0937b40344e748d591aa40f481b48f7845e3ec23fec141028e070a29ec7fd0a79226626e85c290ef00cc28345138a26461482847f795de46ca252c47f09490c7611788ce836311fc21490f11b9e1fdc0b8883111ee0e520bfc3051681045618e830516820e7c18e8305022a44fc44c8a43137a1af43838a99159a06c40d5817f1f2a0cbc11d88771df200d46738fcd0af638c40b34ab1a3522a9e3818a94953b0bec27890329133226418e4a918d9613bc42448999f7a0e7c1828115227e1c243828701148626f4548817d153a)) (q (ReplayFast.packedGroup 6 0x32c03a4d2589ae118a690cd211a4a355c3098d609a433564690860d1a4d3566308860f1ab12e2e84b8be1033a2e2a84bc19b032e2e32845cd7920e300846bf4b3189a22cc265bcca51936329c268820f166310142338b30996b32dc0cb8cb48c73119c202821309a22cc2319c6390c652bb600e8d7e8c6726b44da8633135d269e4d6863d128118e657689ab0c72269a3b6c0511471010e02182930eda2d2a82bc03d00e90d1e131825f068e377a226c067089a1cc281ec039012540d606e8120a0670e940e2503189ba41c2817c28f05760b82806d00f1b7d400673e82e089cf3c642734fed881213242294fbd807201d27dbc0ef02752a5e26a8a9686ff0bfc1bf4fb383da062a7b8c05f006a10d47b84fa9869e0d141ff4fa58bf23dc26aac2c31aa91d366518c93192a326c3a68c9c9f3f0aec1724d398332010c04a4d1d9a3a344419d8d389a3b0ce419b8d1c9f2f014412382410cf217fa7cac21d05aa09727c4c2d105e90db626d841308c90c0e121873706060db41d0805b06553e167bb84531f03003c00a824a9ef7103456f4d5d8cd63572757c4d30d1135566aa90ec9d4f19d4757482381f240e234cc6991045092602f8ea704913dc602f82489caf275401a810506550dbe1b786d506060e8477983c71cae0d5a7b0c6d30dea16e4785c4dd092d3be626a865e9d970e847654ef386da3752765c36d1e5d3b1649e836112a11ece02f8a4c8b071ecc2c14ebb8afe33a26a1c6130c1e350a713cf6909ae154a38ac1e10112389a025c40700961c526f7c0611bdd3ad601d80db032e03440bc8abd00e93ac60ee853314853a26267907a9d0b01a47854e61882636b47f085db08c9380e04582d501913746264840908a1373e06d81cd02f108961428281044a197a6e3c5c503a6432239fc03b0e7d36de1f586f09b1707747654d6d89aa12cc0518021092d35762ea86609a57167488747d78fe61f5a67dccfb1ca533f681c8cfba05e3efa673c0d300e9225e2af8cc5112d060e35986b103063e5c1cf8f80998f13441078b30998b16947c44c8d8b4a3702644cd110a6e345a5b0c2fd0e312d7633a8b5b85da1a5a5acc247048a0e9c181836f06551de619c877896ab19a43304905875224125a9c6771f3d2d2e06790b694ab03347b043638b420d8a1cdc39b14a92d262ce8fb696870b347014b3f80ca425a59cc06321452cde0208ef2966b0cd48894b318c26386483b4b27839e290a592c7770e463a640028250964302048004b1f85ce0322210d05319fe1924210442b885633fa58ec0f91ca52c6e1d386f0961b01742204b0b82760c241954aff8916164a57ac6f715df0f2c1e480c8957f0e6455f4add8cc235bc3174ad7810e023426249fd9aa232244fe8c90959b1ac435980f49593181c30085d708812b1e35b86af06ad2af63ab871e93ef135427148d793ee235a55cc4f709f6378255ac3ab0ce2169c8a64ab183c23782555c30f1bc129162ec8a44955313fc20e4aa58db62c6a551ca1f21e2289a550cfcd02d52a7e02d8240952b1e7c42d86e2952710d427c852a951b1b5c8bc4a458ce22912526c08d14992a2e0f9839094fb29f46958cc7052233f253eca7d051a0a4c6624a7d99760a3c67d436383020d8a53dc7f722b129e6167866094ef3ecc7cc4a75859e0a02538c26906f9299e06182ee94cb085c1434a55860a0caa528c1eb1bc1293e0178f70949b103401a4a49881a291e26a849693d327a453e8571150127a62b789e8948b007c01991aa948703640904a3d85da0ada51dc2ed055e0ff451bc2d7051128ce32b826c945f106424b49f795ba15cc4fb4a2b85b2097a514c1a7035a05ba510c4df08bd286e1ad8374940314dc80049fd88d232324fccadf0b3127de5268a4f0ade29424f9c97f132227b62b689a493d725841b289328fdf03643f7496392c624d24f4c57314f1276e07786ba93af1b6c8bc49d5860e0c2401a49bf861a26fa4e9c0591d0927464ea89f30ada27924e6c1f102d9270627e888e937f0c3c01a49bd89b2138a16fc2cb05bd24be03290b09107220c49c450f90a61fcc28790f109de2c82482c10b066123be35c835491cb3ea42bd48d7a292296a46ac8d515262aa42b68abc91ab2a2c2b8856f151922f62b88a7a91470c5435d48a18cde1bc2447c5a10b25221617e82fb1479220e55a896686c714142ca435f86c60d7a1e0c66f1f090d7e1af894086c72b5c1b143bf877e0f0242cc6ff160d202e25886f08fef1b5c31347f59d120c6a190c22f06421e2414a46dd85263ad231ec22f1259179e20584608a27190431e897c865f214c37142f985f623da08ec4f11209045e1e986f6822b0be408a811716922d341cf811d0d7e1bfc46b8b4b15b60f0c5a2912f19fe05c40c18af50d661b4c5a38b3708fe0e3c59385d104ce13cc4474117822a0be408b870116b505f610b8dd0822f1c0417c8115073e047435f8117146e280438283c315b62d740c18b45225e33fc59f8aff0da61b545ac847f166229c42e882fb158d045e08e82f9022a0e7c1828117065e36dc0be81830bce280217cc5130d661fdc28986b3225e202c38188590fea04742e782f90db9216628983050d6644bc502480b8a261acc89782f90fea144c1828a33110604723fac7f502390be617c85130d661fde897919085f31c0408e8d5d0a26) (ReplayFast.packedGroup 6 0x456c2ac855709be0b9c0ae856d170611d462e866509d2360c34b8e8f0c4d15b607d86c10d7e28342af8acf0d4e1aac2ab855909be1af437486e50c9e194c30f85b70b92307c27186951cee12f402f82b7180a28242b688fa8b9301cc35f85c9041207ec4c88b058ae6262a2e4c0fb120201cc43686c10d7e28342af8acf22b61a9c35585570ab2137c17385b70b921af4327861f0c12194c35683750666431458282530eee382c6ce871d1c1a2c2458fc0d902452c2634a8bce960b3d6461e4a5b8d2a30222e4c55f0d561a9c35f8acf0ab21af4327861f0c1201cc0ae86c116ce2dbc5c28b7901b20b2c2e48e7706ea017c1998b6d0246083c76e45b78a1a16da2e4c15d0d7e0dc41f788d706762dda2dbc6bf235e15cc4c842e78abe03dc35e86e90dca05ac6258ead1c6235fc3298c0b0036014c620850d22de23ea07dc0731202051c0a28c4b16ea00ec2db807301f608240fd807301f608240a3814516ea00ec2af86bd0d7e1b042e48871169a0b9c1218c0b11f624d2173c2b907ba0a2c1738c3301a6400403a45c990fe1c0450a40fb8d7e2b3c4388073028e05144808c4b16ea00ec2db80fb0abe2d3406385c901a63c4c61945c980e6051c0a28b7500761afc03a8723100a454c2ba45b796ea1af423784750c9e310c71b8c4081f703ec4ba85711349154e35e865281f715b403ec56f12fd01ce36080730d7e2832039c5c90a1a157c07b807d02ce05bc37386bd0dd21afc36080f901f6296c1ba83dd160a07248518fcd0aa616dc7e1809b16121544039840b088d01ce62d8bff16f2074c0394b098d7a1b044e88c0f17fe2de462a8e6f054a091c0688c2b186a085423782bb183e355c62f49d18d7a1afc21f45b78d7a1b0412189d3181d154e2af816721463f340f480eb0dd21b9c0e4887102de1b041ba806b0d7a2c241fe89d10dce1a9c35686e90d562c7c14d838f1bc216dc2c984db0aa52c2636083750d4e2c2437a49d1941215bc4e84a0994122672584cfcd01d63f6a582c1fb0b91296e07b855f00fa05bc1b881670266172452d856f155b1c245564a5b81ee157c03e816f06e2059c09985c911c22cba350c6a1063517262af80f700fa05bc8d785c9160a1afc3808a5a960b1afc1b891528b93157c07b807d02ce0ccc438816f0d820dd42e4806b0d4e1afc3558b051612154c2df8af4960b1c048d748fb91f61afc48f48fb8d7a1afc47d45c992022c148d786bd0b92300c829864e97f31afc5674b058abe03dc03e81670d7e1544584870116092cde068807480fb03dc03e8b370abe0d740b486bf0d822b3c5068133172b235c1b0899080fb01f459bc0f70dce1ba475681c903f523560ce88a683f71afc3608a0d01f2455c486857111cd01f648086bd00fa07ec6018ead0ca61a545c682290dd21afc3728bf9056e0a4c48f41fb80fa24040fd814b11aa312a0fdc8951202157c35386ab0aae3ab40fd8ba517ba03344de80d909422cda46ac07d045203dc37386bd0dd21b943608ead0ca607240fd814b11aa2e5a0fdc6e901ee1b9c75681c90d7a193c32986bf159e08a42af86a70dca1b0435585590aae187c22d81fb171223560ce8695056e229a0fdc68b1d5a46bc02380690d7e0364593874b0ea237f43c980ff171607e40fd819d011207b446a8b911b8630f41728b9480fb01f47188c0b02962f2406c8b270e9637f47568b8f0082067407f51a78f96200203ec55f0d4e1afc3558bfb17e6052c028807d234d46ce34a8652a35f1afc4c551ad80be091c0198444a3573a7c6e851a98966135427251a78ab22b3a61ec2cb057a30f28d2c20f057a09428cbc72b218d239e56880f911cd38de30491750c3e016402f8c4d183a2e5c6059079019638da8c8c4bd087d463e74f8078a30b20148bec5750e0215da8aac4b7088d408e25e8f6c9c4f1cac04a4a2583b6290a50ac6c1144923ae35f86c115aa285407c88ea944b289435f8b0901f2240a5a6d15b229a1a9c3558e270191274636086bf141a1af44e8822f16332c648aa8b4c961f15c45874ae18d7a1afc569cae122aa2b4a332c6e70d7a1aa435f86e50116006c0168087011a02f48118665088a2aec2714b0f8ae62c3a8bcc0531ced45d635e86bf1ced459e8c780c903da428a8adc6a70d56079c0f1855694971c2452551598d4e1aac098855703ce059a8a6c6a70d5601ac037855893db15c44b94901920227b48a5c5710ade25d2499c93301f222b24f6c90113da25fa4c6c69705a61bda480c6bd0d7e26344c8864112e1225635f898890ff1afc3608901144603e458248678d7e1b0444a886701f221fa1c0c26907011fde32987f6a29319bc8a05147a2521a5a560c1e703c22b028a0c5db0cc144fe0f985c29e831afc1d58f40a2770bec7d851398c5e41a41a486baa26b15046c9506985b241a220cc4190b1a127a898c3c307f1443677e910d0b253b4e00f8ed2a23b168c21b8524884319c4210510f8da6170437c510b89ba3d6a545c1ed151544062cf859298f30184031806718f11e3e06982bb042200f414682e10f1e08ca878c215064d43b635f859d0de1425e37586ef05650bde02680a4853b0a7417b4ce58bb62d5265ad097196a066c67250b78cee181a858c3351ac1428e37486e70385425e0ce8cb49ac30b2412948ef8d6223ba6acc2d904b9355e268913a9a4f)))) (q (q (q (ReplayFast.packedGroup 6 0x240635386bf0d5615645678c6108e22dfa458cb8318c611bc63747718d5a1afc355857b11ca19947868f9a82731b041ba835f2002310c62084711bc62dd2025c0450d521a9c36082e905da012c1ba835f188245d46c1801f1869012e0258871008a1af435482e90cea20fc09c829b1d3a316c3308c2b18be364c62b8657135219044d9413990e222c403780450cea04e477a8b7882730ba4438883f0666011409c910917361dc40fd4139809611e40e58333008a14bc09c8fb3189e04923b8c04b08f20ba4438883f09ae01141458f2903d63ecc6278c8f1c1e2fb2025c8b1008a1af435486e90d7e0ba41768675051631745c19001087e45d474e8061094212b400f801b006e017c5d28c7318d6197c41f82b50196133414481cb0ee20f3c1668c52808b1aa41768675051640a4038806108ea11ac23b8c6f18c640041998045029e056c0b089011782300c06c811f1eca36745d2829b054a19846178c19204e020c108804b18d50116814847718e611ac63184d705da4004868847518de01c435386ad05d2428c4808357008a021c14d82a51fee3c346178c19180631c404182c72173134c43050a389ae151c097845d005a20fa022d02908ee2e9406582ed0d824004199846b18c6135c868803f00e21af435386ad0dd20ba433a890106ae428c15a8fdb1bba35e4022883ea1473a440f58e3b17e140a635486a70d5a1ba4176867520522e0c8008e311d5a22c431282b518c640742338c6f02c640c60a68358a0531b04176846920520dd41af8c4311622dd2814c47308d21aa435386ad0dd219d48148b7b18c2058c7188ead029a18941ac901d056940a6199887105d219d403788b1107e135c814812f008a10ac2315029970a1af4354829b054a2dc43308b6d0bd6409c5be86571351409e259919ca0031b041ba835f1895316e0e5852f1d3a3ab4152829b1856303c5bc8c5d010611e462f8c59058e151c2a08fb318b6313c52184d3177221840aa8bfe9fb700cc0109028991f00e406586bd0d7e10fc2508c8e9f671a9c5ec8bd51dde1bd2627c4790d7e3f6c7d98e9d18b215ec145874b0e56400436082ed189e3f6c1998fb306ea0d7c74e8c40a0031af435f8c5d087e3a7425088351749313e6ce87230ea220543dd874b0ed60a2c23c8fdb1f660a6c1528e9d1856303c62c803d0422150474c823518be316c068863716862ffc0f28c4e9fb736743918ee29f6702e4037867517363bd62158d82808b072c29788b1120204940228ba508ee2d8a480cb6708ee2f72022c045083e22c476a80978ea220543a5872b018a02e403786e705d219d4145868b0942131404b88350892104c05680af019a2e14304868316d619547b481e11ffd22c635486a70dd20ba433a828b1c623ab46bf804f056a006c01080531dba22c45cd8bb9107e3cd46bc81310c4e24045ea8f9518b20ccc0af8f6517fd22c614582e91afe013c33a86e91d5a38c415a801b00423b742398d7f0042006c0278ead0d521a9c41f8f351af2072c09886271f2a0ccc4548ba1177a456c5ec8f65180122a66bf80211af214bc01b801d009e3ab471886e70d7a1a9c35686e902c6057c1ab81c91daa3fe425088a9175e2e1c5d68bab0bd6066445848a98d822e2c77a872d01322e3c5cb831911513bd63a08e2314862f245e88efb17893b7675686a90d4e2e945e0883f1e6a35e409886270a5e2f747ca80fb066631bc7b2815f18053a7602c91748d0b0b1c3424e6f9b5207ac1c74e6583da16240c74e3781e2062a0d1c931034625a225ac4b50b0e40c2180c6c906012b6e1cc8ada8a2313bc2b28510996719dc71b488984d20234043808b011202446618cb308fe05cc4444e378b4610dc56b4ddd803600ac1234d75810e00a400d80890232054c0e24c3d8cf635d261ac25d0c4d307e35986b70c4912ae04884aa9813021c0459026979f174427988dc867f046c19f4b95993217ac6524b57833207fa597c08b01120e4e1cc8392955b212c74e906691b719dc46d4a6d806600c418a4a1d8cee17fa50dc5a5142b0e9454c49658b4610dc85c8b528a0700c42818efd1f66164a4a4c209021a3f0a49ac08b011a3bd247dc5d904722d4a475c5b91d7101ce2b4807291cf1c0437f8a6c91c30d74360835f02663ab40b2470d85361c3244ece651069225e2ab84df0ab1225635f857a90cf1c044fd45b781b207740904365932a0d944b241fb8d4e1bda07dc07310ce03ec0fd85b690ff1afc4c886bf12921afc360893483f703dc2af887f112a0d7444b86bf0d8228340fd8b94912f1ab41e38f9a912b456c105487f86ba1b9c35386ad0dd21b043558b5704120d7c0998f9b1bba22e42ac82d909be459a433c55f0d56453443388971139172635f86c122d228722dbc073112a16dc104887f0ade28522dbc89511c22ab4597456d8b223632173ce7d05c903ee2b680fb00e624042af86a70d7e1b04355886d159e28348ad85590aae137c17385b70d7e1b0450686bd0c9e187c2e488eb0e02239a2e4c55f0d7e2b3c3328b4d0d821ab4104837507ae43122dbc90100e603ec2af886d0d821afc5068acf22b61a9c35585570ab2137c17386a70abe1aac35f8acf0aae156426f915b0dca199427486970d4e1ab43608ff707ee3a3c50d456d81f601cc480855f0d521a9c35f86e50d821aac4368acf141a) (ReplayFast.packedGroup 6 0x2e5c61f8c1d01960cec5804139989e19d4374802704520ad403081290d4e0bb41458139170e032c4208fbd1786065438e8199175a451437a4199832a01fc0cc8bab1ff22edc0e882cd0e623dd42698bbb21d22efa09ccc4f0cea1ba40138229056a1b9c176828b13d6296c09c81c9009504e636082ed06ea1a5404586a90d4e1ba4174867502c2051c5a68139107e18944d4893317ba31bc631853501f504e634a86a90d4e1ab4374867503c2079483f813922a226a432f8d930c49296e5cb8841032a012a385c05f088d12760258bb8804f296c38582990cea30d435e86c10e16377452d8bed05d2313c5c78027174e134c2688ba321963da2013cc4f171e02bc176812917da1c2c52d82991fb60a2c24e9021108212840ca8027228a2e4c63684d318d12e4e26684a318bd2e3e52d870b17da2e3c3548695174a1af43608ddd0d4e0ba45c9883f0c4a404c4994b938d4e079437b4b8f8516032c8108a5b0e160a647ed86bd0d82377403086a905d219d42508b8f17262e6c34a8083007e2e943308ba723420b1c5cf840700ea1c743e587311fa2072c41f8b9c971f128452d870b05323f6c094828b0d1612740138b8f094630ac62f803900ea1c743ed8684971f1afc3608841032a445c0258bba804f1b9c35f86c10d56009c0ca8840893b0a6435486750cc1009e24c8adf093a0314013818b0b291c2e52d8bed00c21ba417482ed0cea0a2c15a8b8f011601fc0658039189e01d481088410e3a065438591451836303c60b84a309a6304c26a8ea91792077439882cd0596303460281e500da3f925f1c0550231012e35f86c100952a0e02c86bd0d7e2fc252dcbe3054a0a6c6038bed0d520ba416e867514b61c2c022866118360b1c5418c1109a23862541c2a50536301c04386e70d5a1ba43558a8297c70a9414d8c07010e2fb437386a90d5a1ba435582e905ba19d405680af14b601143308c1b185e3864541c06f09ae20fc8138f691fee07847378c130b26305c6068a8317c538666078c1b18321a2c60884051fa2183485087d2985f1af435f919097db0ba41768bed01a2032c5f98e5b1719300e02e811897e310348aa4bed8d2a1aa4353867517da189c312806d09ae2f7c05c842a97db1a5402282e917da404c12f8c19183600cc79a8c110c1a25e25f6c70b0d2a011417482ed17da396c14c8fdb1e6a24cc62e900118e630946178c6306661014268884d0c263862499c93312f12fb660c8c1b180a183c4bc470b8d7a1afc385843e97bf1af437486c10cea3e347488901810e377415a470b8d2a011433a828b094212f461a829920422e3a094c6bd0d820bb416e801d01ae449c480812901c60394385837502a6040c1998bdf17922f8c5f981d51c1e03446ce872314b6011460c8fbd202e2e3c60784bd01452f7e018801d0d7a1afc2228901007a1b04176870b06ea0ccc094815301ca038c35e912717be2fc45f64bdf81a21a545ef4bf18d820bb43858375066604a407280e317e224025ffc2dd16112fc635e901b007a3a6438e87490d2a2f747078bf097db2fb471d8bd48e170bb43858695008a27ae36089eb12fd2f7e35e8bf31806406c5ff470b8252240400e802300521c2c7c68bdf01a2032c5fd8b9709c206dc0514bdf8252038c5e8890105da1b0435e912718161c2c5ef8bfb00e2035c35f816d1e661c743a490de97bf040c105470b818a04a40718bd101ca2fa436086bd224e302c4808023005200bc37386ab05d22f7c0f98ff7189216545fd80d11f363104799870b0e3a083c3a48c1d1c1e0ccc72c4f9b80620074854470b9202008c01482e9005e04a407186c10d7a449c60580e517d22f7c7fb8bfb01a22f440ea8081007a018406b80311e661c7439187490e163bd486c8121080e0664621852f188a2e5c2328dad05363392799cc4f20ad3bd60ea8d9d0e9e1da40908f3302f12f7e5e886a70d5a0d5c61f825d183a225e1078f388253240403886c10d7a449c06b86ad0d560bb444b81cb025203d40f0816506ea0ccc5ef8baf17922fcc01d8e2b191f0344632cd9d0d2a1c8c022807497bf0ba401788970d5a1aac09480f503d61a9c36082ed120201c40f0816506ea0d6c12f8609066607b406b803d0d2a01145ef871d00f12f7e0e58da50e921f6c7158bdf17a62d0c5ed4897912e0ba401180290d4e1afc355883f1c2215ec096855c912f225c48080710d821af489380d705da305401e8c21066604ac0b58bd9184e316e7158c579b3a1c8c629c079189f1a540224c27866602c405581db1bfe31441a08c2298431b041ba835f188d225e4808071004600a435386ab0abe2fe48ac812d112e3e32575ca8f01f5240600e8d7f12012a3e54791af0aca2692547c6bf0ac215a44c849339266183c3088c649267309c3068c2092030bb434a80451201025e04b8b6292031a545c186c10d7a449c5b6801d00621afc2228b790bd62a3c3818aea91cb2b3c5bf48b18d820dd41af8b7482731a9c356812f06b5012e4998970808b0bb4022804b02721aa435386ad0dd219d431288b118ba3154236847118b22de40b18ead029a26a41ac48b18d52012c353862505da011409c86bd0dd21afc33a90ab087e378c27084bd135230d40458e91025e1a9c35686bf0d560d6c78688e5120222c261ac6bd0dd21afc15a8fdb0ec126a680e90130569)) (q (ReplayFast.packedGroup 6 0x7144588133112a0d0e1768019116204cc35f88e4838b04e436082ed027e05340a581c5177a2ed41af813317f1071609c82ed029a052c03586c1038a0d7c0978bdf0d4e09ae26c86f480e71afc07d80730ac226420e2caeb188d04e6176828b027209ac0e2834302c60de47b2815906c90de635386ad0d820d641af8bd086cb1a9c35686c102c60d641af8bb486871a9c35686c102c60d641af8b96838b09ac09c82ed051607141a1435b8a6a04921a1c6a70d5a30840fd815706b1071635381c50d5615645fc426b838a04e400c86a70d5a0bb414588b116ce2dec5b18359039e3d945b2815b16fe14d409287530faa1a5402290031709071609c80190dce1a9c35686e90d7e1b04176828b038a0dd41ad826b16ce2d8c7b28b651aea056c5bf806f0d521a9c35586951e1a2e0c3138b8511722e0430785330b8a2ca2135c6a70d521a5426b86271afe080e010845e83f72e845ec8f651779071600c86a70d5a1b04176828b06b20d7c4588b9717a23d9478d8bb48273006435386ad05da071409c86ad0536021c00c86a70d820ba4176837506b620fc0f58ead16ce2dc470d8b68838b1a5402280191d5a1a9c354862b12662e0a09cc35901373ab445840278c5e193a00cc6950136034409c86c105da0dd40e2834306820ccc00c829b004e04a402290570e3a1d2470581fb1bfe0b2c74a8c3083f71afc3608bcb023e383c5d88be5035a2f8a04dc1390d820bb41ba81c50682026c19980190536009c01e8bf717ea3a54705871d18a5071604d86c105da04e41ba8333004e00f40fd814f02b607145fe8bad178e076c06c8c5a838b04e40fd814f05ba0714584820302721b0417681fb029e07145e982c503a20344013821101061ab4353837506b601b400c803d051601145ee90570e3a1c7c6f7877d0ed6131c135823517be2f142f581ed17aa2f6c54184cb17ad071606880270406084404186ad0d4e1b04176813906ea07ec0a7835b00da056c199835d007a0a2c0e78365176e07141628bab0d2a01145e090570e3a1c7c430877d0e921dac2638e5f1c560494119823517be0de40708e530bd207b43ca8bbf0a721c621b2c0d1004e1b04176813906ea0ccc01e8c65023d080e36082ed02720dd40fd814f02b6026c19980190536009c01e8bcd17662fdc647811e83f7026c36082ed02720dd419980190536009c01e807102521afc101836502ce2f8c0d681fb003201c436082ed0272026c013829b06ea080c1b281670d7e04a45f181ad06660a2c108875b01a217223adcbfd178e06645f045c9803201c436082ed0272026c013829b06ea080c1b281670d7e04a45f181ad066600f42e48bd31c762faa2e4c0270422006403886c105da04e404d81670d7e04a45f181ad06ea0ccc14585c917b22fbc0ccc1991c1d17260138211003201c4360809b02ce1afc0948be3035a00f414585c9178a09ac3c0872100ea2ffc02245c983a2009c36082ed02720dd4199803d151e31940924365866605041a28bad17662edc5d880d1058a37fa101c09b0d820bb409c83750666006414d802700e203dc0b3834515d630046168c2301a20b0c6ff41c584220ccc707874b0ea239046fb826b0405026e09c86c105da051c0b0815306ea0ccc00c829b004e0a2c04d8bbd17662ea45478211038a06540d38bab1c1e39cc3a8837b1bee080e5db83411d2a2ec20e2d125229e072c0f28bab024a2edc0ccc74b1c8209aa04dc1390d820bb40a3816106ea0ccc00c829b004e00f4030828b15d630b45ec8083042203646138e2b0e963904387809b224a453c0f28bef04d6314204dc40305361af435486bf0cea026c04f844718b210142038c6118ce19848ce41398d821afc09480190332071414d802705da0a2c101835f06ca05240f18133041606540d38139185a2ef45f782111bf23bec3a1876e86cb1b041af86bf038a021c03886a70d5a05ac1ab835903ca3a3c35386bf036215ea101c6c10d7e04a400c8199038a0a6c04380270d5a0ba4176828b185208445da8365032a069c1018da917d22bac06d8c470292172461f826b0eb63c3a2e4cbd117d230a435386ad0d160f6c19983591c1e3a3c3a884c70dea205462684dd0d0a31121b2c6c10d7e04a400c8199038a2ed4025c695008a012a0e2c1b717c506660cc8bfb01a2009c00c829b1852084401e828b1d321c7c3b5823506ca27440e28c4086cb071425e8c40838b17ac34a8c4a8333006403881290d7e1b04176819917c605bc470857a83330bb4360835f0666220c0138019007a01c40ca8199038a05940d6836517c22f1c62b8e0e86cb00f41b28bc5039a44da1b2c1cf226d07ee5f38bcd17ee034471d41c58d7e04cc2bd4199832a0bb4360802706be006414d8087007a01c435682e9145205b46d4806b025e04cc09c8c011e6231447088f3e82732a3c1b285c88033313c33a86e9004e08a415a808b02521a9c35f86c105d20bb414581390332071408c801903f62c0678686f494b7134c39849eb8e0226720e2c03d0dce1ba43608195038a21045c6869501a201d438e874913d62e640e88f31172e0dd40ad814106662e845c48a8f024927ae5d38ba501161aa435381eb071a20fc79f8625173a3aac30688728333022c35f815502a604f40cc8e39032a21045d08b4d159d066635386ad0d820d5c1af8f9517a2) (ReplayFast.packedGroup 6 0x14bc1658613173640140d68ca9194a2e7e26a90da97371f443e98d9d1bee048400882509733187c7e7845e972701a40644b9186660d3c7078c92971f3a7c03d42c581060b143e74133971231d405780b5098e04cc5c08333170e2094692845d194a182436c8f3d007e0d3488f8c9a971b0af41618c9f1d2232725c5cf3d1af12e26099908b17032a0c65342ab85563f5a5bec3df03b632841a28c9296ef073c0a68c9296d30d3c64d4b638c2632c25a6c3e704012c260a68caa95c305246554ad9851a327254bc13b1925249664e8c99193e0ab41468924951f0b046584a8389a232c2514cca313a30f7c1dc49cfa0f60d4a2e4ccb10b92051464989cf193e057465089d11936057c65584d11bc6329483d87d11b3a28a4199833719460b644584a29824604947ec81db03ba02246518cad05b23a124e8c2c109a2184c19c82530eee1dec6ce87d5215a048a4e7c5c909a2378c652815f195641ec3e887d31b3a37dc0ae8ca1139e326c1658613067209540088122939f273c1998384939f418c0928c95039607740448e8f1267136465645c98b9214d449949a982ba32824b5cde9042a2d62499c15f1955239614682e291c3195c7e987870f7a1a12458d0831afd0e161c28d7e9153137420c4895a2a20e343b8ce0f1929163e04190ae85d3017c5c381cb03a607440e781cd195a328c6498c9509b2150c035808901d6170c7e686f30b1e0d2c6ca82e88edf094c6cd8e0b0002354a3adc61309a238f47248453002a41da315c4ad152d153e06a81d30a9d17ae2568ca48bd319cc34b45c9828a324a2aec5911b591526055860f1c7e1dec3de855d0cae1524654455d8d1a183c15e86808a9f1a3430782bd0a9e020c040800d193a32546d58251071a0b5c145877b050a1ef432a86828a9f0af4032824b0e7243bc6f8820d0426205464c828b193a1a0c6d98fc71b7e19541c489ce8a93072c05984db00de1a3430782bd1fca32741098e3f1b561dec705828d0f7a1c7464c86830caa46742568ca51eba38c463a453983be075c65685911929127658389b486f301ec63a43659d16324a1afc39f21f50d663c687db0d0d0d0e0b8834318ea0534655846706a7378c6524343829e07bc5c3807108de11ac2388cab194a32bc0a4854309b23d342e1801d006203b407786f30d7617d422184ad1df9053e0a5814f18ea11bc65542e9855600d2119c2130466096683b8ca68467084c1658251038f18248388d7c835b184c20284d108ad0666108828d0466397c7ce8e5082730e0c1d58dbe825304347dc409b84d6032204bccb519a101ce2a2853f0d75012e2a4854f1bbd01160d786f080330064022804b16d6025c0a98161028e2d945bf8b6701f614d42998b7b170201bc03940978096006404b8b7f008a2dac1748871169a2fe204bc04b00320bb40228b6b11621a9c356814906b20d5c03681e517be1a9c356814906b201b426b87708097011436082ed00960dd41af8bfb012e057c610409785da1b04025835f06ea01145fd814517a23c6c5da806901f614d42998c43189201ce0f3807280973c6c022804b02ba058c5d68aeb1801012e022804b17f6025c0af8c46812f3c6c0258bb5008a2fec03480fb028a01145fd86a70d5a2f441ab85350a6607946218c4900e7137c5ef404b9e36011436082ed0096025c0a28bad00e6300204bc04b05da3c6c03481290dce1a9c35686e905d219d40b4835906ae025c0f28bdf1d5a0ad410581c7071a37842dd8f3e80970ccc78d804502521a9c356867502be05345e3835906ae025c7568bf3175a1b9c37482b503923fe45f08b8b1c1e3b3477d404580320bb4022833311623c6c176804506661b041af837503ee1b9c3748bb501360724025409b85da011419980190135025e02881c4808b066409c80190d521a9c17482ed0d2a011404b862504c605341a7834517062e145bd8b7716ea183408fc3e112d5025e2a3908b214622c2022c199027207dc353811f0dee01b426b8bdf008a38c473480970389011603684d717be072c05c8695008a006437386e905d219d414581ad003e008412e8341012e378c026815903920ad476e88a90939025e0108d790a5e00dc0e5801916ce0594092805500ba025c76a41ad8d7a35fc8ba8b8316da40645bc411f8d2a01140cc813900da006435486a70d5a1ba435582e90cea189480989a9203a097c1318087003e083408f83571e1a15746bf8b83170a2d9c5bd8b810c1a14dc56c411f82c6056c5b38b7b18f22db45b88b65008e020c06c811f0e961c3c202840916f22a0c5be4199827207dc0cc81ad03f6096434a806d02521aa417482ed184204bc4388bdf107e0d4c7e742598d7e45ac46b41fb9e3605a20d6c1f7068605b20ccc13903ee006409486bd0dd21b04176867506ea0d141a081fb16ce059c5bb90f116da066467f89a883331afc360828b05362f8c5b881ad042206645b441fb8d820bb41ba81390d521ba433a815703f62ef434a8de3008a2f045dc8ead135209647cb8baf0bd62b820fdc1570d820bb409c8375068a0a2c5758ead03f5071635e86c1042a091a09cc1f700320a2c09c8b6f038a055c0a58bb117963d947568b90838b0bb400c8b6f038a308c35386ad0d8230741af8359027e2ec4039c0731105071635386ad0d82058c60e903106bd04e600c82ed0272))) (q (q (ReplayFast.packedGroup 6 0xafc650832d07ce049417287930ea10afe65882c1049a325c19981cb0682328c1f1885d0f6a1e32025c35b1962324c02582bf194d012e0618ea50c3e097a000cc930396030c63a821f01a20004655804b024a3674391807b1d3211e4237803d195e329c83a8c98843f325c0f28ca303ce32b40f08c950186087c12f825d0c120ccc6588e0f09a60b343a887350f7620540698860843f325c0f28ca303c2325410f821d193a0e5c1bd82070443256c3848956800332c463a80d1039627443ba88b10002000c01e871719320b041638221193e251464e48b18eea03440e588b11d32002c80a48b180c2072c06887751c76385c64a82cd03d6328a025cc75018632ac2998535195a329c0f681e70096325464b8caf1962034483a87751c7600f464c432d994214bc4588ca70a6e32b40f98ca3065a2e9a458c0c51137226c6bf435b818622c215fc4d10666093464b80c31c6232641ad8ca3137e0afc06a8ca1193e0dc4740404b83e207cc0f38c930096325a56cc8130fa1274626884d3099a329c6569135195121865a18c9e88ab14dc22a47758666030c12e8f95042a327464c8083058e21843ba8ea518e921861998f95193a0b1c04180c304ba085464c801f04c635fc63a804b10c232bc268861f194d26fe0e582cd09a226a429b8cad03da32547ec80810e2d26a659c8e25010610660078c9d08ae182480e4221809632bc63a80d10186085489990752012329c3048cb109a234d4652805f0bf62d62025c04b196107d673f8c98809731d4068804b192a07b437d411b85320bc2025c9d1039631d4040804b194e18342688e82809707dc08d817103ea02044e880c518ea2e1c4d480330442085410e804b1932119431188611bbe133420c8ca8935303744e880c318ea1cd42668ca9137e26a2563c68d05c926fe20981cb018a030c05f887118ea2e1c8998333202e329402f8d83149a26fc31089d793ae117239ac0dd0102072c061873493a3030c63a80ad058e0b341608c9d1946327c10e81ef03d6324c64a89451353326401e8e3b12d30ccc12e49459bd20f3c7f8493180c20b2c307891d8496246e39880051aa51526037887101923f9416c82d3193a326c64f8083042617ac0698549210121ae3068471231e11523bac1e503e6325c85c8cac883316347f484188c0735fc63a442b83de04ea1a4c2d104be35fc1688caf10e201b402880530fe20d241b882f5220610aa1a4c053194a01445ca80210c12324c1268c97175a0b444388333170e05a44bb8469194e20fc6bc8621196214bc2a08073024a32b41a4875119461eec40a8b4288db0d141a7824d08d917261658cb086d70cb4651824d192e073c034835b19360dac3bb877b1b3a1ef40928e2b0a6e3f6465681ed09b236246588b8d0d16424a1b5c20f20ee32c21adc2d9049a325c0e78f211bc635fc7428ca5003e32b4202825f0a6e1824871812486a70b346584337866e083c164824f0eee39246ce87cf001638aa196c337049a325c1f081cf057e326c10782c90eea093a15fc353066e093464b83e1075e08a40e7811b06ba107c1ad832d158e0dac2368c9f07fe0afc2e486050cf219ac48d8dbd15b1172664f893110d6019c4b4822f15063882236c2d11d021a547e283a307f50dae20f8229195e180c234901886b70d74126838507fe2512126c15d049a32bc1b58ca702be32ac23685c9123a328c650835b028a324c19b894686b70ccc1b58ca7049a32bc0af8cab1bc63294202846d0b92247465181451926076c1ad87530faa3f44658436b828a172448e8ca3049a32bc4388c93178632b40f3815f09be32ac7478c9f13520574650833706d526a62e4806903ce21c40648e8f193e0ae448e8ca313521e8c6d281db066e27425e1c5ab1786135c2e4824d195e21c40348e8f1c06378c76a8e31172a42dc4924bc38b9224740618ea504be188c37e45c9993632c41268caf0c1e0b2c0af814502ba32ac6498ca10dc20ce4129877b1052378c3078ca508e6191c7188b9486d70f7c1b5424d8b92093464d8bbfa0e22e62126c24d194635fc0a280211926076c65881991af124766bf801f05b2097c48e8caf0c3e17262e48ca6923b0b6400f825f00a632940288631123a2e543f88ca708d225da48ec06903ca21c416c8ea2849b135c126476b88ee117c2058ca4849b01a48268c9d058638c464c820f049a057c6f18d7f028a05746558ca50036008401b8c9319423fdc19c8c9f055a093c658828d0ee632dc48e876b08ba08d47d38427123d17ae3078cb084ab182416a8c9d05a2327c65880630572031c80582c5102a38f434386890d161a3432b8caf1952187c6538457080a17ac272400d83b6018c19d800d0f9e3914724801104a90036005800d1dbd2eee041821321012ee615c82d105a6326c651821306762ede12a8e0520c52ece65880c709a2134c2668ca7195a32a45d98ce509d12ece2dc8dac85bf133416f4bb1855a0a3448e4bad839e07445d5cc93069e328a4edc34f027603b44ed480f858e32c22d9c80f0b652a5e2978537152d2e8e0928c92838f3c8c65041998a5e0b2c5d18ca709ae06640e38ba8833301a43b987771c821dac6ce812502420ce419d800301ba3f6465180891c6207ac7f28c99019232741698199193d2ea683c8ba79c62326200ac013002a048470282509747) (ReplayFast.packedGroup 6 0x2d412e825f053b3d6c334866f053a0ef414040b58b920ae4017825d0eea0b1c64e865d0582327c1668ca306a6329c2e480b5015a0ae40178b87061e0d4435d850504be1824312883b06d631d241dcd35101f35ec652435399620ae42e4802f04ba0d4c65484db0eea0b1c64e865d00622e1c18789d686a71dd42e482b9005e11f41a98ca3101e32c41638c9d1b7e19bc7ad825e901f20ec2e4834f061e00c440784d7193a0e3407a850108b920ee2e482b90f6b00bc12e47758b920ae4017825d0b9232c41638c9d22a20b341e88ca28e6b3d9c64945c98b92326a2a6c6f50d5e197a186c033170e1cd418689d90a9a35e239ac5df005e00045c3813b20ba116c36b8ddf1e26189a322c2cb0a6e184c5db463980c601945b48c928c5b13442668ca71952023441f41f5a01207d2196c2cf06590dae6588de3194a38c464c869506d6326c107862d1b02329a316c00b195a2cc483b8cab0ef605343ea8c930a6e06b21b5ccb1001632b42698d7f004238c464c86951f120e145cc833308da0dc46538c9306d632821f1c44b0c521a5464d8609049a31d41f18ca11b0e3fd4167828b2292327440e86390cae32943158ca887c711bc2688007216241e471f8ca319323274169832c800f1dec70587d50e3a114c003807887c3195c344435b993a083408fc2c71465002e1618ca7049a325c26c835b19562ddc274811f049a325c34a8c9f01aa32c416084d11c623264345806700d200040058c9b1c063274041828d1be1002e34a8c9f19620b047188c9907c2002a08fc4d906b632ac27482c3194e093464b8069000232bc43880c9196218341f18c9f02c63a3c78682eb194218a408f8ca287c7136427489bd0ce60b7434b435b89b20b0c65380011c6232641ad8c9f1bc63c846528e8f080a119c64d8cc719610d6e6f1835a87c3093464b83e7041e035483b8e490f224384172435b8586329c652846705ba38c464c84d900d200041ad8e03176232721adccb719610b0e83884df14420b0c64d861f06b50ee600082b917250d6e657887100d200046f18e311c063a3c3f88b9512490cde19d91151ac10b0e26f845d0aa204bc65841999bee417a097c24d192e324c0e78198809701d400384528017058c6504001809631d40008c9b025e002c5d48cb08017002c657804b18ea000464d9071058504be0258c75049a325c0008c9b03961ddc6ce87b9066e324c0978cab02c6328477b8339192a07ac65182c907c20ee2097c77b001632bc0258c750002326c6f18d7f025e00841614337801632bc0008c9b018a0d6c65583370c121844653813108c50d6e025814d18e90cde3bd804b18ea378c097c04b18ea38c4414800b195e32945ca84730c8a1a2c09742c38c1218446be8ca6825f0314274400b809631d41268c970002326c0978c9f057a0354005412f818a3c4a005c00119360d6c656821f025e02040058c9503d207ac6498ca305860cec19b435b86b607c4649435b83da32540f98ca30002326c19d8e63066f381465180011936012c63a8e3122263262097c04b18ea38c464c8001193601940e580b70e7236746fb8337192604bc65681f303da328c7318c94866f000464d81ef1946052c6508335216904be0258c751c6232641268c970002326c03281cb05863f640f58ca3066e04bc59f42c3809631d40008c9b039638ac0908339025f14cc65081631955012e0008c9b00ca072c0978caf0096328c0f281ef03d607cc64b8c93192a3f6465680d101020d6c653821f0586367477b883d194214bc7ac9109193e329415e8349807e385a161c12f195e012c65181f3195a07ac0f28c9701a2087c64a80810002326c03281cb0e4639fc64c80b70002326c06182c3057a0d221adc04b194607ac64a808103ca325c06881f3195a07bc6498fd9025e32bc0008c9b0396030c267853721b224bc5008d9d193e0b0c3918c9d1cfe0cb464c404b825e32bc06283e30096324c0f18c9701a207a464a808103e232b406284e90002326c164806503961a2c42e8cb114b61e32025c00119360cec0978caf018a0d6c0258c9710760f8e7898c9e86b71d446fb800119360cec0978caf0396030c31691131d2a034c64c8349993a327c196c2991ce904be0008c9b065a034464b81e303c207946498c9519460cec0258f390ea236740028df70e4604bc3048d60865b0d240008c9b03960d6c653861108e23e141648ca3065a380403d435b86b632a4042800119360d240e5893119610d6e209800119360d6c31880c501862e1c2248d931b4218241f18ca5007e11dc03a871d1c1638fc64e87351b5a3ffc27e81890ee3403c14447358bb6189a1f1c4ad1f050d261a48cb086b7000464d81cb03e207cc649862d19450d2605780b50002326c0e584d3195a07c40f9836519450d0606a80d3192e093463a432d839607bc0f581f319263f6486b8cac857f0b04563413581a639fa097c07908ee11c46528d83194d012e0f181e10ee2324a000c001009631d4097835a8097012c00081e3192e034403081f1195a07bc65181cb1d321c8409a8f95193a0b1410fc4d3196104d609780008097000406180bf01722e1c01e803f1932329410a825f04ba1b641a68135055500066498cb1009631d40008775043d012e0258caf06b60ccc1268c971962324c0e58ea50692327c06a82c10d1a)) (q (ReplayFast.packedGroup 6 0x12c6498063005e187c72c8f9504ba32c46578c9f193a0b6434683411946076c096900b07621e4c7cf434386860d44651434385be048c199804b192600c4017833b19363e541a1825c86a3131c16f8031004600a400080c91fca0d0e5d98d78849f012c64980230052000412742df80623cd2127cf0d19463a3c19d8c9a8247135c00e8603049e327c018845d0a0214bc22f804b1926035c0918541195a07740938d9d068218240258c93016a2e1c5928c9b06a203c46588c9509a62c82091c24f193e0d04018845f0c12117405a8cab024636743918b251936187c7688cae8247012c64980d70a5e048a127c04b1926035c018824f05a20b4c1678c9b1946327422e845f0a5e182482d82599c0a417a127c029026f000441f412d8106012c64980b501ae00040ed812d193e04dc64d82d103f21c5c3168cb083f30b440178968826f012c64981db0106018c05a833b049e131c26f80b7195a32c43dc9064825b012c64981db00c602d406b8031025a326c19d8137098e137c8058cad04b232c2096c12d192a03cc078804b1926076c031802f170e0d440fc80c7098e137c132900b195a32c419982598f7641920fccb87025a325407880f306a20964654808303f213346584259825a325407980f1006200bc5c384db04b2326c1a884650a5e053c0258c9303b602d406b8e5d20b5096626d824f8096324c0ed80b501ae00c419d8137826e1edc1dd41379c4639240938ebf20bd04b60258c9303b60ebc13380d702e204b40bd857d049e04dc12c8ca91b5a19543a6425981ae012c64981db025a05ec05a80830afa093c09b8c9b0676084c018825908ca14bc72290630902395212cc60905be32c2127c4df09b632b42bf8ca8826f020c05a804b1926076c031826702e204dc8058815196207e430486210c3e3f846578ca90d1a195c34141f98096324c0ed80b501ae00c401784650a5e39140a7c33304c104de2638cb109a613346568ca91cc23f8435b8dae825b012c64981db04ce020c03180b500621d3c05b84c7025a117c263803117661172096c4c7004600a400080c881df0cec127404b9962012c0778c9f059e0b4464e8c9b025a1dcc09b86091c7d04de0968773009603bc64f82d119360b3c64e821304b2012c0778c9f01d60b4c07680c7006211946d78f78825b03ac64a804b01de327c1698ca3059e32741bd82d11936084c1a180c7016a035c0188e410eae09c40bd86550cae15f424f8ca881df012c06380ef01da00c40178b87025a326c0a78ca706a2119409b8260829f03ac64a804b025a326c16c8ca305aa32741bd83430682020405a8aed18ea018426880b70f72053c65083df076d053e0758c950686020405a802f068a0984304814f0e2504b61a083430096031c0758c95010200c40fc8cad09a604b463a83e3194e3c041a0835287c70d043098353a1de2e9a096c34300ca03ac64a8081016a1ce46fb812d194e246c83b412d8096031c096423388f232aa096c031025a11720fcc03103f213447768ca683f301941a08343009603ac64a808101de03b405a80310e7237dc0fc8ca3068601940758c95010202d43e7804b018e00c47708ca70c261d6c883814f194107e606382d7193a084c119907718ea07e465343438096031c0758c9501de03b405a8031015602cc0ec81cd03ae32b464b8ca3049a0b646588c75193607e46538d5708de2b820fcc001170e15242a88caf0c2e1192025c0290046000402580c8825702dc40985b4809704ac0258c9d098e0d4c64d80eb192a02d426b84d9194e32c4656861303b2163a095c353193603ac64a80ef1962135c26c84d5194e32b42cd8ca90c2615fc0958c7501a6034464f8c97029232ac29883e3025a2c8a095cc9509aa32a426c8cad0afe135c658824d192e035464f812b06d618a2095cc9b09ae329c3098998809703ac64a804b03b224ca025c4d501d6325404080b5098e0d4c64d8065016e1d3c65887cf1c7a012c65180d7005e32a40fc828906ee419c65684df194e184c204845302560d0a0fccca9098e020405a80650e761f9432a8f9903f215fc49941f9898e00c400e8489090e101c25084431949012e0758c9503ae0ebc1a98c9b01da02d406b8023005200bc0008cb10096032426b84d909aa329c6568ca90c2615fc2e48531195607e441c87e11d5e215432a8505193907e626c8cad09aa32a42bf80af0e9e204c0bc85b103f21dd60a48c968b93401456c884e809732c42e4812d01d6325404080b503ae0d4c64d80650f061ce440a8031009632b43ba861308c2329a3bac0b51d5e19543ba404b86a6326c0758c950102075c3c180311e5a329c309804b220e3282025c3531936184c03280eb192a020405a81d70f9e1c8471e814b029e012c63a478381da03ac26984d1099a32b46538ca91b5e0db22e4c6d10b911dd60758c9503ae0ebc1a98c9b01da02d40178505193a1dd42c745c9996203ac64a81d7075e0d4c64d8065010203bc07680b501ae00c40178b870d76176c2828c9d04260dec2e482710cae32a43ba80b70e9e05ec2be8d910df91dd607680eb0062134c2688cad194e36bc6bc45c9810202d406b87831c821d3c399817b09a213342be8ca71b5a32a2282c28920fe0a0a1a9c12b0f690d4631086230d7502d665887750b920ae401782cd058e0b046518c9d193e) (ReplayFast.packedGroup 6 0x3264123812d194906066498341193e0b4464d82d319460cec658860f059e327471f8e0b0e3a1ddc6ce80ab066e38ac297800300f211dc8848ca4825b0c346c14127800221c4658883f0192329c26a80f5081232a2025c00105b2012c64e8127194e187c12f802b107d012e16c8749099a11f410e804b193e3e5480e8333069e0a7444a8c928097087404582d9010a003c16e8341009640246b4834f0c72324c39881d5192a3fe41c68fc702720a2433782b680970b6403687cb010a00045c386090c3e186430e8ca700ce102422b87310a5e276c649884b039e012c656412785b21f6c3be84cd0cae049c7e98c99025a4022093c4cd0f7e195c42a857d0fb6327c093812d8c121a22093c65705b21d243be800f000244a412f820d04e20ddc6f08b911929048e6f08c9481eb11c47e840b5800201b47018c9d0e3a1f6c4388e8f193e32c434684cd0d09008e0e98ffc801f048c6538a83001e32b4011812c80973da464b40238046071c64d8123194e012c64980b501ea049c6588613001a328c16b8c9d1c7e1dec3ea9005035a203c6544127818e008c0e38c9b001e32b40918ca70096324c06b80ab0682327c12782cf024e32c464e87510c26066207accb1030203d464a800f195a1644654857d0046071c64d8123194e012c64980b50c2600347498ca30cae0b5c64e4181818e008c0078cad0096324c06b80ab0682327c12782cf024e32c464e874b0fba0952011c1c71936003c6568123194e00042978023068204b464f80c7049e0b3c2e18cb1193a184c82f909f04a9008e0258c930a5e003c65680f5192a008c014824b039e076c64b8ca31ed2031c6c683c90302453a125c24b04b232c2125c1c71936099419982c51946048c6538b63038e326c07a8c950096324c03180b5005e163c1258c9d041e0e347e38fc919323fc414583dd1be6327a162c04b1926071c64d833b04cb32c40258c93016a035c38b82598246329c0e38c9b0c26003c65680f5192a00c4041808510ea327465484dd0b22127c32e90a4838f071c0078cad05aa32746588083016a0b4464f83410096324c03182d91946076c39d87e504aa031c06b80011d8e387a12ac0f5192a048c653857d0b22215465441f989ba15b20e3c00f195a04b6011802900023842007c02f038e326c00782d912d2071c64d800f05b200bc096400f838e326c0178ca303f2003c1a08c9f05a204b6096860904bd003e65182550246329c06b804b192607e46c587530faa388c0e38c9b03ba14dc07a8c9501e2018c05a802f1c8a0b140078c9d08ae0b5430482650daa0d5a12ac123194e035c0258c9303f2362c3a987d51c46071c64d81dd0a6e018c05a82551c8a0b1420c425581ea32540798b870682327c16883470c1204b20fcc1c7193607e464f83410666012c64981dd0246329c29b802f04c2095412e41c78096324c12c833b038e328a12cc30f193e048c6538cb10c26096409641c7838e325c1878c9f0246329c07a8c950096324c05a80d7003a0ccc19c8ca107da3f2464e808306860344301434383ba14dc70f41c7861e327c0918ca71962184c12c804b192600041a1812d06660cec19c81c7194509660918ca70096324c06b82cf05a63274651833b04b2362a1a1ccb1061e327c0918ca70096324c06b837706860b4c651833b20ca37d46c543438246329c65886130096324c0ee853701ea325405a80230e2a32a45cd884a8467184c119430f8682012c64981dd0246329c29b80b505bf2d8c119cf771f02115a07accb101ea326c0258c9303aa048c65380b50c261344119830f193e0d0416f833b06a2328a187c233018e048c65380f51936184c0258c9303aa035c00082cf05a63274651821317720dec19d86450a5e213465687730eae43ac0bd42338246329c07a8c9b0c26012c64980d7004600a40008233061e0d0409680c9193e0cec19c84d909aa328c6508cad19520fb47608aac861f048c65384d101ea326c0258c9303aa020403180b50e7237dc1878c9f07c641dc48d8c74861f012c64980f519360b7c19c8ca10676328c0918ca709a2075405a808100c61ce440a861307da1a1c34582f485bf048c16f8ca68467048c65380f51936184c199812d8246329c0258c9301ae008c01480010192136426a8cad1ece32a207ac02f01ea04b41a090ff193d04b607a812d005e053c119412d82462e0207ac123194e00bc07a82d9025a09741998342825b18240918ca70096324c06b8023005200bc00083410192327c26c84d51cb232b465483331ecd03d60258171159a00bc07a8caf025a0d0464f8e5905a20dac740830f06ae31d41fb80d1192d04b63048ca301ea32bc30c812d0246329c1a1ccb105bf1344119c04b192602040ea80d7016a1c5a096c123194e32c4268804b192607540408063016a035c018802f066607e464f834104ba3e543998739018e32743ab881506f605ec2be8fe9093e0f8465440f582e2048c0258631159a307c31286b501e9048e5768c7505be182409183330096324c05a8031170e04b464d833b0672328c6508343015607740e781d5195a325c64a84df07de03c40798fc9193a084c1288e0b0e3a01ec22e88630a8208cc6574343825a326c014804b1926048c19d8ca3016a0b7c3048343026e0d4616982d7193e32741a0858e825b0d0c16f81230666))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112420b8ca90cce133432b806522460ccc552834d1926076c71a4065993a0b74032404b800e0b5464e808305b2328c65882b900060d040058c7500c2134403d804b195218ac20684ad1af619546ae84430a72017c39c8c990f0a3f4a025c00705aa3274658807b009613440638003017a326487088e0817b17ec327407b801631d4652846b0096001c16a8c9d00060b7403d91231762326203dc00b18ea3294235803f000e32c426882d5193a020c16c8ca30572000c1a0800b18ea37bc5be912d12c1012e0038cb109a20b5416c8ca30572031c05d806d00060d040058c750c12187430c825b04ae012c65480791a6a329203cc03719ca18aa025ccb109a2327404182dd001631d423e86570cce254c4bd846b194a012c032cc99055a0a34494404b8682002c63a8061001e2e1c02f85fb0556012c1238245060a3284145895d07be0ecc6f9404b80be17ec19182aa800f01b40008e291952012c0038ca6809701b400084d70095001e0368001000e32b426c804b90e20322003c003001631d4025846f195632c400382c1081213240428341001631d4030800f00021f3c39c8e3d0f760194425845719262a5c1a2834f066628a4650406585820d040058c7500c23dd438e860903e9012e264808500060d040058c7500ca32bc65882c100961c4c6f78609007a0602025c00b18ea077c651804b1d2d019620480030682002c63a8cb1171e03d2002c2bb11c9000e64f8003195e1a546c08004806f12b42724005800632bc34a800509d10056167811a800b329c0018005098e031c06080bd195e002c63a80010d2a384426a8cb105e232b46548015007e00f46528c990bf6194a00ac28b0d2a005464d806519320cb464e86571039005600a871d0efa36943e58079109600dc6494065a0f243f403240158812005422b87cd0fa239046ce87b900f20ccc0e38037174501e672c8f9506b500de0e38037069e0b346514015801631d429b8c93002a441464b40658516083c11a85e50ca500160028c9b000632bc6588613194e1a546c0400783a6077464b8149192500163048003195e0b44809901d0d2a3a0417883a3056a19e4326400390e2000c0028c9b0332135c653860d196100162f58003800621cc001806f00da18c43144003996221c4318800b18ea00040028003193618a41008e910192327409682d3010638fc6518e491c161c7403d800b18ea11dc23c8ca519563bbc4e88ffb1959000e0028cb110e2002c63a80011d1e001c653847109aa13646548cad081203d43ea8727000637a464c803d00f1000e0058c75081203d43ea872708e221c436c800300f1001e1688871026d00164388001000e326c0cc82d12026326400281ad001631d401e8f6b09aa32a2003ccb110e2002c63a80010596080474880c9193a04b471f8e0b0e3a019465384d1000d01960058c750ed60192100c2cb10e2002c63a8001018e131c0028007035b20fc653400788e201da002c00b18ea00140034003801631d40078b87000600fc01e8ca5193237a410a82ab06660d3439a406586f2002e658800b195e0194304860d194e183c64d814f9afe3f3c101412785821f3a032c00b195e01946538de3194a11a46f1800b195e38c45ca89770fe225e2032c4d710e200040328c9b024e3a3c64f412780ca326c093800b195e1a3443883b9049a325c0348001029e328c16c80c8829f134c1ac885c80cb002c65788710772093464b82c3195a074c0a78ca3035a327c1a0868d00ca21720d6c2c3195a134c43883b900d200047488c9d1c7e1dec3de90e10d0d053e269800b195e21c41268c970002153c64f82d317250196032887100d2003c3c8878d1c923dd412890791952083464c841300a200d2093c2c31959002e127800b196208046bf80211af22e64093400b951e0d0465882011926093464b800b195a134c0e78ca71afe14dc00f8053167232940d684051936115c304814f135108065848cb10402052c650800b195a134c118852f049a325c2e2836b193e092c2d98762849f0dac64f424b86822d32118c24d192e074c0058cac8403052c650908b194e003c000813b17120534655824d192e002c65681d30b8a14c41188c9f06820f9c10087671c7a273a118ccb11c6232646f1846d196d08760e98c96838f07740ef8baa833300047474181a01232620a3c449195104be64981db06c9049e0978c9a80d71754302403786661a541a782f51d1a328a002c06b01a2325c0388341193e02bc056800110e204b441f8e11024e32c46538cad0fa618342388df7104e00540c08cab028e3284370886b0c8e00dc002803d0bca094464c896b193506060688774802b14c4570400790e20004038812d107e329c23880d1192e02bc0568c93002a14d429b8cab195a05847088ca100da326c3088339000e094a00acc9310e20004038812d107e329c23880af015602b40c08cad1c2201b464d8611002a2e6c2294181992621c40008071025a20fc6538471015e0604093845500da184464d418188e21f443ea8d9d0e4e43640018078825b31d41a08c9f015e0b441678cb1193632743078e3f025a329c2388006825b31d41a08c9f05a2326c658860f059e327471f8e0b0e3a1dec41487770f4e0b4c65180d1192e06040a38149194232ac19a86e108f20da43238079062e17941188037007e) (ReplayFast.packedGroup 6 0xf946ed419f967a05cc28480f9163a0ec43ca879d14de37343d5875f0db6067a24fc709090311941d1896c88db0e9c1d18a048763459442383b0833f39440cf83af167a2ba443d407980f22c5a232c7010e060e8c4b34455952a394a0f2c1e5221d0dfe0b984f10b060dfa229c55b145e1562221c05f1cf50ec61d8837e887313f42dc911b0da63d542ab4419a09e150c7aa8fba88231acc35686b90ee10f8e38086ff165903b6076842a87c3095c2cc419181e206421a4c107022200d2186c1cd06910aee15d830c8593073475a40ef859203ba1efc48d0a05033e067902e8777033469c43b98cd23be21acc0c306b10ece2649094843f1aa410f40778cf601da150c29b209505f6150817c8437086c7d2438585da3a9a1bec0391a4d0de62988e8886d7065c6e743578cea0d5a0dbc59d1f1d01560db805483c306940f043698cd63c7a0d8c6d303610d963348f5a832707a40c943118cea28ea012c31100490d6e06c8e6686b30f246e24357874628f21a9c64123290d4620584150a550d3e83790c12185048e2c88122869b016c6e94349819a2d5a1a3c1d520690d1610383fe86870a3c81e4341873e0eac53a403789aa00da19bc5911b210cb60678e2f0125087e35786b7043d0c8e16c8262861f19d47a0430d822a19ec6b842478cea0bb41238a3c829f05c42cc40b5874602d2060c0f90a2901a626b806905a235fc845814f070a006c36b8ff71ed203042ab430b8b7a0c2c2cb859303d6238a17ac0c90b760bd4185c6eb0a990bd62cb85931e8a1ac435a8a9b23121bf47e4866685d316ec37a42e38bb6177c14442df8b46149216aca4f222d0b165368f3c858719c430042bf9a120dec68642138426355215dc66d1ae101ae335806a826f3d4c33083af026d0aae1cc9130853b0bfc4224271845e206c3cb86a10bdd091e12182470cea39c212dc42904b509962e686cb0d49096e17e87f484b318d48444257831606440f68592800f1334003425184a2094c4c242559e7a1172129c98104a2108c4bb425192de2602127c373065102be2ba880110061f2c3b38451016602bc0ff424d899e17142988451234e15d2125c4cb0b8a16ba11ac0db0e7d08ce03090f884630e8c33a90ec83c303940f0818c80ab0154051421f9e7a118210ec66d2131080e368864e8403124478e41f5897e1a3a0e3c38d20d506b6017801d048906660f98cfe830310e487b417587423eb20a3c3a11d96016c779413784ce0df2028c05b00a205aa099c4d50966126a097c08d09ba3fca096c6ed07f1049e37783fa824707b444c411b86162aaa060c6b10d720d5a05dc6bd211902d617683f880db0e941cc818a800701b4001407b89ea447203cc5791f4101de2cf806f8d822c6a032cdc105dd012e06a8126801b0e941fe400b87423bca003c4071fcd00163368f5a800708541554001800e329c0058c7500060d0400286091b06329401f8e1d000e329c26b80050c12117c201800d195232c4000806f00ee01947f28c9d0cae012c242800f89423b52002c00d195232c40038ca709ae0004037807700ca3f9464e8657000a326c109804b00060af40078e3f0ee61dec72087dd0f7a09c434183770d16139425084870afa05d40914077801a32a404280770006001464d82bd068200346548085001631d4030804b000e329c3048d830692329203bc04b0006001464d82bd001631d41a080611239019665181db03be324c6568cff1de100360038ca7089218240028007194e000c0328ca30826135c0258c9b057a0d046c98da10a5e003464985510df901960038ca70826135c025806f001631d4001800519360d040008fe5193a35e4224860900f238fc5dd8ca51c1600fc38e8ce708ea32ac2a3913519260774656404b800e329c0258cb1099a051a025c001000e329c0378cb1099a32a471484c70006001464d82bd0682002c63a804b025e328c7f28bb31b25012e0038ca7001e0004099813b0aa2087c6564007801e000403280b3000e012c2978133027501960028c9b16c6000c15e800b18ea0d04007800100ee11bc655806500f60ccc05a8c930276150c0a4821d195902d6032807b001631d4001800519360af45b1834100ee11bc65581cf0672325c0b08ca080f7001464d8b63001631d400182bd04a61dec3de8065068232c403b846b194a11bc6558dff19320ba464b8149192607746568fdd1b1101960028c9b16c6000c15e800b18ea0d040078001000e012c297813b06661dba025ca830006001464d82bd06820b7a003ccb1000e182400180051936324c15e834100021344119886d0b1e14dc64e8cad09b23f9467f40078006001464d82bd001631d41a080611962184c26888751239001600382d5193a32c40018341001631d40258caf0d1a019464c877f000a195432b879119521c843158f5d1949019600180071962012c657868d001631d416c8ca305aa327415c806d0682003c10a80650f66329423b8f5d016a1c9403d8793057e217417183dd192e0a2c1348959139604548a240b592fa339422489790c1a329a03dc00b18ea18ac652847712f5019610a8003001631d400382d5193a32c406380bb00da003c6548657016a3d74652805f006a102c2088ca70cce11c44bd404b800e0b5464e808305b2328c65882b90006002c63a8b870096329c30f8e6b1e6a)) (q (ReplayFast.packedGroup 6 0x204c139818501911b1e588851116510e2e36286c683d70e2c0f5891d9f720caa468c70111a1246e1e18cfe90bb0bfc42e46c78d8e1b2452f400d85da0032476c877055d18ee07c88ec8c5b18b431d8602922b157c662479d8cf6153a321c2690122330a316c6ff0c861e7431646438f3a1c0432189a28f3b245443884208a232c7407c85110f3924562f8864113d5242e1fc83fb040e1e32472c15502b60fea470cf2d0de910ce2198a1c86ab1b541b883548e771cec34b48db87ae41b2463c4371439223e4478f5491871c044cf46ed81860bc22c1c5830dd90fa61f486f091631c0444148998e0222ba12fca0704bd225653f8569150122368cd88f490f72b7c4e5463b8e0218ea43bcf8b056521d63188b5c80f715e403d487389c2032231dc63b133d0cf619e893a90db0e9446346359a561374431435386a618d41a9897690d7284c572486389ee1674430c3e101ca166242fc7010bc5091e1d1824690631afc27b86ba8ddb26242b4898a85c70b5c17143cf8dda1a5a1e6c3cd079e0322417c1f30191205e3808b508f631c0448544ff89fe20ba20ec43f08391e2e37b83c90796026a389cf3d10c516c633485b10ded196e3348f530dee1bec35986af0e260e422f8c60312fd0a5e2e787af0f62205c3c588310be20a5c251865a829f11f40a747638cd21b442ed876306c92176134916c90ab0bec12c46678d7e3232187c30f0d7e1694333484f8da616e437c4667873e199a2d8c5b10dc110662dc8418909b16fc064468390e220ca22dc5bb0df5060e0d8845a801b0f0c00681830ded00361e1800d040a19765af82f589b21bea155c3c30d063d4c1e18b2f060a44b432e8f0506e6093c7e682ab157e0e6c14c8051042e0b3c103810503c200d4141849505e9166e436859a8bbf21b42ef459390da164a2c7c86d0b1d044e4368112869b21b41a6434990da0d2217ac86d05e904be436812e905f21b4417445b90da116a425c86d1c511ece43687b2813721b404d484790da3e4241dc86d22f510864368420907321b47b8431390da0c4a419c86d15dd1c564368714905321b472b482790da29321dfc86d077d207643689d4902721b4820480f90da236a403c86d2099200e4368e908feb21b47f947f190da3f923f0c86d1fd51f6e4368ff68faf21b47b947d390da3dba3dec86d1ed11ee64368f0c8f6f21b475547b590da38423c6c86d1b851e16436885e8f0721b46bb40c990da032201ac86d00691dd64368d6a84f30f0413c86b70d5e3c746d481230de914463fc8510861721b4812849104021dd4185827505e91dd633984910402087411286af0ee91dfe7ad85db1b2618ba20cc6d3083210e234fc6c107523ed2197c69f065d1dee436903b0ce61dec6d184e1095e2bbc3a6865e8ef721b481286a70d521bdc37a8b55077207cc7f14773987a1a9c00c863f2092085c3b9877785121dd616b86f68ee721b41d58c3d0032302482486a90d4e1bdc1dc82751c9a1bd23b7c3650c9d1dae2ed8adc8ec7364c56e45b185ae08942d8900c8dc33c743708b548ebf21b48298cff03e619a4672910b1fc91d6e17f86c9100d1d3e33485db06ca442c2ad874f092d18d631a89788e9f00cc461454d90da19a436d90250a9a197c786874d8d5e1bda39dc86d0daa2c04836473590da2bd2398c02f10ed16c635885b10de914ae21e90590a551c961cf8faa8e2f21b475947138246197a370c5e11e151b6e33486968db316e42ab443188620b7a36bc03d11191a96202842c8d43109c66e46898c263522342c6730a9d1a0e1b9839b02aa2afa333cfb50229197618285488c9b19ac37846478b3a3eba322c57d02f118fe1d5809f0c7319ec15b4637815601d2037c67500dd18b63808ae68c4b25fc4d68637135d188e30e897e8c431b1436489508b0b1c044cb411390e2044c359858507920f2c04d45858b0a044a30fc3f10ded187638086ff1345104616b84108c330bfc17e89fa8c2f19dc21b85a3217514b62d2852c8bdb176410a86008bd70f6488745938da6045c7a986f507aa384222dcaef1ea504c62f689e70aca277a034cf1b0b263604098905302be05140348bbf0bd226f2098cd810bd6116c5df8d7f0036185c0988e8f0d2e19cc76a46178bd6164c0b4854120a5180e38089748bd7117426f86230de9178e50489388bbf02248af45c989be414a2dac6e90801164e6bf801f1c26164a289c5b50a2644644d545b5936a18fc4bf45b3837e04546f045b18b1a137451745af873a0e3a2cdcd6b0a55164e31186f68b1f0d2429445838aca27b22b6c37307fd03a628e80e88903445c601860486770dac55e848084ef19bc2f182770cc1000603a837d00760002077c1db06764454077438b83d60e2c71b45599bb21b8a2a7c6bf1d7915261e18399071d14e60e981dd19b514964de86f48a2b13f42ab45059a9a350c68c450392461c04496449f83de078c1fd8a6687bf127c0df4191837e07242d08a50817f38dc0c880bf0b3e0f7c4ea45019b3e0d1a24fd07d0325120601d910488db1acc35b862688cb158c6dd87d708f50f962b384f30b5a1ffa1d8c3a3075620ca03cc3ab08ca120403c8914874f1944890407988ca23ac240846d074e0e741d1849f1512220c03c419f8abe05a203cc6ef033e0ec407b807887632cf40b98e530f2a1e743d5875f1ca2) (ReplayFast.packedGroup 6 0x8f411d80150ca20e8410381eb060635746b79186819f0e841b984011fe200546ae865280df0d5c0de806e816302c449485d1124d02c649689211232245c48f838b12cd00561d0837304ba033c1b98015074202c476582e105630dcc194830707420af40878ecb1b3221c441486b705861acc35c86c1062e0ac41a98c1f08b2242c834846c85c3423c028c57b00a102c605882bd86e60e840a382070af607aa0a3c37307420cac1fd40b1828e081c058801506e621c41d083f905d609163da86fa816300541b980cf028e2d740aa8acf027a016c1ee831707e236d41228de701620af41a9424596ba0fc415e8245005625a215ec6710d2d051e1b980150742423c2bd8146846f12bc4fb40cf86e60e8412e8373002a0e8406783290662043c24f83f9159e15ec1a58385014229f428142158e02248a067c3730742127c200857b040e033c0f5cdd50769033e1d08373093e0fe406782ab03d5033e02d8015093e0e841b9857b159e1b041fc8401042a08dc1b38db51bda04f419285f106e60f7434586c1062e0b9c0678d2513aa35e2067c2e1057a31ec19c80ce857b34c415e82e5007226aa11bc325020a016c1d083730802081c1fc86c1207608f411b842b0f0a193c06384d50bba275c20e862e842b08546f582d914560ef41448649048a19d415981f506250d9e2fd8366852333d465e82911a11127e34a801485c30b84640441d8d5e1ac44398ed5083910ae33a82ed100e0acc0fa88ec882309ac34142e581a60b9473e8e98878b0dcc1d0825c876b2c2c0b5436f86de276a1b3c80908890cd637f89b0802b005447d43038d820c9408289d685c3347c2358d2284bb38c44ec40b19412351a00ac01506e60e844ec8e31002b02c41b983a1002a0cc419483071b323cbc500862d062e06b6158825d1cb206b2158c3dd02aa3d2c09e8acf19d6338c6a38c911a0a07541588d370f1e1de46968f951a510ac61f88e591a9e225c694425d86e615b42bd8958835b2b3c2bd8d47192233cc6828d2912b210446a7871d1c162cd2058c1ad06e60e841fc80b1002a0dcc19486b30c3d06b61b9801506521adc35986b90d8219444df8682819f0d9c15887a318ee3adc63e40b1802a0dcc1d08f2f13cd00561b98a010c5a0f7418b8015047a08ec11f857b04ba06b40508acf1a8e0dbc0678d4f13f202c43918d290f4e0cd41b340cf999e0f741f88db51a6e34b40678e7d13f1097600a837307420dbc12e83f90ca217dc6f590a50c362594829425d84ba19441f88cfe84bb15ec00a81ad847a0dcc1d0814786de01464ac849f07fd0056500862d0ca60f14005c57b159e32441b98d47040e0f7418b8015001606b40a3813b00a2338c39b9111140d051e1b983dd062e0ccc0a3830322222582005cd3701a60dcc6a383dd062e0a2c11b800b016234a415e82e10f221c843d28f0306ce336419c813d19c502c612e80c709d1002e06983dd062e0ccc0058367027a1e943d48ce30f2238cc05882e0802b15ec56783731a8e081c1d083dd1c860fc400a912b1a9e34b448e8ceb08560bc416883b51a5110ae2bd86c105160a9c41a8f37097210fa1e2c3730af605bc02d893302da2804329862d07ba0c5c5678d47078a444439b8d2d1a520ac419983350856353a1e2ca010c5a194c5678373126605bc0b683dd062e08dc4f6856d12b20ccc7d483bd078a0a244b049ed851628043168653159e016c72182991a5a20d44e88d5f0cae358a41acacf199e32444f6871f0e5620d425084ea9413338c503cd2906722582500c9b50e0a26924fccc911dc6333a448c299112127b6567857b199e32441be8d811aa1279e2bd89db92b20fea4eccf1b0661275e30d8f3d1b2e09524eac61b1e79127e0b6849f1a6527463d9840d04761112195c32b139f03b40b249bfa0a6137c89c49ab807e33324d4cd511915268e4ca844f135d266633b854e9313261c23f899a85cf35246418d2f1a2a332416580d305ce3b8a4b2c4df08ba00b439a48fb93621c144d04465884611922cdc965196610dc2d1867715262aec02b859b11f602824c2ccb312ca2d4c0838111108d26062e88b6092f315ec68a46d989fa1b4c36c45938c0a1ad429442b580f219cc2c9808b010e0ad248ecf4f1239240633a808b120125be33c896e92ef00e40fe496f8d7a375a4b5c47f21c9223621b8646909b08a47d8443387121e0c219480f89ee27e4695450b8a164142392cd911395189678a82628b83169454c41858b822132014c02903090d4e1a986248687032c1a144338712203a155c17f0555103e2d0872481d3103c0744411807a44121c4c5d708650d2e1c4841081db0d2c076486380c2385a119c0d30465037606e8ef486230e8c1884025805600921adc03b06b5094e25082528497074c125456f8b3e44322b4c88d0ade15a4478463590c612640628fb90c6925a682983c90f7911ee20f847a92cf13bc17f90a692c334b46a382b11a511f861ea83d30fc116fe7a985bf106525761e98cfe87030bfc1c042a5854a02924acc16d126610aa492c959124a29624acc56f0ad2295a4abc6ff12891ec637f87b092a7159451149518186170a4a2c701146124ce0b780e302d924c617d8a3e925f170475c49258aca297243bc1891026165c35c8a8a902706242cc4313874619d443b8384830b0e74018801d0626))) (q (q (ReplayFast.packedGroup 6 0x36c418342e385c618722e0c5f10acb15c419f42e3a25a15941c28357001a3e542dc8b5d1daa193c67f82e3214916e61e182731f0e2b0417a87d68acb44b42b2459384d227fa2b2c61d0aca164c3c78587042a08bc47b870104b226843af899e8b270e641e1865b19fe1e3c10a822f0e02163c89d894c8b1f29ac42a8b4e8b0f0bec17e894285ff0bfc2e685608b0b08bc42a4565801a27aa2b0c56509de429a212c4250be113c61d28886895700bc0c643bf87321e341df83f8801b00344dd447b8e022a9a192c3250b72272a219cb1510d50ed627a85790b1d0c462778b60801b44b400641ad8b4a21b20d5c3a5021a08240d640cf874a375a006c587092600341b0877e81832afc89781ab234500362c380c10d7a0ed433c89bb001a16946d1400d801a030406789bb076a19e435e8da30c3a0d5c52281bb0621003606083b51376003430e43b5818226ec1da83a50b8218721dec35905090ed630e83b505f610cc06080cf022a1b243f587010b0a262c4d089831246256c4cf84f107790e064dc838113fd10ce06085a11376285430e40cf9376033c0604423875625ba1dac49312ae03044dd83a50b82124c506862d092603044dd83a50ce21af46eb86c90dc6214c3f98701143e285c50884231545033e1d2806b0cd61af46eb86b681831e4406080cf0ac1030606080cf076a235a19fc0f908f5030621983b5067e1fac31680c108f603e44668423119511ee34d917f0dc5030606088530dc61a74362863b11a503063f980c1115510ce2498867076b1e3c364862d22961b8c42987971046226219fc0cf15961bfc06784930c5a25148c18736819f124c3d284ab0cf226ec1d190ed0c3a0d5c1768ead067e157c2c983fd076a0e141a582d70cf21af46d183c307960a2401785d9019e3e4c2918432876b19e42ea83b4867f1c044a687010c3a1fac310862d0dc6214c3cb8493137612ac1ab8ead127240e407b82fb10a21e841768679074625d423d859307fa059c1d7833e8b273db402a85928f4b1c043d1d13d127112ae25587918f1e0d842c3478f89261dfa310c6c50d9229a2276c3990786196a255c61d0fd61884249862d0efe1c044918975115e25344cf898308f612ac4d085d109da214c371856b13261e16369852489db0bec3cb87e7108a40e427680f70a52149c20f896b132d12ae035841f0d6e12ac29387e901ee1e648b1447b85f61fac4cf862d0abe1b8c429885710a21e5c3ec903901ee15e44c9844f0f0a26842e8871909e6265c23d86468f0b01ac20f8d648eff1c0449c4779874602ea39bc8e706c242cc42987b10f2e0d844118aca8ae71cdc2b98a0e8eeb1c0437f88e706c228c23b8c89d1dc51cde511856b14211c5e0f680c88d9f05bc0b581e302751ade6bd8f98871f2adc1f6838e8cb3196450146638bb61fda113c6bb044e1dd21d4cf8b212d01be2f8865300dd024645a8987012224b2184c6ff15f50a96368877e83231c0445d417587522d04085820906e605d4184840107f6064414ec057054904764f089dd13c6047414e46618c9e1b6a317d00f0eed18361e48cfe86630cc46d145dd8dea44fc37b44ff89fe23c427988f28b631bfc5a8459b8e0229622c3c701129915b63808af68ac31c044c544ff89e213bc47f449f893e29843658a72893f1b343678b32892b22342cd449380161162247d199162511b645a89b3125a257c4c3897f134609a40488cc088b326ec50144338276059a215c90d11fa1584481441d86b23fba20cc86109322b7c0628fb90b290f164528869111621f44498889113d0ef6134847f23250ca62779042860f153418383290d5e2d521dacd6d0cbd0e8617f8dca86df3c2c32f436780360ce6016844515ad0cc62c386f4860740b4181432b912a159445e43298db629d40198a46864b167420c43078b621bd214ec5cd05390c0e38b883085cf273469942e595a62c3c58c42e18ce21812156c2ad056e19bc3b8400b90e2060c00542c3958613a215ec61d14010ac637f892a855721c40c1425d8e02294a127c70113dd08fe4c489b2847b27f46a88c87135107ae2ed81ea84770efc51b4237913222d20f5ca8d09fe00d20dec4491f31044e4a6870112a9002e005837302260e8471883308017042c00541ad83220ff2089c1130015051e2d285a7087d044e104810b028d041614482b28017044c00540cf8ce21764302406f9af227f2028c5a30989005600a860f0c22351200acd110c1a346a005c3c500160e841b980cf057a005476582b100de014200ac00b019e0af4082810f002a19a45ae81bd0116444438b843314ed033e1b9801507421b040058fb50cd2033c12781750d6e0c1c08788711052197c24784950b51033e1b983a10d823ed433481ad040e15ec0f5805b020a033c1fc82370c9e17dc33083b90fe108de11b8364819f0dcc33483a105da06f404582172222200c0678828835b0dcc33483a1028e423c20083fb00b604140de808b042e3fc48888829077e033e2498f988017002c7658015062e0dcc12781751b320c1c06791210a2606b2067c0150016093c329866b060e05d4087830900d6209c7ad865080170aac1b980cf047615ec00a83a1040e07ac02d810500160da44e88f98801708ec0678513001508ee1b9857b07420dba0dec6610cc6023438b40cf86e6033c2bd8653047e) (ReplayFast.packedGroup 6 0x1bc35f809b05760e9408683fd0b4e3c1c376809f0ccd043607b806f0d7e026c15d86670796027e2d383a5021a06b40e184c3157243da037c0f70136169c1d2806f0cf645cc897809f0ee6047204fc2090b4e19ec1d29173225e35cc04f8fc3206603940fe821d14a104761d285a70cf645cc81581370c3e04740d8883303f904de82481370c7d04761d285a70cf645cc815909b013e17947e1903301ca21640c88a51023a312c39a825b0c9504761f681aa80df03dc104806e8163137c37d406f813608541e483cb10e221cc10a806f03621a0a037c0f7013608541e483cb0bca090c12783a50b4e01bc378811d013a065442c8fcd22ba10040ad80b0823b0e9420085a7032a070c3e98ae30ffa02c40d88858816310040ab83dd023901be07b83a5049e100410a83c30796026c2d385e50dca19b4339825921f640cc0a0810302ae056c6f086d910b202c436884bb0be2194c03782c50479096e2dd905284b3130404d424f842a03dc04d824f074a169c8b98410849f085407b809b0b4e0e943728f50842b03dc04d85a7074a0ff410a81fd0ce60bc43068f530b0602c68598853016209c44ab40b181ee045405842158b4e0e9433681fda2e61bda0c8cfc3013e0a2c1ee81950ca606420d5d0490c7e085c19341918322351c6788d3b199605640e881fd007232120c8c15702b633cc6a78ccf192207444bb411d97b22dfc60a86d718010276084809c813703dc2f282e3023a449c0c8809b0d7e169433382a9054e06aa04dc0f705c6179408e81910452026c4ab86ff0e020974565825b150d06461e184f1053205f65628548829f00cc8c6409b81ee1794171811d1bba0bb427883c9079618ec04d4137842e1dda098c2ed0c9e1a5a08ec24305c503de24987a513760cc4249817d026e1afc2d1909b026e03dc0be811d0262272437f870111ce0be44f8413181ee085408ec13702fa04744e48956823b188443880f7026e173c0be886703221c044ff814f144e04c43d7875b09e604720a7c1910e02168c27b814f10a61b8c2af84390ae5053e3d6882d0702053c7bf41918e02164c4dc413781ee04dc0c882a504b21c045658a59049e0bec426425984f2096444c42a5832204dc07b886712ae1b241278229206e207c42b8a0d0dc5093e1c285b906ad064607b824f0322166c17d870111ee277a0c8c27904b2064213cc78f11a1093e09b80f710ce1b24380824f0a7a17ca127c5e50dc6214c40d85e3206d04de07b8137049e2264380898b04b30bec36485cf10460cfc3cd8795103e142c38c424f826e23443c7859a826f03dc2e788670d921c044408136842b085447b87011109064646882fb11ee064209bca1f13fe18642b0811d8306288a07bc17d01ee19ec08e86bf0b46368a08ec0f702fa047409b824f07860cd43808cff162624242c7833f04520ad4247424f81ee047409b83350e0240ec5898909150a14440c18b2a826f05f43bd861c823b03dc49f89570ef605f207bc11d01ee093c19a817d0b461afc3369055056219b411786ff0e02239c34e8a8705fa233c2c287950bb61b447ad87ab0ed604dc6c9424f92ae03de08e887104b203dc1278271045e09e438088530b1e1b8c82985bf086503de0be89c90ce6168c32d86b10d5e1b0c368865f1fbe099c15284ad05be43dc2af80f70e0211544e242a58bca0c8416e866084f308bc34c425982fa04744e4893f0616196c35786c30da63f7c13385730dc6214c3d68701026323144fd89ff0742289a08ec11d026205f42f283350dfe1c043d88acb0cda0cfc2c28b0722823e54331413192ae047608e813109da093c11787011236163a098c4ed127d047613c82ff023a1c042e08b12823b21c40be85e506121b24197825903061d8c098833f0dc6270c08e885284b30bec36488710ce609c418e822f0e02214c3cd82590dc6207c2f785cb16aa35bc0c182a50d8e0caa197c30b02f90c264388183124a0cfc2cd42ff90e224fc43386c903061d8c3808a1f13fe288c17f8a2c84f31e2c46886c90e0223d445d88d9045e23042ac417d8bca124c13c847b0c5a09e40be825d8e020c220bec32f04f21b7c114825d05f60d8412c856d02fa1c047d88af882fb33941b2824302fa091c0108a4711d61cda12ec27904b90cbe13c8701142d09e631689bb0f4a0cbc36f877f0c3a090c11487010f2208c413c842514d21b443068cff20a60f0c3a788851f6229aa13cc60904b23f0435182fb110a2064531853d04f23734254847f0b1d1e46380842514b21e3e46b833e85fb0bf4498464188de17c2197c32f066319042f8432f8f161e3c46f878b0dbe08a446882fb065e3ec43808908865f1b7c114878b065e234417d82590d7e1b7c38087b1120e19a482986d10c1a0d9412183310e9d0cbe197878f86c22342197c8d10d921c0447a88c1065d109621288ce8f171c0446245f392a6287a212c79b103e10942f947378cd233947ca82a48dbf1c0c4db912d0f220b8a2c2c6df0dfe239c4f8858516a11a7637f8a871b921dd42ac417f929e24ea0bac17f02e90c162ce880e817f0c1405f44f98d7e3e4a218c4f908611a6e48a8ace86270bb41894355878e0d5214bc22f052d196e812878a817f022405f42e38c5a0b8a31dc20316b918863648866860f153436d82ed05d6212c1e586f70df61acc35387b70b7a)) (q (ReplayFast.packedGroup 6 0x346c0718d0d05ae012c68884131b5a3f842ed8f3480970734040806709a2012a029c40d00a64352081c02519aa03940688dc7046a345c6878f471af634442be846f0591039e2be8d7a81cb07dc012819e81c7035475040e186f22bcc76440df8afe41ba06ec5310a6e0d2468a40c582be31fa01fc03f166d02fe89a8d1680fb378c63f40799a120d0c685407386fa032c79240658d161a546858d1b05821c6a02ac2b90191010e3e5874908a2004c09040398942128c7c18f151096344a012c5f1008600e403c815519de050c66f81cf02b231fc068857b0a5e00946878c1d08ee411c68c84d70a821a5476a83811a2e346c68580e709a60b045908ce900ca015408780be80cb169c0d7868e80ab31fc0688be3066232f2021c03902b2188c0128d81208d00e60128d0f1a2a3c6c63f847500f201f2012c03900f200945678d148073009403c857a804b010c0ac8785008614bc0128d110286337c01c815519dd00e663f84bd197a12b468983d908e2132420480cb197e128401c84571dc6073c38e844d0e921efc41e8125090a037c07086cd0ba219fc30a403998fe032c01c87d50e4e3a62021c52f004a344468a804318fe015425e84ad197a0fb46894055804a34442378079161a103468983ed1ba232f43e880551eda1da467781951b8e01164de8d16808701746bf402580ba01e460e8e7708161104250804519d20094021802f01ae039c0718cdf00ca174c5468acf12f101960ea840b0892118422f8a21037a344c29780c7098e345c1a3857f0e961d5c3ee817b090e0ddc14490448087124c601402590e2040c03c805d1cee102c220804519d200d442380730cee169c0d580dd041a17940218d15183a019406180c7059e0b4c0128d091a1a0dec4f4895e808733d42508d0b0086031206ecd15088634646f18c7f08f201f64b8807d12e901ce03c805d081611040ca804519d2307477781590286055468b8c7f19be33bc06880dd01ca0864039857a81cb1cbc2508cf50776031625e8cbc808b01e402e8e770816110433b8c1d01ca04f468a80c5008a0462062c089108e102c40e878300e603140c5413d80f2017473b840b088219dc04480e5108e04f42af81e1034a12047aa87831b31069603c805d1cee102c2208677183a01162d38044827b03940d2914f0016120203cc079027a343c1c98d13080e3b544de8d111a2e10040ac90470af225cc29b833c8803345c68885091a2a119c298824d12e61554677439380f227da16fd1a70aed04f603c8ed51a22148468a852300ba30747c18f1509d626f44258d171a2614c409e868f200e32f41f68d7f18fd04f668c8629002a18b44d74079983a12841c98d15086204f468884d705be12f402e851d097610dc8848cbd1b4213a42a780791d9e35fc1d0ccf518fe0e8434a8d0b07a30a4c3b843a198fe0e8468c42df983a0b7c35886b909ea2e2a09ec3930862345409e8d0f05be2d2427a83d0827b0e4c68a813d027e190463f43ed88de0f6209ec13d072607866f1816c827b0e4c68a81e1097a12b465e8d1302a204f463f8cdf08de14d41ecd1ab06f9078668a8d0f05be2d2427a8d8f03c204f468b8ce919be14cc2808378872712842908d0f02b231fc01f8509028605542bc8cdf19de073c068839308ee411c68c84d71b2613a46898d1b0d2a02142668d0b0582218a1e8cd791a22119c4b985350a62337c68b81f116050e8623c862d12fd0e4e068803f00ea1c7438f87490f861a942168d110806004c26b845d0a5e151c41e8cde83173cec6cc818a87130b2467443818a8a14fc389432186421f7a1b9cd0b06d30b0468d434d839e0d260a68cde867b050c66f4335871a3422198c07f18fe00e4431432f8a86337a0bfcbc10de101be09b806f02fd00a601480c9031a09cc1c9432b8c9e0c1a193c0d11c0d0c86390837c861f26541b08936861716447854309819a171a17fc4d9105d020e0418f1685fb0e6432642f98c7a26b2178c6ed22e109761d2825c85bb04dc4bf8361128d0ad62b4842a85633fc434b42a98ce238c46f18604854f1bec26e84e2850b04541424139842e0aa41588669056a0b7409c82f10bee2a64249865f0b420a9a178c21705ba36fc15a82b105524444010805b00ae103c523876e85bb0ad44de86fa856b0ac42d382b50b4e0ac415482170d7a2a642fb8b45038236cc1dc82811ea6254437d42a985520ac2162cf3504790ac608a8a6485530aa42d3821705620ad634f824285632a641a086da8553085c1548115061e0ac41b4849304850ac66dc87b30a990aa67f886db14c90a9e6f28a46818b031441242a58e62365214cc4af101509e668884cf1a2d09c619e89ac83571af41d581aa84bb1af40d5425991061c042c0424f92c6264210fc6790bb208e4302421d8c7e003210ac6bd0daa1bdc6ae86f51f320f641e8900d09ba16342e141fd83fa176446341fd87120d2430b41c3930a00320e0c5d5043906b610f85e70bfd06ae2d381c0826f124c8968883026e16020c8c0f9132105d62b18a90828302840284137892644b4458411d9bc605aa085c3d910e503de37b86f503e621ca04fc9bb013b03dc03781750bca03dc03783a502160dcc1048905013a3f0c7a4406f866201ba04dc5bb15fd01be3d280f7013601bc4a4809e821b36541a6831520c1027e07b820901ee) (ReplayFast.packedGroup 6 0x3444237804b037606e4273404b8a62009466a90230dbe343c28682df06f100d60298cbd096613740128cd5006233a406d8053197a345403c8d0f006a029c05282f7032a008463f8ec9046a125c39e80ab0afa3baa01ac02519aa01e4687804909ba00c467480db0102014c65e8d15051600d4010804d00ae125c56f8c7f19ea15f432a806108ea0b24677812f057209d4684821104da1e0438884050432344201ac0791a1e13740128cd5006233a406d8053197a345405181951d921cf43aa804b19de06ec046849b0afa05e405581d50e7e00d2025c02519aa34540188ce901b63b243a0804b03e20392046c3ab183a228203cc053197a307480884b51ef63db41d588a0806b337c0a28c7e8063014c65e847d183a135425980311a2e01e42c58035032a3d5c05180a718fe05dc01080d301a212646858cef0cde3cdc8a7403580f200942938053197a12cc68a8cd5006a408c7c58d0f0dbe143447e403580f2014c65e80311a2e12cc26a8d15011a11f40d3836319de02bc24c803518fe03440bb4035809a0bdc13b8034815f17140128cd5080610342098d0f1a2214342338531015d01e60298cbd0062345c25984d51a2a009466a8d6d20e6156c24b81a71a1e34442018cef0a1a119c1264031896616440f6830b026600c401085e11bc20f0405240539a2a009466a808f00f233bc0298d1709aa039c674859103da35ec4258d0f0a1a03c466f80d9217a128409186d308a503c62c884d502f6064c24d827d0dc23d0a073c07919de014c68b802519aa067468a80db039a03940f8804b0e823b240818d0f0eca35ec3ab864480971d9c02540799a2a02340128cd501e231fc06580f31a2211bc1be818b19d2066c11a807901ce343a0c5c0f118fe34540798d1108de0df4391880508fa089468b802519aa16446bd8d8f1a1e14bc286917c81e711f407882251a2e31fc68a802501e633a42c88da702d503ce065802519aa066c11a818b1a1d03c668a802519aa307412484131bc6343c2868d791afa07840de81450a5e337c0788ce921863b341a340f19b5a176c38a80f11fbe09f455840f18826136c6d084491b260234017801d01e603c42ab81eb0ab90926012810f1a2234540a28cdf0a6a009466a8467049241ec2688d1a849314348c287d084373ac46cf837880a711f4112802519aa010468a80cd03a606742e28eff03fe128402987671a1e38f41bc81e11a2106f60128cd51a2a07842568d0f0a1a104c26d8da10892364c27e821b0a2a06f4274422598fe032c0bb41bd9a2e009466a8d151a1e143484e891105ca22e404f8ad5162e11d42e281bd18fd086e2be802519aa15442c88cdf19d207541a742198966078626d84e283bf3ab465e40c5819603120bbc1771a25075e0128cd503c607a41c48cee82ef345463f84d509c613540128cd50076307425084b3095e12b42588cbd1a1e11d403a80730e3a06540ce819b1b4a1d246778ce91d62177c8a78cdf05720f746db8f551a1a0ddc0ef83b6828f009466a803b09aa135c6898d1108de14c407ad1ab00e900de01b808f052233d41498d0b059e0a2c60e8e751a32051c07a8de318fe11c41778d110016360c3f588a6828f0a2c67a82931a16023c825829081af05340ac403799ea0a4c685802519aa010401b8d190d2a378c2758c7f094201ca01bc02519aa01040098cf51a36035c685808f028e0a44167828b0c62009460e81771b0213ac01b82f30c52005425c84bb044a3cdc1cc81c911d105de167828b0c62307407a88ac828f210403e40f58d260a1489081471e320e7c1a08225095a3b4a06bc29305821a34196401380fa009466a804100e60df442084a10e3a1c7c1458da50f961d546fe81d71a16004c67480db218603f42848317043609242fe802519aa036c0f08ff111220b3c1bb865f1096072c0bb401380be009466a80d71a3607847438d1101ea100c00990cd0e15078668d86310bf235743158d1303c2344420584d714f6360a0f0c40901e9035e685828b00be08a40128cd504ce44447f88891042e3f1c16785fd0bf20ddc68687b71a2e035c07e82950f121e6446790651a35075e145805f004a3354020828f1a1239b48888217062e0e6c2fe85f901fa0a1c06bc0d7104e197a0e7c40d21a6156a0dec14519dd06be0a28cde83333f2c26f81990b8506ae0128cd50a5e151c2db8cde834b31fc67a86dd1a15067e03f802519aa03640ee8e1f14860ae43a585df0e56431c677418b895a3b5203cc02519aa066c06d871d0e3e1d543958179004a33540cd81d903ae345c68684dd100e1f6c03c417ba3020d7c0c94159804a33540ce80cd19be073c0ac84a1218e42fc39787691dc9056666f8143024904f62978cdf221204f20a1ced5027b26f46444125839e009466a819d164e1d2c711872b0ece431c25089bd0612345a08cc02519aa12cc0718cbd0e5a1cbc395807f019a388c3b4812519d204640a68d9319be14bc5934125819a009466a819d039a3b941864119804a335408c81ed0b222c0c2978543164e337a08ccd1100ce009466a8d1704f2074c06e873314860ae466f81e91095040e0128cd5032e036c68a81031d9231fc087c0531a1d038e0128cd5094212cc8638cbc8097212c26a802519aa1d6474d804b1a16200c16982be8097009466a80db039a1d640bc857d1096)))) (q (q (q (ReplayFast.packedGroup 6 0xe48458d1080730374003402d80e2008c29780111a1e000460e802d08ee411c68c84d708c6004c272861b1a36001412a82cd058e34341a58d08805b004403880230a5e0ae40128d0f000e07dc01f8d1109ae35e401680c90072059201fc0ad0002344c265844b1a6a346c00a867d1a32004c4be40398002344c0f48ebb03ad008e056802519aa004468780490002344c0118cdf007231fc01f80411a22411c07a40418572135c2a38d79005a3ca4025403f83ee00940b740398046337c15c80111a1e001c2d58001004a335401c80db19d202240f4803f107e064c7aa8d11138225cc2338040807300e468482c71a3500e60118cdf06d2342c15c80111a1e001c0128cd50116346c1668d0d03de20fc688803901c201060a68d148073009466a8195033a1c3465e4023804a3354593802318fe04940ef40239b3a1c8c056802519aa0044687804900e201d473c90471a32135c27480138d2a0dca008c1f7004a00446f18164802300440008d13000e132c0e98085004a33546f18c7f007603440118ce9011207a401c8d15002615f40c98863007f346c16682c7066a343201cc0d100c2000468980070996074c04285c5028e015419340138026378c63f80371a32008c67480d100c2000468980070996074c0fb80851e56344401f844f00721ccc39c87dd102a0ecc25084eb0d161a1c68d403f8026378c63f80371a32008c67481f7007200046898de318fe034403080070996074c042812a807303ac01282b91a360b0416682c71a1634346848e810d2a0e347fc83a505420f7a01bc47908e234547958d10804731fc0128cd50002344c003857f0675004e00880131a2a00dc6748089007207a402980011a26001c26581d3004a3354030803b01a201d438e87230f961efc0118769057207fc06484d71a3634442048dd11fda16b433f8488807300dc67480131a2a056465e9023097a06d40d9813d12e615e421f8a9909d500de0098d15000e0004689802519aa036c2bf82c906d631fc3ac8e23029a337c86c8b271a2214bc88440138022001c0e9802519aa171403e803b166e391c8644011804a33540ca819d204632f2003c0011a26001c2668d1a801300940fb8168800f346c0038d0d03a200046898085004a335416680091a1e004465e8041019a00dc03e8061002500de0128cd5002232f40ce80cd0012343c0038d0d059a074401c8d151a2e00046898085006e31fc030846f0f9e34441ad8f4719bd00de0088cbd004a33540ce80cd0012343c0038d0d059a074401c8d1703ee0004689808502d23d1c68880670e661cac718803714a9004e70a8b36802300246878d1709b24372004c0071a1a0b340e880391a2a00046898085004a3354286801118fe004c00481df094642f2009c0011a26021401c8d15000e34340e882cd002231fc0128cd51d5a32f406684a3232e1cca008c06108ea034470a803e800f00e40fb802502de346c0128cd50022343c0248d1703e613643f88d0903ee000468982c7000e1ee4044808719d206fc04b8cbd10ca128c6c240078002344c68486571a1e342c7188cf51fa61e1c3f28ee9000d004603e8d1703e613643f88d09007234540008d13010a009466a80d1002211bc6888d1b22123d1c163852f0fde337a008c0d1004a335401d8d1703e613643f88d09166e1c7c3958011197a0674049834305160a44685801305a639d468c40118e3e37f438e877d0e4203440128cd5007601840f984d90fe234241d780011a26021c4e9902305fe1ee414581951a36411415c8d0b023e020c1378fd30022073471640398be2345c0008d13007234442648067010a009466a84d909c613a425080791a1e411c234834d1a321a546858d1b01aa0b04399872b218e077a03ccd1709b2138c27484a10be2000468980391a221024264802519aa12e425e8cbd033a431c39487bf090a035c0008c1d18fe11c468c86950d1e0694822805f0bf60a7c8884073829a056465e4039804a00c62a084df09c611740cc859f06a215ea000c031000201e405f4001807232f40008cef004a33540ce8b9f1a1e012401889f70942046463f904700e501e60008cef09aa00c46c981ab0e961cac07184e280a7053463f404b9a1a0b3468d4001800232f401cc4d50966138a000c03102be012c297808f00fe00c40128cd518fe032c01c819b19d2000426d85410a8e177c68b8cdf057203640ee8e1f09a6346a000cc7f0a5e2e7c6878031004a3354688904700021c743e587491e1202cc13c8a43065d00e663f80cb004a33545cf8d0f0092014c823803900e5014e025802519aa2e7c687804900623b542a084a11a2e02547b181aa80972e7c018815f0096364c823404b804a00c45cf8cd5009633a40cd815f18fe343c0248073094227da025c07f0062009466a814919be03640fc8d1703ba1c5415c8d931a2209e429b80c51c3d00d686c85370ea61f547844031804a014c65e804b009a01e40188d0f096e073a018c081032a01e420984db006233a401a8d1703b2009466a80db00a632f468a8ec90e7a1d540bc857d0966125a040c053197a012c026808080f3014c65e804b009a01e4040c4b3014501e601a8d171a2a3444025802519aa00c467480db032a0384087404b806a345c0298cbd1a2a11f460e8c7f02ee034c0688d0b19de13542598219053a) (ReplayFast.packedGroup 6 0x399426c84e3095e3bf46c740078a963eda002c85f134d00060078c7f001200046898085004a33540028d0f000e14bc0088d17099617c423b84751a3234542a384d719be13a406c81dd00261a5470f80d31a150046003800f001200942a8854102d5001e2f88009000e117420a80051a1e003c63f802508ea345476a90f70af5001e26b8008800b002420580050a5e11742f385c9001100160048ed500123b5c65e910909ae001401284a1000e337c7958d15002e110c274800f0741001e0048ed7197a135c0008d13000a346c266800f18fe001c0168d16800f003c63f80cb004a335401d81dd033e290c674874b0336389a002c00f18fe00240008d13004a335468c84d72212360c0038cdf1dae32f4065800508f234540188ed51a2e128426581dd0356067c3a58ce90eae037a002c02519aa03640078c7f00020df438e874902420d1c51281dd19d2343468b89bd002200144bd40078012360c26b8d190816003c63f8f47006e001c0048da10df9001e00484d7000e33bc000880714f641142ed897a801f001c677815f1bc6003a00bd09d09c5003e0038cef035e3454687800f1c6233d40ef802519aa036403180011a26101c0248085006a005c38787930e96008a01ac0011a26101c251802519aa14340248039085e036411681010e7a00d43a24039804a33543e387c1006b1e4c3a480239d62345c0328d88801f003c0128cd51a2a343c28680011a26101c024800909ae001c6778d1910e211cc7568cbd094610b43e087c50e921d0c75890c31a2e33a40f39145137a362433983bf1cca1312007c02519aa3454687850d0002344c20380490012135c0038cef183a06540a28cdf1daa360406c84a10b4e19cc07f84c50e8e06e476c87c91a3211cc2164009800e33bc0048145000e33bc0048d1118fe003c23781491a29003e0128cd50076003c0008d131a22463c6e8400f800e33bc00481e31a220094297800f004634542988d170416363c29382b5225a001c67781e30002009466a8fb702763f3400e8ce91dfa066c0518cbc8047001c67781490011003e0038cef001205246888d150a62345c0078c7f0a5e344468a846f000e33bc00481e300723edc0038cef11de008c65e8087006900e634d8d14806b0f5c3de4023800e33bc0008d131a221024264837d09b2363c38e88070afa1efc8228488801f001c6778145001334440038cef19be003c004853502be3452004c00f19be34440048d17000e33bc0128cd502be345410d8de31a1d002668880011a2610242648cdf0012008c22b80390e961f7424286550ea21eec6fe872b001e009466a80d900ce001c6778085183a346c822867f1c6233d4023870f041a00fc67481d5008601040ca80fd1ce608ac1bb8099050e00d465e404380860f0c51b404387ba34341db8377050e0a241d182cf07f10106003914519dd00fe03380011a2602140128cd501b21024023870f041a001c67781e709921f742428655076615f401f8d0d03b60104105802519aa011c6fe872b000e33bc0ca81a701fa32f4115809880830f741db83770412063a01fc38d146d00e60008d131a22337c00484090992003c0128cd501b2019c0038cef010a30745218b1f21b20d1c51281cb0666345c6748d0d1c6233d40238011090a1f7c388820d042234240e38fc9100e0b5c1c68fc707e20fac2dd86f3031e0ab401ac2a31c9500460008c1d0caa0042011c02519aa03640008d130812132460e87cd0fa21f746ce848521b20d1c51286551a2e33a46868011a08a071c1c686f30c5d003e66f8d110002344c0128cd518fe00ec011800f00223742007c023001e009466a8c7f0076002466f80d90002344c68884090992019c04284711a32346c0168d1703ba436476d874b0ea608343ee87d5090a115c32a90450cfe387c06980cb1a1632f414d8ab6805b009466a80d9000e33bc0008d13010a30744de8d89097a12e425d868f002632f40658e1f1642076c6748d0d035236dc8a74023801e31fc0048cdf0002344c68884c9000e33bc29785371a2e008c22784711b12363c68c868b0afa004c1d98d1b21421f8a011cd11000e33bc0008d131b1e26f42be84bd07660c8465e400fa08e17c2004c02519aa337c06c80011a26344426484a10012343c2518cbd001e411c01a804480231f443ea8d9d0e4e18dc521400f804a335406c80011a2613240038cef009a3d5c879815f032a33a468a81d508ce14d476480430e79002666f84a11a22002465e807d0196009466a80d90002344c264808509d626f40a18d1707b207742388e1f00263462004c4a1000e33bc60e9023037606e4275868f0c52346454c8352800f0024011802519aa004468780490002344c00384cb03a6021463f80d110c500260048ead00e500260008d130022343c00381f7004a335460e8d150a1a00b46748089001e15f400481e92302064c296839f0072119c2398d111a32135c0648f151b0207d40bd4039800e34542e28ad0801f345401c8801004a33540008d13000e0044687802d19d2132c28685c5080e002401f824b0aea204423387dd001d00fe0f485ab0002307429785311f9a344426b8d7908c610547ea919f111e046a01cc0011a26004468780070996101c3e587bf06f2003e241800f1a2100b606d81970afe3b24860836a8047008c297802d18fe)) (q (ReplayFast.packedGroup 6 0xbac37d85bb0fe900ae04e89ea802b00542d586fa802b00d436a8493005602d403b899b134a25544a080d1002a2644411901f1169005603b80350926250436a895507f60fe43688093002a24b40fb802b016a266c4d280d1063a26b42798999018a024445a81a102e605c456d895e81a3124c4a086d512aa0bec27987950f3e373446e82651ace17444d6847d1f3226ca062ca1b040a2b0c5af40778daa124c380894d12720fec36886d50126005401a802b013a1c044cb84f3133a02d403b898b0b062a7407c901f115d01de3578493133201341148de5060217444d0861d0cd201dc37d40b58da202c646189ae805700ac4ca40158daa02c404e80b50da21c0400a80c5168d005601a80b10e0202d4368867901a200542d840d1816a1942058c0b50da200d44d780c50cf2194400ac0010da21abc2ff80d101620052068cd8d1d86352c3088d40818b1b4401a86330c9603146a580b11b190316368864b002900d601a8a01006a1872055c1371d8900d624980c106ba00d42498259026e21c40628cff0306032c4d789a501561bac37786f712161abc37d84dd0cbe26cc2e8899b12aa250417d83e50be103161a2865c815733fc4d7849304b204dc01a91290156187c10383f50d4e2d7c8b98fb51e0e1bec058869109ba08fc69040ab8156124c09b835d04b221c44d28cff135e060c03f80cb203e00d455f895f1336255445a84f30b5a1d742e585cd135a1bec15482e6815733fc09b849304b221c41ae818300fe032c05a803501a2035c2f8857b01060c1c062899b135e269411f80aa81b722d44968987047e26cc321895e81af04dc03789a7135a266c4d78955128213cc17d83531bf503462498259006a0344103865c81a30d7424982590d2a0ffa066cacf012232ea065c30f026e252a01ac0cd01960d7443880d7040e035401a83990ca2116c48540358196033443880d7040e00d406a86f70ca2193c35782a8806b035c065820710e20354066865101ae032c103884f10e2035410480cd006a04dc1ae8493016a1bdc37d857b0c9e1ac435785bb01a219c448586050dde26f4256856f1542166206bc49304b10336438849304b2032c10380d5019a116c3c684e881ab183412d80c8819b124c01a80cb06ba0964104884f0af60fe41d180d1025a2b3c3a680cc81a304dc1ae8e31149e0b5436740cd8c020d4c03789a71a0900d6249835d04b2032c01a8207205a1bec2dd84e912161e341e7403589ee1bdc36882030df626f401a911d02aa43da065c49304b2033442780cb026e0d7437d857b05cd032e42780cd0af60d746bf804f003a04dc438884f024e05a409d80c30b7a238c06540cd86ba124c12c83ff07f60e8c37d849304b216ec81685bd0f1a0b0a065c0cb0b2a3f340fd816c819716ec2de8b9305cd031624980c18e02018a05fc271084e093a05dc4d90e2d00a6669802881671af47da8d5d1f320e0c15340af8d1234fa056c8790e0221ba025c41b009502ae2d68d6709e61b2c22785670a7502962cf909a814739c415b409b863624e204cc5d71551025e3818912811b21c40464095976a1bc202cc43f088a016431c4093864644a41fc40138b4610c424a84370cee04445a48012811f00ac2b5860280571c044c9401b8056006c120408d836217ac46d80c881170e8c4cc408989da0452043c61d136902163d5826919ee3b9a025c04b10f501be03788b0810732cc0fe40818b3e026a03fc38b093d001e0f8800680fb04dc43f407987e60e3a03bc6af06dd01d61b88d46807300e48904073934a40ec2108b5d00ea267c36288af00e625d203ac7a3127206545ae863100ea0b8c18984e31e2a08e42fb83b905120f0c17a4075a0760e8c4cc898b067e060c56740738c621e8c17683a312722a642d2821d09e2262c11483c30ae215644ad40678aca262a032c6bd05323e62031c1370f4501565c1805398c611ac62e404d96a60032025c02d0e49011e27b8fa2808b0bec0ba404390660ffa01fc03f1bca3cd2020c41b1b2100fe79a8d83082e181201cc6690562357201ac4370c9d005600a8504806326bc4ca844f12fd00b62cf8031005a19cc01c8035048500de10b80368063167c3398031006b1af482a84588063167c3398039005a00c4100811500860104245848d13960cdc01f9055006a01141e688f8808b272c8a284b3008900d6339859f0062080402080391396123419b803f20aa00b401a4045937609641ba88b5197233b2020c0310086167c02280c30312010417f8596808719cc2cf8042808b21cc4ae88730062167c3398039005a236c08b86b30406152412c837506a626ec4d38d008087006c81683388083062445b8812807f1ba435683948063272c2de8031007e080c08b403f811621ca01dc25906ea00d460540398d82421a018c673005a00c4248803704f6022c4e585bd10e500de55b86968063167c33980310de20e1c1c191431df900d64d38703034500c6355859f10261a9c045811710e500b601686730b3e0e743788a9900ee240443b803104e621ca018c6ad073a16bc27087e0805b272c1ce86730b3e164424586f1073a1ab4545907f0fe20e52012c6bd022a030417e4023826e0d7472c8d5907f1005e12e800c8027028455d401191b6042c836400f894e299c401400985da0e8c05d8f8709e2060c37b86fb0d62) (ReplayFast.packedGroup 6 0x12c0228039084218c4021802e80970bb41d48384808b28dc7048a448087011c3808072806f1164018c5f10556010c01b801d0ce206b402282090af62b3c249804d0c5a26bc4d28995006220343078d22808b00dc33882ab035a012c0218047003a019424986bd13a60114067825d22ee36e47c185b3153e042456440458af62b3c20f8493009a18b44ca8031135e25544c889411a46182c022404d9ab634a46b180310c2602ac4c7893d067e22ca025c04b008e19c424986bd0c0e17fc00d86b50d5e09ac01f804d00a2124c061910f03ca060c794837502c9013602685f080a309ac4c680c8809b19c42ff86af0c0e124c6f2803711c2012c00e857b0479012e3388de30bfe1abc24986bd0c0e17fc35a876c808f44b422c40438ce217b412f80378926108400d87ea805f17c44c88995130e00c4232401d803a001c292401d80f610dc0038671003a014401790f7138e2862017c4e109ee177200ec4930d0a10dc003800300ca012c1d689c711521bd2003c00300ca19c424986b10d5e001c2d184370d0a14ac4e3814100960eb2003c6d100061b4c69280650daa26ec35884931086001c2ce8599036e3f34379862506ea09644d2803119c2347452540078926019400188430da21b4c36a8d2506ea09644dd823f006234f2001c0650ce2124c333801d086e10d401780030d621acc3578601006e1524003859d00830c148d08a4f04ad001e338802f00061abc3008667003a10dc03286b3006e152411486d30d8610f405484930cce28d406d862d0119000e032801d005e000c21b86710cce10d435e8871015e167418282e920aa468412b81870f1a1a5a001c4370ce21af435a86b909ea011c27d851b01d2145c3008a9910e2000c1aa8de3000e0fac37b40078d9e059c1f480070df100be00e8437087a19c433380650d7a19242fa80bd009a00bc35886b909ee44bc1ac83bd078a089c8968262805f00742fa8649017a013421b86710cce0194017853d064a0f140c1402f808200742fa86710d7a00bc35d82a900861bbc37b8db707d2273a021c6f10a3e1bdc076811d07de059a017c04306b2010400e86710cce019435e86b30daa015c03f8adb20aa15247e6851f0506059c0178207031901fe00e8043086e019451a85f50c9202f402686710cce10f405483bd01b5015e2fa82a8808700742fa8649017a01346c184370ce2199c21e80a9086a019435e859d20aa46842ce83e1005e0a1c236404180ca19c4333801d086e17d432480bd009a1af42919055086a10f405485230a3a10641de8a3501b50076338866700ca124c35e801d205a16745a484f70c8e4154430841b0c6a0204020815b02aa1a5402140418ce2199c03286bd003a167482a8647092613dc430841b0c6a231c30386af007f016c060401d80ca19c41ac88bf02fa0d64488912d00ca19c445f8667092621c400e803f00fe015c17085ff045218c405080410df60f2c43988c901b60236047808c808319c402081411379015e00e835900ca19c445f866709261af435a86af01821bd402081410142015a01fc01d10e22444032867109261af43698eb909ea010401f8099018202cc30240c1892628e2059c5d90769007600e86af015f1bd437b887106b20bfa02bc00d01b500768968493003e007418a86710cce0d644888065117e0b842ff905909f208a402b8631092a01fc46489bd0dea1ac4294855f01b60236060806b8efe156406f4065892617546ae806b00ca13b404682e11cda3fbc4878358811b0194276867100d6199c7cc8d5d087a10dc1538dbf005e088c7fc8a491a561bcc181406580d6124c7cc841b00ca10dc7b082150d6e35747cc82a71f920b5c2ce8d2b01663c42032c06b09263e6420d8d5d0baa24d417083b9027239b402d890f092e01940c0827d0d6203da035cd5d0baa124c03582e102720b5407180ae80d701ac2498f99083635742ea89350d7a03343698f53011a24bc7b082d707b610ec13f883a819b124c7cc841b019a02ba035cf991aba13b407380e500d5039e6ae8935092604e40c182d5015f15ec7cc8d5d0baa02bc27680e705c2085c7f78dbf06b2070415340e78af63e6405784ed1aba03962568f1522ee0a02057c493042a24d41ba8d5d084235a412c80011f320db407289af159e02ba072cacf1aba24d421082151ad23e641b685d50caa19c4345849311620dd466b80011a7e352430982cb0d0220dc39080e514f20bba072c5d51a5e0aa47068c8281c7124c7cc841b126a35743698f531ec20b5c07b4065892635740328fef06b20eb2070cde5149e141a06fc70112b502b6056823281a302b487340b7815a02da014c0d1188d00261d182ed0012035c17a802881bb087c0358a3681af2b04842409b8e02214c3cb809a81a303ec5da40cd895a2c32062c0a7116901b6369818d00da024a05ac995116a264407c8cfb1f7e29048b087fa813b124c4a0409b9272221404d409380ee021c37f8a0100ef21c403b83fd0df616ec2de878c80ef01dc43883f7040e1bec2dd80c9013a024c2cf89bc814f06444a040938d660e4437d85bb0daa1b4435386b10de23ed47be8599212200cc049409d892601dc37d815302c2149c10486a7006a162454c8f071efa090c05382e3134e0332049c261050e0b6a03bc87107f60fe400a80770579024637f881680ef))) (q (q (ReplayFast.packedGroup 6 0x15435f86bd0dca1b9c1b384df0021015635f85410af5009e01389bd2315009e372803100321a5c8c586bf0d7a1b94373836700aa15ec35486a71ea6061416c802680ab00c48c584d900231a9c39a80111841014e60a8aeb175d012e35e86bf0d8201bc45a89f3014e2ef2020c6bd0d7e1b0405f403d8d7a1b040024033856e0012018c04100621af4019865317063064637805500ad00ce2f8804b0062006437386bd0d7e1b9402c805b00c2194c61d8c1901a600f402e805318ba0944129803306ce04d430484d7003230ec38e871f1c161cac8d28b4b184a2e9416c91a918e6032463582c103963dd2019c4d7003230ec2318fcb08be11242a38c71006631ac29c8a2b099602b4612405d803230ec35e86bf087e12f425083d11749016e35e8653170501660a486bf1b1213a42bd84d721e9015e2f880190d7a1afc23a846f18aa30dc21f84bd09420f445ce405589ae1b9c37486e50be2016c41291750a5e017407d817e80971a9c6c486f8806300c42f8855300aa154c2f886bd0d82135c0208b8300b601640a7845f08ba14bc2a0854718e22f740ee80191876034c03086e70d521a9c37486e518e6189c16084d3009602dc0bf8d9d1485010635e85128063017c00c86bd0dd21afc37286c10486053c7af8447097a028a00cc0570be200c435e86c10032193c1a98b8318e6378c6bf8c5d003e008487f8461184a318c3098467135e31bc03781631895006602080570d7a1aa435386c10c4e0c7c0318b830a2618b400c8243134e2db2031cd7f004201a202bc0570062010435f85f12212016c2bd805880af17c401886bf0082015c631846f0af631ba02bc0410d7a0c7c1a9405380e2015c029405b88f211d462e405998b211dc637405580aa015e02b90cf16f5015e234847116f1014635e86bf04a1012e02d81c4806321c40c1803080831af48d94031808200c400c870680831ab402082d305a24312020c70700320bba01fc52f027e151c014403b96de2dec3098b8480631af43608243007500ae00a89b2803715c4582400d801a005600189ba8027001c55f400d813a26943828991010e004c36889af001a1b5436986c30d62005400b8043006e18c44aa82fb134a265449689b3005e17c44af84ef0ba221741f287ff08fa266c2d59100802f010c03240158daa2554009804300ca00dc31886d1135e1b4c17d89a5132a26cc01785f10ba200b41f2899a802726b436889af001a1b4c36184930b9a004c17d8015019626442778849084e0b7200ac2fb0da226bc2e6800d0daa1b4c36186a7134a26544c884ef002a02d44af804b10921e54214831b130e30f431e401593221b4c4ca89a505f600343538493002a261c15d80c519f9005636889af0b9a1b0c19440138daa2552006c6d3159d001e1e186f70786001c42783990125001e1e18b2f15820d6412240038056019c001800710e206c439a40038056000c12e800d130a124c316808f00e50036006802b0006097400386bd002a125401f85190025005611480150c5a00ac00386bd008244b402880170bee00c2006c02b00ca1872001c02b001a001c02080150d7a124c00d80030c3a011c01885f700ad000e00a802b001a124c11480070d7a000c89680590eea01aa02cc493149e006c2af808f09ea365401f88390a51015e0c180178926293c00b402581b2034200bc2a501c2228a00ad12f000f0054015800700ca1b440208017074d005600a802b000e019436886b309260e641e18db1074e293c178806c802b00ac02b802506ba005202bc02b04ba00340038041002f10746ae40158e0200ac12e800d0452001c335866700ca124c49c86d50da61bfc473849d23621e7c42d862d2165001e36886d30d8600ac02084930c5a023c02b80070e0224e400a895b00c6156402c8229002d018e249806280b3262c047862d0dc60cfc42884ff120e260448440158056015c0038701131601041ac86710da6023c31686c30d6600542a4835d117e1b8c20f850e80af1b5424987750926010436986d10daa023c31686c30dc6214438086ff12ae23ec473809107c62f3c59d401587860e6400a912e809b1d8402c4041808200ae896802a8083010402688eb0af50136475804d0d7a015c067808f0c62010424980738e0224e44c58063067e22ba028c493011e0142026c041159e18b4026806780121872026c04d0d7a015c0678041092600dc47387010dfe255c3d8836100ce25f2035c62d0926372403540578ce21872026c13700e901062ce902d09ee1af424981c3009a015c02085fb0c8e041c430807307960f1c0948d2b0de60432039c59d0ef2000c22d84e880af167435e8399078641542fe864711ca2d22020c59d0ef2020c0e1804d0926015c2ce84f71bca010202bc1c30b3a1de4249890f1cda3572028c7750926026c859404d89ee1af406785fd138d012e3658310808b1a5c37b87b90de9010e004845880733ab41ab40098746002401c884f00ee1bda01cc00909260f0c4758038801340ec0c1903b0cf2010c3338009078640ec02186bd1efa19e4333800901160d6402580451c1217541dc84e2808b0d5c81180dc8087124c0268043008901361ac86bd1efa0bb41d1903b0cf216a43bd84b910e612fc10f80d70209011655a903b084219e45ad8631005d00e61e4903b0d7a02947be82310846) (ReplayFast.packedGroup 5 0xfc727832b04b1006e249801b004200fc2c38e4f04b200d443a83af0a0629c413482968043006405885cd092617bc40c87ab007e161c7278259006a00241d78a710a05006e249803a803300644de90528033138467f868308b1002e22c80098cea2d6c005801900a200241288025000617c400a86310c9e006c3af802a8037414441087ed0ff21294025882b0091002e5ae800b1f0601441d186750012006c2d4903b01aa193a005c03900160e8c00486750042014c0118357029e006c257804d06ca193c013404d8cea0e8c17680230036167c27082b3014640ec11d8f87040e2d7a011c4bf00450086028800b07460bb4004804d0042408c12340399c6200e2029c0510af640ec0c140518746002433a879d137a414c0984015802a26b2012c015004900be00a802e809f005417c404b802a2bc2024c01515f9010600a89a4807f00544af403d802a261a01dc015128100ce00a896c806300544c84029a04a0112013c2c50be100960ca83b10cea0092000c0011e0d00960008dd6804700047be401f80023c9a00dc0010de100660008c3c8007000c00c8aaf0e022aca00cc7090e062cf2008c0430039000e001899a800300040088157004e007c2af80530dd2004400c86e51d5a009c15b803c8003000436082590022000400f855f003216d41048151009500062f8801f0022000462184671bc63102000c0110be2006c26b8c411c62226c00c8c331816004400f847318962efc000820f0abe1af435386e90d7e1b94355852f007e00a45e8855702a203bc2da8c3f03e61fc41578c2913760a344fa842713c9007e008801f029a0064008801f029604fc71886bd0d8230e46238c15177a04dc18c8145180216d41f38271013e282a00fc0111c6217c400880190dce1af437486e50d823ab46bf8de3056e007c027802302c605740128c15174200c460040238dca006437482b70d7a1b04019813700de096403e8955135a269c01186a080671b9400c86e9056e004437386bd0d82311c6058095172e057c5fd803183922352012c01102c60092013ce31002100960ab8bbc8037004435e86bf22f1004600885f10d7e006c4f940118be2462c00c86e90d7e00445bf803116f6009c5bc840509b215ec2a1866516ce00945ba80410b6a0fe40aa87bd100e2d9416c8b71009203645b7803b042500960088b7f23161afc0188b7b0af6150c5b38b8509a200645b982c10a5e05840ad8b6b004a2d92013c6bd0d7e00443608c2f235a006435e86e90dca1b040198b6c8023006435e86bf004e00440188c3918b210fc74e840b09422e843b083d1182900c602a918a8023009c02880312316)) (q (ReplayFast.packedGroup 3 0xb478a400590e221cc4de89ca800708bc72780850f29000600c80170ce6000419191470dee003400882028003002c00b8673003202c4249800100ca090c00280030d5e197c22483530c9e340c67c86131a0d000e03280170ce6006432780288003124c01d8019016200ac2e88001003a0d4c00a804f207e0082000c017001a21c4020803f022600c43848033000208dc37a86f70b560ebc1bf873505d2000a000c5a7074a000200bc03d0032006c00b8043006e17c4318801d00560104018802f237223ac001401b8926006c00580048037005400c80b100361e6c40f83531f81006e249803b002a006c01580190926) (q (ReplayFast.packedGroup 2 0x2002d12d0001000e00686710cd200ac33a80150926001400086d5026e44b4110865900062812006c871000a1cec0004005801e0e7433a8005001a153c7c1400d800a0f5400686f6801f00141ea80c30172004434980450df61acc05d83971b62003a008c5e91f06001600280c7022e0f4c36986fb0b86) (ReplayFast.packedGroup 1 0x15e80970066000400480890009000622c80470002002c00184ed07862b6c0068007210a1a4400f86f70df6162435981ed095601e2006c0470026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29721 : (runProg 6 (evenMask 217) (s29721,get4 s29721 0) p29721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h72 h76 h84 h100 h104 h112 h119 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s29721 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u12 12),Z5341,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1658 u128 128),Z6334,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2608⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4288 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z5544 u112 112),Z1070,Z1070⟩,⟨Z1885,Z6814,Z1885,Z1885⟩,(R Z2847 u63 63)⟩,⟨⟨(R Z464 u12 12),(R Z5022 u112 112),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1250 57),(R Z5748 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2125 121),Z7529,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z632,(R (R Z5138 u20 20) u84 84),Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),Z6018,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2316 u46 46) u61 61),Z3521⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z5380 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1720,Z6422,Z1720,Z1720⟩,Z2655⟩,⟨⟨(R Z294 u72 72),(R (R Z4666 u112 112) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1108,(R Z5610 u112 112),Z1108,Z1108⟩,⟨Z1924,Z6891,Z1924,Z1924⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z515 u12 12),(R (R Z5064 u20 20) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5789 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2177,Z7612,Z2177,Z2177⟩,Z3353⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5174 u20 20) u84 84) u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1539 126),Z6086,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u126 Z2384 126),Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z911 u84 84),(R Z5429 u124 124),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1760 u100 100),Z6538,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2680⟩,⟨⟨(R u71 Z329 71),Z4939,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5639,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1966 104),Z6975,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5086 u20 20) u84 84) u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1372,(R Z5830 u124 124),Z1372,Z1372⟩,⟨Z2220,Z7751,Z2220,Z2220⟩,Z3415⟩,⟨⟨Z700,(R Z5220 u124 124),Z700,Z700⟩,⟨Z1582,Z6162,Z1582,Z1582⟩,(R u127 Z2446 127),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R Z5479 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1815 u100 100),Z6638,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2767 u119 119) u125 125)⟩,⟨⟨(R u1 Z402 1),Z4985,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),(R (R Z5687 u100 100) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2059 104),Z7250,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3091⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1398,(R Z5869 u124 124),Z1398,Z1398⟩,⟨Z2243,(R Z7842 u119 119),Z2243,Z2243⟩,Z3458⟩,⟨⟨(R u71 Z733 71),Z5271,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1612,Z6234,Z1612,Z1612⟩,(R u121 Z2550 121),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z796 76),Z5347,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1672 1),Z6358,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2613⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4408,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,(R (R Z5570 u112 112) u124 124),Z1075,Z1075⟩,⟨Z1897,Z6859,Z1897,Z1897⟩,(R Z2851 u63 63)⟩,⟨⟨(R u76 Z477 76),(R Z5038 u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),(R Z5759 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,Z7568,Z2136,Z2136⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z641,(R (R Z5148 u20 20) u84 84),Z641,Z641⟩,⟨Z1484,Z6034,Z1484,Z1484⟩,Z2325,Z3530⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z5395 u124 124),Z864,Z864⟩,⟨Z1729,Z6454,Z1729,Z1729⟩,(R Z2662 u119 119)⟩,⟨⟨Z298,(R (R Z4905 u20 20) u84 84),Z298,Z298⟩,⟨Z1119,(R Z5615 u124 124),Z1119,Z1119⟩,⟨(R (R Z1949 u46 46) u54 54),Z6895,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u76 Z520 76),(R (R Z5069 u20 20) u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1336,(R Z5797 u112 112),Z1336,Z1336⟩,⟨Z2186,Z7628,Z2186,Z2186⟩,Z3372⟩,⟨⟨Z681,(R (R Z5179 u20 20) u84 84),Z681,Z681⟩,⟨(R u126 Z1545 126),Z6102,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2396 u112 112),Z3586⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3839,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z915,Z5437,Z915,Z915⟩,⟨(R Z1764 u100 100),Z6558,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2693⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4953,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u7 Z1146 7),(R Z5648 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z6997,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z579 76),(R (R Z5092 u20 20) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1378,(R Z5839 u112 112),Z1378,Z1378⟩,⟨Z2226,(R Z7765 u119 119),Z2226,Z2226⟩,Z3422⟩,⟨⟨Z704,Z5237,Z704,Z704⟩,⟨(R u127 Z1588 127),Z6178,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u64 Z2473 64),Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4116 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R Z5489 u112 112),Z1032,Z1032⟩,⟨Z1821,Z6662,Z1821,Z1821⟩,(R u126 Z2800 126)⟩,⟨⟨(R u65 Z422 65),(R Z4997 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1212,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1212,Z1212⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),Z7322,(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z595 76),(R (R Z5121 u20 20) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5966,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,Z2248,Z3472⟩,⟨⟨(R u71 Z742 71),(R Z5283 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1633,Z6254,Z1633,Z1633⟩,Z2564,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z5356 u100 100) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z6374,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2623⟩,⟨⟨Z267,(R (R Z4488 u100 100) u112 112),Z267,Z267⟩,⟨Z1082,(R Z5595 u100 100),Z1082,Z1082⟩,⟨Z1905,Z6879,Z1905,Z1905⟩,Z2917⟩,⟨⟨(R u76 Z481 76),(R Z5045 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),(R Z5769 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7590,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3321⟩,⟨⟨Z650,(R (R (R Z5155 u20 20) u84 84) u124 124),Z650,Z650⟩,⟨(R Z1496 u125 125),Z6050,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2336,Z3547⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,(R Z5400 u112 112),Z884,Z884⟩,⟨Z1743,(R Z6490 u119 119),Z1743,Z1743⟩,Z2666⟩,⟨⟨(R u7 Z314 7),(R (R Z4915 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1125,Z5629,Z1125,Z1125⟩,⟨(R u104 Z1953 104),(R Z6900 u119 119),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z526 76),(R (R Z5075 u20 20) u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1340,(R Z5805 u124 124),Z1340,Z1340⟩,⟨Z2194,Z7705,Z2194,Z2194⟩,Z3382⟩,⟨⟨Z685,(R (R Z5187 u20 20) u84 84),Z685,Z685⟩,⟨Z1554,Z6118,Z1554,Z1554⟩,(R Z2425 u63 63),Z3594⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R (R Z5452 u100 100) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1787,Z6586,Z1787,Z1787⟩,(R (R (R Z2717 u84 84) u100 100) u124 124)⟩,⟨⟨(R u7 Z339 7),(R Z4959 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R Z5665 u100 100) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),Z7058,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u76 Z583 76),(R (R Z5097 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1385,(R Z5844 u112 112),Z1385,Z1385⟩,⟨Z2233,Z7799,Z2233,Z2233⟩,Z3428⟩,⟨⟨(R u7 Z713 7),Z5243,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1592 127),Z6194,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u57 Z2518 57),Z3647⟩⟩,⟨⟨⟨Z141,(R (R (R Z4164 u20 20) u84 84) u112 112),Z141,Z141⟩,⟨Z1049,(R Z5497 u124 124),Z1049,Z1049⟩,⟨Z1828,Z6702,Z1828,Z1828⟩,(R u126 Z2809 126)⟩,⟨⟨(R u65 Z430 65),Z5012,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5715 u124 124),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u57 Z2089 57),Z7451,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z599,(R (R (R Z5128 u20 20) u84 84) u100 100),Z599,Z599⟩,⟨(R u76 Z1426 76),Z5982,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2256,Z3498⟩,⟨⟨(R u71 Z749 71),(R Z5295 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,Z6286,Z1640,Z1640⟩,(R (R Z2585 u54 54) u58 58),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z5369,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z6394,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2643⟩,⟨⟨Z272,(R Z4582 u124 124),Z272,Z272⟩,⟨Z1103,Z5603,Z1103,Z1103⟩,⟨Z1920,Z6887,Z1920,Z1920⟩,(R u57 Z2939 57)⟩,⟨⟨Z491,(R (R Z5059 u20 20) u84 84),Z491,Z491⟩,⟨Z1302,(R Z5777 u124 124),Z1302,Z1302⟩,⟨Z2166,Z7595,Z2166,Z2166⟩,Z3325⟩,⟨⟨Z654,(R (R Z5167 u20 20) u84 84),Z654,Z654⟩,⟨(R u126 Z1530 126),Z6066,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2346 u125 125),Z3566⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3822,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,Z5408,Z897,Z897⟩,⟨Z1756,Z6518,Z1756,Z1756⟩,Z2671⟩,⟨⟨(R u71 Z324 71),Z4927,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R Z5634 u112 112),Z1129,Z1129⟩,⟨(R u104 Z1961 104),Z6949,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z2963 121)⟩,⟨⟨Z538,(R (R (R Z5081 u20 20) u84 84) u112 112),Z538,Z538⟩,⟨Z1349,(R Z5819 u112 112),Z1349,Z1349⟩,⟨Z2208,Z7734,Z2208,Z2208⟩,Z3388⟩,⟨⟨Z692,(R Z5201 u112 112),Z692,Z692⟩,⟨(R Z1578 u63 63),Z6138,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u127 Z2439 127),Z3610⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R Z5466 u112 112),Z958,Z958⟩,⟨Z1803,Z6614,Z1803,Z1803⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u1 Z389 1),(R Z4972 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5675 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7168,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1391,(R Z5855 u124 124),Z1391,Z1391⟩,⟨Z2239,(R Z7822 u119 119),Z2239,Z2239⟩,Z3445⟩,⟨⟨(R u7 Z720 7),(R Z5266 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1598 127),Z6218,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u121 Z2542 121),Z3656⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4183 u20 20) u84 84) u124 124),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1058,(R Z5522 u100 100),Z1058,Z1058⟩,⟨Z1838,Z6757,Z1838,Z1838⟩,(R u126 Z2816 126)⟩,⟨⟨Z459,Z5016,Z459,Z459⟩,⟨Z1235,(R Z5734 u112 112),Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z7499,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z621,(R (R (R Z5133 u20 20) u84 84) u100 100),Z621,Z621⟩,⟨Z1458,Z5998,Z1458,Z1458⟩,(R u76 Z2272 76),Z3505⟩,⟨⟨Z773,(R Z5308 u124 124),Z773,Z773⟩,⟨(R Z1654 u128 128),Z6306,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2596,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z785 76),Z5342,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1659,Z6342,Z1659,Z1659⟩,Z2610⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4305 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,Z5562,Z1072,Z1072⟩,⟨Z1893,Z6844,Z1893,Z1893⟩,Z2848⟩,⟨⟨(R u76 Z467 76),(R Z5027 u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1265 121),(R Z5750 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z7550,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z635,(R (R (R Z5141 u20 20) u84 84) u112 112),Z635,Z635⟩,⟨Z1475,Z6022,Z1475,Z1475⟩,(R (R Z2318 u46 46) u61 61),Z3522⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z5383 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z6434,Z1723,Z1723⟩,Z2659⟩,⟨⟨(R Z295 u72 72),(R (R Z4668 u112 112) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1112,Z5611,Z1112,Z1112⟩,⟨Z1931,Z6892,Z1931,Z1931⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5066 u20 20) u84 84) u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1316,Z5791,Z1316,Z1316⟩,⟨Z2180,Z7614,Z2180,Z2180⟩,Z3355⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5175 u20 20) u84 84) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),Z6090,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2391 126),Z3581⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z912 u84 84),Z5432,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1761 u100 100),Z6542,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2683⟩,⟨⟨(R u71 Z330 71),Z4942,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5641 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1969,Z6976,Z1969,Z1969⟩,Z3018⟩,⟨⟨(R u76 Z576 76),(R (R Z5088 u20 20) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1373,(R Z5833 u124 124),Z1373,Z1373⟩,⟨Z2222,Z7752,Z2222,Z2222⟩,Z3417⟩,⟨⟨Z701,Z5225,Z701,Z701⟩,⟨(R u127 Z1583 127),(R Z6166 u119 119),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R Z2449 u112 112),Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R Z5481 u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1816 u100 100),Z6646,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2769 u119 119) u125 125)⟩,⟨⟨(R u65 Z415 65),Z4987,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),(R (R Z5688 u100 100) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),Z7288,(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u76 Z592 76),(R (R Z5117 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1401,Z5954,Z1401,Z1401⟩,⟨Z2244,(R Z7851 u119 119),Z2244,Z2244⟩,Z3469⟩,⟨⟨(R u71 Z736 71),Z5272,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,Z6238,Z1614,Z1614⟩,(R u121 Z2551 121),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z808 u72 72) u112 112),(R Z5350 u124 124),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u65 Z1689 65),Z6362,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2617⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4416 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5588 u100 100),Z1076,Z1076⟩,⟨Z1899,Z6861,Z1899,Z1899⟩,Z2878⟩,⟨⟨(R u76 Z478 76),(R Z5039 u112 112),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1274 121),(R Z5761 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2138,Z7578,Z2138,Z2138⟩,Z3317⟩,⟨⟨Z646,(R (R (R Z5150 u20 20) u84 84) u112 112),Z646,Z646⟩,⟨Z1485,Z6038,Z1485,Z1485⟩,Z2330,Z3531⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z869,(R Z5397 u112 112),Z869,Z869⟩,⟨Z1732,Z6462,Z1732,Z1732⟩,Z2663⟩,⟨⟨(R u7 Z304 7),(R (R Z4906 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,(R Z5618 u112 112),Z1121,Z1121⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6897,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u76 Z522 76),(R (R Z5070 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1337,(R Z5798 u112 112),Z1337,Z1337⟩,⟨Z2187,Z7639,Z2187,Z2187⟩,Z3373⟩,⟨⟨Z682,(R (R Z5180 u20 20) u84 84),Z682,Z682⟩,⟨(R u126 Z1546 126),Z6106,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2401,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z916 u84 84),(R Z5441 u124 124),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1765,Z6562,Z1765,Z1765⟩,(R (R Z2714 u84 84) u124 124)⟩,⟨⟨(R u7 Z335 7),(R Z4954 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5650 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z6999,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z580 76),(R (R Z5093 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1379,(R Z5840 u112 112),Z1379,Z1379⟩,⟨Z2228,Z7766,Z2228,Z2228⟩,Z3424⟩,⟨⟨Z705,Z5238,Z705,Z705⟩,⟨(R u127 Z1589 127),Z6182,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2507,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4139 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5490 u112 112),Z1044,Z1044⟩,⟨Z1822,Z6666,Z1822,Z1822⟩,(R u126 Z2803 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5000 u100 100) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1217,(R (R Z5696 u100 100) u124 124),Z1217,Z1217⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112),Z7393,(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z596 76),(R (R Z5122 u20 20) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5970,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,Z2250,Z3489⟩,⟨⟨(R u71 Z745 71),(R Z5285 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1635,Z6258,Z1635,Z1635⟩,Z2576,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5359 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z6378,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2632⟩,⟨⟨Z268,(R Z4548 u124 124),Z268,Z268⟩,⟨Z1088,(R (R Z5596 u100 100) u124 124),Z1088,Z1088⟩,⟨Z1909,Z6884,Z1909,Z1909⟩,(R u104 Z2920 104)⟩,⟨⟨(R u76 Z482 76),Z5047,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1280 121),(R Z5770 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7591,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3322⟩,⟨⟨Z651,(R (R (R Z5158 u20 20) u84 84) u112 112),Z651,Z651⟩,⟨(R Z1497 u125 125),Z6054,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2342 u125 125),Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R (R Z5401 u112 112) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1744,Z6494,Z1744,Z1744⟩,Z2667⟩,⟨⟨(R u7 Z315 7),(R (R Z4916 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1126,(R Z5630 u124 124),Z1126,Z1126⟩,⟨(R u104 Z1954 104),Z6920,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1341,(R Z5809 u124 124),Z1341,Z1341⟩,⟨Z2196,Z7708,Z2196,Z2196⟩,Z3384⟩,⟨⟨Z686,(R (R (R Z5188 u20 20) u84 84) u124 124),Z686,Z686⟩,⟨Z1565,Z6122,Z1565,Z1565⟩,(R Z2426 u63 63),Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z942 u20 20),(R Z5457 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,Z6594,Z1788,Z1788⟩,(R (R (R Z2718 u84 84) u100 100) u124 124)⟩,⟨⟨(R u7 Z340 7),Z4961,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z5666 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z7072,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u76 Z584 76),(R (R Z5098 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1387,(R (R Z5845 u112 112) u124 124),Z1387,Z1387⟩,⟨Z2236,Z7801,Z2236,Z2236⟩,Z3430⟩,⟨⟨(R u7 Z714 7),(R Z5245 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1594 127),Z6198,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2535 121),Z3649⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4170 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1051,(R Z5501 u124 124),Z1051,Z1051⟩,⟨Z1832,(R Z6710 u119 119),Z1832,Z1832⟩,(R u126 Z2812 126)⟩,⟨⟨(R u65 Z431 65),Z5013,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u72 72),(R Z5730 u124 124),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u57 Z2095 57),Z7484,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 Z3256 127)⟩,⟨⟨Z609,(R (R (R Z5129 u20 20) u84 84) u100 100),Z609,Z609⟩,⟨(R u76 Z1432 76),Z5986,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2259,Z3500⟩,⟨⟨(R u71 Z751 71),(R (R Z5296 u112 112) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1643,Z6294,Z1643,Z1643⟩,(R (R Z2586 u54 54) u58 58),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z5371 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z6398 u119 119),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2647⟩,⟨⟨Z290,(R Z4594 u112 112),Z290,Z290⟩,⟨Z1105,Z5604,Z1105,Z1105⟩,⟨Z1921,Z6888,Z1921,Z1921⟩,(R u57 Z2940 57)⟩,⟨⟨Z493,(R (R Z5060 u20 20) u84 84),Z493,Z493⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5781 u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2167,(R Z7596 u119 119),Z2167,Z2167⟩,Z3326⟩,⟨⟨Z657,(R (R (R Z5170 u20 20) u84 84) u124 124),Z657,Z657⟩,⟨(R u126 Z1533 126),Z6070,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2347 u125 125),Z3568⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z899,(R Z5413 u124 124),Z899,Z899⟩,⟨Z1757,Z6526,Z1757,Z1757⟩,Z2674⟩,⟨⟨(R u71 Z325 71),(R Z4930 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z5635 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1962 104),Z6955,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z545,(R (R Z5082 u20 20) u84 84),Z545,Z545⟩,⟨Z1358,(R Z5820 u112 112),Z1358,Z1358⟩,⟨Z2210,Z7739,Z2210,Z2210⟩,Z3390⟩,⟨⟨Z693,Z5204,Z693,Z693⟩,⟨(R Z1579 u63 63),Z6146,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u127 Z2441 127),Z3611⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,(R Z5471 u124 124),Z961,Z961⟩,⟨Z1808,Z6618,Z1808,Z1808⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u1 Z392 1),Z4980,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1177 u119 119),(R Z5676 u100 100),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u71 Z2016 71),Z7200,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5108 u20 20) u84 84) u112 112),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1393,(R Z5858 u124 124),Z1393,Z1393⟩,⟨Z2240,Z7828,Z2240,Z2240⟩,Z3446⟩,⟨⟨(R u7 Z722 7),Z5268,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1600,Z6222,Z1600,Z1600⟩,(R u121 Z2544 121),Z3661⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4184 u20 20) u84 84) u124 124),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1060,(R Z5523 u100 100),Z1060,Z1060⟩,⟨(R Z1839 u40 40),Z6760,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u126 Z2818 126)⟩,⟨⟨Z460,Z5017,Z460,Z460⟩,⟨(R u57 Z1239 57),(R Z5735 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z7508,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z625,(R (R (R Z5134 u20 20) u84 84) u100 100),Z625,Z625⟩,⟨Z1461,Z6002,Z1461,Z1461⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3506⟩,⟨⟨Z774,(R Z5320 u112 112),Z774,Z774⟩,⟨(R Z1655 u128 128),Z6310,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2602,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,(R Z5345 u112 112),Z787,Z787⟩,⟨(R u1 Z1663 1),Z6350,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2611⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4306 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,(R Z5568 u112 112),Z1073,Z1073⟩,⟨Z1894,Z6846,Z1894,Z1894⟩,(R Z2849 u63 63)⟩,⟨⟨(R u76 Z469 76),(R Z5036 u112 112),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1268 121),(R Z5754 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z7562,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z637,(R (R Z5142 u20 20) u84 84),Z637,Z637⟩,⟨Z1476,(R Z6026 u119 119),Z1476,Z1476⟩,(R (R Z2320 u46 46) u61 61),Z3524⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z5388 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,Z6442,Z1724,Z1724⟩,(R Z2660 u119 119)⟩,⟨⟨(R Z296 u72 72),(R Z4716 u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1114,Z5612,Z1114,Z1114⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6893,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z518 u12 12),(R (R Z5067 u20 20) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1322,(R Z5794 u124 124),Z1322,Z1322⟩,⟨Z2183,Z7621,Z2183,Z2183⟩,Z3357⟩,⟨⟨Z679,(R (R (R (R Z5176 u20 20) u84 84) u112 112) u124 124),Z679,Z679⟩,⟨(R u126 Z1542 126),Z6094,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2393 126),Z3583⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),Z5433,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1762 u100 100),Z6546,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2689 u20 20)⟩,⟨⟨(R u71 Z331 71),(R Z4945 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5643,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1975,Z6978,Z1975,Z1975⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z577 76),(R (R Z5089 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1375,(R Z5835 u124 124),Z1375,Z1375⟩,⟨Z2223,(R Z7753 u119 119),Z2223,Z2223⟩,Z3418⟩,⟨⟨Z702,(R Z5228 u112 112),Z702,Z702⟩,⟨Z1584,Z6170,Z1584,Z1584⟩,Z2461,Z3637⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z5486 u124 124),Z969,Z969⟩,⟨Z1817,(R Z6650 u119 119),Z1817,Z1817⟩,(R Z2770 u125 125)⟩,⟨⟨(R u65 Z418 65),(R Z4989 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),(R (R Z5689 u100 100) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),Z7297,(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z593 76),(R (R Z5118 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1407,Z5958,Z1407,Z1407⟩,Z2245,Z3470⟩,⟨⟨(R u71 Z739 71),(R Z5275 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u64 Z1616 64),Z6242,(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2560,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R Z5353 u100 100),Z811,Z811⟩,⟨(R u65 Z1692 65),Z6366,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2619⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4442 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R (R Z5591 u100 100) u112 112),Z1077,Z1077⟩,⟨Z1902,Z6865,Z1902,Z1902⟩,Z2885⟩,⟨⟨(R u76 Z479 76),(R (R Z5040 u112 112) u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),(R Z5766 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z7588,Z2151,Z2151⟩,Z3318⟩,⟨⟨Z647,(R (R Z5151 u20 20) u84 84),Z647,Z647⟩,⟨Z1487,Z6042,Z1487,Z1487⟩,Z2332,Z3545⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,(R Z5398 u112 112),Z873,Z873⟩,⟨Z1734,Z6478,Z1734,Z1734⟩,(R Z2664 u119 119)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1123,(R Z5623 u124 124),Z1123,Z1123⟩,⟨(R u104 Z1951 104),Z6898,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u76 Z523 76),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1338,(R Z5799 u112 112),Z1338,Z1338⟩,⟨Z2188,Z7683,Z2188,Z2188⟩,Z3375⟩,⟨⟨Z683,(R (R (R Z5181 u20 20) u84 84) u124 124),Z683,Z683⟩,⟨Z1547,Z6110,Z1547,Z1547⟩,Z2402,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R Z5444 u100 100),Z917,Z917⟩,⟨Z1771,(R Z6566 u119 119),Z1771,Z1771⟩,(R (R Z2715 u84 84) u100 100)⟩,⟨⟨(R u7 Z336 7),Z4955,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R (R Z5656 u100 100) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z7012,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1381,(R (R Z5841 u112 112) u124 124),Z1381,Z1381⟩,⟨Z2230,(R Z7768 u119 119),Z2230,Z2230⟩,Z3425⟩,⟨⟨(R u7 Z707 7),(R Z5240 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1590,Z6186,Z1590,Z1590⟩,(R u57 Z2509 57),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4162 u20 20) u84 84) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z5491 u112 112),Z1046,Z1046⟩,⟨Z1826,(R Z6670 u119 119),Z1826,Z1826⟩,(R u126 Z2806 126)⟩,⟨⟨(R u65 Z427 65),Z5008,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1223,(R Z5699 u100 100),Z1223,Z1223⟩,⟨Z2083,Z7401,Z2083,Z2083⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5125 u20 20) u84 84) u124 124),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1421,Z5974,Z1421,Z1421⟩,Z2253,Z3491⟩,⟨⟨(R u71 Z746 71),(R Z5290 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,Z6262,Z1637,Z1637⟩,(R (R Z2581 u54 54) u58 58),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z5361 u100 100) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6386,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2635⟩,⟨⟨Z269,Z4554,Z269,Z269⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5601 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1914,Z6885,Z1914,Z1914⟩,(R u104 Z2923 104)⟩,⟨⟨Z483,(R Z5052 u124 124),Z483,Z483⟩,⟨Z1282,(R Z5771 u112 112),Z1282,Z1282⟩,⟨(R (R Z2162 u46 46) u58 58),Z7593,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3323⟩,⟨⟨Z652,(R (R (R Z5163 u20 20) u84 84) u124 124),Z652,Z652⟩,⟨(R Z1498 u125 125),Z6058,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2344 u125 125),Z3563⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),Z5404,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1746,Z6502,Z1746,Z1746⟩,Z2668⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4919 u20 20) u84 84) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1127,(R Z5632 u112 112),Z1127,Z1127⟩,⟨Z1955,Z6922,Z1955,Z1955⟩,(R u121 Z2961 121)⟩,⟨⟨Z531,(R (R Z5078 u20 20) u84 84),Z531,Z531⟩,⟨Z1346,(R Z5812 u124 124),Z1346,Z1346⟩,⟨Z2198,Z7714,Z2198,Z2198⟩,Z3385⟩,⟨⟨Z687,(R (R (R Z5190 u20 20) u84 84) u124 124),Z687,Z687⟩,⟨Z1574,Z6130,Z1574,Z1574⟩,(R Z2427 u63 63),Z3606⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R Z5462 u124 124),Z943,Z943⟩,⟨Z1790,Z6602,Z1790,Z1790⟩,Z2719⟩,⟨⟨(R u7 Z342 7),Z4962,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R Z5670 u100 100) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7097,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5100 u20 20) u84 84) u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1389,(R (R Z5848 u112 112) u124 124),Z1389,Z1389⟩,⟨Z2237,Z7813,Z2237,Z2237⟩,Z3441⟩,⟨⟨(R u7 Z716 7),(R (R Z5256 u100 100) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1595 127),Z6202,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2538 121),Z3651⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4171 u20 20) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1053,(R Z5504 u124 124),Z1053,Z1053⟩,⟨Z1833,Z6713,Z1833,Z1833⟩,(R u126 Z2813 126)⟩,⟨⟨Z436,(R Z5014 u112 112),Z436,Z436⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z5732 u112 112),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u121 Z2112 121),Z7491,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z615,(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),Z615,Z615⟩,⟨(R (R Z1442 u84 84) u124 124),Z5990,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,(R Z2264 u12 12),Z3501⟩,⟨⟨Z754,(R Z5301 u124 124),Z754,Z754⟩,⟨Z1646,Z6298,Z1646,Z1646⟩,Z2589,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z5373,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z6410,Z1706,Z1706⟩,Z2648⟩,⟨⟨Z291,(R Z4614 u124 124),Z291,Z291⟩,⟨Z1106,Z5605,Z1106,Z1106⟩,⟨Z1922,Z6889,Z1922,Z1922⟩,(R u57 Z2941 57)⟩,⟨⟨Z509,(R (R (R Z5061 u20 20) u84 84) u100 100),Z509,Z509⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5784 u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2171,Z7598,Z2171,Z2171⟩,Z3351⟩,⟨⟨Z663,(R (R (R Z5172 u20 20) u84 84) u112 112),Z663,Z663⟩,⟨(R u126 Z1535 126),Z6074,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2380 126),Z3569⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,(R Z5424 u112 112),Z908,Z908⟩,⟨Z1758,(R Z6530 u119 119),Z1758,Z1758⟩,Z2677⟩,⟨⟨(R u71 Z326 71),Z4933,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R (R Z5636 u112 112) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1963 104),Z6961,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u76 Z573 76),(R (R Z5083 u20 20) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1363,(R (R Z5821 u112 112) u124 124),Z1363,Z1363⟩,⟨Z2212,Z7748,Z2212,Z2212⟩,Z3412⟩,⟨⟨Z696,Z5213,Z696,Z696⟩,⟨Z1580,Z6154,Z1580,Z1580⟩,(R u127 Z2443 127),Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R Z5474 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1813 u100 100),Z6622,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2764⟩,⟨⟨(R u1 Z398 1),Z4981,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R (R Z5678 u100 100) u124 124),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z7207,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u64 Z3088 64)⟩,⟨⟨(R u76 Z589 76),(R (R Z5111 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1394,(R Z5860 u124 124),Z1394,Z1394⟩,⟨Z2241,(R Z7829 u119 119),Z2241,Z2241⟩,Z3451⟩,⟨⟨(R u7 Z723 7),Z5269,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z6226,Z1606,Z1606⟩,(R u121 Z2547 121),Z3663⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4248 u124 124),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1064,(R (R Z5525 u100 100) u112 112),Z1064,Z1064⟩,⟨Z1871,Z6767,Z1871,Z1871⟩,Z2832⟩,⟨⟨(R Z461 u12 12),(R Z5019 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),(R (R Z5736 u112 112) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z7518,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨Z628,(R (R (R Z5135 u20 20) u84 84) u100 100),Z628,Z628⟩,⟨(R (R Z1469 u30 30) u61 61),Z6006,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2295,Z3517⟩,⟨⟨(R Z779 u12 12),(R Z5325 u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1656 u128 128),Z6314,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2605,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z790 76),Z5346,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1666 1),Z6354,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2612⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4307 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,(R Z5569 u112 112),Z1074,Z1074⟩,⟨Z1895,Z6856,Z1895,Z1895⟩,(R Z2850 u63 63)⟩,⟨⟨(R u76 Z470 76),(R Z5037 u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1270 121),Z5758,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2131,(R Z7566 u119 119),Z2131,Z2131⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z638,(R (R (R Z5146 u20 20) u84 84) u124 124),Z638,Z638⟩,⟨Z1481,Z6030,Z1481,Z1481⟩,Z2323,Z3525⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R Z5390 u112 112),Z859,Z859⟩,⟨Z1726,(R Z6446 u119 119),Z1726,Z1726⟩,(R Z2661 u119 119)⟩,⟨⟨(R Z297 u72 72),(R (R Z4904 u20 20) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1115,Z5614,Z1115,Z1115⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6894,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u121 Z2949 121)⟩,⟨⟨Z519,(R (R Z5068 u20 20) u84 84),Z519,Z519⟩,⟨Z1328,(R Z5796 u112 112),Z1328,Z1328⟩,⟨Z2185,(R Z7622 u119 119),Z2185,Z2185⟩,Z3359⟩,⟨⟨Z680,(R (R Z5178 u20 20) u84 84),Z680,Z680⟩,⟨(R u126 Z1544 126),(R Z6098 u119 119),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 Z2394 126),Z3585⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z914 u84 84),(R Z5436 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1763,Z6554,Z1763,Z1763⟩,(R Z2690 u20 20)⟩,⟨⟨(R u71 Z332 71),Z4948,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5647,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,Z6988,Z1977,Z1977⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1376,(R Z5838 u112 112),Z1376,Z1376⟩,⟨Z2224,Z7764,Z2224,Z2224⟩,Z3420⟩,⟨⟨Z703,Z5236,Z703,Z703⟩,⟨(R u127 Z1586 127),Z6174,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u64 Z2464 64),Z3639⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4086,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5488 u112 112),Z1023,Z1023⟩,⟨Z1820,Z6658,Z1820,Z1820⟩,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨(R u65 Z421 65),(R (R Z4995 u100 100) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,(R (R Z5690 u100 100) u112 112),Z1210,Z1210⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u112 112),Z7310,(R (R u104 (R Z2080 u72 72) 104) u112 112),(R (R u104 (R Z2080 u72 72) 104) u112 112)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5120 u20 20) u84 84) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5962,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,Z2247,Z3471⟩,⟨⟨(R u71 Z740 71),(R Z5278 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1623,Z6246,Z1623,Z1623⟩,Z2563,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z5354 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z6370,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2620⟩,⟨⟨Z247,(R (R Z4486 u100 100) u112 112),Z247,Z247⟩,⟨Z1079,(R Z5592 u100 100),Z1079,Z1079⟩,⟨Z1903,Z6867,Z1903,Z1903⟩,(R u104 Z2916 104)⟩,⟨⟨(R u76 Z480 76),Z5043,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1277 121),(R Z5768 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7589,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3319⟩,⟨⟨Z649,(R (R Z5152 u20 20) u84 84),Z649,Z649⟩,⟨(R Z1495 u125 125),Z6046,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2334,Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z5399 u112 112),Z882,Z882⟩,⟨Z1737,Z6486,Z1737,Z1737⟩,(R Z2665 u119 119)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4914 u20 20) u84 84) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1124,(R Z5625 u112 112),Z1124,Z1124⟩,⟨(R u104 Z1952 104),Z6899,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z525 76),(R (R Z5073 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1339,(R (R Z5800 u112 112) u124 124),Z1339,Z1339⟩,⟨Z2189,Z7693,Z2189,Z2189⟩,Z3376⟩,⟨⟨Z684,(R (R (R Z5185 u20 20) u84 84) u124 124),Z684,Z684⟩,⟨Z1553,Z6114,Z1553,Z1553⟩,Z2423,Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R (R Z5447 u100 100) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1773,Z6570,Z1773,Z1773⟩,(R (R (R Z2716 u84 84) u100 100) u124 124)⟩,⟨⟨(R u7 Z337 7),Z4956,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5663 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z7032,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z582 76),(R (R Z5096 u20 20) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1384,(R Z5843 u112 112),Z1384,Z1384⟩,⟨Z2232,Z7792,Z2232,Z2232⟩,Z3427⟩,⟨⟨(R u7 Z710 7),Z5241,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1591,Z6190,Z1591,Z1591⟩,(R u57 Z2512 57),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4163 u20 20) u84 84) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R (R Z5492 u112 112) u124 124),Z1047,Z1047⟩,⟨Z1827,Z6694,Z1827,Z1827⟩,(R u126 Z2807 126)⟩,⟨⟨(R u65 Z428 65),(R Z5010 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5700 u100 100) u124 124),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u57 Z2086 57),Z7413,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1423 76),Z5978,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2254,Z3493⟩,⟨⟨(R u71 Z748 71),(R Z5294 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,Z6278,Z1638,Z1638⟩,(R (R Z2582 u54 54) u58 58),Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z5366 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z6390,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2642⟩,⟨⟨Z270,(R Z4562 u112 112),Z270,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),Z5602,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1919,Z6886,Z1919,Z1919⟩,(R (R Z2926 u119 119) u128 128)⟩,⟨⟨Z485,(R (R Z5058 u20 20) u84 84),Z485,Z485⟩,⟨Z1288,(R (R Z5772 u112 112) u124 124),Z1288,Z1288⟩,⟨Z2164,Z7594,Z2164,Z2164⟩,Z3324⟩,⟨⟨Z653,(R (R (R Z5165 u20 20) u84 84) u112 112),Z653,Z653⟩,⟨(R Z1499 u125 125),Z6062,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2345 u125 125),Z3564⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨Z895,(R Z5406 u124 124),Z895,Z895⟩,⟨Z1755,Z6506,Z1755,Z1755⟩,Z2669⟩,⟨⟨(R u7 Z317 7),Z4924,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1128,(R Z5633 u112 112),Z1128,Z1128⟩,⟨Z1957,Z6936,Z1957,Z1957⟩,(R u121 Z2962 121)⟩,⟨⟨Z535,(R (R Z5079 u20 20) u84 84),Z535,Z535⟩,⟨Z1347,(R Z5817 u112 112),Z1347,Z1347⟩,⟨Z2207,Z7728,Z2207,Z2207⟩,Z3386⟩,⟨⟨Z689,Z5195,Z689,Z689⟩,⟨(R Z1577 u63 63),Z6134,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2438,Z3609⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z956,Z5464,Z956,Z956⟩,⟨Z1791,Z6606,Z1791,Z1791⟩,Z2735⟩,⟨⟨Z387,(R Z4964 u124 124),Z387,Z387⟩,⟨(R u71 Z1169 71),(R (R Z5673 u100 100) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7133,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z586 76),(R (R Z5102 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1390,(R (R Z5850 u112 112) u124 124),Z1390,Z1390⟩,⟨Z2238,Z7821,Z2238,Z2238⟩,Z3443⟩,⟨⟨(R u7 Z719 7),(R Z5261 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1597 127),Z6210,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u121 Z2541 121),Z3653⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4182 u20 20) u84 84) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1056,(R Z5506 u124 124),Z1056,Z1056⟩,⟨Z1834,Z6752,Z1834,Z1834⟩,(R u126 Z2815 126)⟩,⟨⟨Z440,Z5015,Z440,Z440⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5733 u112 112),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u121 Z2115 121),Z7493,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z620,(R (R (R Z5132 u20 20) u84 84) u100 100),Z620,Z620⟩,⟨Z1447,Z5994,Z1447,Z1447⟩,(R Z2266 u12 12),Z3503⟩,⟨⟨Z758,(R Z5305 u124 124),Z758,Z758⟩,⟨Z1649,Z6302,Z1649,Z1649⟩,Z2590,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z5375 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6418,Z1712,Z1712⟩,Z2649⟩,⟨⟨Z293,(R Z4644 u124 124),Z293,Z293⟩,⟨Z1107,(R Z5606 u124 124),Z1107,Z1107⟩,⟨Z1923,Z6890,Z1923,Z1923⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z514 u12 12),(R (R Z5063 u20 20) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5786 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2173,Z7608,Z2173,Z2173⟩,Z3352⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5173 u20 20) u84 84) u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),Z6078,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 Z2382 126),Z3570⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,Z5428,Z910,Z910⟩,⟨(R Z1759 u100 100),Z6534,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2678⟩,⟨⟨(R u71 Z327 71),(R Z4935 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z5638,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1965 104),Z6965,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u76 Z574 76),(R (R Z5084 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1364,(R Z5826 u124 124),Z1364,Z1364⟩,⟨Z2217,Z7750,Z2217,Z2217⟩,Z3413⟩,⟨⟨Z699,(R Z5215 u112 112),Z699,Z699⟩,⟨Z1581,Z6158,Z1581,Z1581⟩,(R u127 Z2444 127),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),Z5476,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1814 u100 100),(R Z6626 u119 119),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2766 u119 119) u125 125)⟩,⟨⟨(R u1 Z401 1),(R Z4984 u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1198,(R (R Z5685 u100 100) u124 124),Z1198,Z1198⟩,⟨(R u71 Z2021 71),Z7217,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u64 Z3090 64)⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5113 u20 20) u84 84) u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1395,(R Z5866 u124 124),Z1395,Z1395⟩,⟨Z2242,Z7838,Z2242,Z2242⟩,Z3456⟩,⟨⟨(R u7 Z725 7),(R Z5270 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1611,(R Z6230 u119 119),Z1611,Z1611⟩,(R u121 Z2548 121),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4278,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,Z5542,Z1067,Z1067⟩,⟨Z1879,Z6808,Z1879,Z1879⟩,Z2838⟩,⟨⟨(R Z462 u12 12),Z5021,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5741 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z7523,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z631,(R (R (R (R Z5136 u20 20) u84 84) u100 100) u124 124),Z631,Z631⟩,⟨(R (R Z1470 u30 30) u61 61),Z6014,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2310,Z3519⟩,⟨⟨(R Z780 u12 12),(R Z5333 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1657 u128 128),Z6318,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2607,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29721 ok29721)
