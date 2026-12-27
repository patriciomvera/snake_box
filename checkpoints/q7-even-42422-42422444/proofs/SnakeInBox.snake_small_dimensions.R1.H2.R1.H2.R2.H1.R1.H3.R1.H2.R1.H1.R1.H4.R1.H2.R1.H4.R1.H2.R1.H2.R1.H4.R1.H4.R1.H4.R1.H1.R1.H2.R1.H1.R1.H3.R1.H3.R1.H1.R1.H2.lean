import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s27838 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053942377691824182) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 94566053969964) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 7674755336560062316552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407344877774)) (node (node (lf 918820095555379338) (lf 702645112806801432) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 90673421238057828838834188) (lf 981884782378696758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 7453340371076686266388) (lf 62128917192781) (lf 62128917192781)) (lf 3244303)) (node (node (lf 29139004497941) (lf 756690505747988508) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 1053954470105055308) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 7453223284083444187168) (lf 52232909840411) (lf 52232909840411)) (lf 3277119)) (node (node (lf 18143888236565) (lf 7822338313941447966760) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564849) (lf 15704391786) (lf 1564849) (lf 1564849)) (node (lf 127558718603428) (lf 8781559999676346351658) (lf 127558718603428) (lf 127558718603428)) (lf 3441021))) (node (node (node (lf 106662426919046) (lf 9328918600) (lf 106662426919046) (lf 106662426919046)) (node (lf 26940786663461) (lf 1035926877187407924) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058123378647646346) (lf 7453151215494289850380) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023635)) (node (node (lf 1433745) (lf 810731500642664472) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 954865383637680186) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 909818389160312854) (lf 14698586323) (lf 14698586323)) (lf 3244315)) (node (node (lf 954862087519248530) (lf 810733702887145500) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135252212596902) (lf 963886876543598676) (lf 135252212596902) (lf 135252212596902)) (node (lf 6241869853) (lf 1044943975939096608) (lf 6241869853) (lf 6241869853)) (lf 3375437)) (node (node (lf 2214846487) (lf 1026913081534218280) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 127557308473424) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 1044949474571059248) (lf 127008828350631) (lf 127008828350631)) (lf 963853892201398296))) (node (node (node (lf 1630343) (lf 1053958870366240852) (lf 1630343) (lf 1630343)) (node (lf 128104447402121) (lf 981883681256456244) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713499443340) (lf 8781343810401557757964) (lf 112713499443340) (lf 112713499443340)) (lf 16577781975)) (node (node (lf 5435957261) (lf 83570400493592) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 112158239719496) (lf 1450033) (lf 1450033)) (node (lf 6376054855) (lf 909834881834975254) (lf 6376054855) (lf 6376054855)) (lf 3227943)) (node (node (lf 1677910025) (lf 8412670146501176623132) (lf 1677910025) (lf 1677910025)) (node (lf 32439015923739) (lf 117655798022230) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610177982622) (lf 7453250308979743342630) (lf 122610177982622) (lf 122610177982622)) (lf 3375461)) (node (node (lf 10625473221738958618640) (lf 8412553061706957799468) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125358554316997) (lf 936823494652641288) (lf 125358554316997) (lf 125358554316997)) (node (lf 1925227) (lf 1071984267817238596) (lf 1925227) (lf 1925227)) (lf 1035920282600914984))) (node (node (node (lf 352267) (lf 1106016) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 918834384642572342) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 8781541968785162420236) (lf 16040730831) (lf 16040730831)) (lf 3318163)) (node (node (lf 14027202705) (lf 119856968712216) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 786504) (lf 3691421747) (lf 3691421747)) (node (lf 6510272537) (lf 7453223280784909303834) (lf 6510272537) (lf 6510272537)) (lf 3260721)) (node (node (lf 85231410240267290920763402) (lf 6863008542915004121128) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074909) (lf 15301640288) (lf 4094074909) (lf 4094074909)) (node (lf 15504023779) (lf 8781559997477323096102) (lf 15504023779) (lf 15504023779)) (lf 3375473)) (node (node (lf 55528894308389) (lf 954857687056285740) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035941177349128326) (lf 1044928581165465608) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742797) (lf 1071984269562069086) (lf 7315742797) (lf 7315742797)) (lf 837768496066019380)))) (node (node (node (node (lf 155659) (lf 100064887242806) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553286) (lf 7896026217641687826484) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 1044957168468213768) (lf 120410416455883) (lf 120410416455883)) (lf 131407076245678)) (node (node (lf 253969) (lf 92369177608216) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 12214599734) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 8191291198819703324692) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3178773)) (node (node (lf 99516071190675) (lf 6641602571436743295004) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148048020) (lf 1026932872743518284) (lf 12148048020) (lf 12148048020)) (node (lf 122610245066955) (lf 7231916398394055458848) (lf 122610245066955) (lf 122610245066955)) (lf 3178821)) (node (node (lf 85837127663780156267462668) (lf 918826690477129768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1597507) (lf 909801899774525448) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7305766433879904206896) (lf 1892455) (lf 1892455)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 9329115208) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 918833286473154612) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 8781316788803793485836) (lf 44535388921869) (lf 44535388921869)) (lf 1728691)) (node (node (lf 1695883) (lf 819738699897421848) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 936842186350477334) (lf 14430134467) (lf 14430134467)) (lf 3375389)) (node (node (lf 84022336846697872777953286) (lf 963856087936204828) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120623157) (lf 1026937269984690260) (lf 8120623157) (lf 8120623157)) (node (lf 6241820749) (lf 1044949473497317408) (lf 6241820749) (lf 6241820749)) (lf 3211601)) (node (node (lf 4228112411) (lf 92367030714408) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 7674476113383164837896) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805189808295) (lf 7453376422963449479230) (lf 135805189808295) (lf 135805189808295)) (lf 83571944390680))) (node (node (node (lf 79790579942186610048679940) (lf 117654187327499) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289417) (lf 1035926877187604532) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 8191075021639542636556) (lf 5436465223) (lf 5436465223)) (lf 1007723)) (node (node (lf 3288604689) (lf 8412634115505134338072) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 1026937269984591944) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976631495) (lf 909835981346619414) (lf 122609976631495) (lf 122609976631495)) (lf 3408169)) (node (node (lf 1677893641) (lf 1026906483659112476) (lf 1677893641) (lf 1677893641)) (node (lf 105015911276715) (lf 128657222615126) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338129) (lf 1044931881713664038) (lf 6510338129) (lf 6510338129)) (lf 3506533)) (node (node (lf 10805829785) (lf 954857684640268332) (lf 10805829785) (lf 10805829785)) (node (lf 56630687899719) (lf 7674566185375712411656) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288167125515646877738) (lf 8191291226307494019142) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 92367030124551))) (node (node (node (lf 1400971) (lf 126453166309478) (lf 1400971) (lf 1400971)) (node (lf 1053944579064422538) (lf 100062001168438) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14966972615) (lf 720657306387398676) (lf 14966972615) (lf 14966972615)) (lf 3227913)) (node (node (lf 1812111379) (lf 10201333784) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 15435874376) (lf 12550840499) (lf 12550840499)) (node (lf 6510256201) (lf 7453250302382673575962) (lf 6510256201) (lf 6510256201)) (lf 3473717)) (node (node (lf 120407194837147) (lf 8633895973994342301736) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 128650914381920) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007363) (lf 7305703380186586021930) (lf 15504007363) (lf 15504007363)) (lf 3482023)) (node (node (lf 99517413531813) (lf 981879284820557868) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 7674638242969750470664) (lf 44535120453701) (lf 44535120453701)) (lf 7584194605) (lf 98965107179572)))) (node (node (node (node (lf 548883) (lf 102263910498362) (lf 548883) (lf 548883)) (node (lf 127005875314855) (lf 8412553066105004310580) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314784459) (lf 5903624713299868942348) (lf 129207314784459) (lf 129207314784459)) (lf 1657386792662171696)) (node (node (lf 385031) (lf 774702703623634968) (lf 385031) (lf 385031)) (node (lf 96768634470540) (lf 12214730806) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912791199888) (lf 792721498568917014) (lf 114912791199888) (lf 114912791199888)) (lf 3162391)) (node (node (lf 117110136283283) (lf 8633850931400998748188) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691307031) (lf 1035940072535146572) (lf 3691307031) (lf 3691307031)) (node (lf 122060489244874) (lf 7453340377673756033056) (lf 122060489244874) (lf 122060489244874)) (lf 3227975)) (node (node (lf 88521223348365) (lf 954855486422417448) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644359235) (lf 765696606900404250) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643239) (lf 7453376415266868084784) (lf 128108608643239) (lf 128108608643239)) (lf 756688309610414104))) (node (node (node (lf 2483200005) (lf 112159514951756) (lf 2483200005) (lf 2483200005)) (node (lf 2751766537) (lf 112162266251316) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939107644646129676) (lf 891789696731103244) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 958549)) (node (node (lf 1433759) (lf 100065759117336) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1053944575440011322) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726246480931749908) (lf 891809487940616214) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244321)) (node (node (lf 84023517546408279781031942) (lf 10469572636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557105689) (lf 14227865684) (lf 3557105689) (lf 3557105689)) (node (lf 53332690034767) (lf 7453250307880231714852) (lf 53332690034767) (lf 53332690034767)) (lf 3342673)) (node (node (lf 6375858207) (lf 7527082324569524437036) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 7674512142180183867400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 7674737355146901635140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 819740903416971292))) (node (node (node (lf 79791760605869320014209030) (lf 14362001419) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044931881915957384) (lf 1026919678603984948) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989323) (lf 7674593209172499939340) (lf 6375989323) (lf 6375989323)) (lf 761917)) (node (node (lf 10805715085) (lf 8412670144302153367576) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 981902372551442504) (lf 11879702701) (lf 11879702701)) (node (lf 135254830145746) (lf 936859778536783894) (lf 135254830145746) (lf 135254830145746)) (lf 3260715)) (node (node (lf 204809) (lf 1053928082765594652) (lf 204809) (lf 204809)) (node (lf 104466155454634) (lf 119854821277786) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510223393) (lf 7305793449980110340134) (lf 6510223393) (lf 6510223393)) (lf 3391851)) (node (node (lf 10805780625) (lf 94566053642284) (lf 10805780625) (lf 10805780625)) (node (lf 98530627489893313900199942) (lf 7010510420318724866056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207851638955) (lf 8781650087062056714310) (lf 129207851638955) (lf 129207851638955)) (lf 810742500255236140))) (node (node (node (lf 80999653353768227677749252) (lf 9329115248) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 12214403126) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 7453205263087864905748) (lf 1712209) (lf 1712209)) (lf 3178765)) (node (node (lf 12013707411) (lf 1053925883742339096) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 917576) (lf 12550824083) (lf 12550824083)) (node (lf 5704851481) (lf 8781532969282489057306) (lf 5704851481) (lf 5704851481)) (lf 3227961)) (node (node (lf 120409073901723) (lf 102265856147496) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732412989545260630046) (lf 983136) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 55531981545509) (lf 1044942877098541098) (lf 55531981545509) (lf 55531981545509)) (lf 3539315)) (node (node (lf 98967590600869) (lf 11543511084) (lf 98967590600869) (lf 98967590600869)) (node (lf 44535120453641) (lf 7453340364479616499720) (lf 44535120453641) (lf 44535120453641)) (lf 1957999) (lf 100064618414134)))) (node (node (node (node (lf 1597575) (lf 116557292929096) (lf 1597575) (lf 1597575)) (node (lf 1035927981128999046) (lf 954862082686779444) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 129207314768067) (lf 6493920523659648335884) (lf 129207314768067) (lf 129207314768067)) (lf 811091)) (node (node (lf 81605370723245044590002182) (lf 8633850929201975492632) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 102261024423994) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 936836688792256534) (lf 6107603027) (lf 6107603027)) (lf 3293463)) (node (node (lf 117110136348821) (lf 810733699665920028) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322663) (lf 112158240014412) (lf 135802505322663) (lf 135802505322663)) (node (lf 999919527894007962) (lf 1044942876427452448) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162443)) (node (node (lf 86321998758028) (lf 963862685677174824) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235326147) (lf 909820591069544490) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288167) (lf 7674755358550294872112) (lf 135805324288167) (lf 135805324288167)) (lf 819738704393715736))) (node (node (node (lf 319495) (lf 981901276328181844) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 116560312827956) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 1071933684510277644) (lf 114912724033677) (lf 114912724033677)) (lf 8121147447)) (node (node (lf 1187857) (lf 83569326751768) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 981896874993221704) (lf 16040452267) (lf 16040452267)) (node (lf 117112082825364) (lf 891817184522125334) (lf 117112082825364) (lf 117112082825364)) (lf 3227941)) (node (node (lf 1677910037) (lf 918820092333621276) (lf 1677910037) (lf 1677910037)) (node (lf 1405152774043533336) (lf 128657088397396) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 122610245099727) (lf 8191210142822503530532) (lf 122610245099727) (lf 122610245099727)) (lf 3490139)) (node (node (lf 12819095707) (lf 810742498980167724) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 855758700152012808) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108541542568) (lf 1044946177378304068) (lf 128108541542568) (lf 128108541542568)) (lf 810740301231980584))) (node (node (node (lf 92368641532038) (lf 119855828107354) (lf 92368641532038) (lf 92368641532038)) (node (lf 90068884478223274941366282) (lf 126455917625396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 7674638245168773726220) (lf 7449862223) (lf 7449862223)) (lf 3195139)) (node (node (lf 11879456905) (lf 963853891194765336) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 14630469704) (lf 11879686289) (lf 11879686289)) (node (lf 6510272597) (lf 1071971067906097174) (lf 6510272597) (lf 6510272597)) (lf 3522861)) (node (node (lf 10268868744) (lf 8633850937998068514856) (lf 10268868744) (lf 10268868744)) (node (lf 4094124085) (lf 1053962167626055770) (lf 4094124085) (lf 4094124085)) (node (lf 6778806339) (lf 1044943976341749798) (lf 6778806339) (lf 6778806339)) (lf 3244399)) (node (node (lf 2886000675) (lf 8633995055385167888428) (lf 2886000675) (lf 2886000675)) (node (lf 118211393151171) (lf 7674593206973476683784) (lf 118211393151171) (lf 118211393151171)) (node (lf 129207784521898) (lf 1071984268219891786) (lf 129207784521898) (lf 129207784521898)) (lf 94567329103916))) (node (node (node (lf 112710479126669) (lf 6641530511643681980440) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926403964941) (lf 954863184614424630) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434569) (lf 7453232284685629177876) (lf 62127843434569) (lf 62127843434569)) (lf 3293453)) (node (node (lf 945853788618653843) (lf 10201530392) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 4094074917) (lf 8043744298613848326220) (lf 4094074917) (lf 4094074917)) (node (lf 8120967193) (lf 7674755346455666966554) (lf 8120967193) (lf 8120967193)) (lf 3522875)) (node (node (lf 8043618172539944263818) (lf 1026913080728682536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292335) (lf 125352379547748) (lf 12819292335) (lf 12819292335)) (node (lf 107598678076771388835266596) (lf 8781541985277836836906) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3219847)) (node (node (lf 1026919682631073957) (lf 1035922480349102124) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4899512329) (lf 7674728314962298044424) (lf 4899512329) (lf 4899512329)) (lf 13503521126143398363182) (lf 100064618610742))))) (node (node (node (node (node (lf 155653) (lf 100064618741814) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 11543642156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 1044946173351772168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407344877742)) (node (node (lf 918828891648401546) (lf 756688305114120216) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 90673421238059478307602444) (lf 119858981978166) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192777) (lf 8781505944386189901844) (lf 62128917192777) (lf 62128917192777)) (lf 3260687)) (node (node (lf 46732801187861) (lf 8633832917002489233436) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148162724) (lf 112157703012428) (lf 12148162724) (lf 12148162724)) (node (lf 50033349713947) (lf 8191093047033168429088) (lf 50033349713947) (lf 50033349713947)) (lf 3309887)) (node (node (lf 18143888236557) (lf 918826689403387944) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564833) (lf 15704457322) (lf 1564833) (lf 1564833)) (node (lf 1044961022799544484) (lf 8191291210914331230250) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473789))) (node (node (node (lf 872488965) (lf 128652189450312) (lf 872488965) (lf 872488965)) (node (lf 2751782949) (lf 98963563282484) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 7674512144379207122956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023603)) (node (node (lf 1695889) (lf 810731502253277208) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 936839987327189014) (lf 14295916739) (lf 14295916739)) (lf 3277083)) (node (node (lf 30238650343447) (lf 98966515908636) (lf 30238650343447) (lf 30238650343447)) (node (lf 135252682399910) (lf 8412697198885266473044) (lf 135252682399910) (lf 135252682399910)) (node (lf 6510321749) (lf 8781541979780278698016) (lf 6510321749) (lf 6510321749)) (lf 3457357)) (node (node (lf 4228128799) (lf 125355600674856) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 5460866824533992112136) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 1071984266475061296) (lf 135805726941383) (lf 135805726941383)) (lf 83572212629528))) (node (node (node (lf 40133852209157) (lf 116557561659476) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318121808009) (lf 981883682867068980) (lf 97318121808009) (lf 97318121808009)) (node (lf 114362968211596) (lf 6493974566855176880140) (lf 114362968211596) (lf 114362968211596)) (lf 16577781943)) (node (node (lf 2214731785) (lf 83570937364504) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672361) (lf 13690830920) (lf 62125695672361) (lf 62125695672361)) (node (lf 6376054807) (lf 936856480001851414) (lf 6376054807) (lf 6376054807)) (lf 3260711)) (node (node (lf 1677910025) (lf 954848890963263516) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558541550665770) (lf 14362083414) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610177917086) (lf 1044928583178731558) (lf 122610177917086) (lf 122610177917086)) (lf 3391845)) (node (node (lf 87046200935750735069642768) (lf 837764096744439852) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 127552475807752) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 7674755370644922777670) (lf 61030076604459) (lf 61030076604459)) (lf 1053934681110429736))) (node (node (node (lf 614411) (lf 1138784) (lf 614411) (lf 614411)) (node (lf 837765199746654346) (lf 954863182198407222) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893198023) (lf 8191291194421656813580) (lf 13893198023) (lf 13893198023)) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 1026904284635856920) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 125352379449416) (lf 3959857203) (lf 3959857203)) (node (lf 8120885321) (lf 7453232287984164061210) (lf 8120885321) (lf 8120885321)) (lf 3309873)) (node (node (lf 85232590831888008332066826) (lf 819747495990444072) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094009373) (lf 126451891093600) (lf 4094009373) (lf 4094009373)) (node (lf 15772459235) (lf 8191291208715307974694) (lf 15772459235) (lf 15772459235)) (lf 3408241)) (node (node (lf 55528894341157) (lf 116559775957036) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575395639430) (lf 7231916385199915925512) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7315742765) (lf 98965106786356)))) (node (node (node (node (lf 286731) (lf 12214919222) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 819754094670823476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 1071984263790706696) (lf 129206509478091) (lf 129206509478091)) (lf 1076488969238724782)) (node (node (lf 385041) (lf 6641602569237720039448) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 125356540198966) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027440332) (lf 1044949472692011028) (lf 14027440332) (lf 14027440332)) (lf 3195157)) (node (node (lf 117108257235091) (lf 6862963500321660567580) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 1026932873280389196) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 7305703374689027883040) (lf 122610245066907) (lf 122610245066907)) (lf 3227973)) (node (node (lf 88521223397525) (lf 918826691014000680) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 666609718516678668) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 7453340386469849055280) (lf 61029808136231) (lf 61029808136231)) (lf 9060286475))) (node (node (node (lf 1409392645) (lf 1105992) (lf 1409392645) (lf 1409392645)) (node (lf 2751782921) (lf 8412634130898297126964) (lf 2751782921) (lf 2751782921)) (node (lf 42336231399437) (lf 720652908340887564) (lf 42336231399437) (lf 42336231399437)) (lf 135255098540210)) (node (node (lf 1302663) (lf 7527091320773662916632) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 102262635233338) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 1071950177184858134) (lf 14430134419) (lf 14430134419)) (lf 3522845)) (node (node (lf 84023517438318590189256710) (lf 981870486714122268) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691323417) (lf 1035944469373648980) (lf 3691323417) (lf 3691323417)) (node (lf 6241820701) (lf 1071984265401319456) (lf 6241820701) (lf 6241820701)) (lf 3244369)) (node (node (lf 6375596059) (lf 11275272232) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 1044912088490803208) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394310) (lf 7674737351848366751806) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 83572212826136))) (node (node (node (lf 79791760533807327459983364) (lf 117657073090646) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 792726454291169416) (lf 98963563479092) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376005711) (lf 8781370831999322030092) (lf 6376005711) (lf 6376005711)) (lf 1007707)) (node (node (lf 5436088337) (lf 918817894384107544) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795094032) (lf 1053958868151468104) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068487) (lf 936857579513495574) (lf 135804653068487) (lf 135804653068487)) (lf 3162411)) (node (node (lf 204821) (lf 85769960816668) (lf 204821) (lf 204821)) (node (lf 105015911276699) (lf 14362214486) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338081) (lf 7453340380972290916390) (lf 6510338081) (lf 6510338081)) (lf 3539301)) (node (node (lf 88521223381137) (lf 963864884029227052) (lf 88521223381137) (lf 88521223381137)) (node (lf 47834057990211) (lf 1044923083607244808) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407411962059) (lf 1044949476047454278) (lf 131407411962059) (lf 131407411962059)) (lf 92367030124555))) (node (node (node (lf 1663115) (lf 128652189565034) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 1035927976699035702) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 909808493555531796) (lf 16040714439) (lf 16040714439)) (lf 3260681)) (node (node (lf 1812127763) (lf 1026904285441196056) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 128650914381896) (lf 12148170899) (lf 12148170899)) (node (lf 8120967253) (lf 7305703371390492999706) (lf 8120967253) (lf 8120967253)) (lf 3522869)) (node (node (lf 102814874558611) (lf 100066832859176) (lf 102814874558611) (lf 102814874558611)) (node (lf 1432179320012849182) (lf 15704342624) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 15772442819) (lf 7453277332776530870314) (lf 15772442819) (lf 15772442819)) (lf 3359091)) (node (node (lf 125905692598437) (lf 1053936877919010860) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 1044931879700398088) (lf 4899528773) (lf 4899528773)) (lf 7315693645) (lf 98965375615028)))) (node (node (node (node (lf 548899) (lf 12483387450) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 837768494790950964) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439491) (lf 6051198665889813790732) (lf 120410416439491) (lf 120410416439491)) (lf 1657386792527724592)) (node (node (lf 385055) (lf 7527046284777389129752) (lf 385055) (lf 385055)) (node (lf 95119165653132) (lf 12214796342) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027440272) (lf 882793492458504214) (lf 14027440272) (lf 14027440272)) (lf 3211543)) (node (node (lf 99516339658901) (lf 774704905868115996) (lf 99516339658901) (lf 99516339658901)) (node (lf 7986405415) (lf 126457528238156) (lf 7986405415) (lf 7986405415)) (node (lf 122060489244826) (lf 7305793446681575456800) (lf 122060489244826) (lf 122060489244826)) (lf 3260743)) (node (node (lf 720662262378037388) (lf 8412670153098246389800) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 999883787524096026) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 7674737344151785357360) (lf 131407277777095) (lf 131407277777095)) (lf 810731504870522904))) (node (node (node (lf 4630683653) (lf 112159515148364) (lf 4630683653) (lf 4630683653)) (node (lf 3288670217) (lf 7896161325630509187124) (lf 3288670217) (lf 3288670217)) (node (lf 100344827939109294114897932) (lf 909804095509020684) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 958517)) (node (node (lf 1695903) (lf 954846689523990552) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 128655343566906) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 909823886718533654) (lf 117112149942421) (lf 117112149942421)) (lf 3277089)) (node (node (lf 1253401) (lf 7822338307344378200092) (lf 1253401) (lf 1253401)) (node (lf 8120606761) (lf 1026937271326900308) (lf 8120606761) (lf 8120606761)) (node (lf 53332690001951) (lf 7453277329477995986980) (lf 53332690001951) (lf 53332690001951)) (lf 3424597)) (node (node (lf 10805829787) (lf 810742497369554988) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 1044916486537379848) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608659625) (lf 1044943978355015748) (lf 128108608659625) (lf 128108608659625)) (lf 85771235688476))) (node (node (node (lf 92919001391241) (lf 14362435670) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044931881915941000) (lf 1026919679140855860) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449731147) (lf 7453250294686092181516) (lf 7449731147) (lf 7449731147)) (lf 14020074998952721350716)) (node (node (lf 11879456909) (lf 954846691940007960) (lf 11879456909) (lf 11879456909)) (node (lf 11879702697) (lf 117654187327560) (lf 11879702697) (lf 11879702697)) (node (lf 135254360342726) (lf 1071967769371164694) (lf 135254360342726) (lf 135254360342726)) (lf 3309867)) (node (node (lf 88520954912905) (lf 85769960947740) (lf 88520954912905) (lf 88520954912905)) (node (lf 104466155454618) (lf 14630518874) (lf 104466155454618) (lf 104466155454618)) (node (lf 1859683) (lf 7453367402570055188518) (lf 1859683) (lf 1859683)) (lf 3441003)) (node (node (lf 725166411895472272) (lf 11543314476) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217785703672605851654) (lf 7231871349203642138632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139978) (lf 1071984267951456326) (lf 130857656139978) (lf 130857656139978)) (lf 837764098019508268))) (node (node (node (lf 81000833945388945089052676) (lf 1106040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124898341) (lf 918834385984782390) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412365) (lf 6272631656766815633428) (lf 53331750412365) (lf 53331750412365)) (lf 3195149)) (node (node (lf 14161191059) (lf 128653061865496) (lf 14161191059) (lf 14161191059)) (node (lf 837769598330101906) (lf 983112) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 8120868889) (lf 7453376403172240179226) (lf 8120868889) (lf 8120868889)) (lf 3277113)) (node (node (lf 120409073868947) (lf 918826688061177896) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325111) (lf 1035953266137808996) (lf 12819325111) (lf 12819325111)) (node (lf 13134604257418382426180) (lf 7453376411968333201450) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3252619)) (node (node (lf 125355869667493) (lf 1026915280557473836) (lf 125355869667493) (lf 125355869667493)) (node (lf 4899528713) (lf 7674701293364533772296) (lf 4899528713) (lf 4899528713)) (lf 62129856929895) (lf 100064886849590)))) (node (node (node (node (lf 1204363) (lf 116557561364552) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447494) (lf 963869282075738164) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8043708269824413548682) (lf 7010429357724455305228) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 811059)) (node (node (lf 1187979) (lf 774702706307989528) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 102262635036730) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 127554086502422) (lf 6107619411) (lf 6107619411)) (lf 3326231)) (node (node (lf 810733705035423890) (lf 7527082315773431414812) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 104465887019174) (lf 13691125836) (lf 104465887019174) (lf 104465887019174)) (node (lf 6510321755) (lf 8781532972581023940640) (lf 6510321755) (lf 6510321755)) (lf 3195211)) (node (node (lf 87971467526284) (lf 92366493712424) (lf 87971467526284) (lf 87971467526284)) (node (lf 13624729795) (lf 909820591472197674) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1044946176036126768) (lf 128108608413863) (lf 128108608413863)) (lf 83571943997464))) (node (node (node (lf 581639) (lf 116557293027412) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 963869282746941492) (lf 128104447402149) (lf 128104447402149)) (node (lf 114362968260804) (lf 6272586616372495335436) (lf 114362968260804) (lf 114362968260804)) (lf 7986798679)) (node (node (lf 1140957193) (lf 1026904284635660312) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1035940071326974024) (lf 12819226791) (lf 12819226791)) (node (lf 117112082825364) (lf 909831583300042774) (lf 117112082825364) (lf 117112082825364)) (lf 3309861)) (node (node (lf 18143619768329) (lf 918820093944234012) (lf 18143619768329) (lf 18143619768329)) (node (lf 1405189058061467672) (lf 116556286525524) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 122610245099679) (lf 8191237164420267802660) (lf 122610245099679) (lf 122610245099679)) (lf 3318163)) (node (node (lf 14966579355) (lf 98967589650476) (lf 14966579355) (lf 14966579355)) (node (lf 116561924366530) (lf 882780298318888968) (lf 116561924366530) (lf 116561924366530)) (node (lf 128108541542568) (lf 1044949475913236548) (lf 128108541542568) (lf 128108541542568)) (lf 819747500486737960))) (node (node (node (lf 92369178402950) (lf 119856096542810) (lf 92369178402950) (lf 92369178402950)) (node (lf 90068884532267570048622602) (lf 1053941276905127988) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 7453340366678639755276) (lf 14027448523) (lf 14027448523)) (lf 3227907)) (node (node (lf 14026940553) (lf 117657945423896) (lf 14026940553) (lf 14026940553)) (node (lf 11879653521) (lf 125351037239368) (lf 11879653521) (lf 11879653521)) (node (lf 8120885333) (lf 130857453862934) (lf 8120885333) (lf 8120885333)) (lf 3178801)) (node (node (lf 10738671752) (lf 774711502937882664) (lf 10738671752) (lf 10738671752)) (node (lf 4094124077) (lf 14630649946) (lf 4094124077) (lf 4094124077)) (node (lf 6778806307) (lf 7674755353052736733222) (lf 6778806307) (lf 6778806307)) (lf 3285391)) (node (node (lf 1351717) (lf 918828889500385324) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 1044926382142177288) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071985919098699946) (lf 1044957173300052048) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 11543863340))) (node (node (node (lf 112711552868493) (lf 6715317487938654404632) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538393350181) (lf 116560447045686) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192783) (lf 7674593213570546450452) (lf 62128917192783) (lf 62128917192783)) (lf 3326221)) (node (node (lf 1220629) (lf 6715371533333206204444) (lf 1220629) (lf 1220629)) (node (lf 4094074901) (lf 981896875395989580) (lf 4094074901) (lf 4094074901)) (node (lf 8120770585) (lf 1044946174559731738) (lf 8120770585) (lf 8120770585)) (lf 3162431)) (node (node (lf 8043618171440365453450) (lf 1053934678895558696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292319) (lf 15301804132) (lf 12819292319) (lf 12819292319)) (node (lf 13134604257418382180388) (lf 7674755355251759988778) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3375485)) (node (node (lf 1368103) (lf 1053936878321745964) (lf 1368103) (lf 1368103)) (node (lf 5436416009) (lf 1044942874816839688) (lf 5436416009) (lf 5436416009)) (lf 13503516619794991923246) (lf 100064887046198))))) (node (node (node (node (node (lf 286725) (lf 100064887177270) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 11543707692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 8191291192222633558024) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1076488969238724782)) (node (node (lf 918828892453707914) (lf 756688306724732952) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318390292645) (lf 1035927976699232310) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 8781541973183208931348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293455)) (node (node (lf 83417800140907063963435012) (lf 756690507358601244) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148162708) (lf 112158239883340) (lf 12148162708) (lf 12148162708)) (node (lf 104576584825608357357961290) (lf 7453232291282698944544) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3350935)) (node (node (lf 15944730714125) (lf 8412634124301227360296) (lf 15944730714125) (lf 15944730714125)) (node (lf 1450145) (lf 983152) (lf 1450145) (lf 1450145)) (node (lf 125909249589412) (lf 1044949474168406058) (lf 125909249589412) (lf 125909249589412)) (lf 3506557))) (node (node (node (lf 1409359877) (lf 9329049672) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 98964100153396) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 8191020978444014092300) (lf 1679437) (lf 1679437)) (lf 1859795)) (node (node (lf 1302667) (lf 810731503863889944) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 117660227125306) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 792726996127137814) (lf 14295916691) (lf 14295916691)) (lf 3293467)) (node (node (lf 47830836387863) (lf 837755300651417628) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421737) (lf 981901275053113428) (lf 3691421737) (lf 3691421737)) (node (lf 6510321741) (lf 7674755349754201849888) (lf 6510321741) (lf 6510321741)) (lf 3490125)) (node (node (lf 6375612447) (lf 126455112319016) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 7231754255613330292744) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 7305793463174249873470) (lf 135805726941351) (lf 135805726941351)) (lf 1026904287253135384))) (node (node (node (lf 40134926016521) (lf 14228217940) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289445) (lf 119858847760436) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695823) (lf 7305631306099873546252) (lf 1695823) (lf 1695823)) (lf 16577650871)) (node (node (lf 3288473609) (lf 10201137176) (lf 3288473609) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 963886874261880904) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839052823) (lf 127556502716438) (lf 5839052823) (lf 5839052823)) (lf 3309863)) (node (node (lf 204823) (lf 981870487116922908) (lf 204823) (lf 204823)) (node (lf 94905178124558541550665754) (lf 125358687682646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609909481630) (lf 7453277330577507614758) (lf 122609909481630) (lf 122609909481630)) (lf 3424613)) (node (node (lf 10625756950164884619280) (lf 102266124582956) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 56629748359235) (lf 7453178234893030866952) (lf 56629748359235) (lf 56629748359235)) (node (lf 109412288176133265261609034) (lf 1044946177512521798) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 92366493253643))) (node (node (node (lf 1155211) (lf 1053967666459263076) (lf 1155211) (lf 1155211)) (node (lf 1053937981860438154) (lf 963870381587365942) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14966972619) (lf 1044949472155140108) (lf 14966972619) (lf 14966972619)) (lf 3482023)) (node (node (lf 1204243) (lf 83570400690200) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 15301640264) (lf 3959873587) (lf 3959873587)) (node (lf 5839069209) (lf 7674593216869081333786) (lf 5839069209) (lf 5839069209)) (lf 3391797)) (node (node (lf 85232590957989897477251082) (lf 7527091329569755938856) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 15435874400) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1044949473899970598) (lf 15369789635) (lf 15369789635)) (lf 3441009)) (node (node (lf 88253503491431971867082756) (lf 963864886311043116) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575865442438) (lf 7305703361494888349704) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7584194661) (lf 1026919680415924276)))) (node (node (node (node (lf 548875) (lf 102263910105146) (lf 548875) (lf 548875)) (node (lf 100617059377319) (lf 819754096281436212) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410282221763) (lf 666609712141336588) (lf 120410282221763) (lf 120410282221763)) (lf 62129856716849)) (node (node (lf 647185) (lf 6715389545532692463640) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 126456051843126) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912791199888) (lf 1044957169273520148) (lf 114912791199888) (lf 114912791199888)) (lf 3227925)) (node (node (lf 99516339626131) (lf 774704902646890524) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309031) (lf 8634112166567665778764) (lf 4228309031) (lf 4228309031)) (node (lf 122610245001371) (lf 7453277327278972731424) (lf 122610245001371) (lf 122610245001371)) (lf 3162439)) (node (node (lf 88521223397517) (lf 112161460944936) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 666609718919331852) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 7305793455477668479024) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 702645114081869848))) (node (node (node (lf 2483134469) (lf 1138760) (lf 2483134469) (lf 2483134469)) (node (lf 3288670245) (lf 918833287546896436) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 792710503452557324) (lf 44535388872717) (lf 44535388872717)) (lf 991349)) (node (node (lf 1433735) (lf 819738701508034584) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 12483035194) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 855780690384781334) (lf 14698569923) (lf 14698569923)) (lf 3178785)) (node (node (lf 84023517546404981246148614) (lf 85768350007324) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120623145) (lf 1053958868151566420) (lf 8120623145) (lf 8120623145)) (node (lf 6241755165) (lf 7453232293481722200100) (lf 6241755165) (lf 6241755165)) (lf 3260753)) (node (node (lf 4228112407) (lf 6862999537914772619308) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 666607513118081032) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394278) (lf 8191291221909447508030) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 10201653272))) (node (node (node (lf 79791760605864921497911300) (lf 117657073287254) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044931881915957412) (lf 98964100350004) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449747535) (lf 8191093036038052151308) (lf 7449747535) (lf 7449747535)) (lf 1007675)) (node (node (lf 5436219409) (lf 918817894920978456) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914660876304) (lf 116556286296136) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1108007568553951430) (lf 127556636950550) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195179)) (node (node (lf 2214797321) (lf 10469769244) (lf 2214797321) (lf 2214797321)) (node (lf 105015911211163) (lf 14362280022) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 7674701309857208188966) (lf 53332689952801) (lf 53332689952801)) (lf 3359079)) (node (node (lf 10805813401) (lf 94564443029548) (lf 10805813401) (lf 10805813401)) (node (lf 56630151012419) (lf 7453223270889304653832) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407411962027) (lf 8781587036667273412678) (lf 131407411962027) (lf 131407411962027)) (lf 92368305848360))) (node (node (node (lf 1155085) (lf 15704612970) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 1053942375476953142) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 936830091722407956) (lf 16040845519) (lf 16040845519)) (lf 3293449)) (node (node (lf 5570256915) (lf 1026904285978066968) (lf 5570256915) (lf 5570256915)) (node (lf 12550856883) (lf 15704342600) (lf 12550856883) (lf 12550856883)) (node (lf 6510256153) (lf 7453277323980437848090) (lf 6510256153) (lf 6510256153)) (lf 3178809)) (node (node (lf 120407060603027) (lf 8633913988392851816488) (lf 120407060603027) (lf 120407060603027)) (node (lf 1432179320012783646) (lf 8053981280) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1053968771944571074) (lf 7453340383171314171946) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3424627)) (node (node (lf 125906229469349) (lf 94565516967980) (lf 125906229469349) (lf 125906229469349)) (node (lf 40136939708425) (lf 7231979435594699227144) (lf 40136939708425) (lf 40136939708425)) (lf 7315693613) (lf 12080701492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286896647) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800968704134) (lf 102266661453876) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 129206509461699) (lf 6124985642184786214924) (lf 129206509461699) (lf 129206509461699)) (lf 1007715)) (node (node (lf 647199) (lf 774702705234247704) (lf 647199) (lf 647199)) (node (lf 96768634421388) (lf 954865381221662778) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027423888) (lf 891800691847462934) (lf 14027423888) (lf 14027423888)) (lf 3227927)) (node (node (lf 117108525703317) (lf 94568469331996) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 1053954470507790412) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489179290) (lf 7674728328156437577760) (lf 122060489179290) (lf 122060489179290)) (lf 3293511)) (node (node (lf 87971467575444) (lf 954855488033030184) (lf 87971467575444) (lf 87971467575444)) (node (lf 13624713411) (lf 127554355683364) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 8191246178216592326704) (lf 131407277777063) (lf 131407277777063)) (lf 810731505138958360))) (node (node (node (lf 73735) (lf 963886877550231636) (lf 73735) (lf 73735)) (node (lf 10920688686960707141640) (lf 954862083492184116) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 114912724082885) (lf 936825693675896844) (lf 114912724082885) (lf 114912724082885)) (lf 8121147495)) (node (node (lf 1695919) (lf 963853888912949272) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 102262635364410) (lf 11745452199) (lf 11745452199)) (node (lf 14295908548) (lf 936845484885409814) (lf 14295908548) (lf 14295908548)) (lf 3293473)) (node (node (lf 18143619768341) (lf 7896125283639350624284) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120606745) (lf 125358553464916) (lf 8120606745) (lf 8120606745)) (node (lf 52232909938767) (lf 1044931881579446308) (lf 52232909938767) (lf 52232909938767)) (lf 3359067)) (node (node (lf 12819112095) (lf 8412526040109193527340) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 8781316786604770230280) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638249700) (lf 8781541999571487998020) (lf 15638249700) (lf 15638249700)) (lf 85771236081692))) (node (node (node (lf 756688309946753158) (lf 119856096346202) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 7305703363693911605260) (lf 6375989319) (lf 6375989319)) (lf 3162371)) (node (node (lf 14026940557) (lf 116558433779736) (lf 14026940557) (lf 14026940557)) (node (lf 11879686313) (lf 117655797940296) (lf 11879686313) (lf 11879686313)) (node (lf 135254830145734) (lf 999913472794427414) (lf 135254830145734) (lf 135254830145734)) (lf 3391789)) (node (node (lf 87971199090824) (lf 10469965852) (lf 87971199090824) (lf 87971199090824)) (node (lf 104466155389082) (lf 1026940569861783642) (lf 104466155389082) (lf 104466155389082)) (node (lf 6913040483) (lf 7674728331454972461094) (lf 6913040483) (lf 6913040483)) (lf 3457387)) (node (node (lf 2617548835) (lf 918828888426643500) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 7305658325498614562824) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857656139946) (lf 1044949476315889738) (lf 130857656139946) (lf 130857656139946)) (lf 94567328710700))) (node (node (node (lf 81000834017446539126980612) (lf 1138808) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 8633995060882726027318) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 1044925283435839508) (lf 62127843434573) (lf 62127843434573)) (lf 3244301)) (node (node (lf 12013756563) (lf 83570937692184) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 954875277631717452) (lf 1482805) (lf 1482805)) (node (lf 8120967241) (lf 7674737332057157451802) (lf 8120967241) (lf 8120967241)) (lf 3309881)) (node (node (lf 6862900449933387776138) (lf 954855485617012776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 1053967665184194660) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418382426148) (lf 7674737340853250474026) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3449251)) (node (node (lf 125356406538405) (lf 1026915281094344748) (lf 125356406538405) (lf 125356406538405)) (node (lf 5436416069) (lf 7305793433487435923464) (lf 5436416069) (lf 5436416069)) (lf 62129856897103) (lf 954863185889493046)))) (node (node (node (node (lf 1597579) (lf 117656804573256) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652230) (lf 981883680853655604) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634004080183119200394) (lf 7231790286609372577804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 111830139851395718072385586)) (node (node (lf 1187975) (lf 774702706844860440) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 12482838586) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 765702099425329174) (lf 6107586627) (lf 6107586627)) (lf 3162395)) (node (node (lf 954848893111279762) (lf 810733701276532764) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1107989974220161190) (lf 13691191372) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241869909) (lf 7453376406470775062560) (lf 6241869909) (lf 6241869909)) (lf 3244363)) (node (node (lf 1302559) (lf 92367030583336) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 936842188833816618) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 8781560002974881234992) (lf 131407143526599) (lf 131407143526599)) (lf 83572212432920))) (node (node (node (lf 1122439) (lf 116557561462868) (lf 1122439) (lf 1122439)) (node (lf 97318121824393) (lf 963869284357554228) (lf 97318121824393) (lf 97318121824393)) (node (lf 936861435992506508) (lf 7453178237092054122508) (lf 936861435992506508) (lf 936861435992506508)) (lf 7986798647)) (node (node (lf 2214731789) (lf 1035911484024619032) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1053954470104891464) (lf 16040452263) (lf 16040452263)) (node (lf 14295793812) (lf 1071961172301299734) (lf 14295793812) (lf 14295793812)) (lf 3162407)) (node (node (lf 2214797335) (lf 112160655638556) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 14228062292) (lf 1531963) (lf 1531963)) (node (lf 122610177982670) (lf 1044949473765752868) (lf 122610177982670) (lf 122610177982670)) (lf 3342687)) (node (node (lf 14966841503) (lf 819749698234925100) (lf 14966841503) (lf 14966841503)) (node (lf 125358017388738) (lf 891787497707847688) (lf 125358017388738) (lf 125358017388738)) (node (lf 15638249640) (lf 8781587035567761784900) (lf 15638249640) (lf 15638249640)) (lf 918826692289069096))) (node (node (node (lf 106507) (lf 14630871130) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 128654940913716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 7305793435686459179020) (lf 14027448519) (lf 14027448519)) (lf 3252619)) (node (node (lf 11879587985) (lf 981868288093667352) (lf 11879587985) (lf 11879587985)) (node (lf 797232803100295312) (lf 128649974775880) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510272585) (lf 7305631313796454940698) (lf 6510272585) (lf 6510272585)) (lf 3211569)) (node (node (lf 1269787) (lf 810740296735686696) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 14630715482) (lf 4094124061) (lf 4094124061)) (node (lf 7181492323) (lf 8191264187117543702566) (lf 7181492323) (lf 7181492323)) (lf 3309935)) (node (node (lf 29140078370853) (lf 918828890037256236) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 7453250292487068925960) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194667) (lf 8781650092559614853200) (lf 7584194667) (lf 7584194667)) (lf 819754097288069172))) (node (node (node (lf 112711552966797) (lf 702645109585575960) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 963870382258569270) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 7453250299084138692628) (lf 53331750395977) (lf 53331750395977)) (lf 3162383)) (node (node (lf 29139004465171) (lf 756690504137375772) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557072917) (lf 981896877006602316) (lf 3557072917) (lf 3557072917)) (node (lf 1794139) (lf 1044949473094664218) (lf 1794139) (lf 1794139)) (lf 3211583)) (node (node (lf 8043618172539877081226) (lf 92367030386728) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 860289795624386718) (lf 15436021862) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108474179749) (lf 8191264189316566958122) (lf 128108474179749) (lf 128108474179749)) (lf 3391869)) (node (node (lf 56628003282983) (lf 1053936878858616876) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 7674737322161552801800) (lf 1663051) (lf 1663051)) (lf 131407411994831) (lf 1026920779927552054))))) (node (node (node (node (node (lf 548869) (lf 100064618807350) (lf 548869) (lf 548869)) (node (lf 88859811120682653817520134) (lf 819754093060210740) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 1044949471886704648) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407344681134)) (node (node (lf 139275) (lf 756688308335345688) (lf 139275) (lf 139275)) (node (lf 97318390292621) (lf 100063611977782) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 7674755343157132083220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326223)) (node (node (lf 86321931657363) (lf 92369446043676) (lf 86321931657363) (lf 86321931657363)) (node (lf 99517749035156) (lf 13690994764) (lf 99517749035156) (lf 99517749035156)) (node (lf 104576584825608357357961242) (lf 7453250305681208459296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3547567)) (node (node (lf 18143888187405) (lf 8633995053186144632872) (lf 18143888187405) (lf 18143888187405)) (node (lf 12752126112) (lf 909801899371872264) (lf 12752126112) (lf 12752126112)) (node (lf 127558718357668) (lf 1071984266072408106) (lf 127558718357668) (lf 127558718357668)) (lf 3539325))) (node (node (node (lf 2483101701) (lf 9060679752) (lf 2483101701) (lf 2483101701)) (node (lf 3288670247) (lf 12080185396) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921925) (lf 1044916486805815308) (lf 44535388921925) (lf 44535388921925)) (lf 1859763)) (node (node (lf 1433739) (lf 98966247473176) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 981886981401952314) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 909820588183601174) (lf 14698602707) (lf 14698602707)) (lf 3326235)) (node (node (lf 47832447000599) (lf 918820090991411228) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421721) (lf 119860995244116) (lf 3691421721) (lf 3691421721)) (node (lf 6510321693) (lf 8191291205416773091360) (lf 6510321693) (lf 6510321693)) (lf 3178833)) (node (node (lf 2080595991) (lf 128654135607336) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 7453115184498247565320) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 7674728344649111994430) (lf 131407143297191) (lf 131407143297191)) (lf 1053925885017407512))) (node (node (node (lf 40134926082057) (lf 117656804655190) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 1026919677798645812) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465227) (lf 7453205258689818394636) (lf 5436465227) (lf 5436465227)) (lf 135805122822326)) (node (node (lf 5435957257) (lf 918817893310365720) (lf 5435957257) (lf 5435957257)) (node (lf 91882494582086001678942224) (lf 116554675683400) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 1071964470836232214) (lf 52232641372183) (lf 52232641372183)) (lf 3326247)) (node (node (lf 2214797333) (lf 981870488727535644) (lf 2214797333) (lf 2214797333)) (node (lf 94905178115550791936065562) (lf 126458199326806) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1004422578034032798) (lf 7674638259462424887334) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457381)) (node (node (lf 10805829789) (lf 918828887084433452) (lf 10805829789) (lf 10805829789)) (node (lf 56630151028807) (lf 7453205256490795139080) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609002) (lf 8781560015069509140550) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 92368305782824))) (node (node (node (lf 1269899) (lf 125353654681700) (lf 1269899) (lf 1269899)) (node (lf 1053944578930204810) (lf 981884780365283382) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16040714443) (lf 1071984264059142156) (lf 16040714443) (lf 16040714443)) (lf 3178761)) (node (node (lf 1543675923) (lf 83570937561112) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 126451891093576) (lf 12282405043) (lf 12282405043)) (node (lf 8120885273) (lf 1044926383350136858) (lf 8120885273) (lf 8120885273)) (lf 3424565)) (node (node (lf 85232590957989897410068490) (lf 8412535045109425029160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148511) (lf 128650377511008) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772475619) (lf 1071984265803972646) (lf 15772475619) (lf 15772475619)) (lf 3457393)) (node (node (lf 88255274378863047984037892) (lf 117659287601196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 7453277314084833198088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584194637) (lf 1053941278180196404)))) (node (node (node (node (lf 286739) (lf 1053944576715079738) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 100067638165556) (lf 127005338443943) (lf 127005338443943)) (node (lf 129206375243971) (lf 5682263784414951669772) (lf 129206375243971) (lf 129206375243971)) (lf 1657386792662171728)) (node (node (lf 385035) (lf 6862963498122637312024) (lf 385035) (lf 385035)) (node (lf 96768634470564) (lf 128655075131446) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912791199888) (lf 909811792090447894) (lf 114912791199888) (lf 114912791199888)) (lf 3293461)) (node (node (lf 117108525670547) (lf 774704904257503260) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228309015) (lf 1035940071998275660) (lf 4228309015) (lf 4228309015)) (node (lf 120410684874907) (lf 7305766425083811184672) (lf 120410684874907) (lf 120410684874907)) (lf 3211591)) (node (node (lf 86322065875085) (lf 7896161319033439420456) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 738667312957390860) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643271) (lf 7674728336952530599984) (lf 128108608643271) (lf 128108608643271)) (lf 756688309341978648))) (node (node (node (lf 4630618117) (lf 981896878281670732) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 918833288083767348) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 882782497342144524) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 958565)) (node (node (lf 1695879) (lf 8633895965198249279512) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 125356808634426) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 882802288551657494) (lf 14698569875) (lf 14698569875)) (lf 3211553)) (node (node (lf 84023517546408279848181766) (lf 85769960620060) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120623129) (lf 116556286394452) (lf 8120623129) (lf 8120623129)) (node (lf 53332690034775) (lf 1044926384021225508) (lf 53332690034775) (lf 53332690034775)) (lf 3293521)) (node (node (lf 6375596055) (lf 810742495758942252) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 5903624711100845686792) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 1044949475510583358) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 10201686040))) (node (node (node (lf 79791760605869319544422404) (lf 14362402902) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044928033423917192) (lf 12080382004) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214727) (lf 7453232280287582666764) (lf 5302214727) (lf 5302214727)) (lf 893021)) (node (node (lf 9731940489) (lf 112160387203096) (lf 9731940489) (lf 9731940489)) (node (lf 97318524526761) (lf 14227767368) (lf 97318524526761) (lf 97318524526761)) (node (lf 122060220809414) (lf 1071965570347876374) (lf 122060220809414) (lf 122060220809414)) (lf 3244331)) (node (node (lf 270361) (lf 1026906485001322524) (lf 270361) (lf 270361)) (node (lf 102816351084699) (lf 1026940568519573594) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555735073) (lf 1044939578295173158) (lf 53332555735073) (lf 53332555735073)) (lf 3359083)) (node (node (lf 10805813393) (lf 94565516771372) (lf 10805813393) (lf 10805813393)) (node (lf 56630687948871) (lf 1044925282630533128) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411765419) (lf 1044957172628963398) (lf 131407411765419) (lf 131407411765419)) (lf 11275427880))) (node (node (node (lf 42334217805837) (lf 9060679792) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350187) (lf 100063611781174) (lf 33538393350187) (lf 33538393350187)) (node (lf 8781650092566125297862) (lf 7453178241490100633620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326217)) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 8053981256) (lf 12282388627) (lf 12282388627)) (node (lf 8120868937) (lf 7453340374375221149722) (lf 8120868937) (lf 8120868937)) (lf 3211577)) (node (node (lf 120409073885339) (lf 837761897721184296) (lf 120409073885339) (lf 120409073885339)) (node (lf 1432179319744348190) (lf 917600) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1876069) (lf 7674728333653995716650) (lf 1876069) (lf 1876069)) (lf 3473779)) (node (node (lf 125906229502117) (lf 94566053838892) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 7305766411889671651336) (lf 5436416071) (lf 5436416071)) (lf 7315497005) (lf 12080734260)))) (node (node (node (node (lf 1204359) (lf 112159514787912) (lf 1204359) (lf 1204359)) (node (lf 1035923583082487942) (lf 918833285130944564) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 129207314800843) (lf 6272559594774731063308) (lf 129207314800843) (lf 129207314800843)) (lf 1007667)) (node (node (lf 647215) (lf 8412490000317058220056) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 963872580610621498) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 909815090625380374) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 117110136316053) (lf 6862999529118679597084) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841255) (lf 1053954471044661324) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 8191237162221244547104) (lf 120410617757850) (lf 120410617757850)) (lf 3342663)) (node (node (lf 87971467575436) (lf 116559507521576) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161584323) (lf 792727000757698602) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 8781541988576371720240) (lf 135805324288199) (lf 135805324288199)) (lf 819738704125280280))) (node (node (node (lf 188423) (lf 963886877818667092) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 954862085102796852) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 127552744243212) (lf 112713566560397) (lf 112713566560397)) (lf 8121147479)) (node (node (lf 7600842271574581133446) (lf 981868287690866712) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 12483231802) (lf 12819226795) (lf 12819226795)) (node (lf 14295908500) (lf 1071953475719790614) (lf 14295908500) (lf 14295908500)) (lf 3195173)) (node (node (lf 13745439023113) (lf 8043699236229295472668) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120508441) (lf 1053958869091172436) (lf 8120508441) (lf 8120508441)) (node (lf 105784551419033653416149022) (lf 7453340379872779288612) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440987)) (node (node (lf 14966595743) (lf 810742498443296812) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 720650709317632008) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108541542568) (lf 7674755369545411149892) (lf 128108541542568) (lf 128108541542568)) (lf 10470121500))) (node (node (node (lf 83572548509830) (lf 1026940571136852058) (lf 83572548509830) (lf 83572548509830)) (node (lf 58827831877675) (lf 1035926878395613236) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 7453277316283856453644) (lf 7449731143) (lf 7449731143)) (lf 3187075)) (node (node (lf 10805715081) (lf 963853889584152600) (lf 10805715081) (lf 10805715081)) (node (lf 97318390276241) (lf 14362001480) (lf 97318390276241) (lf 97318390276241)) (node (lf 1108007568553951430) (lf 127557308121110) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3457325)) (node (node (lf 10738671764) (lf 774711499716657192) (lf 10738671764) (lf 10738671764)) (node (lf 102816283967642) (lf 126458467762266) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181475939) (lf 7674737338654227218470) (lf 7181475939) (lf 7181475939)) (lf 3162479)) (node (node (lf 2885984291) (lf 8412634126500250615852) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 7453232278088559411208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857655943338) (lf 8781587038866296668234) (lf 130857655943338) (lf 130857655943338)) (lf 94567060668460))) (node (node (node (lf 95118293082253) (lf 6346382606463792283672) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538124898317) (lf 954863183003811894) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412361) (lf 8781388850795878055956) (lf 53331750412361) (lf 53331750412361)) (lf 3260685)) (node (node (lf 14161240211) (lf 10201464856) (lf 14161240211) (lf 14161240211)) (node (lf 3557187621) (lf 954875279242330188) (lf 3557187621) (lf 3557187621)) (node (lf 6510157849) (lf 8781541976481743814682) (lf 6510157849) (lf 6510157849)) (lf 3359035)) (node (node (lf 8043492070650799079562) (lf 92365419773992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 128658162139236) (lf 12819325087) (lf 12819325087)) (node (lf 13134604253569890156580) (lf 1044943976610185258) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3187075)) (node (node (lf 125356406571173) (lf 125355869110316) (lf 125356406571173) (lf 125356406571173)) (node (lf 44535120437257) (lf 7453367386077380771848) (lf 44535120437257) (lf 44535120437257)) (lf 13503521126143666798638) (lf 981884783653765174)))) (node (node (node (node (lf 1597587) (lf 119856096297032) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 98962489540660) (lf 1384489) (lf 1384489)) (node (lf 8634058124478226456714) (lf 7305577262904345001996) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023651)) (node (node (lf 1302673) (lf 94568200896536) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 954865382027067450) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 909817289648668694) (lf 14430150867) (lf 14430150867)) (lf 3195163)) (node (node (lf 954862087250813074) (lf 8486313007608072929308) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135252682399922) (lf 963886874932985940) (lf 135252682399922) (lf 135252682399922)) (node (lf 6241869901) (lf 7674737335355692335136) (lf 6241869901) (lf 6241869901)) (lf 3342667)) (node (node (lf 2214846491) (lf 11275075624) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 127557308424272) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 8191291214212866113584) (lf 131407143526567) (lf 131407143526567)) (lf 954846693215076376))) (node (node (node (lf 1368199) (lf 1026937272601968724) (lf 1368199) (lf 1368199)) (node (lf 128104984289447) (lf 117659824472116) (lf 128104984289447) (lf 128104984289447)) (node (lf 114362968260748) (lf 7674539165976971395084) (lf 114362968260748) (lf 114362968260748)) (lf 7986667575)) (node (node (lf 3288473613) (lf 1053925882802536472) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 112157702848584) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 891820483057057814) (lf 1761367) (lf 1761367)) (lf 3211559)) (node (node (lf 2214797335) (lf 954848889352650780) (lf 2214797335) (lf 2214797335)) (node (lf 34638576050203) (lf 981902374564741206) (lf 34638576050203) (lf 34638576050203)) (node (lf 1004422578034032798) (lf 1044957170347261988) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3514795)) (node (node (lf 1318945) (lf 100067101294636) (lf 1318945) (lf 1318945)) (node (lf 125358554259650) (lf 909801896485765128) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638233256) (lf 1044957172494745668) (lf 15638233256) (lf 15638233256)) (lf 1026913083346157608))) (node (node (node (lf 221195) (lf 9329115232) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 12080578612) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 7674737324360576057356) (lf 14966989007) (lf 14966989007)) (lf 3293443)) (node (node (lf 14027071633) (lf 981868289704280088) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 8053850184) (lf 1466419) (lf 1466419)) (node (lf 8120967255) (lf 7453205266386399789082) (lf 8120967255) (lf 8120967255)) (lf 3244337)) (node (node (lf 50031738724379) (lf 98967321215016) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 125352379449440) (lf 4094074925) (lf 4094074925)) (node (lf 6913024067) (lf 1044946175365038118) (lf 6913024067) (lf 6913024067)) (lf 3342703)) (node (node (lf 55528357437477) (lf 954857685445673004) (lf 55528357437477) (lf 55528357437477)) (node (lf 963883583311200390) (lf 7674611221371986198536) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742821) (lf 1071984268622544976) (lf 7315742821) (lf 7315742821)) (lf 819754097556504628))) (node (node (node (lf 774704907479523466) (lf 8412417942723020161048) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 90673421238059478307651620) (lf 117659958689846) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843418185) (lf 8781442893991406600212) (lf 62127843418185) (lf 62127843418185)) (lf 3211535)) (node (node (lf 46732801122323) (lf 7527028272577902870556) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025196665124454420) (lf 119860458373196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51133398212635) (lf 1071984264998666266) (lf 51133398212635) (lf 51133398212635)) (lf 3244351)) (node (node (lf 1286173) (lf 11274879016) (lf 1286173) (lf 1286173)) (node (lf 12819243169) (lf 128650914431082) (lf 12819243169) (lf 12819243169)) (node (lf 127558718603460) (lf 1044946175633473578) (lf 127558718603460) (lf 127558718603460)) (lf 3416479)) (node (node (lf 56628540153895) (lf 128654404042796) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 1044943974328483848) (lf 58829979623499) (lf 58829979623499)) (lf 131407411994799) (lf 1035927979182309430))))))
set_option maxRecDepth 524288 in
private def p27838 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa9c0d48f57194e2f74786c0c51e193d5e15380391ead3d561138f549ebb352c6c58bf119760a6c062822902823d6e0d38f5986223a0a7abc1a9067e39dc1b886c10ee61bfa7aac22b17cd3d4e186830f19413d466718cef178a33b464782a704520c540628141035a3a0a38fc7050e3d1a763bb869c826b039c09a81289e9f019c0dd8f449e9b007c1df4059807a0162281c46d1e5d13fe28184ff1bf13d2e06b8e968d071a0c04c4efd80723bf27a4c0e11e8f117405b4f4581c23d0622f80b69d433a8403a46818492016233ec035013200d433e86810eee1dcc333869500923d040944f438c1a121a7a0c21f0616085279fc0611d893cf638686668cc300d403186611e3d3b8e01f8ee29e773bac0e24f17871e3c5a752cea501313ce61508e769e6f03847994f358e1e1c6e3bc871a9e6701a415680b6883f01ac20f4f31845600d404c867d0eee199c02680051e1d3a9e04c8ea702551c4604c867d0d021ddc3b986670e22012c00383d0884701ac2114f2f807e0abc05b4ec980a23b240e24f2b8352017c7954f2d862a3a0a795c0eb1e530c547624f2784ba003c0b04f258be62bb2791c6690d9d3c7e2238035071e3c7a790c0351e3f0fc41e94f1b9e36026278ec727090d3c6e340866900991a1e34380989e3300d409d812a9e2f170c2034f158cd21caa789c26d05893bb609d8eec9e2319f404c4f0f9cf20812786c1411d053c0678080989e1700d4112802700913c2619f83689e0f19a436f4f058276030c114829b1d053c0e0ce836e9d0700d4758873b0d8a080c00780051d053ac601a866d0d323ac2752cea504113c0634187018eb61c0277fc28b05b93a1e04c8e8703893bf607581a700c20cfc18a81611de23bee75486a09df306a402f8ef88e171dcc38547178e0a1c5a77cc36902c21c0c39d86a49d433a8404c4ef78cfe026277acec903813bce33486749de303ac0944eef8a36126c29785069dbb00fc76e4eed806a030c0d081c102523bae75486b09dd31d6c3684ee7807a036402c4ee58da61cec33c4ee38b360f92770c06501a60a2c03f4edf839a065276ec2af0429390634280988d971b2c72082c49db706e41be4ed9807a015a76bc0d11d3d3b5623080b69da711b42a14ed1819e198a767c7770d953b360ec858b04153b2e3b986c09d931ac4334c7730cd13b1e09d81c09d8b00dc04c8ea702611bde3c486f69d8702cc1be46738ef219ca6fcc61d0ca637e43b54eb780c200e40ec8eb704b21afc760c7790d993a9675286c09d7f00e475b4ea18cfa1ddc338466380ca01fa330c7170132198c34346578d7a1b1432b86610cce1c547504ebd8d020262750cea100993aee3b987109d731b1439d87149d6f076410240578266015a75ac38f098e0f5a759c1411ce1197601b80c50466050404c867d0d02195c32e86670d2a3ac6024800302510b2616480988dbb01c416286730ef21b72757c06b1d5b116c05b4eab9d4e0262751cea301313aa63b986949d4f1a54752c7730d013a8e3418e3102510b2634282c90dc719843714ea1800e0f4a74fc065032201fa348c7770d213a7601b8027018604ec738c049013239c43334e9b8eb61a8a73fce7f0d793a660d381289d2f00f402b4e958eee1af2749c03d00a93a463bc869e8e1b1ddc3864e8f80c20a640648e8a9d1b00e4113820303821af43bb86ac9d170704744c0991d0f39c4356417980ce05e2742c6970eb61b0a741c12900923a063488e7f8eee199a345c7790d1539f633086c49cf70aec19047518efe1d4273cc6c5013219843424e7783b2080a73ac2c51ce7026436d8e718eee19f2737c09f1cdb02841be4e6b807e0aec10a405b807a016a3b3c03f0576085a332c6650ecd39a60f6830282fb019c0be4e6780a6056a372c77f0dc939960898e6385ce0c12730c2e90609397e24f8e5d822a12da72dc11706091db63b6861c8e671dd43994e5981ea18aa39ac7890e69395e13283548dcf1dd43734e55803e15b2729c2b704c5394615a8264892b104421d448b8916028c24a4e4f803e0eea726c35306ae01a415b82649c9700f406c824300a9392601e824700b5391e18080f10235384e1cd8e129c8b01ac231839b0845390e35e8e418eee1b6a71fc09f0146150a71ec7770df538ee05180b303a538e61f78bfe9c6f01041f0864107bd38d601e80d702a6015a719c7131c631d6c34b459787c2163c2cb862a9c5f0ba41814e2d815202bc0104e2b8bca38a6317857b1c4f194c3a287750f01133e32084cf0082118c1f04e258082118c1ef4e2388da02da710c61f0c4a134270fc45f1c3b06dc29f4e1b88be124a70cc03d01b2090c02c4e17807a091c02c4e1585661822709c06b08c6106a26ac4d50c42133a708c1b703a5383e26884cf0c823832701c06b072a380a706c45d0a8301041c983e08a7b1504059853c9c1711742494e09807a036c02c4e07836e117c2a14e05807a036c02b4e03886a116c20d4e0188ba0f7a6ffc4a9095600826fec51f0c960ffc2f085051bf7194c39a8df98f121dea3a1c77f0e8537de32986d70ed21e0a6fac6290c4237ce10883209be318a431081b9063d37be2d38de89bdb03dc0bb4deb894612940104de9856a08726f3c51b0c9614bc24d850494fb179c292842e94cb379453284f514f9379626f84e314d1378e23f84831609) (q (ReplayFast.packedGroup 6 0x822098c037026104ae01b812a825b00dc096412f806e04ba094c037025110060318400880b018c202407380ba01ca3aec48114f90bfe31982fe896318c4258425d80c20972203c063080d0d0e32683428a0f192c28343478c9a0d1a1a2c64d0689096e030825a8af718bc2bd45738c5e15ca2bac62f0ae91d6e3ba876c8e8b1dd43a247578efe1df236ac77f0da900563b980148de31dcc37846b98ee61ae2346c7730d191cfe3bb8f108cab1ddc32a47198eee1d5a383c7770e311be638386f88dd71c1c37546d98e0e1b62355c7070d551ce639f87388e4b1cfc39247558ed21d52391c7690e451d1e3b487468cb71e2432d474f8f121d3a3a6c7890e991c16382875e8e7b1c1439e47318e0a1cc239dc73b0eb91bd639d86f48d771cec35d46f38eb61bca359c75b0d6519663bc86588d6f1de435b46538f0e194a3c0c7850ca51df63be86528ef71dec32947718f06194a3b7c7810ca518763b8861c8ed71dbc30e465b8ed6187200ac65b0029196632c80148cab195400a46cd818600d43664ec9867e06a415183689d3f00e479c4e9981d600dc74c46cb833e1b2a741c0cf1d2539de22e8ee29ca7192c7774e5180d23942712c0691ca538060208e009c3f036c7054def81be386a20dc06b083502160328084810701940414ded807e37ba10ac03f04291076035841c884301ac210421d807e087210cc03f0431085e01f8216843700fc10d426980d209a2132c06904c9098e034826284cf01a413343e180820f82040c065010137a60338dec82ef019c0bb417580ce05d20bdc06702f50f8e02083e287cb01041f243df80820f7a6d4c39b1c49362e06d8e1698af00fc6f446fb8322054c34246d7819e3a5a369c26b032a198a366cef500911b2e02f80e903020582362c55107f63b22360c56b004110e621c848e8d7b199c3bb86fb06dd1a7e3b486d686db1b343bc86fd06d91a5e04c81c08d2b158c2ec468581a2074a33fc2a700be076419f825d0d9a1de437e81a9061a3c2233cc061067e0974369873b0cf204dc00180708cbf0a7406482c4879f1b2c12c4371861a3d5a09bc06103520cfc7af81608133018435986af0eb61de4368869f1e4d015609b80551a96362c6778d6d19760a6c0d381d906e23444064809918b6060c188813d1d19026667783711a2203240ec80eb034e017c14d80cf0622089c09e8e8d1e02076414d8039007a096475b86cf0d9a16243b987790d2a19fc0958099097e0f3c22283e51b510dc60ec80eb034e017c14d803906e2316c13882590d9e1dcc360831118ad0dc60ec829b00720c441138e770d861d6c36086970ee604a4367813904b232041358ed680ab01546768d451ad632cc02f81a9067e0a9c0ec831504ba015e36687790dfa0dc202ac0551d3e387c6748ca718a602fc02b8d07030604f423ac1a90dfe0f2e77581c080af00f406b805701ae0c54741427d817e00e401e81d5044209f401682030d8a1af439d87770d0a197c33c86990db6026400a807502620b1c1c483cb08ea12fc6b98e011af5387e14e806103b23bc470f8c8e9de307640308039053a0c547b1831503b2018401c829d067e3bc412e4f63987a09c412c8ef19ec61b3a74fc29d1a82338c6508c4f00c206a419f80eb04e2096c369873b0d4a05840c181851a0a14d671a8c7880ab14d402a8ce9194e051418a80cf1d071bfc34b875b0d8600e414e8227040607546988e171afd015614e8e83191e06b418a80551de23d940648cde80ab07640308039019e00f40998055043e39dc36087730d9e0964135813d02723a7c66f4f65862a06b40ec8039053a3bc466f8f5d1ec71dcc3608c569ebb018406786b10d9e070412c8f0182fe09ac3314ef183b2018401c80cf044e39dc36286c10e761dcc34c86cf02520964073826b1d3f3a7c6374e8383b2018414e8e1f867e097436787730d8200e414e8f5318af089c73b46ff835200e418a8ef08a6b033c01e8d4119c63284030833f035214d406680c91ab6341462b80570dfd315e65080eb067e033c14e8c5700fd1bfe07580370d9e1b4c3b9873b0d2a1a940958167097e130c27e8e1f1ab914d665080eb1a820cfc14e853502661bfc62bc17f1ea63be237fc03d019e015410f829d0cc601fc13586ca8a6b328401b81a91a820cfc067829d0dfe05fc03f85350d9d1bfe65080eb006e06a419f806102c21a8429ac7730d2a3d4c7784137826e3d74677413798ae3a0c6a28d4117ae338c6508f53026d01fe030806504b609ac03f413781d606a40628035067e018414e813702ce05840bf85351aba1bfc09d8d0501a23c0237fc1a9006a0a7477886950ee61bfc7844f018266384229ac53502621a6438183708a6b14d4351cf0106e104de01a80610d421a8c3b9875b0d2a1b44778825b027604dc1358d051dae31e2741cc571ea60a9c01c8f63178a33b46748c8f018a08a403081d9035a3c1473b8e8319be1b0409b877318de1b3c76b826b04b13d8e153805f03523d8c19f81d904ba1b343bc86fd1e113d8e7b18d6a87cf01041f34f63854e06a46538bdd1e1b08a47864f619d521bfa7afceb104b93d462a185451dd3129c28b4eb19dd21a8a62bcf511eba06a47a98c571a8a35045eb8ca1053a08cc06281411e123ac4381c73b0e05315e0d482a71eaa3d7c5f38cb318ae050405d8e829ebf) (ReplayFast.packedGroup 6 0x504659460b9eae343409e8cb2879f01546768d6b1a8a182c7aa83ce8c1701546a28d6b054233b475a8d0d1c72087c1118d9b1a66362c6cc80590142028c6ce84490c1636426cec0cb033e017c01c8ebd1d523dcc659460b889a36742c9860b07c20e7c2ec4eb581ae38e4747c21f00b138e602a8d6b1a8a33b41e7cf1719650f1e01882fd020901561e38055079e2f740a08ca688733b341df43cf9eae341c09e8ca680ab10e41e38ce900aa341c1e78bdd0536089c0648d7e879f341c674822705360f3c711cf73194d0f3e0cf80c90d321a4437186ad058a0704135817f03063b44629405588720f1c1138ce90536015406680c51af62f741e78ca71d321a6473e820303aa1b4e3698d3080ab10e41e3822719d20a6c02a8bdd1aff3d6c653468d88da3b8a342c39307bd11e615f8e2280ab0f1c674868500a909f603881050d1a19d202ac3c700aa314c21c8ce900be0a6c7a58153194e31f407583111d320614015847904fa1a4c69886730d1601c4082826b0df70bd40f846f99d0a082223cc0e900be0a6c188827d1a62091c6bf405580aa10e41e3822719d20a6c1e784790d0b069c6534479836a1bec63e80e900ca035c02f80390d0a080c0ea8d310df23af475484788df31be46bd86d39b1635fa342c6c31c6211e60948ca6879f0c4465343c7887207641e38271017e018411383ce878f10e402a8479187a089c1e381330d0a3c8c0a686d717891a1609981b501a21a1463781491d2e2f121e3c43908f230f436983c70342323a6dbcf1509090f1e064822703b201841e7826b1b6e2f141e380d50d8a33e26dbc22703b2032403083cf04d60a6c768817f1c720c4464746d388f23ad466f45f588be151223cc4391eca11e42fa813d186517d61138f2088f33d9421c85f50da60534114819f019207640308f75079e09ac1e380d50d8a33421e3c22901920a6c01c866302fe3a3c0e086cd088a1ac435a80290cd23b2c37180511d7e0b2c1e3858908f2124c6db85411b853dd61148f168da71b4c772c13d177d1b4e1138f17177d17d60678ed91eca10e402a8f750da63ddc11380cf033e03240ec829b00723a5c772826b04da327c7688e8f02263d740e084451d961ad475f86e30b120b2c2fa8cd3057e3d9c3024f778872089c78b84389eeb3d9421c817f1da209ac1138ee49ee70c4474c46d3819e10e411386d2805b09d40164f7185c60d0a7b7c42d00e510e667184391a8135ce22e848c8df31be422480411ae53db637b877a9ed70e4c1dd4f1d8e7e1a1c33387171e393c8e7918cde9e3b013400383d09afb131c09846f988961be40de8d7c9b031cfc78e46f9888a113405b82bf1b01187637c861c9dc70afc30446d39eca10e40ec81bf0da63b8a772c0c91dc93b8e0648ee29ed312fc29f4f678bb2158c0fb4f658872089c7914f3987260f9a791cf391d6a3c8c7b1c141192d3ac60b08eb104b93d7e334804c9e9311ac2a04f39887207640308f231e723d246238271017e0f3a7a4c1331e9202e405f8e97174d3d260ec80611eae3d245d34f5782663d2a7a4c271079d3ce679181331d6a1b5c5e34e9d9d3a1b3a795c60d05953c9e1c583d29e4710e475a8f189e433c5c6194f19992e3c5e1888f119d3e3a1474c4ee583b23b8e03083ce88733ad468284391dca3b8a782c57d077d3b9610f822d1abe34b477281331c913b96064819f0532354c627818303821abc3398ec104e201c400282589aa7033c02c46778cee1acc0e045318e6a14c428244399d6a34140648f0517ae3b9401a80c9033e0a64030814d1e2209ac78b80291aa610e40bf866301aa356c1fd80510cce19ac336873f0d661b8c0e2847b059510e60a6803501923a3c0e084450d6210e4334805088730fec21c4f17806a032414c806100921b34333866b0cda05fc39f86b30dc6198c0e282cb01aa11ec6ad4f118532018416283cf0dbe001433480489e1f0e4c1df44399ab6035421c4f0983ae009c12c8f2300913c1675a8d0501923c14772cc4f030609c414c80610dba00141e7402d805a075c0388ee504b13c1668280c9019e3bac6968059048e357a77ac26b02fe3b42775c06104da3baa778c14900913bbe74080489dd7075c1e74ee384662f5a766c399072e18aa75bc0491d023a6275ac38300a91ae60eb82fd04b2079435c86ce9d4b035c0a98e92864706141914ea18e4a1e0274ececb1d3d3a3609d8e988d0b0644342405780ae0972191c0e9026d0c6e18d8623064519f601f867c9c73032474646c5806a1b121e7c299079d19e615186788dbb017436e4a7d80ba3a823c4c0391e1d1e1e01c8ea48b2f01042cb4661889e198232bc03b0cad1e160d08e9c899f133c2684137854604da3c1c0631e2d1dfe1538f2a8efb00ec766477988a23ad209ac1a102691a0602086808eef01047a4477583423c623b9c1a11e091db62248f208ed30a8475b475f87f638e2026c0350099012601a8048809f00d4027404b806a012a028c03500a1172632485c88b8f19242e345c58c921712282c64b0a0915de31785768af318bc2bc416180be0582101c039040501d602e807484b3018412c416380be058a0b3c05f02cd0f4e01d83d280e30174038440380c6100a1e8c03b07a10f5e01d83d687ab00ec1ea416580be0592103c039040d082e01c820a840b00e410242098072))) (q (q (ReplayFast.packedGroup 6 0xb9c181416580aa00b45ee807102ca088c13b4165805a01545ee807103220154016807119d235b412d8d311c96090c629830d04f2341c0c1816484f30734752831b18fa061447d419183222f7213bce191a6109d607483c6832335b406c8ce90322096c69882431dfd096e18682a703aa080c3618e310dfe329a0c8cce905a60b447418ed1039a05fc683816588ea329a016c055070200b20b0c44b0e7d026612282dc805b00b404c805500e20584677822b187a008c02486671d2a1b320b0ccef02c208ac0d18cdf02ca199c785804919c20094770819118dd059615081d91d2a3b3c74f836704b90586677816119be08ac06982a103b20c3474f86bf0d863b0435982591e0207020b0ccef05420764115830d1d3e1afc73e8ec10cda0964024826b004a3b5c637410580460fdc216804b1de601ca04cc02d00e208ac02a8071005a0a840ec810519760cfc6cc825d02fe1b3c3348f0b0092327c0118098820b0a847ad40999dc230ca016c055070200b203fc5630afd00b603882a103b2018401c8055005a036406980dd01c22f145f88bc7174e0414600833f03060264758825d02c2070c0018ec10ce23bdc2398072805b01c402a802d19de2f1403f8c8e81db1c0c1b7407f862a03b461e807f19be068c1508061007205946708cfb1b161a0467c8cf30aa2112474341658542076413a82590d9e3b2c09bce8f1d3d03b603f8cdf03460a840ec8f5d1d9604dc186869680ff01fc0768c8f061a0644637817f035a039c09486930d160f1c09bcce11c2e33ea03fc07f01db30f464782a103b20c540d680ed18de3a9410f82431d3e338435f82751d820962076c2a103b2018401c802b01ce04a434986991c62196473e86830712082c22283cd0b120f84679407f854207647708ed119c209ac1118259061a3a72016c07105420764030803900aa01fc12d8105064600b45c38b8917e22f1c19f81370cf2058404c825d000603b413b82790ce2070c3688ec100e6149474d8ef70ef614c40b2402d854200b41e78e191a6d0c8e15081d90306344419f825d0d9e3aa437f8c9684b70dc44b086fb0542076419f83231dfa09743678ecb04b50dc615081d9030a0dc433f8c811d4a087c78b8cba84b731ac752821f1ea63a7a03fc07104b601fc37e896197e23bf45df46fd80e21bec1e7cefd1a66325a03fc0710542076403f837197e20db619f8be704b901fe12d807100fe316c77e8c3280ff096c038807f079e06441b683711976019401e82a100c200e40d38f171d7a087c2228e83039202da03fc25b00e201fc0c8836d0df732ec7478f1686e33aa433b436d83b204dc77e80e918d5096e03882a103b20dc4082825b17e20cfc1b6825c84b70a840ec825b02fe0a840ec8ed104d609643678ea90cee05fc768826b00b2076415082590d9e3b2c10f86cd861a3a7a1b8c37102fe01c415081d9079e2fc419f825d0d9e3aa437f8bbe879f01c415081d900aa096c15081d900c200e4768826b04b23b041e7469784463a7a33bcf7319750f3e032803d05aa3a0c0e480b7088a3bdc0d481a719750dc60bf807f00e1096e62d833f04ba1b3c75486ff186504160d4819f1a2101fe02a82a103b20b4403f8c5b00af0cfc0d4830d00ad01fe7708ed1179a2fc4111837080e30154671807f17ae0414627825b0cee34140cf83cf056202ec01186cd0382087c35886af0cd219cc025807104d60b741fd80e11ab519de02a837f04b50f3e0c1837f1a09096e03f8bd7020a313c05d8d4119c6352c151833f04b60f3c34b8d04879f01fc5eb8d411a960a8c0828c4f0176096c0118ce302c2199c025867100e60fec6ad8425035200d402f8055079e11144b08682879f0374246425b99c6350403f8bd7020a313c05d802300aa060c682867700920f3c6718c4f043e01540c18d0501ba35046a5833f05461bec37e8ec104b609ac16e43cf9a9600d437d8d4b03520cfc151805f0dfa1c047488ec10d0609741e7800f09fa059a33bcd4b0cce38f437d43cf8566358422684591ab6381c6ae410580aa0e046718d41020a34146a58d6b00fe2f5c0618d32820b35ac686821f00aa01fc5eb8d4119c636740c88c79004a19dc0748161026e1a240eb8105079e34b26b5cd0d00aa01fc5eb817f1ad5367603f8bd71a1a01546b5cee1046234b2686c05500fe2f5c6718d411a8a34140618d6b1a1a36660b086670092000c002813682c30cfc151869d1d9e0584007825c9ad7030c069817f1dc234b4331826b1e120a8c6864161867e06a40b04d45870a0152699c2a3067e1a5a33bc37f1a9501fe03f821f1dce01521bbc377016d14d633b807080ff01546718d410a6a341403f8d0d8702352a676c2b1037a3d1223cc1bd08f132ce30486071943159c2ec407f85460cfc03f8c4f030602f434b407f867e0a8c06c807f19423d4c0758ef880ff0cfc151817f00fe2f9e36889618e021bee7a98ec88d2f067c34b46b987160f4229ac05506fe14d2305c0d91d2d14d66a08ce300aa352c19f860b189e14d4696824306363d4c1aa89608a6b075c19185348c17338c6a581a91a820cfc02a86b902a632847a98c7901d604a430586931a5a3a44770817f02c11ae66a08ce31a9601547258e831a5a182c63c82d51dad182e0eb82a301d200c409b8ef50d710f3e14586fa80ab01541e7860b17ce) (ReplayFast.packedGroup 6 0x1a42ec85530ace37e431e8868893301ac03384970932145c42d47b785ca095c1a1830f19511e962aa862f1bf11e7e3cf8c35084e30ba3cfc4290856330a3c6c8090cb7218c03280670cb61e943cf878d1ac2196c3db478d8fca0cbc3c647e580ca019c0cc8119065e0ca43ca479f8f6e1f6c275879e8fb701940338d608f4b1ec43fd806500ce065c0cc81cd02321e6419a87de8cb71fcc27588451c721f9471c885d0fb613ac32d852706b618b432687a50bda1dec39a8e5310a638e405480a500d601a42a18e210bb1196e31685270f4a0b9431c865b1c7221b41ad85ed05ca095c5c887e582be217232dc35b0c9a17b43bd806b00ce210412b85571722196c0af84970a2e20e23d2c2e50a4e0ca419787a50fca1f9c27a881a8fcf0cbc19683291c7220fc3f387a70f86045c4b0483f85ca149c1ad85e304ae2e4427a815f103d1f961ad883f10ca38e42f1825710ae057c5c847a580d601a434a883f0f4a1f9472d86270bb13a3e31383029d0f1d1c3744e838ca61aac0c446358c7218d43ff47f58aae15d23cfc79f065e1fd271cc06b00ce128428b4c3f80460122419c7710cca183a248c87110be02a404d806500ce20cc2488c3e972319340348067068e2e447b64c3f890201bc61f4e238ee21d1c2b94d9d8eaa171a34ec69d0b8d0d0e326835b068536660f482929aff35fc3ef83330f7535fe194832d0f711fce27a87f29adb124c21f4d6b80d6019c7744d61839a065a3fdc7f509d61fea6aec067032d356e03280670331352e3a187570c2a15d26a4c2b5042d3516740812893270abc11b82169303264c4c083ab12e9350624f84b509a2134c23485408687178c12b877b0dee0d0a69bc06105323902699c23b042d34c6227838f07ae3cd42034d2d88a60e3c2c583d69a4b03ac64f4d1d80c6114439f4143828604ba68bc5490aa2345a688c1b9069a05d2686c0dd036a02da683c0dd1a0b06dc05b4d0188d60f9267dc2ad050a098a5f5ccfb17d608ac6a44cfb844e08cc5ed4cf98bca3162679c4a909960e7c3154cef8aae15e2674c429084e3072121c24307a1338e0a18c0c99c3037c0688c228abf11241f8855f07a9337e2d3821c997701a415b80b6994f039c0758c0e993f00dc7534c978ad2190c3154c8f8146028430342598532075c13682589903028c02c4c7d88d20f925f8c46317e131e60d08eab025d31c61a68e2498df0abc11e82dc86a30dcc176835098d701f40cd4c5b88da38524e2ca1506be271262cc5550ae9313e0898304988f03bc0ba4c3d894212d25f8c39b07c12f9e3a2875297bb01f414a4bd78ee219943094437886e2f361ca83ba978f189c2c24bc5894212da5dfc2e906ad2e6e25084ba860f07bc1834b99877212ea5c4c64509ad2e1e17386fa94fb127c25c496183da0c2247dc49f096d1bfe20885168dfb0ee42c246fb8c8a0c7a369c5630ba51b4620885108d9f191426846cd82de144a365c1e903211aee2b280208d3b1d3c3bd469789421442347c6f70d511a262b185808cff09841a8467985c60d1a33bc2b7069a3b6a338c0390e2a3aec73e8ebd0016081232ac06308a61cfa30ec6730e1d168e06380bb018a31622cec3d30abf3cf4026453188d206cc264850b0a7d12760db80df1e8111d601b84c70ef238cc09844738d2219c21e7c29d06d10f162b385d286db0a743514075817e10ac0178074862702fc215802f14f909d601483ed07a6090e79e804a83cb14e425385108303028c0508ee30ace181a0b2c30f0251058e06c836c80ab06b418a8128809f15f41de4031818200bc2168074805b0154016804f00622f741c2814d1a0d013e6a2804f005a05347b140578b3a168c315404f805a015c0278ee5178d04de18a8ec880af04dc016805502c62f141bf82a103b2015a0b1c0dd1db104de016804f17ae35140a68d0480e30e7c1ce862a809f015401680318266182a016c055005a013c0188bdd01860e146834031809e33a401680870112022c03880551a8a341c05e80cb18a635ec018813702c634c41218e4b1dc20a2c1c081131ece35b418d8f5312d1058e0658d7b0116058c1c08d6c82c7075409b830d04061b0c7188e228063341c6748b99173600e463e8e1901d2060469881d5006209d417e86890d1e1a7474a86550d761b2c0b1849d0446075410182050abe0794172835b061a0c4c30e8342826f088c369404f805a015409b80c3009e0e1466f404f805a04dc05d80c3011601c402a804f02ca311a13cc22b1d3d05960b2837f18b505961158278809f04dc038805504560e04027802d026e030c03881d901160f140b28d10878b076476b826b04b21b3c7548ecb1d3e3d4c33b404f805a04dc0388055009e08ac061837f1e31097676683ba809f00b409b80c7018601c40ec80870112022c01c80551a8a34446388d25067e03a4012825d1d621b3c0bf86691d96005477083891a0208940278ebf078a162468e832388ba0f8209bc02d00e201541918bc5026e0e046774137861a022404580b9026e0c341e6c6c30e020dba191c05507020c8a1b8c49f09690db61248058864701c40ec802d0116015c05c86fb03b2022c1b6405780ae2fc213cc1d902cb0cfc1868e9d04b900b602a838102ca00b467480711ada0a9c1158d7e84ef07547858e7f0405059602a838102c9096e23583e08323)) (q (ReplayFast.packedGroup 6 0x13a42758ae29f53040c4a84fa780b205527d2c2b504d13e8e27484eb09b22b52347c68f03112dd65bf85e516e93e8615c86069f3f13ac26c8a3c9f3b13a42758a249eb7192452e4f2b84563d6a362c0c70d891b7605f86dc90f7031c43d486584562192786c0cd1e55157e063855e88eb06bc23a4ef185363c32330c0c70cc136ce2388db28fff009477841ab83561ffa7b7c0c11edd35ce0708d729a1b0ac46864f9b836e151204cc0e1013105960d68164820b03040824783889e1e0a3bec2a50ef91de601d87789f3308e40f84f2383763c8a784c1bb1e11061e015818699df177c67743418bba0d02637c0d918dd337e15e8cde826b00dc09a468181b21a02285c1bb0a153e5e2c88f169aeb0ad41314d6f9aea35bc1f68bde9f2b107c20e84a1072a12ea7c9c3bd09693e462c5885c9f1f11b415c80b69f1b18cc32683590ee10a060f182809f1705bc7aa4f8985da0c727c3c2af04351c463888001001a090a7c2c3111eed3e0e062885c9cff0c440a0822b01ce00947c18129012602241048e7f00913e0e012822b0d3238c473e866b0412022c7784f819d02012a7bfc62906413df611b8edc9ef709b432f4f7988ce0ae42e7860490bb358442e4f7783aa088c1014f7588da06f42a147df83b21f7a792c36106c626e25d6c14b175936ce1f88db295d33c945744f6d8c8615842d54ed786ae0a14726475f9dae1d7c6034ed787e63b5a7b3c64506413d961d783ad12e52c4e57483ab1625142e07b850a9ec73a1409743cb827a03ac0c180bd07953d7e0ea82a704053d7606780809eb309141428f578afa07ca7aac4a10a253d4e0dd8c469e7b3b340104e018726380279ac8b1114e0ca447c4f2d8b26096a1e5c1a107960592791c4650a1a150a790c56b081e174a301c025018a0122300c601016a180a78cc261051d3c5e11f8efb855e085a423cefb02cd1ade35b86be90771b8c1624835908e20ec26f8834908f13ac26d8846907f162c41f486b83aa21aa78ac4fd0a7d3c2628681769e0b06840648c9e8a6b02f429a4f018082135405780ab178a150a095c4c7025536ce6d983f71b95061e0c380bd00e53bfe31284ba9dfb0fa45e04ef9862a1dca77ac64109ad3bce062822905361cfc64f866700060122774c1d90f113afe1508ebe84ef089413b4d418c8a3502772c01107ad21ae110886a9db704fc0d081c4980330042158ba89daf0fec6e54eb58e263aec7188ebd001204aa758c5570bbe15d2755c6250c3e134a753c5bf0b7a15842c24ea58e361afa750c2a71e593a760d08c0c9d3700647824e8b8d2204a25ccc49f173137e620885d29b0f0c541538c789aff01f42214d6d871e1002692c1a71a49200e0f185ed0af51fe640187f89ac3004c002859c994300f465048038906200a6a7c6670e1a0f4213ac38b04e9336e05780ab0082151466d854299ff0104673c49f09a5336e25384d2976f05145db4ca198d232840a38ca9827a2eb2650cc69007a2ebe5db8139175d31a60a68149028231a261ac20b1d0a04c2617c1ef178f2f1c1814bcd807e0b9c1904bc9807a2f345e0813d17912f360a6814119312e462b085ae911b02bc04e849290f719ac38983f107a2001c025486d8b9e17442d543cf83460f3a435c29b0f1121960a08f5890bb195c102485784d20bb41a9484587160fac1e8484183aa20fe154820490733d7c395471d8032007425ccdeb09711c2e385871c903738b41f048138b3634ca404c5fd0ace16aa402c395083520060d18e8a8a17142c0be47ff8a02059a3fec1a701d604c23fdc037035e39023fbc4a9074618aa3f9c09d01361f9e1ca80208fcb143470947df8542082a3e3c1ad0261102620481e48f7f1dc43aa85c48f772234037887a8f6f17bc21747b5893e1ec6322862a8f1b17ac3c647998aae15ca3c6c3ab0ae51dae0da8cba8ecb020c0cb474988221102392c7250e911d765e6857e8c6b1dc4391843289ff1494750875c868317cc2ae85c4864b01f4148419380d601a4650402d85ca00b42db863d1afe202419287cc805b1e34053821505ca01ac03280690f6e00b43dd81930d2a17643df82910526175c2a985e50582076c2f886110eca15d20c9c7c10152029c3e186050be6336c1888d66805b00b419687fe805b18d4053821510260b94054806b00d20cb43da802d0326181434a876b0bca1ff20c9c32d09fe01a40338cff1b0e35fc1a0863d03261ff23b5c4ff00d6019403486950ffa0a4414982c103b6184467c87658e8a1d9227fc06b00d217c42f985d71001064e27f835d06b21ec43ef833703261e6227fc5550bca18b432684ff0ed61fda016c0a9014e01ac0348067005a17042f986051bb11dae316864d0f8e1dac3a382230ae91f1e0358067092e145a3dac0a7042a204c052806900ce1ed23dbc0a7042a204c052806900ce21a440487cd03fe1ed66a18ce7067e0df46a741938226064a3c6c871100a0cb43e34325864a1faa32dc06500d20a4a31ec06500d207bc149419380ca019c0e6819285cb0b94409449180d6019421f42e58cb61e3417284991c72216c3ec806500ce12443da8199022a04643d583270fd512460af8490893302a404d806b00ca35b2172c65b0fb20d6c42f878d05ca193442186310a46126443885e90c7a21ac438885f0152026c24980690f6e120c414463d80d6) (ReplayFast.packedGroup 6 0x2352824c2e91cd225fc19b8c4f1189411e00c876196e22bcc2748b3c8a0f1cd4283474d8e9a1d82822c5f316c9410e27a8a2694f713ac53d503b8c922e0a818c46508392d9e23f8b668b0715842c1502da05a0064814502da03a0064818902d09d640ea816c019206240b45b84199832a06640688082a08313c4469503f89d613bc27988b8a07b40b453d503b89d22bca278c4ed09e22b7a81cc48306be40de1618bd6a06b2cc427a8acea0670b0c13f4a87950e13a4537503194f62cf2817c33312d70ca44b5502d865213ac53b4b518a4614745a850299f3a289452684e9146d3e768148a199f3a2862814ca1f09de28d253bca7709de29a2469c8e7118613a446943a3814a0e8a58fc4650a892bfe57f8b1e964b146c5924b278a46146c5934fa3839a055a562cb1f1f462b1459e4b1fa0522c7c59784e3158d40a65b884db09de2b4a590c03d02b12bfe7d188b516421374566401995fe006452f90291cbe3fd47ee502b89f2228627a88a0a053286c52750238902120c50b4f8b91463bd627d8a1e9437286c27a84dd1479286e5128a0989be286a31cc55d0be6171a31bc6390c6e28226feca4f144e2e0627a8a5e95ff0ba453fc1190609033e0e6819b019e020a1aac35306aa01a44f348d780ce01a41aa48b589f2137c27a88b489cf235c27384fb15a5235e45c84e311ad280e4f48e5313c9033e067815493cf0bc401048f39c8a135a44fc64b0c922d6200cc01909423e2c0b7851708ca227c25a48db8652202a456c807064e1ea244fc3b90f6f0e5420e44bd865222b200cc0191702178c2ee8a02803329fc811801907722bfc5ae8633204e192c1dc83a70ee21c8c5c18b1d140a2bcc1ff847d0f6d0066811801916ba18cc25a84bd093e045447988db06be279c270889e91b712d424f84971bfa236c27b8ad69bfb14bc2708dfd119d23ce5a484e111e5006600c8ef4a04f0d7c502502389be13e427a88c51cbe2b5a80bc335113d404619a88f293b327642f085e30bba276a59fc8df1cbe2cfa5bfd01716fd3f3e72f8fcea00b0c9c46f4ef5888212d425e8629031e393272bc1152009379e32182110ac216cc2d64a7f8c662dac4f88b530c920d7c2f18a7f074e0ee457f8b0715c21dc41ff87230f6e11fc5b74a7f96e22dac4f885e306be19245a980190c662dbc53f8aff160e1dc41ff875506822d941948333151224fc4cf4a7f90c2110453f8ffe95230dcc7c44a8d88c2124a53fc06515ea063c25c49fb8bba178c4f648f78b5e16b4210c46b07bd0066035801908ca3c8c2a183a3816206f472b401985ea0e8c7c58a05003226fa1d1c9fb2022408c2f1835f1f16192431983fd20521dc4329877b0eaa1bac39a83a31bce409a1d1cf8b1c8a0ff447b8341074610841d083950976045453f83271e6929fe53f8ef515190e8e1dc83a30b0a15fc0ed8a9105c20bfc19480fb17322d32548ca8d0b6607c247bca91170a2d2c1978e5f11ed40a628d902796ba2a0e1948a82a0473e2c00c50119f1600645b88fff86522a22456c335115900661a880191ffe107a1d1c6250745006600c8af506a205ac13280a1016a108c1d0849320213fd61b983510c8a3fd25bfcb7f0bd227f25c0d023170140960378b8e962b078c71449fb97060ca480e8a8e93b3276458a85ef13f5408e2f489fe93b3179c2f489d8a043057457a501f86e60c6a1d1c3b90976006431383a31c9a108c07780b308b640440bb501d86a20dcc728831aa03727fc2f68b7692230d7c48846178c2e0bfa57ec05902b51b9e373851f0a362c12373cb510a4a2bf230dc6e70c360bfa80cc35f1225405e2f18a04a02b2d7428d8b70a027251c5a885211295251e28d8527128d40460358021072a110c0c784ba95ff404428d852515fd4046583851f16a5402617687b48af31b9c3a282ff201215e2805c4a1201529ce1948a72a01f13d450b500d8c8218aa805c4b5072a0ef2804c3a701f612ea803ca4d0a4e248249dd007127614944a550078a5a149c582493d927a2c1c59ac52d129924f629285271279246e48d8a290a5a247248dc5250a4e246a4f1c633166a3ff44f15005839a066a801c329151524fe1b98211127d40061af81e30ede1d1467783ad15e526fe19489be9ffb0d7c7fe4fff816a09924e9c1e313a53ff60f18fe69ff7131c6124a1989ea28627fcc64306413fde1a883731feb39447c44a7b865229ea7f9c329151d2bd6176837306a524fe3218f8892673fcc57a89330a4a24fa57ac5270a5a2bd27f9c5290a4614ac49c4ff19d0e0bfa7f7c1eb051d3fb61d1856c9fd7094c7ae82949fd30e6c231841c9fcf19242ab85df1fcb389c2ba47bf8c92155c2ef87be9fc702841344fe18c8216c27efc06b1bd612d425b8395021e00827eec8a7065e283a7edc62d0c5e294a7ecc337114d3f3e46f83271501006600c8fce9faf0b5414a4fd5895200827e9c0fb18d53f462bf858503d616f27e7c0af08453f361ae8a149f970ae41344fc986c225527e3c4eb09de2b8256ec4eb09de2b727e2c0df09253f0e16a81eb05293f061b089309f7f0a9c4324ac589be13d45624fbd80420bc47ddc4ab0c553ee62558b889f6f03346c0467986b219e27dac2d9052916361e4858c8ea71d4c2e44fb392a6040c59d4fb18c5a18c451b4c79806e31e27d7cbe70ae93eb62ee8b789f57)))) (q (q (ReplayFast.packedGroup 6 0x5f27e3c19b032e03bc08f4fbb85de05f27d8cd6b152a00827d7c02102d60d527cfc4a90749265e32289969ee30b9c64b427f84ae09fa559c64d0c922aca554c64b0c9a2aa238ec3b70e392c163208fba86af019c03483568a5314a4597852515ed14a6291852916091f9e03587e69edf283c3d84f2b8aca0ed42bf47b1894e1ec2779c2ad04c53a3e0178f6e953f0cbc4624a99837205f23face8f0fe92a065408a9909de2a7a540c4eb15013b7e1ad835913753a3e19983351111394e1ac8f709bf70adc1344a778742106a531ca7709ea298a170c09f05c133be2f885d4989f18cc7d84bbb9ece1d9c37d4b1f963e145a5acc46907c129ee53d8a049693131c6924b3f89aa2b12598c2e70f612c9e0a08f2a962b2fa46c783ed1b252a56257816d152a2b1e8188516952b1444289841d02da38b2548c0b714d314ec0b4851294c7298c53484eb14dd29e60108a3d14f12a2e3218a0f0c552a1e1c9881a916b0e4c51e44e7916a139a540c4f5152929fe5938b3094b7284c12b8a5a94f72e0c12b8ab694f304341824a678c8a3eea51fce8f0b0127264e684eb139128f61758020943327444f784e913c1283e17780209407117c24648b3857a085a279c4f3116613e456344f389e613ac45c49e980723bca469d04111a640b459749bf86b218d24dec64509560bbc31548f39bd6008408784b68ec31d84456cfc72069229603e843e913f2a1c53c471180761c4242cc1690a2d03c607880f30c551f5e507832d12bd0dde03b819686eb0dd41bb475b80ee0b64148473786be2c52366c4fb11a918fe6618bbb07e232fa31bc32914c117160f181e112b516361c983e28a0f155c2e244f19d2e094213dc3af04f50e8e2f9858c85e3141c3bd42e18146151a13dc3ad158109ce2f98272803309ec00c83a305c20bb417482f08747407413d801905c20bc400c827b05c2313c545832f11dd0bc68018a5485c300645bd827b85e209ec1708b7084f70b8413d82ed1ffd0bc6170827b05d2293a170c27b05c20bc41d182ed1fe50e8e1708b8285e30b8413d82e914b90b8613d82df0c520b8417883a309e2397c27a84f9096e12d407d83a71122078c1af8ff119dd0e8e17883a31cbe0b8413d82ed05d23f7220fc41f11e513c613d82e105da29ec1d1c27b05c20ba450c42f185e209ec31483a305c20bb417489bf0c5e299c28d8ffc85e309ec174862907460bc417682e10aae192416f862f148a18dc51f849b1fba1d6c08a81cd0e6e2cfa178c27b05c20ba436642e18c7e0bc417084f104f60bb416f8629140a155c2ef86490c5e078c1af85790ede146c7e7463f84f60ba452f42f185c213c413d82ed05d20bc416f862902de145c52f8e5f0c7e1f5c7ef463f9c72155c2ef86490c5e078c1af85790ede14944568021081a2c72170c4f10aae192413d82ed05be18a431783a310b226f44f289e90c7e126c3ad873709c2280c170889c90b318bc13d82df05d20bb4324855709e218a41d1889f0bbe0bc40f1835f0af21dbc28d86e710b621645408021076612ec08a9004913f283451e863f1486126c3ad873709c2394c45282e182ba045476f427b84f62dac13d89f10032227c6fd8a7f05c209ec5a483511ca22a44321825503c6155c8228fae969312f408a8fa294ff09ec5b84a1b8c8218ac4ffc5690041227e13d8b6b113e0b8413d862f13e22cc47fe489f89e209ec0b78af51ffe0b823c0ca3b09c6287a39cc3b309750b86170827b149e313c474901d065e2a22170c27b149a29fc278427b96b2286c170827b0032227c39c8e5f20211ce66fd89ff0a36192c317835f06521e0439c8b491ca640845474b5994360b8413d8b591f3e40744df4f9f8a36414250dc27b09f22d6444f8a1b1cbe229a59fd01b1ca51fd67ec895e85c309ec17087f5113e397c27a84f9116d299e27a832914cd0b8644f8fe705c209ea366c4df1f3e28ca170c4df09ea2b4213dcb5909e209ec7fa8e5f152623e41938a5e84f72cfc13d8b5905c22bd40ae851b0c9618bc5a68a5f0d9a2812170cb3f16b2393452f815d169a146c27e827b09360b8259fc4f116b240043fa8a43167e3fd45404b3f897e0c9c59f500189e22d747f3c4a107452d6653f889e9673289c51cc32914e1278e547832914b926fe4df89ba92d725ac4af489f913e13ac278489f89e2006459c87f5164e227c4f18a38913f313c27c88d48feb05bc72644f180322dec5b88a05167a13c413d85230c5e40ec52f900117051d461ee85b089e32cf41748c4f09e223e23a1c4a9192d09ee2f685df13f909ce2f6862f04e61d5c3bd8fe70ec61d3c308826d0b8d09ce13d87630e861d443fa82730b8d0b8644f862f05c2155c4fe8b590d9b0d7c36642e185c20d7c501905513790b863b7878105c21ce47298a80a0ab0b8439b4b3196a614745985045a08a2dba170c2e10c7e1d6a80dc15d032909ee2ab861104de09ec7d7cfaf0b8d37ee80d85dd0bc6177c4f946cd9bf6394a2e3c5570b8d0e8e0b786cd0a2e0e8c58f50538c92389c3cc4b238a46146c5914d9d8ee2155c6ce50518c5e3ff2827c07107cd41363178fe6a097134426984690a8510be23f842ea0930af410a504781461512816c4f71599107e232841e932f12a43154019a08e00644cb8ae109de2cc24cbc019205a411c1748e69209213a44cb8337189e) (q (ReplayFast.packedGroup 6 0x184774511180c2018c60b8c2108b632ea887cd8b184d08861108229184e304c5d18e431b16308a721c2270552162c60683111e1a390c104510d819a0aa411490a787e23e423dbc4350f6d3bc622784491842308c0358f408eb310d460e472f8a1a39120d4c1b1035230942868c0e8e431cec3974719984a1c160d78c0c8bef1c142fc45e19de230322e4c68d183606a47918c0e872311242e487590e323aec39383d31e860e2c21283911839172614f860d089217e21c8d0a70a1a303c0d38c0c84df003414f860d019a112401d86871b021cc4382848904de17da164c22f182509be292838f07160e4400680cd089200ec5c58b8d0bc210c439087230e9e1dc42e4826f0591442e11c81f2a21330646139087853e033410f83f11f22305430684490476304c013804d0cce19b438c86e3058e09ac1368c171ca217042fb503f853e183410f80cd0482091c60a8c130b16210476586df059539762c5838b08ae0f5a03bc0770335234e25b8e5d188d1b3646984f389e640fc3664bb782a22eda763c0c31d8d321e50786fa8857421c643842b1845421e2168427184120e60638839210d441e09d812ea20b109c84385c30e521c6c201510384560142843c427210d36be6a489930525356e1ca83be9a5f327c75a801107a131a6697823117b5314e2a18515016d2ebe07a8174953b193454e414798d2051c5d74c3b87e20fa45fd43cb99fa36bc66b8d29079631923f0c49f20191f4e08c8d5a8fa31f4c3f0835b0fa121563038de6907b07b483a4837906e136c275884a906f20dc26f883c901f095c035806500d2019c0378c5318760ffc0af880e90630ee4801482f90aa20c428d882e90ab147c29288548fa70d641af87d28f7f18bc3df51018c46189c2d54d99977e01940348d9905c943fe1088250a1fb01940348290a1f7026c02c435785da0d5a87cc06b00d2176228ac06b00ce145405481c3814a01ac0338f508307060c0e14bbf80d2019c5df50f78216056277fc3b91dfe1bf287ac01f095a32a628b8ca90a2143ce4a18523129525062938523128143c60e6811518d50d56010817306a943be034806b0d29034e0698080a1db07a414750eb8b6236a42e950e98a9a06940e250e78816174a872c2110b69438e2d885b48e4b143470e44338bd610cc392857aa1c3354c70c8290a1bf05bc57a50dd84c20d42384c70d0e11414e2aa8e229f57177c8294b5f96663eac5af4adb89de4372564cadb1f562b2286ec4f5165139ce0668e72868f0b8c12b8346a1b7159c2ea50d984c207ca86bc2d7052943562d88e6b062e18aa869c0f10041434625084b7219f145c7a9851084ff0d6c13f50cd81ae074a865c3b909693ffe7ff802095bb11b456e50c988da11941e250c7a14208bc78350c5893e430e32284d28e170e34201870b0761430624f86cea17f11b485650bd81de03cc28950bb861a42da85cc0690572341a85bc2a704113e4622b8f90a16b11741f250b383ba077c529486790ce1f640f187eaa163170c41150a1804e4282857c027009542b615f8606a08308a482050ab803a0ef2854c0f10235429e2328804a14b165410b50a384e20a641624f079e0e0b12850c22f00911ede22d87b6995306ec0ba4147828e06fc6348ca8a13f00841db81f6a13b113422b8c5e9ce70a7c7398f0ca13730646098eeb182d426600f83bc85e7007c1798ecc9e77068479d5097834204f479dcf3b025142562bf81f4a127116c2205091856a0852847c46307360f9a846c23d00b11e2600680130f1141d62b09074a1171b5c1255089a106283c7b35087888e121a842ca3d0042042418250838ad20f6c2d7508185ce2eea83fc6290c46134283ec211063541ee6f584b4a0f3072483bc37b070d41d62d98580a0e707b40c84f83839a0e1a6cec62f1b393ab614d8f82899b127422e84cc81bf06cc03380df1d5941c60d981749e8703347a14f1b806a3c6a837c59b0a8141b60f88e611c4909e618882789e83036c01e81bd1e8135f603482b5016d11ce227838f07a1061e0d78d7c826b061c23981349407036c501506b8b9e3e82834c5630ba9419e062804ca0cb120c5e45063864e201a27fc5e709fd213e427886109be21ca46dc1cd02b52076430887311b6137c27a881ca0c31704302505f87da36ea46dc8730fda191446d4bcd8c8a2f3282ec03f20b7189c30f8320a0b33bfc2c250578b4e22ca82ace6303e93c3614f8f0c9de30c44778505180fa1102283c5df0a0d171e2ef85c69f97173c7e547998bbe1e627edc6331fb53c0e1558f029b0f00e46c34ea3806e3a8a1b6c1a306d93ad601b8eb49ebf0c347af4eb98b1634b475c8208a08b0fdc014804aa0831b0c335887b809200141024243827621ec1f88e310eea004400182429a4b017c6924d4b8c5e352a81ac2d905a202da818ce4f023940b60f483029a0f037c76a4b2d83d238ba56ec2b31a0d2b2e56e8acb09ea2cb2810c29520370a4c16882689f6b01dc7da501188de3f8429e50058baa35d42d8500380ca01ac220500189a62d642684fff941e299a7fec6210c4603e27fac4ab01f13fce2b28ff1876e15fa7f3c3930afd1e8e2c385810aca0eea3cec7a309ea13e43ce47a38f4613ec4104fdf8c4e187c18f4fd98b4a18aa7e7c5110a2e07940dd80b694c7190c2d7489f94c6227a252c4a1094a) (ReplayFast.packedGroup 6 0xafc05b81b9181e3c447bc8c168cf30754103854f8dc21b0a1b5c36b019a304409e81a101b6447460a854f0d8638c409784c72295153e0ea883f1eee081c614829708c244ca281cc19079b03648464339879a308c19c836b843e08b47738c18867300ec0668c11034204f422480cb099e305418786e10a061a6475487030dea1ac489a8339038a070417c854f06d6017c341829d05563064614823d228222ca1b5c1890d521bdc33c836a8a07033460881a1007604bc09484c70012329c612868300ce06ec14e82ab183230a406c85028dc3033460880cb027a068471886b3025e04a40e084c701ca329c0bf8c251e1230847248c26899f0c3c0ea8223054e080c3618ecb1c623af40048128879b0c3c0668c110342133c60a81d504460a9c1e682028d1f032414e830f03b604f40d0826b051a197c12a86df0db61b8475486f11c7a1acc74c833906d207140e082f90cf2149c34744cf81b60d94267472f847a0e1a267c0cd211a0e1a1c8c30f18190dbe1bf831a819b309c0668c1f07220dbc60d40cd81ae033460a824100b1033606b8e17182607ec0668c1b222e087c1868f5f0d8638c43798c0d183605140d6831b06763794097436fa23230541b7911687230e44614872f182a445c1248c19099e11848918c228e5f035c88d80588df31be409740cd819a133a380cbf1184103b6076869886df035c70b8c13043e3d7c76586df0d861c04718824918320c34153839118520dbc60b806905721d6405981b31ff61cba3acc2b900d2035c01e90b91846448c05b436f81ae385c609826d058a02241b744cf81ae385c60981d503f600f40da876b182e0a8488b821f0eb2080c3618e31099e307c1c88c29057e02dc81f80670e5f44f460744cf807a035c3b58c171c2e304c88b824918320a840ea821f03f606d43ac82030d7e3b0412c85c11a6e30a42e18c211b52391425384bf17e216241cd8c0d229e303c39784ce819b033460a824119010336231845d08d2111401e80d7036a34dc61480cd0d023062066c2a901ae385c6108063184a308c11380cd182607540fd8759181a080c73e87fa9a6f0afc796846b003a02da3accc150bef0c44606448f8b1217dc61182b5182e0abc60c82bd185200dc14b80b5014234dc89a873b1d7617ec2e18c271842166c60f83d707161d6424745f7856a305c03082af18320af46148037052e0334226860d0bee1a1a61ac1ad006e0c540058ebd1d8a3b2c007820a801700240058c34a2ab0aec8a9ce431829454614b82af0562305460d81d9062a453e1058e850ff93ede3068fb6a29b30a4050844d08b2308c8a5ce1b184902b660681a7181e190405a80ad014e134c1ed802101ea45262cb8c26844b124c61141d783ae0a841128204a11f03645d1802701ba30440708c23017202840d0813b229230548a584470892308460f8217043a423c10f830b097e01247409106a29702e406c8ba301ba30448a48c15027606840138061014602848a58c1f042e087410f830b00921e1433382a30d22306c0978317063212fc827514b81ba304406c8ba302760684030803501c2308c05c83f10486131c8578c250cce19a439f9135054a39cc60d514983420a844325147853209b48634fb9857603d47dc862b14ce190410e4fb9803e0aec2cf821d04b61a347dc51438d22450c1859145828630328a1cc5722831654613513d8ffa303272cc1bd0b9e145c2a3417d808205f2265c865182905f61a6850b08d206f465d913d184236a42868fe3099605f42e88e58a27b11a40de913d197544fe2e08268a27b02e401b844700c61a0c359813f0aa207127c2c4bf055244f46138d8b1f0a304a89ec6c31c620c44097513b801e081289cc03d01b202da889c30b2226303289bc33d02fe05d2400c1a300c20a8c34188010e0205fc7648369181e0cf40ba513580c20a8c75e4f3785360a8460c8f37182d44ce2c48608a2633c24607512f807e012401480211d9a3072724c3ef019600ec223806302c630647728e491d3a3af2896c46d0c0d392675d84731c9244a46124e499d3a3922739c68d185139267728447071e3aec1e9858908e612fc065803b00c61cfc77b86ad0db61c6c7398c131c92385c89580a1013e028c88f853f182a13f4113840109020b2a739c03b00c6111c160838f1d760f4c2c481bf045a39cc614868d070d3b9614b829b053e30547728c28a2470a6c066846d08ce30948918c20a25704cc0e2512380c6112401d908787de421c75d87051d7934761f7803b183203341178027009a199c8918c1505364434614846d08ce309461087051a39448e1f78c19019a08bc013804d0cde1cc433686e30cce1c348918589224e30a42368467184a30842399129898e3032893cc19045e033414f91090c1a3524163912584da305a891c445019a3c7c610846718521834137c26f091144862cd8c26a23f08e410b4ef188aa3bc4612511d9c12446e1208c26a2330e4461482bd1dcb16541208216872340fc606816318320e440998ee5182a090488bc0d700b13b9614f84570442162c18882090d861b1c71887171dca04b288ac37f18350e4606b8e051d260e44611508788e640fe2628c0c9ff7035c01e80b7181a06dc7fd4533818e01321c8d03f210e2e8a137c3f108ae1db478f83d504de308429983911849444e09e8e989dd3))) (q (q (ReplayFast.packedGroup 6 0x2cc1888f7304461a6434d8e7d0e7a081c2c483e517e212fc61085010a6d0806607805f194e0da4611844b018e011460a819d06223a8a0fec05506d20fec61141b59e5a309a02ac045182a0da46118055089630940de8c1b181a0c540db8c110376329c0638551212d01561b48c23018e06d460880551836303409e81bd184a15340dc8ca7008a30541888f3a80ab0da461180c703fa01545d18c0d0287011460a83691846031c0a1819d054e0c5485c878682870da461180c70672307c0228c150166018c02f808f1842303c1cd81b9181a306c61a84bf07bd01560da8c1106d2308c0638045182a050c02f80010012303c0dc8c0d183604ec7c080548287309c0da8c1106d2308c0638339183e011460a80b3040230a42c98541183a146415382a11836305c0de81431ef23094822842b0a9a36da28cc3691846031c0fe8045182a0674798420186d2308c0638339183e011460a8039033a02cc67182a91d7a19a4822804b183a000c1c983df097e327c60641b586d2308c0638045182a067406681b5174630347df8c1a818f031c065808683fb16240fe8ba3019a304419c8c1f06d2308c0228c150166027c1f083e517e20e4c1ce84bf184210f474b806319d204cc6068d87183606e40de8c0f0a3230942808ab883fb162419c8c1f008a30540ce80b303fa0f845f8839318423074031802904563c6a0fec045182a0a9c10081fd1836050c3478d0086730ce460646b9845621722a7c3e90d710ce61b48c230892011460a819d1c7a30440658339098e30940de81bb1836303c65382a7062a017c751813302762e8c04f8e9686730da46118e3d1822032c2248339183606e4607854f027a34922a7c045182a0a6c60c833918360da46118e3d1822112406582431746011460a8e191826088c188854e86730da46118e3d1822112406582431746027c6138e170672304a71ec369184611240228c15019a06cc0db81b51746303c6128c1b018e131c3bf4099850a0262347ce8100a1050e0da8e44808b01140a18c11019a44720a1c045027a3032022c143008a1aa21b4c0b3013e124a022c045025703240628087982203345d14045a2b61a4402286df0cd243a45d1812b010e307a095c0cd058204ac1c3408782861a3c04380b104390116160868f028601148ab8369183e40fc60982530b36315c60b82991e250da68ab915b0d22050c0958c1b207e2e8c8ad8e3d033a304c1c88368825706740dc81bd181a329c0958c24a2b7199c8748ba322af446c0a150e98286309c11f823b1832304c06290a0810f169c614808718191a3e0a1868f207f08ec613468f8286304c34786a89ef708fc613468f8d1e2e8c013830b008a067406280490cce38f43488d0106d2306a680c1b50372304481f8c0c86d3031414e90c706d209ac13691568d1f050c108830b033a033411e82391822304c606808718521a3c34c8e99025e303c25f81b91a02306c19c8c1e8d1f050c0438c291832304c108830b008a1c0c37190e918361a3c1e78f7b22af305c19e8d74a1d302cc771508d87ca307a0a1d08d21d2050a3b5c59b042d050e6068045033a02c45d18ce30ed6030c8ab81431c6219ac028804907e6009c6138c1f1026304a8acc1411745446609e8c108ed730440da8c1b0366303c058821522320c2c6148e990ed61a628abcba3008a02c467184c3098a309460f81bb036e303c6088c270186204c8748eb7227b009c60951339d262e8a891c69b0e2e0f52022c21f013e01140998e93223b338c5d14045843e027c02c8044a173087c846c09f00b11bd622b8c28808b02c45d18c27008a34cc37a4045981a309c2ca8c290b36307c22b8ba32172011461281bd036e42346084045983e131c6148589033a0c2c097869b0e2e08941eb8045001a004475182ab06f6306a88cc0b12282085a760ce33025d39160a68c10844b131c1ea4087810e06d46088e450276446c5d14087a236306c10f8ba3044a017c0008009010e303c0d98c110276012435ec6670d220592112cba302822e8c60d82ab0d7a30440d981b7181e309422c8225004e304c11b8ec1018a3062112c1b7184a1164155821f006e0674059809f1ce2031c11246bd9746306c155819d0186309c11f823b1832304c850830f0d79391688d81bd184a11640dc8c0f00be329c0ce80b301622e8c06191191692391460f5119853e1aa2874c30b217302c410a508d843e2e8c37a8c271746030c0588f03102634cc60f85890b2a30a422b8275183a15f482a503f9d1a303a7fdc28505b93c4653383de9e0706fc7be83869d8303ac02f819d061e3a8a722c05f1a4a19f425f80291bcb1a1460e4d3788d60f9a68ec2a518520a6460c9141211d1fee14c82a5183230a407084611e5d1dae3818f028eb3264c37ac23118251b8606386f48cf3087c120823f047616545d18c191826009c33c8c1f07e2112429986671d9e1c3434887071a3a1b8237ac14d21d11b8660c82bd0c0a170412c8c1718ae3de41858c21071e11cc20384fd181a12fc5d18141098e3a646128c0f037614fa33cc0270b2a11c423585410cf230742e083f70a66199c767870704b2305c7bc8c210856111c1c684028d53309c11f8c188cf30af423586048a9f0334608813d007a19e42c4858b1852309c7248c210d52036460c829b0a9e3dda354c46700d6) (ReplayFast.packedGroup 6 0x16a4315408b880e0cf489f4015852e08f461480150116450410e4091808a061c0988c25097e1512045c23d185200548a082ef061608f4614817d183e02442e08015012e022c14b801f002e006c10b821f1ef6306414c829d182e306c2e685cf063218ac6108c0d1bd603dc1c78c0f08422e8c066824104723044609868922261a4c38d836b077e100c6748c228843050475b8027182634cc613423d8122005414b85f1053e306411e83c505473dec10b423d853e30641528c170556306c0be8091002a0a5c11e821d042a08fc43686771ff908f604882a5182e174414f8c190556306c2f8817d183e005404b809301160a5c072830b05de0c643158c0d095e03dc607823d0b1216ac151816317450a8e0a08275025230747188e031eb219ac6118c1307e242ba11ec2171326087c11e8c131746009c0a08eb682fb024400a817d184209841518c2884c3007c66f85a70b960bbc13042a380360a5c00b804502fa308423180b7002a0a7c60c82a305b60852151c17d1842118c04882a5182e174400f82ef1e2105f604880150126022c14b80e507fa108418582ef0546306c0be8c0d0d4230a4152829f182e306467d8c13078a085c1e6821f174605040138eef02511a8600f85a71a6e12ac7dc80f885470bbc0488015003e0aac1518c29182e169c2e6826194ce34da0bec33d08420c2c04980e5181a09845d180cd182204f409486931d2205f423584691852309415281ab182e0d34607417d802a007c00d817d1852169c1f04537802e006c06d8f4684c31084177801f003601141308c230ff6117460b834d01f212ac1ef42618126108400a8c0d061603940a081291c6219ac73083fd003e098461485a704b5098604885f1054a1b4c60b8261140607dc89e442187fa024400a8297043a337c1e24091802a0a5c0488c29053e30642108f7b0429108600a809118520a9460b8fa505560dcc60d4091802a0a5c072809108c211ac23684671846307c6128c210842087418583ef181a131c0c38e3308e510868a080148123005414b91410c09023e2cf8fd8802b0a5c60a82a9185200543038c150542305c1538c1b011e0d3400f801b002e279c00a82a9185201140488c251fea39642578546812330541508c17055230a42e78c210b820a9c60d808f069a303c19e829b1832006c00a80171a1a30447408c23012e024c072801f0a9a14040d586a70e3e1cf42038537071e12fc2108c1e811f305414d8c19008a006c14b8015054e306c00b80b70542305c16c8e24802b005c60a8e8118460a6c60c82a718360aa4614808b052e0394022846d184a00541be837f061630442a69097181900561548c2908ce30842358c1f071e11b461280170542305c14d8c19054e306c04b8091011e039400f801b067a279c1a68c0f0a0206ac35086a70e3e101c2e08ed71826075400a80271746058c6134e81855230a402284611e6d1fee3fd82a1182938f607084929b6f0aa4263858b229d361e226845708a6308c60f8c2100d61dda692c1ad0cd200dc0639135182e199c386800900221cfc153829d182a30641e68ba31a4a3dec6a44d258b12169c3b68c1e9a0306b401b80c70276205450186670cd21c343488129001200443ac8c2920ae307c224876d226a16246a48c169407031c1fd804a902b06b401b80c70002001c00180270252304c34d8ea913261c5c2c4876d183e169c6148759889a0aac75e40398072031c115830d1d3e3b2c89a868f835a303204cc2ad01311a0611490668b2f16242c58c15047e352228cc2b31da911de22b803b054a018423b81b1034b069460d447787e2031c22b803b054a018439f86670a3211dc2c58c151326304c0138759009911de03082a508ae00ec06386870e2e0fc423b45198076031c343871707e2162423bc22518190696063837f1822069474486e087cb0abc11f82dd089211941a58c211e3e1c5439d83e5182e0a942e185fa87cb11946108f1f0e2e19bc1f880c7050a304c01383e4869716241a58f1718290f96118804c86970d2c5d18589018e162c614868d18360a9c60681ad10c90d2e02280cd0492304487d8e49184211947979139182a0acc2c58c2886730ce41168c128673385c0508d33044e3052103c0db1c3507f675a83d080ab01541c9839b184e07f4100c68118323b940668c1101920e6c610806307263074611843d0856111c2a883f5090a20543938e9d0e7d07f62208a0280ab2d6402a819da24230520bec045052e0a7c0fe405588d20f7c60684c9097e2d642c480cd182200f40228055184606740638c270b1e164c2cb8c290552349461a817d181e306c10f8067069601645458e6c83fb44e460c417d96b2162423483df097e30340d081fd1836031c7748d25182e05f4607419d80aa308c226819c83fb0c547b190b680ab11a41ef8055033b06d461441439cfa1f7a02ac0cd182230340d08f84808b06740228c1506d2308c063805503fa2e8c0668c11028630940de81bb181a306c6078ca7054e0c5402f82011d4611dc79d420183fa2e8c04f8ed8828707f45d1809f1db230341b48c23089607f45d180cd1822031c19c8c1f008a305405982010372306c1538315028616241f28bf1097e30840318c788403011460a81fd1746080414d8c191c32304c0ea8c0f06d2308c0668c110a9a112c19c8c1f033a)) (q (ReplayFast.packedGroup 6 0x1bec428400b8bee04dc60c819d183e101c614858b0b5230340d784c7002a039423a800b1d8916a60ce8c1f181a039415682b1182e306c18a87fb030d101e09b8c19181a06bc0ce8c1f098e005407282b30b960cfc7628407062a108688a8c10867f011c607801f00c2018c60b833f1841101e09b8c190566172c60681af033a307c263801501ca146209bcc0d035e067460f84c7002a039409581371746033460884211852101c28cc13d193d101e0308063182e30842038fca884304ac60681af033a307c26380150b1608840434407808e303c0ce8c1f181a039419e834d18360c540c38f61079d04de0958136867f119c2e7826902e6108a09bcc0d002a022e0d78864810f19c43c483d6808f022c0238c29010e305460681a7002a006c02282b30b9604dc89c8865174504de0238c29181a069c02f819d183e00dc00a844508ce11b42308687184230946118717071e131c1f783d0811730340438c150622306409b8087182a067460f8c0d002e006c022808b18360cfc22284491de202dc6708ba30ee6304219fcc190256011c6148c0d034e017c0ce8c1f002a03940228ec5097e131c612846d0a89022e09b812b008e30a40438c15181a069c02f819d183e00dc00a8045067e3bdc3bf84210d463a4438d84bf098e305c19e8c25011609a42e085cf18420e3c78a8406867f067460f8c0d002e006c0228445089202dc61180db19c22e8c77c8c10826f04ac0238c29010e305460681a7033a307c0728045057e0ae460d8c17062a0cfc09b842102ce115427e8ed31849011e0438c15181a069c02f819d183e00542c584570a3216a460c812b0d4e011c5d1831510da306a2d4c519016a067460f8087182a162c60681a701ca011415682b1182e306c0ec9151067e0c546db84bf0efa309435f8e911e2a059a28cc19d183e021c60a858b181a146418884748a3330340438c150622011e0ce8c1f08ae30340d3801500be00dc34387171c8239f40438c150b16039475187870416088400981d518320f4c60980470b5111d60ce8c1f181a039400b801b008a02e406380b71846117c22d8c2508ea3082043c0870a3204ac60c85fb855e0a8a28cc15d010e146460685fb056a0aec60b8c1b061e10822fdc5fb1852017c60681a7002a00dc0ae80870a321a0c718819d183e0394022821d042e0c2c177836b1d8a061c07c8c23097e3094257845f0a7d17ee02f8c0d034e005401b815d010e14643418e31033a307c07282bd043a0c2c0c38c2508da024228cc19d183e005c00d8045088a115c22a8c29184a0af410e80b705de03e425784ab05c1021e0ae819d183e005c00d80450bf60aec39d85191832280c10a830b05de03e425784ab010e111422a80b705c23092043cc0d034e017c00a80e51d46197409e80869407146460c815d0bf60aec39d8c0d034e017c0ce8c1f006e00548a08c291406446c22b823b17461cfc60986670282428228cc5191ef63b7228cc05f181a069c00a815d0bf60aec39d8037033a307c28c8c2308921a0c7189113035514660ae85fb05761cec02f819d183e303400a8017003601140708ced0a3202dc6128a03088a2d240b1837f028d1cee2c4819d183e303407280170036011405c80c70256172c05b8c231832280c22f845b047e3b746128c21061611d22fdc15d1ffa309c2fd812b183208fc76e82ef063d17ee60685891836309c2ca8c29072200dc0ce8c1f08ae069c00a805f1c821cec2108c170d460cf42fd8fa48d47303402f81a7002a00dc3514421981a017c0d38015006e1082501cffd220216ac29bc62501f106760ce8c0d0a6e0982436c2b1056e306460b812b04523ba229bd1210a6d1ff61158c148fcb303400b801b008a1f9229bc01f0a6e0f823f2cced01c2306c797831518291cf63068e728df300a40638839090e308421287e48a6f06741858c0d016a0874130c311182906760ce8469184a303422281af08ba308c06380e5002a118c61080631d4604cc0518e9722b106766068015003e01141ef83e1097e16241308c23033a2e8c066853701b6304402c8e970342087c10781330df230520cec73d183204ac00f83e10b120f7c00a8ce30ffa38c4820819c8e7b098461180170036011439e80e10eee14648a64261803e0f842c483df181a0054063886d184a299c5d18a030ffa338c1fd8c190d3238c41308e7d0cd6305402580050415299e066911900a9280e00f83df002a1ff434c8e3119c639f41fd866b10d61a0460a486d818e007c1f0858907be12ac25f8c0d002a03940d7844b1d8a017c0058c0f182a03d40be486b8256411460e906f184d098600d80450e7a0abc3bb8d8704c2308a340c2290d02001410147fd981a039425f8ce302591cf660680e5003e1cf415782b1055a305460d8c1707be0f8425f85890f8e1fee74287de8e7b303400a80e5003e005c00d8045016e44e405c80dd1746304409d81a11d46017c60780f501ee4522130c447185230842d382610c091a9610e83e7061612fc3fe41378d4a1c0c09b46a78256162c4358c131c86443c61145fb8b8217ea350c3ef1f222e8a2f8c22b174506ae1bf8c1081171114072846b08da119c60f8c25184214040d5838f0115172e00b801b008a02e406380b708c2308a2d4ce191745108672087031d910dae88d8ba3047b3dec884417d8b42) (ReplayFast.packedGroup 6 0x13e0478089010e30a419f800b184a037c009804f182a067460f8c0d006e005400b801b019a2b741f78ba318323c7404887150e2e39f4337868102460142048c19d183e013c60a83ef0036005c0438c290016309456e8c19011e03345d18ead0b12303400a80370026022406f833f1e3a11cc2e48c20811f021c614804f182a002c61280170036087c0478c11019a2b745d182291831023e044808718520cfc0058c2501be004c0ce8c1f181a005407281a1048603d464f40878016309404480df0026011c607819d183e303400a80e5002e006c022808f18323d3c6118087043e024460881a104862e8c89c80d908ca3a4c610813300c6327a048c089001630940478c19002630340278c1501be00540ce8c1f0b1630d488a40878112002c6128017008e303c0478c191e9e308c0ce8c1f009e30542c580df0026303400a80870342304406686a0811f067460f804f182a162c0058c250112037c0098c0d002a005c00d8221010e068460880cd093a2e8c8868c228113004c0278c15033a307c6068015011e02240488c290b1630d460d82b1056e306460b822122aa3afc61186c70e2e34b472e8c211c063072044c0b50026013c60a800b184a067460f8c0d01ca0224063812b184630643f282b3055a04c46148c170d32162c0a140918026013c60a8c0d002a039415f82b91836305c0d683151e7d023e009804f182a002c6128047181e303400a80e50a1a3084031808f012230a415f8c1b035a3ca2048c08f008e303c0058c250a1a308427e8013009e30540ce8c1f181a00542c58c351a62306c2e182b7182d023e05a80130016309460680e50112031c0958c2318321f9415982ad026230a460b86930e360242009c04f182a002c612819d183e011425f8013018e04ac06f8c23183202d43f282b3055a14fc6148c170b161f7c75280908027067460f8c0d097e013c60a800b184a005400b801b0026068460880cd080e2e8c614808f093a308c1f7822b1f21023e05a8f9a802730340278c150622303425f800b184a0054072808f002630a419f840722323a8a009c08f009e30540058c25008e303c0ce8c1f181a00dc00a80e5002e162c07b8ebd1d461e1c75d8ecb026608841058c19002607547a783d31826308c1f88e4b174503de0058c25008e303c00b801b008a018c61084650a1a0b8405b408f801630940238c0f008a02d40478063030e3082047c08f183202840278c15181a00dc00a80e51d7a3a8c765813301ee30a415c8c171d3e087c114913281ef067460f80150b160884104408f809e30540ce8c1f181a00dc00a82b3055a30a460b858b00c239e43ef404f801630946068037002a011402780b5056a0aec15782bd182e306c60c8c2900c206b409586870e3e02447b4808f181a013c1578c1902560aec60d81ad091d03d6099805b1745023e0058c25009e0ad460b82bd1852018400a82af183204ac60680370576306c0d686870e3e024405a80e5008a023c6088f690a3102460238c0f033a307c27e850d0f063082047c04f056a305c0308015055e30640958c0d006e0aec60d81ad0d0e1c7c15e8c29016a002c6128047181e067460f808f097e100470e8c2109fa1e0a047c0cd1746013c1578c190256303415d8c1b035a0ad460b8061057a30a4050800b184a011c607819d183e00540728ec5193e0c2c09982191c2244240b68e071845013e0058c25008e303c07b80f5181a0054072804501be02440278c29011e0cfc236821d06163b140d68c1b1f721512027c091009e002c61280df033a307c60680e507222e8c1f881250b120f5438987171c6219bc11e821506160504096423d833a307c1f88c0d043e04de0a08050824b0e445d1819d183e08f410b4091809e002c6128047181e067460f8c0d002a12fc09b8125012230a41c88ba3027630442008c210cc20dac2c482168123303409b8125024e002c61280df033a307c01b801501ca0cfc23686831c62024209bc13717460e460238c0f01ee007c00b801b2236085410b8a8b0b22309a09bc19d183e303425f804f0016309406f801501ca0e4409b81a1035a30441c18c1a880f11b47cd440188ca1c921c8c00b184a011c607804500c6308423281878a1a14fa09bc0371d461a1c33e830b0e2e001c10e85890ed9013e0058c2501be011c607819d183e303401b801501ca007c00b801b008a308c24e845f182202dc0d080db174604ec09b84bf0a7e13f42868c2100c60e3c77b867d0e3600a40138401183a304c212804f184d04de0058c25008e303c0ce8c1f181a00540728c9f0e22018c1f68c21183a143470140df802e006c02280b9018e02dc22f8c228017002c60a81370576061c185821501be04ac35440df808e303c09b81870616002c60a82bb043a03dc07a808f0cee305c0308c290b12085460681af033a307c2638037002a039400b8c9f0d0e0dac38b8c230ef2308409e80df1821061e0058c15026e0aec60681af033a307c2638047181e03dc07a801501ca061c34d871707223b140308063001a305c61083d7069a16247d2821d0ba20c643154391825611d42038c18826f002c60a8c1b072204dc0958c19055e11d4203c589054504de60d819d183e03946068391030e1a6c38b8ea9001630540d784c7008e303c07a8037002a3b1489a800d182e0f5c15a8589043a))))) (q (q (q (ReplayFast.packedGroup 6 0x1441c28e448357307c0068ba30116026461180cd185206ac6108465184a11dc60b81bf050a304c013819d070a19ac60886b30dc106fe05a82dc8357111460f808b001a2e8c04c8c2307e2031c6b08657185220fc60a8c2707fa0f9423740998116033422280b5015e02a4613800d174601140448f4508b630a416e8c25184202640148027183a304c2be85be813309ac0df8c150356304c04c8c170b861da20d5c8410d6e06aa0dfc38f001a2e8c89483d70e2638c476e830b0e0a45120d5c26b03aa079c098c56f0b7d033605a80af0152309c0068ba3008a087c122823f182630540138131185221043638e950e2e199c0ce8c231e8a116c066419d87e214ca098c00d1746009c044846d18463094894855e8117022c0ce8c1e811716240458c231ae638345f88440811700345d18131182a031c0d5846908d6309461482a9011630320d5c00d1746309c0d582451826009c0988c15043e16240228541183a0fdc29986671d2a3d7c60d82b1028506760988c1503560b4c0ce8c23001a2e8c61382451826009c10f83f1069614cc61286670cd63a543598f5f0dc210820d8c5c308e2114c01483f708561c2c2b785b8835716242de8c26828701040a180b6833b162402280891852162c60f845d0eee050e00e83e082631624613823f055e264c6a4829305b900360068c26819b3084612803b8ef23032008c14302e900360668c11181a00dc0d081ab1846031c006821f049209041238c19182a304c09e8ee506223ddc3618ecb1cfa38c435986df025206c4165800908f63902006c1ab007630a40068c1f04023cb2006c0cd1822303409e8c0d019a30440d58c23001a131c61284bf007630a47248c2108ce01142a2400d819a304460681ab1846031c7738c191dca11240d08eb5001a3c1463c801106160f5c02c85890142086c130400d9dce30647728c0d0356308c22480cd182206840638eb5007630a47248c2108ce01840068c1707ae0ae42e785890c09015622481a1027e0fbc262819d001a34ba01dcee71832015460f81ab184600ec60a82210261067609f83ef033901560d58c23089a3b9c60c8ee5018e03346088c0d034200dc09e8055184a15340d886b50d5a1b8c39f8f0d00c200241138c171e7630541859090835706ac0448c29181a033460880db027a081c61284591b16304c0d08037007a01140958ee51c12090460a83111eee133c7658c1b22223af20d8c12b038906ae0b18c18833b068426281fc807703346088e4918420f0c01d8ebb079a30640ce8c1d030e162419c8130833b00f400587e6830f11241f48f268077061c0668c111c92308428186b1019a304460681a10266112401d80c700160a7c8958ebd0382153402f817f226230920c3d11b00b504c660f9153019a3044306829f089200ec063911b1e1a1b8c60681a10f8a390207bcc1f182a0a6c01d80c7088a390c614846708da30846128063210d030e2fd83fb08d200d460c80c307ce12fc6068ce310d6199c33786690d221cc407b821f02620874352830b181e04bc04a81ad18361cf461386f920de3072098c0c705760ad415e8c1b182e30a40d680610eb103de10c821706160aec09781ad1835030e1fd80c707120e4c1cd8c1d1842111c061821f1a9222cc60b8c290c1a4412061c393183a00a41cd8c2107f611a4063804d1072183461482bd01ed011e0a68e9d01860c2c01a800b008a04c460c82af1002361c0238c2918461b140b3c231184e304c2ca8992808f03841578045088a361c7978047185104c6160813082870cf41e74131837e0d941c3412d9326304c613823f1a92305c8478c0c824b451c60b4123983a00a41fd82290e7a20e438040f78cde1cc43338707088e150460e8ce9071a3d0c2019061185103d62b1858481bf164c2a08f2d0b6a0e7c2c24091982e3444607408f857a4292044c0891832309c2308471151a338406d8c111746023c60a8c0d06221dca047c0a10b2a1822046c5e1174502262308e3c810f10d4246404f855e30340a0804f183e085c2c48045228230a46c38275018606aa027c2af0ed6309a00ac38f08a61c341e9858b182a162423984bf00761c1c0318015182e1e0c2e184fd009e3c5c60c404f9d9e011409582590e7e304c0d88d33184a02d429f4015871e114c38683d30076018c2cb8c1902561a3c39f40139746023404a8097002a011c022801305663d12023c00b003a01ac6108c27089e307c2c9881a802b00fc265401398222e8c60c8047182a005460d8087061630445d18013012a111402285450a86013c25f84fd194e303c88386930d323a4438186e302ce3b2419e8c1704c609ac119865e810f2e8c09d808d012e3c0c6138c130b2a431c62b9124809f11147918c21089e307c2d38608802b30445d18047182a111400a8f231842113c60f85a71dc5005602284450a8a12fc009813b011a002c6538c0f002a0cf43ba837d1c620c5c18c866b046644ba023c08d012a025c4324015812a11142a28f75097e13f4423877480270af415f8c151df2306a005c19d183e011c607800b08aa113c6128f231841002e0238c0f181a00540728017003601140058c25002602240438c29067e11b405b804f184633847a780db182230645d1813b1e09013e044800b184a021c614833f01be004c606801501ca013c60881a10a31) (q (ReplayFast.packedGroup 6 0x199c119808680770c2c60681ad000e02e40068ba3006a1cfc75e86ad1d5200ec023cc0d035a001c05c800d174600d40058045184633840708c1118323a341b68c0f226e3b1a01dcc0d035a00345d1830b0076197460c403b800e00345d18c0d061603740968c110422340201cc0390e7e3af475186671d96000c00790450096082c60e83f10b12150460f4039800e03846118c0d017200345d180610012305c0948f591c6230743359044802b07ec18d4007802a307c01d800708d21c62003c015183e00345d18007182a00ec60681ad183601140208cbb182e00e43338e9504f100e604580471846005460f800d174600e40038c150452021c6f2408b808a005460f8041011600ec60681a7035e303c6128067099202b405b408b8116306c01d80471846005460f800d174600e40038c15181a06bc61285410245022e347803a810f00a41fb8532809b06846084015802a308c023c03b1d3a304460681af1bde309201dc039000e3054006808c802b0f0c01c8007182a0a6c0068ba3045204ac022910d01ee0fc42248c2910ba162400a8c1700d20ae405b8c0d00761e2c01a873f1d7a3c6c78e86671d9600140288127040500ee0d68047183500560038c15001a2e8c01c82290536112409583f110ba16248868c29002a306c01d8c0d008f06bc3468c248077001c60a81d900c211240068ba307e200e414d8229025600d439f8ebd1e3a199c76580510406049c6064015800e30540ec8061089200345d18039053608a409580350d1e3af47658203062a3032003c039001a2e8c01d8297057a30a400a8c230116307c02385890466001a023c00d174600e4095803b052e0af461482b5182e0054611808b183e0fc40268c13184e0b048848047183a00a4119800d010e2e8a045c015184600ec15a8c17057a30a414b80b5007200345d18c2720de166c60e8bf100520fdc610808f0361021e0ce866d0dc63c32003cc27058200345d191090c1a0264003404d804e08bc1368f0700990056613803b056a305c03082bb18360af46148297007200345d18015183e166c5f88c2108a6170c043823b04320c2c60681ad0cb9021e60b812b001a2e8c609822f1dd5005601d82b5057a00540438c210f6e0e5421a90690779021e01d82b5182e0af4614803902560b042e18087043e08ec84d408780760ad460b82bd1852170c00a8087007204ac160808b2136011e2be90550431005601d82bd18520aec60d82b5182e0a5c01c812b001a2e8c60e802907da023c0238c21002a199c119804c811f04ac0068ba3043e08ec0268c130cda09b441d4047810e08640068ba3183a0fb4014803b057a30a422b82b5182e018415d8c1b052e00e40238c11046604ac0068ba31e361c140d48e071849021e01d82bd1852115c15a82bb18360a5c05a80a7007e00e4095800d174616242cc8591041e084c0478c21010e3074014838b07da022c2ce408f9852115c60b8061058200345d183fd0b86176c045896912f60fb460e808f18260a341368958811f04ac0068ba3006a002c2be8f3d03ea07cc174826b12da0d9c73a408b801a08cc5d1403b807e00e40068ba3008a022c6118eaf1842023c60f82330075023e0458c23007e011422e80b7003a309c2cd83228077022c611914b0116308c01c808918521c1414f838f089e018c095800d174600d475e8ebb00760a7c0958063001a2e8c01a86870e3e195436d829f059617cc24584250805022e6138039058200345d1808b183e023c2c485951852442414f860d013208cc003c12b001a2e8c0ce80070052009c3b68c1d18261c542be86e303e609ac16340998c1a11240068ba307e204ac333866f0e1a1cc4137408f842e022c60f8039058234cc609800d174608bc013819d0cda1b8c89386791851022e01c800d1746166c0618c250896022c614829f043a0c2c3828bf11842018c32e8c0c8117166c022846b028500e660c8c27011e00e460a82af0b360a8a01cc00d174608ac04c8c231832023c020800d174601140638c13037e305c0d2808b184201ac05b82b3056230a460d844d0071022e0638c13037e305c60c808b034a06ac04c8c23011e0104613800d174601141fe84470072306c15880b70f82163c2c985db1852170c3e141a58542018404c8c231832023c0068ba3006a11142348039034a30920dfc1ab037e3062063c099184630640478041011600345d18045018d06ae04c8c231832023c020808b184e00345d18045043e091411f8c13182a031e06386671d2a075c4208c17185211ac79940c7801a2e8c0638ce31e15026660c8e0b011f02642498099183e022c0228c23035630840478c1700d23ccc7978c15181a00345d18f1f0e2e19bc1f880c703aa19841538c1b06fe328488141d5834206b4210408f84aa06ac6108c1f001a2e8c61183f10132309c02281d5182a08fc7cb808f1e5e176c8588c2883ab022c0068ba31e3e1c5473e822b1d7d06ae6118099008a01ac7978c15183e022c0d58c2903aa41ac60b41d5889200345d183f1018e0a8435c41c19d961f7a0dfc2ad1ff506ae0068ba3055208ac0068ba3018e429a066c00d0be102660458c1f019a02d404c82dd001a2e8c1c28c11070208c41158c1b182630541428f7d008e305a04cc08b183e00345d180991846031c1f881ab08ce308478f87170cde) (ReplayFast.packedGroup 6 0x11e0708e1a808b053c5db404385c6177c1b081e3068e095c140818505fd00ee2ee8638807306f42a240358e920ecc010402988221762013d0f30a56149c5974015804237ac39c401396a22c94597400f8876110406a8662801b189c30f831c801707ac83a4007828a05445d6400581960582001c6010c12119c2ec4001800a0c2c0078c15181a000400380031efa304c68e8c1705b64242001c00d000600040058006800b00340018001000e0014005cc1901c60a7c0448c28800b003c60a8001181a001c04e809b001a2e8c005812d002a306c0028c171a3a0a946098c291efa08dc2d283170071001600a8c1b001e30540028c0d001a2e8c0018c110276001c05c800b0026303c75b8027182608dc142906c802b001c0708c23001e30540028c0d001a2e8c0018c110276000404b809301720aac40a8c290092199c6928e8a8027344403b8c70801f000c000800b054e0a8460d8c17001e303c0cd8d10801f303418880010542305c003829b183200140068ba30006304409d80b91d6e00a40138c1d18263d646134005801a2e8c3fe8001001a2e8c0028c1b053a0aac60c81671851000e000800701ba306414d829d182a306c0018005800a00d2001c001000e037460c8299182e0a7c614829b182a024c606800d1746000c60f800f0cce450c25f84c7080e3092007c00719c200345d180dd1832000c60f83f1181a02e409b400380020a7460d8299182e0a7c614829b182a024c60680070172028c04d800d1746002c2d38ded062e0c648278141097e44bc8a186668003303400380b9001a2e8c0008095001e000c0238ce0801f012c60c800d174608a40078c1480070004006804b000e038c0098c21182200ec60f8c0d1746010c60a80030cce1a4474a8da917e212fc2c4913b0ee9004e606800d08a6114400940039822010c60a8c0d001a2e8c09d804b000e038c60c80010076307c05c8049002a000c60e8e0d1c02162425f90411c621dd2021c0010076307c00380a1008a010c6094045981a00345d1813b0096306400380b9024a0114000803b183e448462b400f80963064000800d1746003c164404b800202546068007017200345d180e11846011e02384ca808b000401d8c1f0616011460a804b089a111c6148c21073606d2025cc0d000e00345d18c2319c20384608877318310116185803b183e02546068007017200345d180451826011c6118ce101c2304460c813b2142199c348812f097e39dc61340478076307c0068ba3089611346128c290b4e030a022c007014200ec60f80439026309a01dcc0d000e0034224845708aa308c67080139852004c612400f800e028410f8217184e204c2ca86f5183d001600380a1043e085c321809d013600345d1800b062e00ea000c007013a026c0068ba30016003c0008c15000a087c01a8317063200ee1198c1900733cf40278c1c806b087c003801181420852002cc0d001a2e8c0a08c0d006a013401a803b0cce1c3460681af184a003c0008c15000a004401c83170632010c60f800719c2028404e809b001a2e8c0058f3d183a0fdc0c3838b0b120f4410b84bf2212101c6144043800e338460681af184a069c607800d1746030c298817c8073001c01a8c0d034e303c0078001182a00140088c19017200345d1800b0072305c8a38c13207e39aa01cc1cf1a2100d60078001182a00146068007017200345d180351ce2000c0138ea318260c2c0434005800e002c030805f182e303c6888c71070601da000c00d174630340a080cd001e303400380b9001a2e8c01a8b8b171a00e460c80010cce19ac33680430d661b8c60882c50596068476381c50bd21cfc293836300be3a0a000c0cd000e02e40068ba3009200ec000800480873a543488c0d000e00345d1800b039e09e47b980908077001c60681a11822338405c800d17460fec0284005807230640668c0d000e02e4051800d174600d439f8ebd1ce227a43338ecb000a12fc0288205079216248464039981a001c05c800d1746037460881a110c90046606800701ba30440d080e1184602e4051800d174600d439f8e710cce000c0148051193e30741f884bf0d0a307a007cc0d000e02e4051800d174600d460d81ad001e306407080dd1846304409d8011182a0c5413b8c270072304a008cc0d001a2e8c003800f18320374608813b0022306c05c8f7d1826009c01d87850092002435e403b843e3b72007c0110076001c05c800d174600d46068c1b035a012c75e8ecb1d521cfc35686670146005460e8063182a0c5475087870d02011402385890086003c0ce87c7183e12fc79c4063802200345d18063004e304c043c007014240fc10a4063981a306c0d6800d174600d400380b900963aca00ac00d174600a400a404b8022306c6068007013a00345d1800b00c600040048c210fce307401d80150cce1a440a08164808b0c54101403b800e02840068ba3043e08a410a8c14802b001c05c800d1746021c0248ce11c89004660d8015182a00ec0088c1d0016018c61087f3000d004601d800900020c2c60681ad000e02e40068ba30022306407080dd184630441fb813b1a8a012a008c03b00be303c004830b181a06b4003800d1746002c022808b19c2304409d81291dda1a640bf87030021022e1858c0d001a2e8c0458691028204a2045c00d1746))) (q (q (ReplayFast.packedGroup 6 0x18ac2288400817b00f411c801100b2028488f864301363e6417380bf00b6399404f8d75017a18ac6f4835280eb00f411c80590142447c02d809b002210842c880751f32442c22580bd20d20a6205ec23900b200447cc82e72216028488f864320da39441d086d280eb00f411c80590142447c02d809b002210842c480db00ea02f404b809302660c2c262812f0d361c5c1ea884507ae0fbc6de83890afa42140fa40bd80ea00f411c80590142447c02d809b0022108415280930c861624099830b01b6386414f84c5044a0fbc1f58d8f0afa0c8a03ac075053e0aac01e823900b2028488f805b0136004421082a504d6025c2c886430b1204cc06d8e19222e354c6568cb507a60c5c86a83ef02ae0d2c1d08389072e0304095834d017901d670c8cb704d6025c14e823900b2028488f803d00b6026c00884210b22190c2c480db0172445c6a98cd9187232f41f7831721aa055c1a583a107120e5c669812b027e01d466342a584720164050911f21b60a6611c80590142447c2c880110c86162402d813301b6028c04d8e19007a0e3c1528cab053232da200cdeb15890a9670c82a5053e32921c7c09701260c2c262812f0d361c5c1eb83d507120e3c1f78a0f017e108c6eb82a51af50fce1f98d97054a35a21f9c299053e35e2114c22901d63a641f986931b6a31843398030845333dc678822918810896200812e835f06bc2638ec104490e86035862b07420d2a23ac50908ca29da239c1a700aa0cf66da842d18c1069e68d842d189503062e980c08197019c6f880bf01c1017e226803700be069c075833d1d46032c6854313862636c2237c4030e4211ba189c0371b26317c6e18d1f053e114c0d0831288df113414f860d0bf1117e32284d31d5618a4228445d8986152451d8b410666266222dc62f0c622cca228c9971ffd08a62628228889f0d2c0ab444b8c860b9c18f443582fe3c221e9ccb50aa23242074c06b086a4212060cfa5052102f605e80c1019630aa05ec13f090a1cac3968ebb0d660f4c05e8cbf186201d466440bf819a18aa015c0bf005603a2223c1f50ac2425221ac3a11ee104ae3cf812b186610b4668413f8cea19ec75d873107a612142a88c948253068409f812887e70fcc09440bd9a1633ac62a8551017910ae26d84eb133110863218f6d0b5607d42b49084880f112422684471b8d100e226860d0911100622b912287e7131489143e783d641d42b18fd087cb29340b38aaa87a30d741ac8920879f149459a43c98c9a2ada1e1cc5704950e760f48308873709042cd80590142085a114c2290c3a00c21c8c0691f1d0e362978ad686db15ac0cf436b9b8235c42e18db885530aa4710436789de13ac4e64011802201621a5c03d21a50d1e1ac890a83bf257c0ef81e113750cfe25384d0867b11347db427d9b0a31941388da0830b02c404f82dc81d303a40c2827c86730b9c731862b096610e2191c1f5007e01a484882e71cc63cf40888438863312fc2738adf09c2230a18ac4e711b22b5427b8b4085ff188c31385ac85e3198c21f42e18aaa1e3207cc2ef01f10b2e2de8688859317943d242c78c5e3eaa15ec4810c250ade24f88fb218a067c1c984b4856b019414642ad8c4e14da154cb591d550a860538a0f05410a9e7278120854702fc16242a18c8a39ec64340bb817630fa140c33511d109fe5558527124909e62f28a2c84ef26142f2898884eb426425d4273903a33fa137cc57043a0af4834426d8c46134a130ca0b09ea281a0cfc10b004102f60cf80bc84b30bbc04a422588aa089202ac0cb00a9090e20690f4847b02fc85142318bc609fa117c44f1ad908a6224854e811b190404642238c82420a110c03f1af9086e2538fce84170bbc190420785523ae2102c64904e5080e1c9839d0975060e3168633148502f605e8182840307241c341fd869a028454c826301de01da0fdc2b90b9e09920f3c6211efd07660ec83f307de0fac5fc41d983b20fe41fa8bfc83b336c41fd8bf483af045c47d41b7858211c4309404b836e012a056c5e701590756290815f05e1071631785550bd6389c3c641bf85aa3fba0dac5e9206506ce2ba8e8702cd06c65be8b850be62e0a0d5c64109a506a67e78417152106961b1806f0a5a37dc141419d8bb2174c15c860882cf0b8c1ac82fe82cb0c7c3b3832082c30aec10e415186e60bb437d414f801a16b20a4caf315c2137c56b4039857e06f40cb803906fa05bc7ba403988da00e40cb819b01de0dcc54c814f0292019c32281510d1a06043d8831721063dba0a8c645032e0dcc285868d0b26134a0a7c2bf037a065c2368ed30a8a05bc1be864519b505266ae8478828b128420890cf097504ee1b1835d138504de02088b4825b2fe42148bf682571e7c6604127824e26144c08127075225e2086c10d13fd049e7b28980824b06742248d4e8077095c01d40f381e63f52091c72f063503de0e88e6681c708341bc831a81c303bc0bb40dd81a20202066c4af095a0082063cc690456088c5e740c384c6099c15c8f20815b120430740998bbe367204ac373063d0246254808f87b6134a046c56907b616aa045c02102124152044c2e71ecd021e00f811a80c701ac2328d0480c3018463681491781018609c8141176101462978b4a809f06cc866404d85da3eea025ce3b0a8901263108629063d) (ReplayFast.packedGroup 6 0x9b600b89e68473005c65d4233802e11e2118c0171bfd02de00b80b68453005c6f541a78ace4012008ceb100221d2a010c3b3004100d600b8034829312848058510822f005c3248aed0c962b644168a9d15e62b843b0814909f22f14462811706da289c8048a38819b005c06641a1959a09ec5714021802e0ef437f81730041053600b86c0825b005c01040c186320c52057c3b3096902ae1a6817880c304b45d2404187da355201fc55d074500f65e1814d1935005e0d387ad008202bc71e80ab10e6005c01f803d01820cd419781a106fe0c6c3ee87f9023201820d0c03d008903060208017015621cc060837f1942046419a87e2818321cc01f831b018102ae0d384f310e5005e02081a7015e005c3d4886f0156209c4308e3d20c9005e0d380170f3613d44304017802e213c5e68041034e02bc0558e3d01820cbc0d040ab870a010200bc017034e046c1148231002e069c08d8335034e010401f80ab19420dbc3ee4231834e1eb2114c7e9034e1ea4020803f19420dfc18d9062844b050409e8bca835f0e140aa41a7808200f408fc38502b503a60f78a3e80832234020409d86fa0e1a020c041013a3c04427409d90e6010442780e9105602743d683350fd902ae19783290f25027607480ab013a04640e98bcd023e06863cb87f91791047e074832f0f59030619787f0808321cc41a887310c2010427588188083030408f8041007a07643af8e9b026b0c0c314826c823f00f400b80cb8242236c08f40c196420304020803f007a001c3c7879b04a2092c74d81d88183218409a8827015e027401f849310de120c06083810636201c0d0822b061a032a0d0c03f19460c3c6a640c1818200fc01e8d47027f08ac5f44135866e04d441a832d027e202a0c3c5bd0afd04fe199803f01121fb209ac18703421e8409a833320ba04fc3c941a1909e03a60748f00830f137c430413f807e079c5984135865a201c19b8796818300fc01e82330181039e0e680e6825308cc6a340eb8c962f5a074c11704e5039e0898154819700fc01e8bd106222ee2060c22717b102fe2ee85f30c1d02f60e7837680871d043a586f70db21bac0214037875600da04bc35b06ba244a02ac055180e417c6e540939a8608ac5f040758c4e188c2d79049220101ce08b8e5b0c5212da02fc23b21c501762e985d90572098a02acdb318762ffa01bc47d00de10ca018c79917ce141a008c6d90461002647d8153070d001601e823900b2004402d809b0142028c88f8005073616840048393141e11441ef40098c86026c01e844705ce01c48424005807a08e400880590136016c050911f0c8600142cf8595222e0024223845f03ea00c4766844e8063283c7f98ac48013190c04d803d05ce04fa002c23900220164050911f0c86162402d813301b602e4051809f0136386488b8d53007a10842c880750126117c002800907de00dc02a8031195e017c649403187de061c0188ebb185a30ac39585510805015661c8031198d00de22483ef0616015426281af07aa3aec395805d090a00dc0d3405d8a8a31240188d16806f100c2428d09085a310a004c09b08be1624099830b0146027c0048c991a2a0fac0d785451a4d002604d845f02660c2c05c80a3013e00dc2a2800909821154569884907d631e466140378616152c2a2800999aa377463184c508ae017463c4005807a08e400880590136117c06d80a3013e445c0028d1f0012152c2a28dc8801308e402c80db000a373488b8d1f007a016c04d80111996117c099830b0172028c04f800908b2114c6e48dc30a7e143479d80eb19e9002611c805901b6001466591171a3e06846a98c5f00ba00dc03a80b90179001601e823900b2028488f805b013600442108d531c32190c2c8809300ea0c2c06d80b9222e00146188c4518c2315462e80370342154484e83f508061cac3938ea90e7e00240944005800a333c0028e1900e618346584073800a08e46a9801100b60164050911f0c8600f404d84210b22024c06d8cbf07ea10b42218abe80bf1544237400580ba08e4008805b1c320164050911f0c8600f404d84210b22024c03a8133061602e488b8037000a348c6858d13089a18341fa842d005e121c6c0805f0e5206b466e86731a1e01cc18b90d502fe032c0ab4005806e017411c8d530022016c02c80a1223e190c01e809b08421644049807502660c2c05c91170342154404b80bf08e636d4642802f01e2425c76d80eb0d5e1ab467b86730e7e00140398407086a374205fc23900b202e403a8551034200dc02e844d017b1cfc3568eda812f068402e80e7026a3a8c226833c812715f419c81f48063061c049870f0ade19cc0f9826b0061024e216802f07d20e2c0c38709076101d670c807507e608e402c80a1223e00f402d809b002210842c880bd0c86036c051809f222e354c152845f012607bc1128fa501820a6409f8a0f083214fc04b82ab053e362204bcdcd08ba3742049c45f07e609ac04b809308421644321858902660c2c0fa832305ce399407480bf0c5637a42a383131b9a36d41fa822886270a7c1898ceb1b2236346ca83f50a022b62152ce1900ea0fcc11c80590142447c01e805b013600442108591017a190c6a9822501820a6466782ab19710a6611c801100b2028488f8643222e016c18b83a102ad089604d82ed027f)) (q (ReplayFast.packedGroup 6 0x19a41c344e5958a01cc060c4e5018104fe23e8483119500ae0158227027d00ae63d8c511a8e00ac67246318766126410944e589ce139214fc29f0c61081e1888206885b335c662842d186d1a4607a82ab0d2918c671285d88bab378c59d84e916d9069608b88fd12ea255c4b986310349000e00185d48d1f1d7c22346878baa175c035814c8d0b015422346719046205c40687d50f66203c40f41ff83fe2aea112c2d51fd500f6112803c80830104338436986d20e1a341ca6d065a2baa340c8af025629d2334c0a10cd10da632a83691cda124a334c0b103a50b16062829b058a1b7c3348ecb10f519f671783091c6a19ee02c809d8142027c06c809c8cc33f8c04040938126198233cc22b1ab20fc46b240938456024c6b385c31abd19ce1158d668ce319c45ec438d95b20e34570467197a60fa45ea466f8456010602083f707e23542020c0411aad00960128023000119b65748af08cc70fdc1f68cca847b35bc58a823d175119866018be10b86302a2d1c5a301761ffc000465f9ba637142e18d7689cb139427b84dd11b1139647384e5168115a611484b5096e0ecc109405180a22dba298c6270ad214c232ec25713c1195e23e8b1880a301445ad4655816a3b0a31cd0bf21a916862d0832085670acc30246219c763f12296c36f04e61ed2290caf90a4224d228fc5250a3e14b44a2461f894217c41ca85168c3b148428f89388c1f260c29689008c1b0bb412182728b53325c2b9c39706e912c64188eff0dfa042c1b741cb8ae618642584077839601da28ec5a9164614745a7460b9c7220ba2fdcd5302c60a5226dc4db1466137c51a45f98452432a183c63d060e1c7413d45f79e5604b22f8c4a1158e3d522f1c52111b917862b087e08b0f3a9c2c345dd9afe0aac45241b7836e2f722d2c483017d115e2c290590aca115a265c6fd1062132c77f45198b4a24da18ac0b506290aa62b082a883730d6c28c40ab837202aa2e8c01f1529116e316845a8b9f128c39c41d58c9a0752235c6490d39022e04581f4871719141c540df88d6037a18ac0a9062906a625381a8824b0fc409240998c92026201ace390069172e25288d286ab235c1aa436786ce286201fc63b007d0d9e4e4836709ea277a2c1c5b30b05172603d90d68b7336fc6e783ed1811122632086270b7209ea20ec47b083a02cc62384888b8f111c27a8b6e8b730f6c2d845af8c8637ca086cbbf021916b62d584468b332efc17487e10ad216622d5c4f509f623a208cc7d30232112a2d4cb231651169e1ac8335111d05a604f81688a8f151c484835b122d169628d893889b713ac26d8a3a8b3f0874128459d9206256403789868b33084c73045979dbe27122c7c1bd09ad157e31484d28aa309ec181454f837a1352286c50d14220d6c4da454d8a4e149447f454b8f7622aa2a4c1c902b5151e1b1835d135915063248a8e87af25041eb8b2881a30344148453f876e084a29bc49f015e067c47d453384f614c610983048a57127c288851708ee14ec5d743b1876224341af89188a330d8c1af89168a1b0d641af89c08a170edc14c44f1841a13c216bc2d700a6094a157cd49055d1426078811c8a0f15845c8839311ed140e25584b8898b0edc2624501819a1442267d0ad063513367f3812c8997159410944c98c4e059222ec649134d0abe10b82af051d10ae215845c876b0ed422844c7910604ac4b944c58ac211ba261c563137913061bd831a8973191480044b381020a42257c6270c3e0592256cb57168e14bc5b2449d82b2445c0ab42a98aca0aa2247ce551379123624f84d689133d54232847a82d3071c0b48764890f129c534448584c6175a23dc4a1219d11e604f904688ef1284315447394621494527446f84520dd2231c9a308bf0ccc52a445d931e137c4c842b1845212dc25a83b3033d05ee08a801481df03bc0bd409585da02520d2c5ef0349084e088812c829f0de410983870c860ac4159814e88b3190c1738df288af043c096445583b6114e07d816688a309cc1d043d7928214ac4a4410d9cc20ba459680f308a20e3c0868567022204241eb445181e64032227d03d20511136254838e87af0ba47268e6101de04721eac3d707aa24aa225c229096d112620c85d2888f2bcc59c8a710ec201cc54f443585aa422c7eb44338bfa17fc05b43c58bfa202423183c4884f18bc71142759bd205dc0708274819f04540674423874e03ec53e442185b60b4c05b4407880e0cbc1968882880f22a419b896288070cac53744018e821d3c2e343f3893e0e3a1f5c3a71c510f7e85e811a87af14842968ab887ab147c4934141828204e45d9412b82560504030c0611802109c2168ba6836f06dc6bf43d3849e182c12643b186c20d8c4d74017802e12e21c8c01707210e8e00b845e8743005c228436d802e0db21cdc0171f790ade00b82b6833f005c0cf42a1802e0a820d4c0170351022e00b808a80c7005c03140f3802e03ca1cbc01713fd0e3e00b8a1a821b005c086438b802e422200ac01700290dde00b8c8686eb005c5454355802e0d521b7c0170d750d4e00b8c52867b005c84f4339802e41ea191c01720690c6600b8d06862b005c2664313802e4212186c0171f610ae600b8fae8437005c10d42ab802e1f9a152c01714f10a7e00b83748533005c479427b802e28f2139c017141d) (ReplayFast.packedGroup 6 0x1a1202bc4e50c8209140634041805a366427285310fc219042af402d8056010403585bd00ae0c247308305005a189c175807f026e15fc730802d060a0c2427286cd03e609ec1ec815503920c8a03fccfb1dc2076c7c385bd058203b40f782dd030e0aac34a82b300fe0694049868280ff16f424580610cf2024c6038c0317fe2eac6058bdb0852162c58640618b7a122c35a8c651b0a37540468dde80af00ac0358f870b7a0104160848b00ae076c770807f17e21b3408480e90d3a0b740f9812d1c2a0e4c1f886d3034a0184336867281d3139440d801d07b21524191407f83b63e1c2de82c101d2042407681ef05ba385403f82ab0da604bc09581a4825f16f434d407f81da16f4245807f00aa08ec095c66d0ce6302a076c3c10b7503a6245903103b2100a02bc5bd0606015c3138581024d01ae020802b00d606bc36640d38326181a035c02b09ca01ac2b080d3060207bc34e86b881a713941818e2f00d6010406983db077609ec61782e481a7139432080c78abe0c0a062cde3163211f45b6408d8b861672035c0410d65015e76e80c6808300ac24584e500e63b7402085bd00d60c2473083051dc200b467d862705d607fc02b8bf103e604dc16885d904f60f64302832b0d3101ae02085bd0056044403580e90d3a0dbc2de80e90d3a3fc4096406b808216f40158edd09161394035862305d20c0401684470426031c67383930d6a35946038dbb0d520c44353406b8056034c08880410b7a01cc76e848b09ca0c0c02b8bf103e60a1440d839307b20e7c70a819d07f2131a02bc0410b7a122c3474041805601cc76e858900820c14175847b00ea015c183869d03fd015e182848b088e015c855813680af1af40a0813f1916359473f8c06808300ac0398edd09ca127c24581110b3201041808cfb07e618e42f0806b0136029485585bf088e074c02a803d00ae1e9c04987908083034c0398edd0916139418180410b7e1ac40638213077a1e443de806b02550106272804107b6084c31e82e4808313943208ce6805702340158041091603140f683c10b6a167a062cd9909ca0c0c129824b0c52188c2da869306262f1c1c984d2808300ac6cc808d09161394020830512c20f04223827b07b60762020cd9909ca010418080f3071e0424366404189ca19041818253049618a42cd84d280570234245802b0b7a08645f5828c805703141828309011a122c27286cd02661acc0f7868104f60f6c3588f57005639ac10a8297008203b4579832d14e104a6196889e81db12fc1f6863f061e06b4076812e808325fc24581d88057139406283050c4e0c240468e6105d61b3435981ef0d0209ec1ed86b11eae3e7c04281330b12122c24481fb008219bc0aa907100562bc4561848115c100ae17a802b04e208ac09440418916083c35a80411ade3afc7658e950dbe199c2d1823c8d67122c2df86a58782167e1fc8446818b023406285bd04322fac245828d87e225fa11dc5bd09160154107c97512fa13ac4bb412789160f0422381270d6a36ea062c4e5018a042410783010d6e01a404d8bbf09660b92107ce2f041e0c4c0348065051a0b92107c3030c521394077c641011d0316366808d8916139403980c50b3e39844b08447041e0234077420f9c7619541c3408d86123664182827b07b60bac1ce8e610d4a08ec6ba820f011a01541558cb28d4b0c1417586270c463984039848914fa0aac29586a5070e017433486068d4b1acc13d459f818a01cc2cf830104961a94349c1610d260872352c0c50b3e366413d86230d7e13922cfc1111b3201cc2728e6907e603be2da859e818b122c27280ef06120c14352826b03de1b042df84470a661ac410c8beb0d6a36846b28c0719160a6c0628f070ffd1ac61ed80748d4b0c1417583090d021a9418284e5093e11ec03a8137097511ee18484e5093e16fc2be84ba81df1ac417480ef0d820b92077c6b106020ba4311848b09ca084c36185bd0432031c6738bf1072611ec07784470d6a36846b28c0719fa0a6c0628b270d791b0e31186bf893e023a358c11100e6139418186bf03de16fc36083f304322fac35884468d8301a404d84b28d7f0c0c08884e50d020fcc352c5bd03e607fe7f9812c824b19041cb85b08047008c092406197b601840ff42dd816a028c16e43f7872638da1f8c75f1ed60fe21f6c3f10d4a0fb41fb8daa87e3369c5f683f11b491af63548bc283ff07fc53046bb8ac21ae658286b7889a04b2331c805033909c65f48ba904e22f7a2ddc5bb0cc518e62b387e087f7190431c84d687f30fec1fc83f5180d0fee5fd83fb1b751ad635a847d0906262235ac99b08fe260a359c62309120f6c7ba848c8d631ac444384f511091ac627d84f713391abe0c88e2f06f912be2b084ae80f301e424946ad95de2b042408ade8d53335c1fb8cc48d4f259c1d589648d4b2fbc1f48bf28d47098c2ec439580d60e54299459f84a2167c0b086928d430154416466389161a1209fc13f11ca11fc4634407882602da201c40712fa101c20188c28c7f18fc33186a08d032efc1724403880e100a195c0930d020cb419588f08d433bf45de44c78d42024c26346a1957a04ac45f4205917222fc460887d117622f4448852704091a7604d80a705b919be02082270cde2f9458a83e917c51a6e245875e8d332224095898c8d27)))) (q (q (q (ReplayFast.packedGroup 6 0x98c001409d883232a204bc56b0d0e38b43044093881e1762046cb1f0a25022e20b81e481130ebc59d407f890e101c10d4073870a065a038c64d155d01ae03585e90bce17944eb406b80d627cc2f78b0880d717ac2f689da80c3008c44d40578bd217b45bc40559bc200ae5b88b5d0a5e2d32011c5e90bda23aa00cc02309ca00640c882e70c8a00141904019804600ac00c805b1aa60734089819a803301c46cc82a5003e008c27286d71e963a5c050809f05b60e1c357837d032e07a400c810d02de07f40a680028057008c27280550056016c6a9807300ae3864002911700b207bc1c3809b0142028c06d809d06260ba400f8565089a16f477185f70afe1d74369839304ca0184579812912fd01862de8061011204a41f781b11ba5015e33e8022805713946cc8e6903da08c431186270056134a02ac02309ca015402b805b1aa616fc039806b1c32001488b805905220e1c04d80a301b6027486c867706260ba47d0801f089a111c03f8bf11e1e1104093889f01120cb42ea40899b42089c6b2407f8146027c2df84d51c7e3d442068127113e0cb42ea81b11bbd01ae6a98ee70529015e01184e51b3207a481682d5165a0e7431186271c6a0d2c1c3807f049a3fac876865502c2172411c83db0a9d015604481f3004602240028e190d023b44272824700ae398418284470c520b7c311862705d609ec111806b00e6014c22d808b06ca38942698e1f026e0f645f8843d053e24cc1b380550baa09f2045c20109a6412c5f88ca880d7008c70c8f4b1d2e39bc1c3405789ca008c0448247043e001470c86811c6a03cc1c3805700d601c6039876080d7190471a8ed11c0a3a5c0518ee300d60f8400f8393096a0472035c44700e201ac21f86311ab501ae22384bf20620e54035813f09f60312038c44300e204fc045813d1a420fa468c408b998a0fa4666407199ae35946948c65062204f42a5405781121a0427280f30602015c189807109a5015e01180890d02139407983010c56386471a8387048e087c0028ed11c0a3a5c050809f014606041be810d00ae0f842694057897e01c476687f70ad610ec132844700ae0dac32f83e900d5015e02b8b1709ea2c0202bc42d00ae11f45b3405780ae377a044c0231c5e0c2471a867b0d020c0c011830904f6188c3148e351c5e139403f8089049a0e1c0b082bb06fa0f6c2c740898d0201fc71784470606008c184827b0c4e188c3148e351da2139406c83cd1de60b4c74b822300e641fc2698f5318b6386c09b83d917e244e421e85db037a0f2c2ea83f506d62b2a03fc30300460c2413d8e351c5e139412082490b6a12241c383db057e153c1be406b9bbe335c02bcd651baa081c6e5402b826e1612011c02301ce1b3408c80238056064402b81ef00461b2c272864505ce398c03f849902ca0b9c3a18645011601ac1d1407f8056015c365802309ca19141738e630f6a18c4801853102c9015e272802b00ae420402b802b004601fc272864505ce41cc21c800f09322fc41d1407f80ae00ac83984e505ce398c01187b5022201d47f6856d0766003a03ac4990299015e01582e70046139402b84990d75015e0c8845903e5015656583431501011e04b813b124900b616e8e3c80571d8401184e5005a00ac24c80470b7a2fc402a8057060a04dc53e405789ca011c5f881110bee206c1d981f307b210ec220807b0925015624c807309ca38bc181813704f60f6421d86211c7a0da2023c3db00ad00b60398023005600b402a8219080616f4272849f0ebe188403f8e0f008a011c03a407f8c4216f401e80751dc2424c71e407597d6222202ac13509c900b6272802d00aa16fc03a87e1093214c202acb9906021782016c303099616fc03a402b804636642b4402389ca00ac011802d21021394245802b1cc6008c02a82e70c8a01c40358089021204b4416859b07e101ae17385a10a110156173864500e2127c088881b02fa3fe2016c2e709ca1914038845910362d6425586ce804700ac011802d21021392016c02309ca00ac32282e71cc6122c3a1802d00e6042412e812d0d4200ac17384e50e86398c011802d011204247168b8706f601cc2c887b10083150c59f402d805a0b9c24587b50bc214c42df875f1059008e01584e50c8a0b9c0c8848b20e61b2c04284590b6a008c0398b87011209741b98e25046e01541b383a304fa209440b84811041008e015907308b216d473184e5004600b608e801b0745008e245802b1cc61d7c365808505ce13943da8111005a38ec33486090046026c05281d28047087c27284bf025a05341c4866d18ce374c6ef8023181500b60158e630222122c3af86cb032241cc2728645005a08dc1c3848d06e638943468687007a0812016c02b05ce1394322831d07020942015c48b005600b4169804100d6023403f824507e2111a03fcd99060601fc09b8bc70b690236015802d1b3201ac046853307260914245859e811b139424f806b005a36641818137096901ae3b08041005600b4245806b0d1d01fe10e824e80d7139424f82db05a6366412285b506120c0c29f86230c4e03d413d8f9f083e104c05b853b091901060168d990056122c272804107b6015c035807f03da1a9203fcd990aa101ae2728d99048a08fc06f84890605015e298827b0fc10106016802b0916010402b883d0782) (ReplayFast.packedGroup 6 0x7fc1478069019907fe0038141819e1e74273814111f60edc0ff40bf8012001c05f8761000e0064137879d09ce127c06e8271898a12d2137c7610012001c83c901d04ca097612e84df09ea2b5a12ec25d15c109b6250827708ed0996862811f1fd24342124c6430491093e0068580849316cc10885830492141a10ec29300d2158410e858481e303c409042498c8616cc1088de705a62e441ee8606848338e41bb423d84e63fe210ec3b708dd06e62a381b906c20d1a100c6b9025a18a41ed84d683ff043c29640bf851e08f405f829482c7246c199821c823f127c322904a81c316343af40dd893e23ec04384b8817f0dcc06e838681470dcc6fd409f950e430a004c0070ac602fc07a83b721de09cc3da84e700121a240b1811e8013001c07a80bf0ac60edc877846f017e03d41db90ef0532001c2b180bf01ea0edc87782730f6a139c83c824f013e006413886890c5a0b2c33180b50146000c04082551fae080407081ff06360d9400482410ef61bdc7298aa509be2ab2120c51f0491038657a901f01c209040ac425d89c62d0a127c7b5094209742e5808c848b0ccc491417787020c6a05fc56301ea001c05f907502c22b148618b3f094e012423a8f750da502fe3448177017e058c0d6c8db0d9902fe0bb800701ea1a243668e4f0b7a3e0c1278373035a02fa0bbc0f50d1200640bb8163047f1b34153815882ef158c07a8689048a05dc14a8081014638fc331823f167d05de122800701ea05dc34442619a920c6a0bbc6cd1c9e02fc83c817715e9091612282951eba03740ad86cc848b006400380f50d1216f43668e4f054e091212ec37306a9093e7da80f521de0a5421b86d3086608ee0e39076835b1a242b181ad04763e0a122c6890ac606b412281d100b20562122c3870477389434841ad8c860bb41b98af51f1218ac2ca850f0ba502fe2b185bd047617f42ff88050d45001e0038019017e06b41308a65066a397c25e84f5115106b644f80bf800e00641978329017e06261388e5f1142228a05fc329017d049e32d80cd8a16115a05fc0192051001e003902f000e00643eb40ad88fe408c50f4009819a0912003c0071fae06fc00582d5024d001e00485c7003209bc00c800713b2080431683cf049e38e42508bc5187a03ec1db861f083a05740b9826d03120ca42a08a65151e1d5c1c7876304ca17cc05f80ad01e506263168f5b14ba09c43ab86530ee20e3c3b186ab0eaa09740d68341017e10a40c4427b84f60d841af887684f7222c1b1887884df09bc53984f50c6d09be8078a2884030ec427a8201121e0d7c48e420186c60802102ca5d06c20812127c51f0032278c32480190c5a1dc43918755049e0ffc1a082650b060e9c27f842f08622734037892c84cb09741948a8509ea29aa12eca2109ea2922127ca83148213d450e42498a42138c1ea420592222972100c361136506b652e891d1232169448f4007800e002600c844e800f001c34485b3035a022c13785ad0d120024124811e8013158c07a86890b660584004824b0a9e3b8c029823920d106b607a83b7000e158c34485b321de198c05a800318ae16b40d68009049243dc09640098012092a0d6c56321de19541a6839b033e3ff409640f395c211fc58340cd8bce17a40d689c6813f192c1278116800f03d434485b321de00643238205013e0a9c72780f3000e0564124825d019a1a441a4834f04020232003c6890b6603d43238205013e393c00c82a7000e099474b40078032001c79a40f385e60eea04fc56321de0edc250847701e609dc058809e84ef2ebc04642058d1203d456285b30c8e158c87783b7040a03ce13680f284e31e0412dc4f51411091612d85ef0489099609a81e484b72afc27a8b02849f13d45a9424593da13d44e7419d882237e40ce813508c20bc2079c0f30c5508fe2c98e130da508f63309020847741a43698263016a201211bc56721d508c62008eb0844f120c81b4215842a089c4d0422b961e17ac5b942278bce09da10ec54d0c1d086624d82c8842b17ac13b41ef83de27742f38a00842725442938b68841f2dd42ef8fac840f244c29389ee831f033420685170a2221640c785f5087d068658e8af3038a2df2089c1130341081604f80b50cc507fe106809e8113022458c41fb8c9a192455841f393fa0b1c4fa41ef8bde17a458c41ed89ea212a0f4c01d077e400a061c14d018604b20f2c68700d20534224812c83b316d41e9406188da0672011c02300c106f680590d0835f192c5ae41ad89ea27520d2cbf10d2e2d646798c7c830f220429388e683031024208819c82fb235427588e882c32fc47a485d280af015c50085e513e905061b880c08047008c2f28896827f158c04f4097829a025c0348686827b148c5b8413b966e19745504109821204645bc41378ad6030e0618092826b02840518608812f18040a685cd014e025a097c4191da504ae5648adb16bd04a62f28b84823317942f58b188227044c08c8b32824f3d741e1411d8c5e1dbc3a28e2918b22c4a08cc3a9075a2c2a089c3ab075a2bda088cde30d5904362e7809d1952104c7ca41098bce179458540f38c4a43e411440ed8bca17ac58d40e98a4e2bea073c62f1fc9037e1f0825b17e202d4242409d803e027206cc64b0c9a2a9a063c2430a2a04b2062c8371086217c26c884c813f)) (q (ReplayFast.packedGroup 6 0x1ec6a9838b02b208840908409017d05060fa865b056d04c6065816301a601ac32d82b08013032c2b7825f04ee034c0988141070200220a0c65b0c8a41e47c18bdd06e60de41e084c91f6a0a3c05b8d491ece09cc134841507b23e7a098c0d304ee032c035865b02620dcc1bc837b02820dfc1918c8102b50506098865b052a0a3c03d8d4904723d9c0f3905b081209cc134814107b22e220a1c2d915f9036e0e68e57022a354c0aa40d3819615bc0fa40599aa6016406d8442819700e4065864304220c6c105837902862b141118f67071638b406982fe82870b540659079048a0972065c27701c600e416a90790286126406582d7016e10240e3c6450492412c254812c819709dc12f80ca828709dc07186450072097c16a90790196089416b81c7049a3e0c18b817d0742189482540cb85aa41e4071824901ee050c00280cb02b1050e7b381e720fe430c5ac83d9028509de562825f9a82097212dc2110715094610682cf04a107160f384b482fb06a403f830c82630abc18d401783b6005c0e240518a7a014469f408f86ee09cc3b38f66807304c412e80190072023c0be4233893216d402f812e811f097401c8019011e1ebc19a87ee825f084421a408f84ba15bc031c49f0b6a08443228ff9011e09ca02fc49f0b6a24fc108864520fa3fe482d837b05de09cc723820107b60434769805e807315bc2da893f04220b5432280e320f20c6c105905b00c6126401c8bdd051e031c1348141040100e62da812d04020f6c02f8ed30466090c0e7807b0071018e2b782d521fa16d416a9079048a0f04108905b0c8a082c071893f00c604bc7da828f016e09a48648200825f16d4096820107b6017c7cf812f2259018e16a9079048a084482d86450416038c00c806b048e04b4090820102aa0f6c0e880631f3d08f607b823d09a5091607190c5218203dc1ee8352847b0f7405b422d84e60c8203bc11500ed08ae24c80af03fd08562b3846e8327064c219823683ff084411e41df8942090c2b9409381260ecc2078289088105f60be8f9c838f01a415a41c58ade15dc2bd85550bca08aa0ccc16d020e0662030c0610ba505be03e816f1f8d0646057829882ef1dbc30d80e6816b02d420584850816118421d4173890e1024210405180a233e4256416f839e071c16a832504be02dc2059051114a0c6479083be82c710ac19984da8283150c76990e681ab19341ac8756806b006401a832904ed00d654484f514e100862508e390da21bfc01081731c36035401a40218942008424a411d881a067a056c5e50bda26da021c0431d6101be2b3837480d701ac003828d0322117c0a0406b851a06440378333015a01ac1b982ed0df6096a035c28d00d601bc0c883331f9a0a340c8824500dd02b61998191149d01be146806b00de02b41b08906815b06444af406b851a06440a08333146201bc146819102c604740a0833300d605bc0bb84f5066602b4511417780de01ac146819102c604740a0833302de292c056c333000e18b42df848b015a2f5c1168d3c82df190c325864d0c9229742b38f9d148a28541768476828301bc0a084f512fd0506037899e823b0a340c8806f000e0472035c06f000e01ac1468191023a058c0a0833302de19347ad90dd142905be316876f0e8a07fa0a0c95f0282193422e90dd02dd05064c689a5038a25fa08ec17706660852035c06f000e01ac146819102c60504199899f09ea04720a0c191000e01ac2db8a4f0282077c5ca414189ea18b43ab876312ba26bc5118141142d0a36037801912d60ccc3eb4279866a2322037c00700de03ce5b084f515c901be079806f04f109f613e836106be245213ec92306c626ea079c01904ee0d844a684f5126101be03782d5052622b400c80070c5a097414b80f309ea0a3422340f385aa03b449e8b6f15c203cc1d582c716d63c647eb81bd155201b431a406f852624f44568019000e097425f827700de13d408b827c80df03b449e8b6f13e201bc57081e30c2a0eac715429384f20a7c27a82a51f82001c14982a5053e13d4076893d02390a9e0f19024823b045c4e9811c854b0a7c27a8019144d0a7e0768019000e293c5b28555052601be4a68361127a27c40f1806f01ce02145c742978b560a0427c88c485030a04527428d927e41e414642938b6a089213ec06b0c5a111c108893f098209f44e5828d837a047a13ec76f0e8a078c40180e7074e186461e811f12522b441c681d5152d09e658384f5158509de8218a4e82fb0cd40be417782ee29442f38a2a84df014c16d825284cb1f3c19987ee80ff007403f409d89420272127c51f0a31092600f8502847f146c30e40938ad6024a057c4a3015d017e02f85be83fb00640fb41d586ba0752055c1fd015508761ef8bc483ff28c452c82e1144d05de2f58278802f0e9c00b416f866625c20b4c4a102d205bc046414185860af2093ce39098a30f207ac4671fc103361558500817f1914255904a810343bc07a84c303fd002677d831a800f02fc004800705aa0b6402c81270359001e05f8009000e05040d68c6f02ed002605f8009000e006406682d505b2161c0408059047e087480d8daf0b7a0dcc12741ff876e14b2066c0090ec202fc00380cd0492097424f90c1218a2d641db84b4819b00243b080bf000e061412e82650552402205fc761017e) (ReplayFast.packedGroup 6 0x24099821f06160cec377871b00ee003c01880390c0206c46a0842501f615bc2da808509fa18340d28dd3045e04746ec4039821624fc01c9013008e084401b81c4813f084400c8177049500de00c83a7015900c603b8015001e00242b781890216190c108893f01ca0e5c260826d0061003e00a8077001200dc2b7805701f618bc0078d4101d2021600c827d029d003e085893f01ca058c01c83c9008e04dc007901300561dec03783fd0e6a125c2828b5c806f01dc00a8085001204cc10f830b06761bcc335809f127615bc02b81330032087c24581110b6a00dc632806b017606e4603837302a6048a04fc0e5032a00c624581110339005604f80090266087c185833b0dda3a5403b856f002a0b541589079043e0c2c2458111031216243218211127e091410581750062015629e802b1ac6367c14d82088063128408685f0802b00242b7809f041e04cc10f830b06761bbc38d8077003202e421285cf11f640ec00a85b50c0206c41f18dd300aa13f45cd822f074e00c410282130191005632182110416005205cc09f00120444245856f03122f140ce409f8b820024099821f06160cec37886df0dde1c6c03b856f013e10942e788fb01720b5486e9079025a08a407c806f02f216d427e86d1082217d42a2844508da10146ec8d9b1e1a375205cc0090ade027c47d8077003202e42da81c90a7a00ac646811703ee34fa0e4c4a10da2104423c8e1b05e102e647d86430422130411b843303a2014c0aa409f80ee027c16a826b001204cc10f830b06761bcc33586f10dbe15bc2458111017216d464582251b42180c60380051eba3594632829b054502e616a907921ba04cc10f830b06761bcc33586430422159c122826d0056064c29e8c890172014c3ff8c04813f122c004856f02222f140ce809f0b6a00ac29e8dda833b04cc10f830b06761bb474a8589042224fc260811f005614f46b190bb1d3e36b47128d82832b190c108893f0ace130413641898c02122c2da81b11bbe04460888b6d0cae2bba0bec3fd0f7e2e0a0bdc9550a4e2dc202ac53d00a905de0ed904d026229720b1c3b303fd056e250836d02ad05662ab81e30c9e1284867827f07fa0b8c12b85790ea5055e3688df900521bfc23c81bb0721053e2b781af2026015c05b81db02ae281208bc1db05fa055c4dc40e986da0672072d0c507b6067a056c2c70ade02b40f940cd8a3e03a205bc62f0ee21d1c62c813114ad00de49d8117019a25545b88a05163a076c01b406b819202dc035409f893e29f4124809e816f18bc3b887470192316405b89dd07562742066c95514be28141538b1c819318bc0a7905313f102de0f18571145e1e34512408d8942023203bc133043e00242b7830b022a03941358077039a0b54878833b032a41dc2458f830de20dcc1bc86df094a02dc25d9099077a2a641cc8203019a11b40aa81e51bf60a3c70b800514c606c46ef8da31a56044406482cc81cb00642b781f7022a033c2e78273001204cc10f830b06761bbc3458e5f02fe15bc0ac853d005605ec07285af0b6a34fc1e38c8c82b304540e6819502da05ea0abc53d0ade00ac2da8d3f03c6297a0a7c62f0196414c52b40ad83f6056a035cae707562c42011cb710a4a2c72004c0230f3a02b40118009003215bc0fb87db03d201aa056c023014a38e408f80ac826b137c43140ad90c6137c4294023803200240a780ad001204d40a7856f066a008a0a7c14f026a13ca0a7c135029e40ac7c5414f829e055c09a8009066a09ec0ac8163066a078c27388e10c96032c211813082b305642f1894c829f04d4004814f02ee04d4004901682c7225427a8890829f055c0a7818909f23bd20a7c135066a0d7c0f1814e82b313d428d88b6829f139c47088e911f6192c28d814e82af04d43fa8bc5026a055c043827309ce16bc06e4157987a0e9c5e281350012437c0c8815702b205340b18177911613e44d94163866a169c163889882af002486f8c3d074e2f1409a859702ae05341638ab302b7032c52e414d821e437c096814d083201720acc159066a26cc29289b082b32254292889282af11cc19a88e90a4a233a0a7c0fb0261050e0f18130826b04d445641418c8a055c0e481c71bea412a07bc64501c60cfc07b85390a7602da09ac009026903a6127823f01d104d62b7807b04b904c6317817680ff038c7d18107025a07dc03f82db00a609bc872824a819717b439b407b8a6e397c0fe806a807312840ef82ed0b51002600c8009019600243fa807b001200e487f813101363a5a098c25b09cd032e16a87f480f700243fa82d5019600242b7807b00fa43f4098816f1f8e2bfc247812d0952177432283151f8904c687e819081570e0c7a5825106ee173c049818b10ad01ee0658039001213cc87e8299003e01ec098838706e6050405e875b026a02aa0a0c38706f21914114823b02fa412a098d0fd0476073c278817d0c8a08a482540ab815607946fd40d38706191418f83771c8e173a065c00909e6002406e807a817f076c2ba80170aa642a203dc4e7001300e400480bf00f6032c0e680d3028605440e6865b029e190c83c8fb5051e02dc1e28fa5071502fe065807b02c6073408a80771f4d01ee00480cb007215bc098814101a601ac32d807b05b22bf40e4837f064601241ee90c280f7196c83c8295051e))) (q (q (ReplayFast.packedGroup 6 0x24012c33111f1008619888f520722272007c001001226aa006c25519de1842000c0090002019c0078af51022217c03b80190fd61eac2b788670fb217b41ac864d09da210c71c885b0a36052c0984005a0322482000c0190012297c0068021006e00241ac800106e62ada000c36105f60d6417c82d504d6087c0048387156e0d4457a893f04aa06c430080790316063418d8c7f190631dc000829d000a1b740128bb4806f00640048a5f001a0d6401090dd00122ada010c00d0032002452f801f8012409a00bca3702ce2a82006c00d001e1b32006c01f0012005c0068351127e09540d880991705003600b801f001e002400680370042006401b856f091e2e0c16383a70079008600c80090ade083c0fd862f03621dbc3a2802109422f140be90ce807b046c53e40378ade083c0fd80c1006e006416a812f03b6096c123904d013e2974478810112a100de0608037093e006425d8053023500360c8800c80432dc45c18a5f170a2d345ae8b7d1d620bdc056400d802e0024006856f0311003602e8017001207ec00f856f041e18bc3b78745001e0034060802105aa04bc12d81db048e413404f814b11e10086108864320fa0c8482d82ef009a0e0c0cb82011c7e020a006c56f041e00f4010800d025e076c826857b162e0eac575403d84220114023907c802f003c0048017007a006411580dd16e223e42708b4c807b005c007803d009e01741bd80b30162006430480491fbe174c331841b010e12ea02ec37b20f9013e01e80170ade013c13a8af4809f00f400b801f001e0024027805d01b2017c08c862f0ede1d142b785b5044a076c62c88f916c613dc573405f8232036403a405d8182127c2b7805d025e017c12d405d8ace1914031805d1eea384c5c4404f8012003c00f8017007a030406c804f0c8a046400c862f0ede01ac3a28084809f127c32282110c72013c08c838703a6035c12581db1c8e0fac25d403d802e00f4037817115e900f600b803d06e601ba042c0190ade16d405f822480eb0064035403d8ade003c00b803d003203040458421070e074c06b807505da19fc2da81f704a501d604e824080df15bc0de403d894224fc04e806e802f0644004800f003e005c1bd803d00ea00240d781a080eb190c10885670416122c06082010a8611947ba84692021005e0c8803d20fa06bc31781190ede1d1400c856f0b6a01ac16a8387039e3a5c12981db002e03ec05b40638ace017470981a6809f159c16d842108661d4201ec4a1009e00f403785cf010a063a027c04f06f2437c1e4862f0ade04643bd86f700c6030404581a91dc601d405e816d03c901d60a68bc480c70dec1b290df0c86084419082df00c602340ae8345156d013e250804f20fa00f2027d0df079241f40d0401f8012007c025c13d16790116108905b0c8616c46d480c90089011e856846d08ce01160f38510803f002480a801f008e003c00c80090ade06440c3804500960b54119825b091e031c1b98af5070e013c0698252809719140049007042615bc7fb826703ee081c13f81e302b2095c63981391939011610e847900963a5c02240478012008a010cc3d07260c32006c01903ee17440c48211001a092c74b8c8f02490036108848705b60b4c1c084210436003407a401f801e002400f856f0032004c294802702de008201ec0b5012e055a010d0df026e0efc023401f8012003c05c88f90ade0304322849f003e404c49d84110da20084867852b04863f7c1508383028e3d0436b843e803f16d40118093041a007c03e82d51fae0a4400280ab0079007e24f864500ea007c1778259137a043c15680df0df6135c1318f230d1a175a03ac0752012030a049c645003207640fb8093045903262348544817315bc03180b8817701bc042c56707b6103c042406380c6096a05cc2110c86159c19086290416006425a84b7042a046c15580af07261b9c0a485b110b217f42a240b58302025e37f816d012d02161d983a480a70bbc2d7400f8032003c02983570fa201de16a90fc80a700240078871001e019c57a80091022193403b886900321fac2f2805280ef003c052800910be20a4042824500ed014e05a885f003a006c414881b218a210c2918052816b213442f864d05c602b442d8e39018902b631d851b04310216426885f09ba20a203bc4e91085010e0f18042806318bc714876f05fa1d1439981ca801f003c03b803080f30be41b0823112a101de0048079003201da03cc151158901de03b801900f20d6452684e9144901e655584e9153501de51b83591541015602a89b906b6284a02ac35f06b2270a029c3ad0c5e414c2748b628063002400780190ade014c0a883c900aa01dc01885e5205203dc0a080fb016e078c1b382d520f2071a03bc0e302a200642948027002607340b9840900fe31ac3048325020e0794134405580a6038c32282111bea130411e4053801e2b1200ac0150b49011e3a480b500f2125201fcf8d154500c60048b84802b1d3401f400f802a0024099821f06160cec3768e9500ee15bc00782b1006100e61e88ab6806300c40c482d520f2042c10f830b0b12190c108893f01ca0e5c136848b02220152018c2d520f2067c86e809d023e00ac29e8031091604442da8dda806309ac099821f0b12190c1088193091604440298c051ac60b146cf400f802a) (ReplayFast.packedGroup 6 0x165b880050c9e194400180010906148c00b800d004e14a400989e1146e437c16181dd0c261d8c36a81b504aa04ec2b18028801b000c24180050a4a003c250800d0002005c32780210586184c3b186d50dca00ac8658a2e80570b0c327865103ba06d4141825500da0d4472b893b04fe0ee422984ba8043432c4ee4017843e16fc0fc89f521660b0c69e802d00850036000800d006623341988a2e801f146c10f894714860cc406d88de800b2dc400780030042005c0008483005600bc02a8f2521be0012017cc4f140a089c017803c8043000c0078017035e313c502822706be297a007cb710006003c01082b70006003c01084a10002120c01582710906087c2de803703de122c5d08b9f007201547928169000900e61138a04806f087c0f884b08057087c2df81f91fb6294c02b89f521660b0c1af8b9517ad0086241821f0002003401581f1005e02045bf901d04ce008402a89b914b60b0c1138b97005a2e72015c4a1187a432c093805b091616f4070400f8006087c01b800f023e000400184830072087c01b800f035e00ac29e803b0c86036c04a817900aa00fc31981831726284c0af8920807f13744f285e9044d00ee2de8ddb091642d41dc80590b7100e67ed8a5300ae27d45aa82c306be03aa01bc0c10002000c006802f006e00e40f78a5f004318cc01040398ac2087c0f886fc806f120c10f85bd006607bc2458b9f0042297a019c21f00890036529833111d9000e006899f001a000c023803700660a0407b8a7e806700340018047006e012c0008a47066a238c03d80330a3900de5628037008e000c01d84a1018200e4003893d096a066419e403b806e000c06085f9019e033201bc00d0091000e006899f001a011c527825d009200c400189fb0bd200dc4f540038062012c4f880e302a2098c2778a8105522cac01f87550076000c565404b80623502024c00116c1011e5b8800d89ea0032022c3b903e2161a006c00d135500460008b7a801b003400884f50a36012c0118b5d007312848654011801a00c40088b80806308442b086430b66082c2668a62802313d400b800d002200bc3198483006220cc0d8803781c6054409f403182a20152017c3c9035e40ec17685630f61004627a8010802f17a4502401189ba2d32006c00114aa000400b802f0a4e148c2928011042213040068245006d0036000800d00620cd443f819111a1004600b80010022350401bcb23006701fc1eb403180022ccc0c8894e805f005c7ed8483000200bc49f82110a1a01c40718f670636098c82d82df06ca27dc55785e9068620cc6778b76805f00046a0812a802f000426e8b4480230004004400d84f22c2a004c8ef066a2dea000c01900120004006856f03ea1fac3e681e11052217c054809b10e216fc24984831a79003e0c29078801b002452f800d002205fc135800f02660004004856f039a011c019801705da054457a835106e6437486f816b0a7a3e0c107801300560b041428287033603ec15c802f03c20be44d48031133900be69c8d3f1a0631342db81a30a6a190c0178ecd1a7500c63178bd7026211c424081e10bba262a00bc0090252003c0068011006607340008009006214a4009804900fa31ac0f080fb002e148c55583e503661ba42ab8747006e2da200bcaa1002e06cc37485570e8e2cdc01bc57b074e1d22018c00f001a00440198009008e0734000803113522ad40f083591c5204c47e9808880630024007803106b22ada018c00900020734023803103c215bc714813101f631ac08940318c5e26544b7835901aa194c01887630dd60e9c1d7898b036e11546354033a1e2045400080090ade16fc088848b20aa322c17e8d3c802300240948001006e0024008800d003e00cc4a5894309d224ba019c009004e00e400089ab03c204c40818b3c80230024006801f025205ec008401f8792437481d4011800200240088fc90c5e04c40738e2901f618641d38955006e29f45cd802b156e07545ae4011800200240f089aa801b00340048a5e801b0044007800d003e002402380010b8a15bc02b8133061601140258032809326742918994808f0f2486f81ae8067352c0bf862f02621dc40738e2900661a7c2ac855b0aaa011c5c287630d920b0c0da861305063a3c0828675038208d2023c33b0f921f2c4ca86ef01fe1962022c00914090036008800f00120004099830b001a054401ecb71169a136459e400d804e17142b780570c5e01541e48131007a41343b880e70d3e154c0228fb3036a00347d4813a801b009c3b886650d3e06d4161800c808b27840818912802300240088a5e808716fc69a4011800200dc000800f01b6011400480550002003c099830b007a28142e2801100aa15bc02b81f90b7e011a008c27f0426010c00882c312a50116000800f01b6002402a80010ade07e40078a05008a17142b785bf0ade015c02390131276128405d81c8808f2e540a180cb01f60e9c5cd8a7d0a7a00ac69f40458ade16dc50285c503f201542b78057008a03ec0239013127623ec0e44047972a01542b780570c5e032c3b8806b074e1d1c1b8814500a101165ca8c750262404c49d8d4102b500f62e2856f00ae0cec3e487cb133a256c4b789050dde193429380cb0262039c01980fd0ab2156c32c4037812a0d441b9864304c1003e007800914be)) (q (ReplayFast.packedGroup 5 0x6c293800c800b00145be4021800a044200fc005021100760028b4c803700145b8400d800a2552000c001001a23e2003c0070266000200bc3930779005626a83f709a1004e72f8009800a002447c4011a132006c1588f4c801b0ca400c88a6801702bc09640098002001e193832f0032297a000c0190002001c7ee8a0c800f001c00083351525001e00088b0800b000401a4003888e000600c8003000200141328874800b001410880010152004c87784cf1bcd00160008005000e35ac00d801d103602a40528040800b0004009806715ea03148778069037e01944188e391cae182c3388005026a07b2002c7d1000a1faa003c0a51c72047a001c001000e000c00c80088007000400190ef0152029c42a40098012002c19b83330f29002e3d583310fd500263dc8791066a1f32003c0c100021b3400d801d103602a40528e39093e150c5c4400380320022000c019000200a40064001801a00040018007177618a4257857f0c8a007c1c990c280070034010800b0006000400380150ac2005c753864508a212a41ed8f9f1712008c2328011064610641fd8f82804741e40dd828b00e5005e000800d0016008400180070afa17ec72f81ac802b001c2de401189523e7c26b84650a8500360088ac48017000400680270046191400a80030002001c012801700560c6c2de84c903ce1e8c3ae801f024215fc1c98b8900c2028c00590e102a900ae00a86cc804f008c0008007004e00a60008561137a1ae4096862901dd009e2de8f2b011d00362b08643002a001c00680f1000e1272005c37f001500966a4821701420b442594023802a2b12010c007001b1fd400640158002001c00882b7002a158424f8375010e1c7200fc27302c900562de8ff3011d00460008011098a0ce2008c007018200042de8ff3033e112a005c0d109650006003800108c62dea003c003002a004400581eb003e001a008c0010012005415b812a8017000c00a8011001619140df801f01c605446a082690ac6130c1f3816107760aac254806109ad007e0df80e302a209a42b183b507cd005e322820a802b2b140608003002e07ac25880070222002c7e1801f00da2e145798b7116fa2d3452f8b1d0046005431985e7170643741f38ab7074e26fa00bc00104ba2dea009c001001f03cc5bd400980020022006c9ab004a297a001c00f000600344bf8333144d003e007800315c1003e009800f001a000c01884eb1a822b3a009c25d0019003e000800315c900360018af2800b2dfc31981b1170629ec0068b7c800700140018b6e8013002452a400589ea0012006c55d08d500165c28003800600141998a4f09ea) (ReplayFast.packedGroup 3 0x1d84000801b00060072000c00906e20014005801111f60e9c07d82d5003237f4009802303b6000400790fd056200342bd874b0dd6001c30b8e2880230014000801903e9002e00c800103ee00160048001000a11c40108371002212440054005800a002424c8536800b122c0028009092214da006c001003d001e6fe8361001900160028001000e00942da40058002127c69e80091cbe0dc40eb8023002e0e9c0d5800f000a15545d080ed084e0be46fe4007804e000647d800700020dc41db810b1c5a0dc41db849f002a070c0964027893e3e4a001c4dd0005009632080908047))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27838 : (runProg 6 (evenMask 217) (s27838,get4 s27838 0) p27838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h52 h63 h64 h66 h75 h81 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s27838 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4356,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,(R (R Z5310 u120 120) u124 124),Z935,Z935⟩,⟨Z1893,Z6869,Z1893,Z1893⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R Z295 u66 66),(R Z4749 u124 124),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1101,(R Z5486 u124 124),Z1101,Z1101⟩,⟨Z2044,Z7139,Z2044,Z2044⟩,Z3385⟩,⟨⟨Z452,(R Z4914 u112 112),Z452,Z452⟩,⟨Z1322,(R Z5734 u112 112),Z1322,Z1322⟩,⟨Z2310,Z7405,Z2310,Z2310⟩,Z3610⟩,⟨⟨Z653,Z5138,Z653,Z653⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5870 u63 63) u120 120) u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7677,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3876⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z4488 u100 100) u112 112),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z971,(R Z5358 u100 100),Z971,Z971⟩,⟨Z1922,Z6895,Z1922,Z1922⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z321 71),(R Z4787 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5549 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R Z7221 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3445⟩,⟨⟨(R Z491 u66 66),(R Z4950 u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5759 u124 124),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u62 Z2358 62),(R Z7472 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3671⟩,⟨⟨(R u7 Z710 7),(R Z5180 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z6683 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z7725 u52 52),Z2655,Z2655⟩,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4576,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1006,(R Z5390 u112 112),Z1006,Z1006⟩,⟨(R (R Z1975 u110 110) u118 118),Z6931,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4846 u100 100) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R Z5661 u100 100) u124 124),Z1182,Z1182⟩,⟨(R u44 Z2194 44),(R Z7266 u75 75),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3501⟩,⟨⟨(R u28 Z554 28),Z5015,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1464,(R (R Z5800 u112 112) u124 124),Z1464,Z1464⟩,⟨(R (R Z2450 u112 112) u127 127),Z7572,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3775⟩,⟨⟨(R Z779 u32 32),Z5229,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z6759 u75 75),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2719,(R Z7817 u52 52),Z2719,Z2719⟩,Z4172⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4670 u63 63) u112 112) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R Z5443 u100 100),Z1058,Z1058⟩,⟨(R u71 Z2013 71),Z7021,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3326⟩,⟨⟨(R u71 Z370 71),(R (R Z4882 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2249 44),Z7314,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3548⟩,⟨⟨Z620,Z5088,Z620,Z620⟩,⟨(R u62 Z1519 62),(R (R (R Z5842 u63 63) u112 112) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u121 Z2535 121),Z7622,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3826⟩,⟨⟨Z879,(R Z5275 u124 124),Z879,Z879⟩,⟨(R Z1814 u100 100),(R Z6827 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 Z2780 62),(R Z7852 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4364 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z942,Z5318,Z942,Z942⟩,⟨Z1899,(R Z6881 u52 52),Z1899,Z1899⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z304 7),(R (R Z4767 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,(R (R (R Z5493 u63 63) u112 112) u127 127),Z1108,Z1108⟩,⟨Z2055,Z7164,Z2055,Z2055⟩,Z3412⟩,⟨⟨Z469,Z4921,Z469,Z469⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5740 u120 120),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2332,Z7436,Z2332,Z2332⟩,Z3632⟩,⟨⟨Z677,(R Z5145 u120 120),Z677,Z677⟩,⟨Z1659,Z6007,Z1659,Z1659⟩,⟨Z2613,Z7698,Z2613,Z2613⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4508 u100 100) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R Z5366 u112 112),Z976,Z976⟩,⟨Z1928,Z6900,Z1928,Z1928⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z326 71),(R Z4801 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R Z5565 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R Z7233 u75 75),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3451⟩,⟨⟨Z514,(R Z4993 u100 100),Z514,Z514⟩,⟨(R u28 Z1398 28),(R Z5768 u112 112),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2365 62),(R Z7481 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3690⟩,⟨⟨(R u7 Z719 7),(R (R Z5190 u120 120) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,Z6726,Z1723,Z1723⟩,⟨Z2659,Z7776,Z2659,Z2659⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨Z162,(R Z4595 u112 112),Z162,Z162⟩,⟨Z1015,(R Z5398 u112 112),Z1015,Z1015⟩,⟨(R u7 Z1984 7),Z6943,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z342 7),Z4853,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u32 32),(R Z5666 u100 100),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2226,(R Z7272 u75 75),Z2226,Z2226⟩,Z3509⟩,⟨⟨(R u28 Z560 28),(R Z5036 u112 112),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1484,(R (R Z5813 u63 63) u127 127),Z1484,Z1484⟩,⟨(R u44 Z2459 44),(R Z7586 u52 52),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3782⟩,⟨⟨(R u96 Z790 96),(R Z5248 u100 100),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1773,Z6788,Z1773,Z1773⟩,⟨Z2744,Z7824,Z2744,Z2744⟩,(R Z4181 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4704 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1075 u81 81),(R (R Z5447 u100 100) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u71 Z2021 71),(R Z7038 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3353⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4888 u63 63) u112 112) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2253 44),Z7337,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3568⟩,⟨⟨Z629,Z5098,Z629,Z629⟩,⟨(R Z1574 u32 32),(R (R Z5848 u112 112) u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2547 121),Z7636,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3830⟩,⟨⟨Z901,(R Z5290 u124 124),Z901,Z901⟩,⟨Z1819,Z6834,Z1819,Z1819⟩,(R u62 Z2787 62),(R Z4306 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4416 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z5334,Z952,Z952⟩,⟨Z1905,Z6886,Z1905,Z1905⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R u7 Z312 7),(R Z4772 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5507 u63 63) u120 120) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7191 u75 75),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3422⟩,⟨⟨Z476,Z4933,Z476,Z476⟩,⟨(R u28 Z1349 28),(R Z5745 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7455,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3645⟩,⟨⟨Z689,(R Z5150 u112 112),Z689,Z689⟩,⟨(R u1 Z1675 1),Z6245,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2643,Z7712,Z2643,Z2643⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4528 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z984 28),(R (R Z5372 u63 63) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1949,(R Z6910 u75 75),Z1949,Z1949⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z330 71),(R (R Z4812 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5582 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2161,(R Z7241 u75 75),Z2161,Z2161⟩,Z3471⟩,⟨⟨Z519,(R (R (R Z5001 u63 63) u100 100) u127 127),Z519,Z519⟩,⟨(R u28 Z1408 28),(R (R (R Z5773 u63 63) u112 112) u127 127),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2403,Z7506,Z2403,Z2403⟩,Z3696⟩,⟨⟨(R u7 Z725 7),Z5197,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,Z6743,Z1735,Z1735⟩,⟨Z2665,Z7798,Z2665,Z2665⟩,Z4064⟩⟩,⟨⟨⟨Z166,(R (R Z4619 u63 63) u127 127),Z166,Z166⟩,⟨(R Z1021 u92 92),(R Z5405 u120 120),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1992 7),Z6966,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z362 71),Z4862,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1210 96),(R Z5672 u100 100),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z7278 u75 75),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z3522⟩,⟨⟨(R u44 (R u28 Z566 28) 44),(R Z5052 u124 124),(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5821 u112 112) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u44 Z2472 44),Z7605,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3803⟩,⟨⟨(R u96 Z801 96),(R (R Z5256 u100 100) u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1787,Z6809,Z1787,Z1787⟩,⟨Z2764,Z7831,Z2764,Z2764⟩,Z4192⟩⟩,⟨⟨⟨Z268,(R (R Z4724 u120 120) u124 124),Z268,Z268⟩,⟨Z1079,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1079,Z1079⟩,⟨Z2030,Z7076,Z2030,Z2030⟩,Z3372⟩,⟨⟨(R u65 Z421 65),(R Z4899 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5706 u63 63) u100 100) u120 120) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2257 44),Z7376,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3583⟩,⟨⟨Z641,(R (R Z5114 u63 63) u127 127),Z641,Z641⟩,⟨(R Z1579 u63 63),(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2570,(R Z7665 u52 52),Z2570,Z2570⟩,Z3841⟩,⟨⟨(R (R Z911 u66 66) u81 81),(R (R (R Z5297 u63 63) u112 112) u127 127),(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z1825,Z6850,Z1825,Z1825⟩,Z2825,(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4474 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u81 81),(R Z5353 u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1914,Z6890,Z1914,Z1914⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z317 7),Z4780,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R Z5525 u100 100) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z7197 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3428⟩,⟨⟨Z485,(R Z4940 u100 100),Z485,Z485⟩,⟨Z1385,(R (R Z5750 u120 120) u124 124),Z1385,Z1385⟩,⟨(R Z2347 u125 125),(R Z7466 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3661⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5158 u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),Z6469,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2648,Z7718,Z2648,Z2648⟩,Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4560,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,(R (R Z5381 u63 63) u127 127),Z999,Z999⟩,⟨Z1963,(R Z6916 u75 75),Z1963,Z1963⟩,(R u57 Z3022 57)⟩,⟨⟨Z334,(R (R Z4842 u100 100) u112 112),Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z5655 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7258 u75 75),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3491⟩,⟨⟨(R u28 Z549 28),(R Z5005 u112 112),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5785 u63 63) u127 127),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2438,Z7536,Z2438,Z2438⟩,Z3739⟩,⟨⟨(R u71 Z745 71),(R Z5206 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,(R Z6755 u75 75),Z1755,Z1755⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z7806 u52 52),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z4128⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4642 u124 124),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1046,(R (R Z5411 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z6987,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3319⟩,⟨⟨(R u71 Z366 71),(R Z4874 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1222 96),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u44 Z2243 44),(R Z7286 u75 75),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3534⟩,⟨⟨(R (R (R Z596 u75 75) u92 92) u108 108),Z5069,(R (R (R Z596 u75 75) u92 92) u108 108),(R (R (R Z596 u75 75) u92 92) u108 108)⟩,⟨(R u62 Z1507 62),(R Z5833 u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2515 57),(R Z7616 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3821⟩,⟨⟨(R u1 Z823 1),Z5264,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1802,Z6813,Z1802,Z1802⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7842 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨Z288,Z4735,Z288,Z288⟩,⟨Z1086,(R Z5471 u124 124),Z1086,Z1086⟩,⟨Z2036,Z7101,Z2036,Z2036⟩,Z3378⟩,⟨⟨(R Z436 u75 75),(R (R (R Z4903 u63 63) u124 124) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u28 Z1299 28),Z5717,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u44 Z2261 44),Z7383,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3596⟩,⟨⟨Z649,(R Z5132 u100 100),Z649,Z649⟩,⟨(R u96 Z1584 96),(R (R Z5860 u120 120) u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2585,Z7672,Z2585,Z2585⟩,Z3868⟩,⟨⟨(R Z916 u66 66),(R Z5305 u124 124),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u44 Z1833 44),Z6858,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z2850 u63 63),(R Z4342 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4358 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z938,(R (R (R Z5311 u63 63) u120 120) u127 127),Z938,Z938⟩,⟨Z1894,(R Z6872 u52 52),Z1894,Z1894⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R Z296 u66 66),(R Z4756 u100 100),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1102,(R (R Z5487 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2047,Z7144,Z2047,Z2047⟩,Z3386⟩,⟨⟨Z459,Z4917,Z459,Z459⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5735 u112 112) u120 120),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2313,Z7408,Z2313,Z2313⟩,Z3611⟩,⟨⟨Z654,(R Z5141 u112 112),Z654,Z654⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R Z5871 u63 63) u124 124) u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2610 u122 122),Z7679,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4500 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z972 28),(R (R Z5360 u100 100) u120 120),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1923,Z6896,Z1923,Z1923⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z322 71),(R Z4792 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5550 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z7222 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3446⟩,⟨⟨Z499,(R (R Z4951 u63 63) u127 127),Z499,Z499⟩,⟨(R (R Z1392 u75 75) u92 92),Z5762,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u62 Z2360 62),Z7473,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3675⟩,⟨⟨(R u7 Z713 7),(R (R Z5182 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z6713,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z7732 u52 52),Z2656,Z2656⟩,(R Z4024 u112 112)⟩⟩,⟨⟨⟨Z156,(R Z4584 u124 124),Z156,Z156⟩,⟨Z1008,(R Z5395 u124 124),Z1008,Z1008⟩,⟨(R (R Z1976 u110 110) u118 118),Z6935,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4847 u100 100) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1195,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1195,Z1195⟩,⟨(R u44 Z2196 44),(R Z7267 u75 75),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3503⟩,⟨⟨(R u44 Z555 44),(R Z5019 u124 124),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1469,(R (R (R Z5801 u63 63) u112 112) u127 127),Z1469,Z1469⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7576 u52 52),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3776⟩,⟨⟨Z780,(R Z5233 u124 124),Z780,Z780⟩,⟨Z1765,(R (R Z6762 u52 52) u75 75),Z1765,Z1765⟩,⟨Z2735,Z7818,Z2735,Z2735⟩,Z4176⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4672 u63 63) u112 112) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u81 81),(R Z5444 u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u71 Z2016 71),Z7028,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3328⟩,⟨⟨Z386,(R Z4883 u112 112),Z386,Z386⟩,⟨(R u57 Z1242 57),(R (R Z5696 u100 100) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2250 44),Z7326,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3550⟩,⟨⟨Z621,(R Z5090 u100 100),Z621,Z621⟩,⟨(R u62 Z1520 62),(R (R Z5845 u112 112) u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2538 121),Z7624,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3827⟩,⟨⟨Z882,(R (R Z5276 u63 63) u127 127),Z882,Z882⟩,⟨(R Z1815 u100 100),Z6831,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u62 Z2781 62),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4366 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R Z5320 u112 112),Z943,Z943⟩,⟨Z1900,(R Z6883 u52 52),Z1900,Z1900⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z305 7),Z4768,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,(R (R Z5498 u63 63) u127 127),Z1114,Z1114⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z7165 u52 52),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3413⟩,⟨⟨Z470,Z4923,Z470,Z470⟩,⟨Z1341,(R Z5741 u124 124),Z1341,Z1341⟩,⟨Z2334,Z7437,Z2334,Z2334⟩,Z3635⟩,⟨⟨Z679,(R Z5146 u124 124),Z679,Z679⟩,⟨(R u1 Z1663 1),Z6029,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z7699,Z2632,Z2632⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z978 28),Z5367,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1931,(R Z6902 u75 75),Z1931,Z1931⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z327 71),Z4802,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z5570 u112 112) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R Z7237 u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3458⟩,⟨⟨Z515,(R Z4994 u100 100),Z515,Z515⟩,⟨(R u28 Z1402 28),(R Z5769 u112 112),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u62 Z2367 62),(R Z7488 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3691⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5192 u63 63) u124 124) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R Z6729 u52 52),Z1724,Z1724⟩,⟨Z2660,Z7777,Z2660,Z2660⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨Z163,(R Z4596 u112 112),Z163,Z163⟩,⟨(R Z1017 u92 92),(R (R Z5400 u112 112) u120 120),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1986 7),Z6945,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z343 7),(R Z4856 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u32 32),(R Z5668 u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2232,(R Z7273 u75 75),Z2232,Z2232⟩,Z3517⟩,⟨⟨(R u44 (R u28 Z562 28) 44),(R (R Z5040 u112 112) u124 124),(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨Z1485,(R (R (R Z5815 u63 63) u120 120) u127 127),Z1485,Z1485⟩,⟨(R u44 Z2461 44),Z7599,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3783⟩,⟨⟨Z795,(R Z5249 u100 100),Z795,Z795⟩,⟨Z1776,(R Z6791 u52 52),Z1776,Z1776⟩,⟨Z2757,(R Z7825 u52 52),Z2757,Z2757⟩,(R Z4183 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4716 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R Z5449 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z7047 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3355⟩,⟨⟨(R u1 Z398 1),(R Z4891 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R (R Z5703 u100 100) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2254 44),Z7346,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3570⟩,⟨⟨Z631,(R (R Z5101 u63 63) u127 127),Z631,Z631⟩,⟨(R (R Z1576 u32 32) u63 63),(R (R (R Z5849 u63 63) u112 112) u127 127),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R u121 Z2550 121),Z7637,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3833⟩,⟨⟨Z903,(R Z5294 u112 112),Z903,Z903⟩,⟨(R u44 Z1820 44),(R Z6837 u52 52),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u62 Z2789 62),(R Z4308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4420 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z961,(R Z5338 u124 124),Z961,Z961⟩,⟨Z1908,Z6887,Z1908,Z1908⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨(R u7 Z314 7),Z4773,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5508 u63 63) u124 124) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z7194 u75 75),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3424⟩,⟨⟨Z478,(R Z4935 u124 124),Z478,Z478⟩,⟨(R u28 Z1350 28),(R (R Z5746 u63 63) u127 127),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7461,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3647⟩,⟨⟨(R Z699 u94 94),Z5151,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),Z6281,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z7713,Z2645,Z2645⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4548 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z987 28),Z5373,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1950,(R Z6911 u75 75),Z1950,Z1950⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z331 71),(R Z4839 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z5583 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,(R Z7242 u75 75),Z2171,Z2171⟩,Z3472⟩,⟨⟨Z546,Z5002,Z546,Z546⟩,⟨(R u28 Z1409 28),(R Z5777 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2408,Z7516,Z2408,Z2408⟩,Z3710⟩,⟨⟨(R u71 Z733 71),(R Z5201 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,(R Z6746 u52 52),Z1743,Z1743⟩,⟨Z2696,(R Z7801 u52 52),Z2696,Z2696⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨Z184,(R (R Z4620 u63 63) u127 127),Z184,Z184⟩,⟨(R Z1022 u92 92),(R Z5406 u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1993 7),Z6976,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4866 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1213 96),(R (R Z5673 u100 100) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z7282 u75 75),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z3524⟩,⟨⟨Z583,(R (R Z5054 u120 120) u124 124),Z583,Z583⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5822 u63 63) u112 112) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2507,Z7606,Z2507,Z2507⟩,Z3805⟩,⟨⟨(R Z806 u112 112),(R (R (R Z5257 u63 63) u100 100) u127 127),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1788,Z6810,Z1788,Z1788⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7832 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4200⟩⟩,⟨⟨⟨Z269,(R (R (R Z4730 u63 63) u124 124) u127 127),Z269,Z269⟩,⟨Z1081,(R Z5457 u112 112),Z1081,Z1081⟩,⟨Z2032,Z7083,Z2032,Z2032⟩,Z3373⟩,⟨⟨(R u65 Z422 65),(R (R Z4900 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u81 81),(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u44 Z2258 44),Z7377,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3585⟩,⟨⟨Z644,(R Z5127 u100 100),Z644,Z644⟩,⟨(R u96 Z1580 96),(R Z5854 u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2581 u52 52),Z7667,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3854⟩,⟨⟨(R (R Z913 u66 66) u81 81),(R Z5300 u120 120),(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨(R u44 Z1827 44),Z6851,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2826,(R Z4324 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4476 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z968,(R Z5354 u100 100),Z968,Z968⟩,⟨Z1919,Z6892,Z1919,Z1919⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z318 71),(R Z4781 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R Z5530 u100 100) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R (R Z7200 u52 52) u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3430⟩,⟨⟨(R Z487 u66 66),Z4941,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R (R Z5751 u63 63) u120 120) u127 127),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u62 Z2351 62),Z7467,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3663⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5175 u112 112) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z6471,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z7721 u52 52),Z2649,Z2649⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4562 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1000,(R Z5383 u112 112),Z1000,Z1000⟩,⟨(R (R Z1971 u110 110) u118 118),Z6920,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z335 7),(R Z4843 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5658 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7259 u75 75),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3495⟩,⟨⟨Z551,(R Z5010 u124 124),Z551,Z551⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5786 u120 120) u124 124),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2440,Z7543,Z2440,Z2440⟩,Z3756⟩,⟨⟨(R u71 Z746 71),(R (R Z5207 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z6756 u75 75),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R (R Z2716 u100 100) u124 124),(R Z7810 u52 52),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z4132⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4644 u124 124),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z1047,(R Z5413 u124 124),Z1047,Z1047⟩,⟨(R u71 Z2007 71),Z7003,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3321⟩,⟨⟨(R u71 Z367 71),(R (R Z4875 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1225 96),(R (R Z5687 u100 100) u112 112),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u44 Z2245 44),(R (R Z7292 u52 52) u75 75),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3545⟩,⟨⟨(R (R (R Z597 u75 75) u92 92) u108 108),(R Z5071 u124 124),(R (R (R Z597 u75 75) u92 92) u108 108),(R (R (R Z597 u75 75) u92 92) u108 108)⟩,⟨(R u62 Z1509 62),(R (R (R Z5836 u63 63) u120 120) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2516 57),Z7618,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3823⟩,⟨⟨Z864,(R Z5265 u120 120),Z864,Z864⟩,⟨Z1805,(R Z6816 u52 52),Z1805,Z1805⟩,⟨(R Z2771 u125 125),(R Z7846 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,Z4736,Z289,Z289⟩,⟨Z1087,(R (R Z5472 u63 63) u127 127),Z1087,Z1087⟩,⟨Z2038,Z7102,Z2038,Z2038⟩,Z3380⟩,⟨⟨Z440,Z4906,Z440,Z440⟩,⟨(R u28 Z1300 28),(R Z5725 u112 112),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u44 Z2262 44),(R Z7386 u52 52),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3606⟩,⟨⟨Z650,(R Z5134 u100 100),Z650,Z650⟩,⟨(R u96 Z1585 96),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2586 u52 52),Z7673,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3873⟩,⟨⟨Z917,(R Z5307 u120 120),Z917,Z917⟩,⟨(R u44 Z1836 44),(R Z6861 u52 52),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2851 u63 63),(R Z4344 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4360 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,(R (R (R Z5312 u63 63) u124 124) u127 127),Z940,Z940⟩,⟨Z1895,Z6875,Z1895,Z1895⟩,(R Z2874 u120 120)⟩,⟨⟨(R Z298 u66 66),(R Z4761 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1103,(R Z5489 u112 112),Z1103,Z1103⟩,⟨Z2052,Z7157,Z2052,Z2052⟩,Z3388⟩,⟨⟨Z461,(R Z4919 u124 124),Z461,Z461⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5736 u112 112) u124 124),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2316,Z7417,Z2316,Z2316⟩,Z3613⟩,⟨⟨Z657,Z5142,Z657,Z657⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7680 u52 52),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4504 u100 100) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R (R Z5361 u100 100) u124 124),Z973,Z973⟩,⟨Z1924,Z6898,Z1924,Z1924⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z324 71),(R Z4797 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R Z5558 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z7227 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3447⟩,⟨⟨Z500,(R Z4977 u124 124),Z500,Z500⟩,⟨(R u28 Z1396 28),(R Z5766 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 Z2362 62),Z7474,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3677⟩,⟨⟨(R u7 Z714 7),(R (R Z5186 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z6723,Z1706,Z1706⟩,⟨Z2657,Z7769,Z2657,Z2657⟩,Z4028⟩⟩,⟨⟨⟨Z160,(R (R Z4588 u63 63) u127 127),Z160,Z160⟩,⟨Z1009,(R (R Z5396 u63 63) u127 127),Z1009,Z1009⟩,⟨Z1977,Z6939,Z1977,Z1977⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4848 u63 63) u100 100) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u32 32),(R Z5663 u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u44 Z2198 44),(R (R Z7270 u52 52) u75 75),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3505⟩,⟨⟨(R u44 (R u28 Z556 28) 44),(R Z5029 u112 112),(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨Z1470,(R (R Z5806 u63 63) u127 127),Z1470,Z1470⟩,⟨(R (R Z2452 u112 112) u127 127),Z7582,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3778⟩,⟨⟨(R Z783 u32 32),(R (R Z5234 u63 63) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1768,Z6773,Z1768,Z1768⟩,⟨Z2740,(R Z7821 u52 52),Z2740,Z2740⟩,(R Z4179 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4680,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u81 81),(R Z5445 u100 100),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u71 Z2018 71),(R Z7029 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3335⟩,⟨⟨Z387,(R (R Z4886 u112 112) u120 120),Z387,Z387⟩,⟨(R u57 Z1248 57),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2251 44),Z7327,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3564⟩,⟨⟨Z623,Z5091,Z623,Z623⟩,⟨Z1553,(R (R (R Z5846 u63 63) u112 112) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z7625 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3828⟩,⟨⟨Z885,(R Z5283 u124 124),Z885,Z885⟩,⟨(R Z1816 u100 100),Z6832,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u62 Z2783 62),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4376 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z948,(R Z5325 u124 124),Z948,Z948⟩,⟨Z1902,(R Z6884 u75 75),Z1902,Z1902⟩,Z2888⟩,⟨⟨(R u7 Z306 7),Z4769,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),(R (R Z5502 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7170 u52 52),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3415⟩,⟨⟨Z472,(R Z4925 u100 100),Z472,Z472⟩,⟨(R u28 Z1346 28),Z5743,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2336,Z7438,Z2336,Z2336⟩,Z3642⟩,⟨⟨Z680,(R (R Z5147 u63 63) u127 127),Z680,Z680⟩,⟨(R u1 Z1666 1),Z6031,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),Z7705,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4512 u63 63) u100 100) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z981 28),(R Z5370 u120 120),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1937,(R Z6906 u75 75),Z1937,Z1937⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z328 71),(R Z4806 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5571 u63 63) u112 112) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z7239 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3469⟩,⟨⟨Z517,(R (R Z4995 u100 100) u112 112),Z517,Z517⟩,⟨(R u28 Z1403 28),(R Z5770 u112 112),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2368 62),Z7495,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3692⟩,⟨⟨(R u7 Z722 7),Z5194,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z6731 u75 75),Z1726,Z1726⟩,⟨Z2661,Z7788,Z2661,Z2661⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z164,(R Z4616 u124 124),Z164,Z164⟩,⟨(R Z1018 u92 92),(R (R Z5401 u112 112) u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1987 7),Z6956,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z344 7),(R Z4857 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1208 u32 32),(R (R Z5670 u100 100) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2236 u108 108),(R (R Z7276 u52 52) u75 75),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3519⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5041 u63 63) u112 112) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1487,(R (R (R Z5816 u63 63) u124 124) u127 127),Z1487,Z1487⟩,⟨Z2463,Z7600,Z2463,Z2463⟩,Z3784⟩,⟨⟨(R u96 Z796 96),(R (R Z5251 u100 100) u112 112),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1777,Z6800,Z1777,Z1777⟩,⟨Z2758,Z7826,Z2758,Z2758⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z4720 u63 63) u127 127),Z247,Z247⟩,⟨Z1077,(R Z5450 u100 100),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z7048 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3357⟩,⟨⟨(R u1 Z405 1),(R Z4892 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1274 121),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2255 44),Z7347,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3581⟩,⟨⟨Z632,Z5111,Z632,Z632⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R (R Z5850 u112 112) u120 120) u124 124),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R Z2556 u81 81),Z7654,(R Z2556 u81 81),(R Z2556 u81 81)⟩,Z3837⟩,⟨⟨Z905,(R (R Z5295 u112 112) u120 120),Z905,Z905⟩,⟨Z1822,Z6848,Z1822,Z1822⟩,(R u62 Z2790 62),(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4469 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u81 81),(R (R Z5339 u63 63) u127 127),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1909,Z6888,Z1909,Z1909⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 Z315 7),(R Z4777 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5522 u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z7195 u75 75),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3425⟩,⟨⟨Z479,(R (R Z4936 u63 63) u127 127),Z479,Z479⟩,⟨Z1358,(R Z5747 u120 120),Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u125 125),Z7463,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3649⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5155 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1692 65),(R Z6395 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z7715,Z2646,Z2646⟩,Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4554,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z993 u52 52),(R Z5375 u112 112),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1951,(R Z6912 u75 75),Z1951,Z1951⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z332 71),(R Z4840 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5584 u120 120) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7243 u75 75),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3473⟩,⟨⟨Z547,Z5003,Z547,Z547⟩,⟨(R u28 Z1410 28),(R (R Z5778 u63 63) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2412,(R Z7520 u52 52),Z2412,Z2412⟩,Z3733⟩,⟨⟨(R u71 Z739 71),Z5202,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,Z6747,Z1744,Z1744⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7802,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4624 u112 112),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1023,(R (R Z5407 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z6985,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3317⟩,⟨⟨(R u71 Z364 71),(R (R Z4867 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1219 96),(R (R Z5678 u100 100) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z7284 u75 75),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,Z3528⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R (R Z5056 u63 63) u124 124) u127 127),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5826 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z7607,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3806⟩,⟨⟨(R u1 Z814 1),(R Z5261 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,Z6811,Z1790,Z1790⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7835 u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨Z270,(R (R (R Z4732 u63 63) u124 124) u127 127),Z270,Z270⟩,⟨Z1082,Z5460,Z1082,Z1082⟩,⟨Z2033,(R Z7093 u52 52),Z2033,Z2033⟩,Z3375⟩,⟨⟨(R u65 Z430 65),(R (R Z4901 u120 120) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R Z5710 u112 112),Z1288,Z1288⟩,⟨(R u44 Z2259 44),Z7378,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3586⟩,⟨⟨Z646,(R Z5128 u100 100),Z646,Z646⟩,⟨(R u96 Z1581 96),(R Z5858 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2582 u52 52),Z7668,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3861⟩,⟨⟨(R (R Z914 u66 66) u81 81),(R Z5301 u124 124),(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨(R u44 Z1829 44),Z6856,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2831,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4478 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u81 81),(R Z5355 u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1920,Z6893,Z1920,Z1920⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z319 71),(R Z4782 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),(R Z7203 u75 75),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3441⟩,⟨⟨(R Z488 u66 66),(R Z4945 u112 112),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R Z1389 u92 92),(R (R (R Z5752 u63 63) u124 124) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2354 62),Z7468,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3665⟩,⟨⟨Z705,(R (R Z5176 u112 112) u124 124),Z705,Z705⟩,⟨(R u65 Z1700 65),Z6473,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z7722,Z2651,Z2651⟩,(R Z4004 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4564 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,(R Z5388 u124 124),Z1002,Z1002⟩,⟨(R Z1973 u118 118),Z6926,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z336 7),(R Z4844 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5659 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7264 u75 75),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3498⟩,⟨⟨(R u28 Z552 28),(R (R Z5011 u63 63) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1447,(R (R (R Z5788 u63 63) u124 124) u127 127),Z1447,Z1447⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7559 u52 52),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3757⟩,⟨⟨(R u71 Z751 71),(R Z5220 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z6757 u75 75),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z7811,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,Z4148⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4648 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R (R Z5414 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z7009,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3322⟩,⟨⟨(R u71 Z368 71),(R Z4876 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1231 u120 120),(R (R Z5689 u100 100) u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u44 Z2247 44),Z7300,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3546⟩,⟨⟨Z599,(R Z5076 u100 100),Z599,Z599⟩,⟨(R u62 Z1510 62),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2518 57),Z7620,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3824⟩,⟨⟨Z875,(R Z5266 u124 124),Z875,Z875⟩,⟨Z1808,Z6823,Z1808,Z1808⟩,⟨(R u62 Z2774 62),Z7847,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4254⟩⟩,⟨⟨⟨Z293,(R Z4739 u100 100),Z293,Z293⟩,⟨Z1088,(R Z5474 u112 112),Z1088,Z1088⟩,⟨Z2041,Z7112,Z2041,Z2041⟩,Z3382⟩,⟨⟨Z446,(R Z4909 u100 100),Z446,Z446⟩,⟨(R u28 Z1302 28),(R Z5730 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2295,(R Z7390 u52 52),Z2295,Z2295⟩,Z3608⟩,⟨⟨Z651,(R (R Z5136 u100 100) u124 124),Z651,Z651⟩,⟨(R Z1605 u127 127),(R (R (R Z5868 u63 63) u124 124) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2602,Z7675,Z2602,Z2602⟩,Z3874⟩,⟨⟨Z924,(R Z5308 u124 124),Z924,Z924⟩,⟨Z1871,Z6864,Z1871,Z1871⟩,Z2863,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4362 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z941,(R Z5315 u100 100),Z941,Z941⟩,⟨Z1897,(R Z6876 u52 52),Z1897,Z1897⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u7 Z302 7),(R Z4766 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1105,(R (R Z5492 u112 112) u124 124),Z1105,Z1105⟩,⟨Z2053,Z7158,Z2053,Z2053⟩,Z3390⟩,⟨⟨Z467,(R (R Z4920 u63 63) u127 127),Z467,Z467⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5737 u63 63) u112 112) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2318,Z7428,Z2318,Z2318⟩,Z3620⟩,⟨⟨Z663,Z5144,Z663,Z663⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6005,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7687 u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4506 u100 100) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z975 28),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1925,(R Z6899 u52 52),Z1925,Z1925⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z325 71),(R (R Z4798 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5564 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),(R Z7232 u75 75),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3449⟩,⟨⟨Z503,(R Z4991 u100 100),Z503,Z503⟩,⟨(R u28 Z1397 28),(R (R Z5767 u63 63) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2364 62),Z7480,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3689⟩,⟨⟨(R u7 Z716 7),(R (R Z5189 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z6725,Z1712,Z1712⟩,⟨Z2658,Z7771,Z2658,Z2658⟩,Z4036⟩⟩,⟨⟨⟨Z161,(R Z4594 u112 112),Z161,Z161⟩,⟨Z1012,(R Z5397 u112 112),Z1012,Z1012⟩,⟨(R u7 Z1981 7),Z6940,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨(R u7 Z341 7),(R Z4852 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1205,(R (R Z5665 u100 100) u112 112),Z1205,Z1205⟩,⟨Z2207,(R Z7271 u75 75),Z2207,Z2207⟩,Z3506⟩,⟨⟨(R u28 Z558 28),(R Z5034 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1472,(R (R Z5810 u63 63) u127 127),Z1472,Z1472⟩,⟨(R Z2453 u127 127),Z7583,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3780⟩,⟨⟨(R u96 Z787 96),(R Z5247 u100 100),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1771,Z6787,Z1771,Z1771⟩,⟨Z2741,Z7822,Z2741,Z2741⟩,(R Z4180 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4688 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1074 u81 81),(R Z5446 u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u71 Z2019 71),(R Z7036 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351⟩,⟨⟨(R u1 Z389 1),(R (R Z4887 u112 112) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R (R Z5700 u100 100) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2252 44),(R Z7330 u52 52),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3566⟩,⟨⟨Z625,Z5096,Z625,Z625⟩,⟨Z1565,(R (R Z5847 u112 112) u120 120),Z1565,Z1565⟩,⟨(R u121 Z2544 121),(R Z7632 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3829⟩,⟨⟨Z887,(R (R Z5284 u63 63) u127 127),Z887,Z887⟩,⟨Z1817,Z6833,Z1817,Z1817⟩,(R u62 Z2786 62),Z4300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4408,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,(R (R Z5326 u63 63) u127 127),Z950,Z950⟩,⟨Z1903,Z6885,Z1903,Z1903⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R u7 Z309 7),Z4770,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5505 u63 63) u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7182 u75 75),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3418⟩,⟨⟨Z473,(R Z4930 u112 112),Z473,Z473⟩,⟨(R u28 Z1347 28),(R Z5744 u120 120),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2339,Z7454,Z2339,Z2339⟩,Z3644⟩,⟨⟨Z683,Z5148,Z683,Z683⟩,⟨(R u1 Z1672 1),Z6047,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2642,Z7707,Z2642,Z2642⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R Z5371 u124 124),Z982,Z982⟩,⟨Z1945,(R Z6909 u75 75),Z1945,Z1945⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z329 71),Z4809,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R Z5576 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z7240 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3470⟩,⟨⟨Z518,(R (R Z5000 u100 100) u124 124),Z518,Z518⟩,⟨(R u28 Z1404 28),(R (R Z5772 u112 112) u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2402,(R Z7499 u52 52),Z2402,Z2402⟩,Z3694⟩,⟨⟨(R u7 Z723 7),(R Z5196 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z6733,Z1729,Z1729⟩,⟨Z2663,(R Z7789 u52 52),Z2663,Z2663⟩,(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨Z165,(R (R Z4618 u63 63) u127 127),Z165,Z165⟩,⟨(R Z1020 u92 92),(R (R (R Z5402 u63 63) u112 112) u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1990 7),Z6965,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z361 71),(R (R Z4858 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1209,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1209,Z1209⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z7277 u75 75),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,Z3521⟩,⟨⟨(R u44 (R u28 Z565 28) 44),(R Z5045 u124 124),(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨Z1490,(R Z5817 u112 112),Z1490,Z1490⟩,⟨Z2469,(R Z7603 u52 52),Z2469,Z2469⟩,Z3801⟩,⟨⟨(R u96 Z798 96),(R (R Z5255 u100 100) u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1782,(R Z6804 u52 52),Z1782,Z1782⟩,⟨Z2761,(R Z7830 u52 52),Z2761,Z2761⟩,(R (R Z4188 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z4722 u120 120) u124 124),Z267,Z267⟩,⟨Z1078,(R (R Z5452 u100 100) u124 124),Z1078,Z1078⟩,⟨Z2024,Z7062,Z2024,Z2024⟩,Z3359⟩,⟨⟨(R u65 Z418 65),(R (R Z4893 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5705 u100 100) u120 120) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2256 44),Z7364,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3582⟩,⟨⟨Z635,(R Z5113 u124 124),Z635,Z635⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2560,Z7662,Z2560,Z2560⟩,Z3839⟩,⟨⟨Z908,(R (R Z5296 u112 112) u124 124),Z908,Z908⟩,⟨(R u44 Z1823 44),Z6849,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u62 Z2792 62),(R (R Z4312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4472 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u81 81),(R Z5352 u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1911,Z6889,Z1911,Z1911⟩,(R u57 Z2944 57)⟩,⟨⟨(R u7 Z316 7),Z4778,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5523 u100 100),Z1129,Z1129⟩,⟨Z2083,(R Z7196 u75 75),Z2083,Z2083⟩,Z3427⟩,⟨⟨Z482,Z4938,Z482,Z482⟩,⟨Z1378,(R Z5748 u124 124),Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),Z7465,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3651⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5156 u63 63) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z6449,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,Z7717,Z2647,Z2647⟩,Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4556,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z997,(R Z5380 u124 124),Z997,Z997⟩,⟨Z1957,(R (R Z6915 u52 52) u75 75),Z1957,Z1957⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z333 71),(R Z4841 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7247 u75 75),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3489⟩,⟨⟨Z548,Z5004,Z548,Z548⟩,⟨(R u28 Z1414 28),(R Z5784 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2423,Z7533,Z2423,Z2423⟩,Z3737⟩,⟨⟨(R u71 Z740 71),(R Z5205 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,(R Z6749 u75 75),Z1746,Z1746⟩,⟨(R (R Z2714 u120 120) u124 124),Z7803,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4628,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1032,(R Z5410 u124 124),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z6986,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3318⟩,⟨⟨(R u71 Z365 71),(R Z4869 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1220,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1220,Z1220⟩,⟨(R Z2241 u75 75),(R (R Z7285 u52 52) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3531⟩,⟨⟨(R (R (R Z595 u75 75) u92 92) u108 108),(R Z5061 u100 100),(R (R (R Z595 u75 75) u92 92) u108 108),(R (R (R Z595 u75 75) u92 92) u108 108)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5831 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z7613,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3818⟩,⟨⟨(R u1 Z817 1),Z5262,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z6812,Z1791,Z1791⟩,⟨(R (R Z2769 u118 118) u125 125),Z7836,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨Z287,Z4734,Z287,Z287⟩,⟨Z1084,(R Z5466 u112 112),Z1084,Z1084⟩,⟨Z2035,Z7094,Z2035,Z2035⟩,Z3376⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4902 u63 63) u120 120) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1290 28),(R Z5715 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u44 Z2260 44),Z7382,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3589⟩,⟨⟨Z647,(R (R Z5131 u100 100) u112 112),Z647,Z647⟩,⟨(R u96 Z1582 96),(R (R Z5859 u63 63) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2584 u52 52),(R Z7671 u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3866⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R (R Z5302 u63 63) u127 127),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z1831,Z6857,Z1831,Z1831⟩,(R Z2849 u63 63),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4484 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R (R Z5356 u100 100) u112 112),Z970,Z970⟩,⟨Z1921,Z6894,Z1921,Z1921⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z4783 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5544 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),(R Z7209 u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3443⟩,⟨⟨(R Z490 u66 66),Z4947,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5754 u112 112),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u62 Z2356 62),Z7469,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3670⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5177 u63 63) u112 112) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z6681 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z7724,Z2652,Z2652⟩,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4568,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1003,(R (R Z5389 u63 63) u127 127),Z1003,Z1003⟩,⟨(R (R Z1974 u110 110) u118 118),Z6927,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z337 7),(R Z4845 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z5660 u100 100) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,(R Z7265 u75 75),Z2189,Z2189⟩,Z3500⟩,⟨⟨(R u44 Z553 44),(R Z5014 u112 112),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1461,(R Z5794 u124 124),Z1461,Z1461⟩,⟨(R Z2449 u112 112),(R Z7564 u52 52),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3763⟩,⟨⟨Z758,(R (R Z5221 u63 63) u127 127),Z758,Z758⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z6758 u75 75),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z7815 u52 52),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,Z4168⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4668 u112 112) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,(R (R (R Z5417 u63 63) u124 124) u127 127),Z1053,Z1053⟩,⟨(R u71 Z2012 71),Z7017,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3325⟩,⟨⟨(R u71 Z369 71),(R Z4881 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1235,Z1235⟩,⟨(R u44 Z2248 44),Z7301,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3547⟩,⟨⟨Z609,(R (R Z5087 u63 63) u127 127),Z609,Z609⟩,⟨(R u62 Z1518 62),(R (R Z5841 u112 112) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2521 57),(R Z7621 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3825⟩,⟨⟨Z877,(R Z5270 u112 112),Z877,Z877⟩,⟨(R Z1813 u100 100),Z6824,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u62 Z2777 62),(R Z7848 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4256⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4745,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1098,(R (R Z5480 u63 63) u127 127),Z1098,Z1098⟩,⟨Z2042,Z7127,Z2042,Z2042⟩,Z3384⟩,⟨⟨Z450,Z4910,Z450,Z450⟩,⟨Z1313,(R (R Z5731 u63 63) u127 127),Z1313,Z1313⟩,⟨Z2304,(R Z7397 u52 52),Z2304,Z2304⟩,Z3609⟩,⟨⟨Z652,(R (R (R Z5137 u63 63) u100 100) u127 127),Z652,Z652⟩,⟨(R u96 Z1640 96),(R (R Z5869 u120 120) u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7676 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3875⟩,⟨⟨Z926,(R (R Z5309 u63 63) u127 127),Z926,Z926⟩,⟨Z1879,(R Z6867 u52 52),Z1879,Z1879⟩,Z2864,Z4352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27838 ok27838)
