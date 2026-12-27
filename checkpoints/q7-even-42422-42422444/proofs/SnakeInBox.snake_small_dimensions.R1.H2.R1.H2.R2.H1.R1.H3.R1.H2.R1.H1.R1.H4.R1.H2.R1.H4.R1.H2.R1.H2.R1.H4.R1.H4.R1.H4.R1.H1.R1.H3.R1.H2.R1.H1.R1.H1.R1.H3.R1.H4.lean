import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s19638 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15301689444) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 792710503452475400) (lf 127005875298467) (lf 127005875298467)) (lf 1728595) (lf 3547567)) (node (node (lf 6346382602072256233604) (lf 1117012562409111592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 765688908372852748) (lf 11879702695) (lf 11879702695)) (lf 14832803997) (lf 3383707)) (node (node (lf 954848892909928580) (lf 8043744286519220420662) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 828753596807315494) (lf 105015777091735) (lf 105015777091735)) (lf 7584210993) (lf 1116994971498381370)) (node (node (lf 10805829783) (lf 1008918474234003532) (lf 10805829783) (lf 10805829783)) (lf 4362592305) (lf 3178761) (lf 105565196386356))) (node (node (node (lf 1335431) (lf 864776897878818844) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145828) (lf 828750296124751880) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1744981) (lf 3424597)) (node (node (lf 1695889) (lf 8043618180232095678508) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 6125012669280108625942) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15369789635) (lf 14630871130)) (node (node (lf 7896026205551422750854) (lf 864793390553235514) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953542185) (lf 1859763) (lf 119856096477274)) (node (node (lf 123708011454621) (lf 116555749605460) (lf 123708011454621) (lf 123708011454621)) (lf 55531042086981) (lf 3227927) (lf 125356540198966))) (node (node (node (lf 11074183301) (lf 1008900880973791272) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 909823886718533640) (lf 26941055131661) (lf 26941055131661)) (lf 16510542034) (lf 3391845)) (node (node (lf 3288604689) (lf 9150593961442522431532) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 747682206444732442) (lf 12148170915) (lf 12148170915)) (lf 1892455) (lf 918820095219302428)) (node (node (lf 1286173) (lf 9150593969139103825978) (lf 1286173) (lf 1286173)) (lf 1414164371814629418) (lf 16712130743) (lf 136347495776267)) (node (node (lf 12013854883) (lf 1117010363386036310) (lf 12013854883) (lf 12013854883)) (lf 8043708269824413548682) (lf 3309863) (lf 123158187999296))) (node (node (node (lf 1155211) (lf 102262098051112) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 8781316788803793485836) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1558297154224275482) (lf 3482023)) (node (node (lf 12013723795) (lf 1008905280094470196) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 747687702794911780) (lf 101716973625493) (lf 101716973625493)) (lf 1630363545429098570) (lf 9329049640)) (node (node (lf 990879889489084564) (lf 963875880890449984) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115691405495) (lf 2015470) (lf 12482723880)) (node (node (lf 99517413499013) (lf 1035953266137808996) (lf 99517413499013) (lf 99517413499013)) (lf 6375989323) (lf 3506485) (lf 119861129461846)))) (node (node (node (node (lf 155659) (lf 136354877866086) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 747678904554258440) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6107586627) (lf 3211591)) (node (node (lf 7527046286980775231620) (lf 1117015860944044072) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 6789095454835348815892) (lf 12819226795) (lf 12819226795)) (lf 12913153249393756454942) (lf 12080701492)) (node (node (lf 1237015) (lf 9150548930943806783542) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 792726998811541546) (lf 105015642742935) (lf 105015642742935)) (lf 811091) (lf 1116998270033264704)) (node (node (lf 12819095703) (lf 9150621000632472748108) (lf 12819095703) (lf 12819095703)) (lf 106115288670369) (lf 3293449) (lf 119858847760436))) (node (node (node (lf 1335443) (lf 8043744272225569259548) (lf 1335443) (lf 1335443)) (node (lf 58827831861283) (lf 828752495148040200) (lf 58827831861283) (lf 58827831861283)) (lf 1531272257522515988) (lf 3424599)) (node (node (lf 1302663) (lf 864785693971841068) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 6493992586751244533782) (lf 864788446912544912) (lf 864788446912544912)) (lf 1035953273856082082) (lf 15436144742)) (node (node (lf 85232590957989897410068490) (lf 918836586081779770) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 106115288719541) (lf 2007269) (lf 123154631360608)) (node (node (lf 1008911880453079196) (lf 8486484176279750525014) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 12027664488512300269574) (lf 3195163) (lf 105565599039546))) (node (node (node (lf 581639) (lf 98963563118632) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 5903624713299868942348) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 16510541974) (lf 3539301)) (node (node (lf 11879587985) (lf 9150404814656219037748) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 6125057710773940551712) (lf 12282388627) (lf 12282388627)) (lf 16040911075) (lf 1116978478823964700)) (node (node (lf 18143888187405) (lf 9150611983537613340730) (lf 18143888187405) (lf 18143888187405)) (lf 105015911211163) (lf 16577781975) (lf 100066027552796)) (node (node (lf 8338730055520019054755) (lf 1035947768579670106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 981897982089117834) (lf 3162411) (lf 12885819456))) (node (node (node (lf 1155085) (lf 1116998268757737512) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 6051225687487578062860) (lf 1433647) (lf 1433647)) (lf 120960977617050) (lf 3506547)) (node (node (lf 7748434236364146507923) (lf 1116991671688364084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296204436) (lf 6789194542823244169252) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15906676941) (lf 94565113888779)) (node (node (lf 1302559) (lf 1008911877164236864) (lf 1302559) (lf 1302559)) (lf 12953575583) (lf 991345) (lf 14630469672)) (node (node (lf 810742502000967812) (lf 126451354255462) (lf 810742502000967812) (lf 810742502000967812)) (lf 7449862223) (lf 3473719) (lf 14362165334)))) (node (node (node (node (lf 548883) (lf 1008892084880736284) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 747680004065902600) (lf 22542605918217) (lf 22542605918217)) (lf 14295916739) (lf 3342663)) (node (node (lf 253963) (lf 7517061160) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 6493992585651732906004) (lf 16040583343) (lf 16040583343)) (lf 53332690018337) (lf 12214951990)) (node (node (lf 10256777044239291965446) (lf 9150593966940080570422) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 9076626847213796245654) (lf 2023669) (lf 112157702848523)) (node (node (lf 10625612834976808796176) (lf 9150548947436481200212) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 869299194036617376) (lf 3211535) (lf 12080463924))) (node (node (node (lf 872488965) (lf 1026906484464451612) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 792724797103849480) (lf 102815948431523) (lf 102815948431523)) (lf 1098999269653364884) (lf 3440987)) (node (node (lf 1695903) (lf 8265105209906579554348) (lf 1695903) (lf 1695903)) (node (lf 105564995944592) (lf 6494019608349008805910) (lf 105564995944592) (lf 105564995944592)) (lf 195719848542244) (lf 1106032)) (node (node (lf 120407060603027) (lf 954865383100809274) (lf 120407060603027) (lf 120407060603027)) (lf 105565532897460) (lf 8121147495) (lf 1117018061242564708)) (node (node (lf 2617548835) (lf 8412724221582542372950) (lf 2617548835) (lf 2617548835)) (lf 98531217821735768159698950) (lf 3490077) (lf 125356808634426))) (node (node (node (lf 1188959098322862084) (lf 100063074762792) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130304007577771) (lf 6493920523659648335884) (lf 130304007577771) (lf 130304007577771)) (lf 66526963769431) (lf 3539303)) (node (node (lf 1543675923) (lf 918833287546896436) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 6494001599448057430048) (lf 1482805) (lf 1482805)) (lf 131407143526567) (lf 100064618266664)) (node (node (lf 88521223397525) (lf 1116994970223247418) (lf 88521223397525) (lf 88521223397525)) (lf 102816283967642) (lf 1693419988264353848) (lf 123155772080156)) (node (node (lf 29140078370853) (lf 1117012562409291866) (lf 29140078370853) (lf 29140078370853)) (lf 14832738507) (lf 3440941) (lf 136353133035596))) (node (node (node (lf 81000833945388945089052676) (lf 981901273039798312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 6789095450437302304780) (lf 7449485359) (lf 7449485359)) (lf 15101305051) (lf 3408249)) (node (node (lf 99516339626131) (lf 9150422830154240180278) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 6789167522324991524902) (lf 34638307581975) (lf 34638307581975)) (lf 1957999) (lf 98963563118603)) (node (node (lf 6375612447) (lf 1035933474928508992) (lf 6375612447) (lf 6375612447)) (lf 12819325087) (lf 925761) (lf 917544)) (node (node (lf 1026919682631049348) (lf 1103463281961631756) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1695949) (lf 3440955) (lf 14630649946)))) (node (node (node (node (lf 1204357) (lf 8264961085922410414108) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 855768595756695560) (lf 31339370061861) (lf 31339370061861)) (lf 14430134419) (lf 3440973)) (node (node (lf 1187979) (lf 8264961094718503436332) (lf 1187979) (lf 1187979)) (node (lf 62126769446957) (lf 7453250299084138692628) (lf 62126769446957) (lf 62126769446957)) (lf 6913040483) (lf 14228185172)) (node (node (lf 819742003734659206) (lf 9150620988537844842550) (lf 819742003734659206) (lf 819742003734659206)) (lf 66524279136309) (lf 2023651) (lf 1117009265149542484)) (node (node (lf 123705863954589) (lf 1008922872280514644) (lf 123705863954589) (lf 123705863954589)) (lf 14161633475) (lf 3326223) (lf 105565330604086))) (node (node (node (lf 4630618117) (lf 1116978477548830748) (lf 4630618117) (lf 4630618117)) (node (lf 837764100167843978) (lf 91265370996744) (lf 837764100167843978) (lf 837764100167843978)) (lf 52232775720983) (lf 3318163)) (node (node (lf 1140957193) (lf 9150566939844758159404) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 6493992588950267789338) (lf 3959873587) (lf 3959873587)) (lf 15369789605) (lf 16644104312)) (node (node (lf 8043492070650799079562) (lf 963872582355566650) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 136352328261812) (lf 7986798647) (lf 1117019159478976523)) (node (node (lf 11476967587) (lf 1026938370301657174) (lf 11476967587) (lf 11476967587)) (lf 99740291233317385788735498) (lf 3162407) (lf 112163071557696))) (node (node (node (lf 106507) (lf 963872580610506792) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 666609715362562060) (lf 130304007577765) (lf 130304007577765)) (lf 1549304248486510676) (lf 3457387)) (node (node (lf 10403094675) (lf 9150548929844295155764) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112755220) (lf 828750296930254880) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 2040039) (lf 112159514787880)) (node (node (lf 88521223348365) (lf 8043735284817523802176) (lf 88521223348365) (lf 88521223348365)) (lf 35738356244511) (lf 2007261) (lf 136349911810076)) (node (node (lf 55528894341157) (lf 9150621011627589025888) (lf 55528894341157) (lf 55528894341157)) (lf 15906480269) (lf 3375413) (lf 126458065109076))) (node (node (node (lf 95118293049477) (lf 1117009263874179112) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 6272640659568023879692) (lf 4228243495) (lf 4228243495)) (lf 15101305045) (lf 3539321)) (node (node (lf 117108525670533) (lf 9150503894947532996662) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 792724799788285990) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 61030076833839) (lf 100064618741814)) (node (node (lf 4228112407) (lf 1116998268758130752) (lf 4228112407) (lf 4228112407)) (lf 1581121) (lf 3195139) (lf 11543642156)) (node (node (lf 88859811120685952419553286) (lf 693631310173929480) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1679505) (lf 3162431) (lf 15033253984))))) (node (node (node (node (node (lf 155653) (lf 15301738596) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 693635708220506120) (lf 819750800901554310) (lf 819750800901554310)) (lf 5839167571) (lf 3178821)) (node (node (lf 7526974222789667537028) (lf 1026943867054456872) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 792710506137124876) (lf 12819243183) (lf 12819243183)) (lf 14832738461) (lf 10470121500)) (node (node (lf 954862087519248530) (lf 8265105215404137693238) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107859607) (lf 828753597209968678) (lf 101717107859607) (lf 101717107859607)) (lf 974947) (lf 918839882200645643)) (node (node (lf 12819112095) (lf 9150593979034708475980) (lf 12819112095) (lf 12819112095)) (lf 106115691389105) (lf 3211529) (lf 112162266251316))) (node (node (node (lf 1204363) (lf 9150449837458353291292) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 747687700647411720) (lf 1400875) (lf 1400875)) (lf 48933972369477) (lf 3473749)) (node (node (lf 1302667) (lf 8412553061706957799468) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491159056) (lf 6272586621870053474326) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 15369789603) (lf 15033491552)) (node (node (lf 1269787) (lf 9150449853951027707962) (lf 1269787) (lf 1269787)) (lf 66524816023605) (lf 1728691) (lf 1117012563684425818)) (node (node (lf 123708011454609) (lf 1117009263874359380) (lf 123708011454609) (lf 123708011454609)) (lf 55531042021381) (lf 3277079) (lf 12214681654))) (node (node (node (lf 73735) (lf 94565516541992) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 96762929217544) (lf 24741897609229) (lf 24741897609229)) (lf 14430126230) (lf 3424613)) (node (node (lf 10805715085) (lf 1026915280557473836) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 747682206847385626) (lf 12148170899) (lf 12148170899)) (lf 61029808136231) (lf 981870490002604060)) (node (node (lf 18143888236565) (lf 8486529196882861523002) (lf 18143888236565) (lf 18143888236565)) (lf 1414164371814629402) (lf 2023655) (lf 136348770959466)) (node (node (lf 15235080355) (lf 1008926170815397978) (lf 15235080355) (lf 15235080355)) (lf 927853687049044106) (lf 3326247) (lf 125357211287616))) (node (node (node (lf 1269899) (lf 1116994970222805032) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 6051207673089068548108) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1558297154224209946) (lf 3359091)) (node (node (lf 14161207443) (lf 9150593965840568942644) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 7453232293481722200100) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1630363545429098538) (lf 136348770959400)) (node (node (lf 990879889489084556) (lf 9150548936441364922432) (lf 990879889489084556) (lf 990879889489084556)) (lf 12953575611) (lf 16510730430) (lf 12885426216)) (node (node (lf 125906229502117) (lf 9150621013826612281444) (lf 125906229502117) (lf 125906229502117)) (lf 7449731147) (lf 3522869) (lf 123159664394326)))) (node (node (node (node (lf 286731) (lf 917610) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 792714901499052040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6107586579) (lf 3227975)) (node (node (lf 253969) (lf 125351842578472) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 6125039689778361270292) (lf 16040452267) (lf 16040452267)) (lf 12913153249393488019486) (lf 12080021515)) (node (node (lf 47832446984211) (lf 981884781841825846) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968320663) (lf 7453313361573549899818) (lf 135801968320663) (lf 135801968320663)) (lf 811059) (lf 981896878281670732)) (node (node (lf 1318945) (lf 112157703094348) (lf 1318945) (lf 1318945)) (lf 106115624272048) (lf 3326217) (lf 123157382692916))) (node (node (node (lf 1597587) (lf 8486511165991677591580) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 90164651393032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1531270608053633044) (lf 3178841)) (node (node (lf 1433735) (lf 9150449846254446313516) (lf 1433735) (lf 1433735)) (node (lf 105564995961004) (lf 6494001593950499291158) (lf 105564995961004) (lf 105564995961004)) (lf 1876069) (lf 15436177510)) (node (node (lf 102815008792731) (lf 9150503897146556252218) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297269) (lf 2007253) (lf 125351439925259)) (node (node (lf 1008911880453079184) (lf 981902373625217110) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 12027736546106338197510) (lf 3277083) (lf 116560715481146))) (node (node (node (lf 1237127) (lf 837769590141796392) (lf 1237127) (lf 1237127)) (node (lf 1351104630041640972) (lf 6051198665889813790732) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 135254360342678) (lf 3359079)) (node (node (lf 1319057) (lf 837768494254080052) (lf 1319057) (lf 1319057)) (node (lf 12550824099) (lf 6493992592248802672672) (lf 12550824099) (lf 12550824099)) (lf 15504007335) (lf 94560953106443)) (node (node (lf 1279039888305635348) (lf 1035930175990972474) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 104466155454634) (lf 16577781943) (lf 105563585773596)) (node (node (lf 1351717) (lf 9150621008329054142554) (lf 1351717) (lf 1351717)) (lf 1679437) (lf 3195179) (lf 136352327729216))) (node (node (node (lf 42333143965709) (lf 112157702848552) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719403) (lf 6125012663782550487052) (lf 3288719403) (lf 3288719403)) (lf 120960977551514) (lf 3539315)) (node (node (lf 1220629) (lf 7822257256844736544822) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 792723699068698660) (lf 1499191) (lf 1499191)) (lf 15906676909) (lf 94565516541963)) (node (node (lf 2214846491) (lf 9150593972437638709312) (lf 2214846491) (lf 2214846491)) (lf 105015911309471) (lf 991329) (lf 15033172008)) (node (node (lf 1026919682631049378) (lf 1117019159479009382) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1695947) (lf 3522871) (lf 14362214486)))) (node (node (node (node (lf 548899) (lf 85769423487004) (lf 548899) (lf 548899)) (node (lf 31339370061863) (lf 792716001010696200) (lf 31339370061863) (lf 31339370061863)) (lf 14295916691) (lf 3195211)) (node (node (lf 647199) (lf 136347495776296) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 7453223277486374420500) (lf 1450033) (lf 1450033)) (lf 15101304993) (lf 12483387450)) (node (node (lf 84023517546408279781031942) (lf 1026920778115612726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9076653868811560468630) (lf 2007267) (lf 1117004867103031372)) (node (node (lf 10625756950164884652048) (lf 981901274516242516) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115221553312) (lf 3244303) (lf 12080513076))) (node (node (node (lf 1409359877) (lf 9150620974244193681436) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 828753594659684360) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 134155184283796) (lf 3473755)) (node (node (lf 1695919) (lf 963864885774172204) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 6125039693076896153626) (lf 1466419) (lf 1466419)) (lf 1603336999258325028) (lf 917515)) (node (node (lf 120409073885339) (lf 9150539925943575281722) (lf 120409073885339) (lf 120409073885339)) (lf 1116998273120780468) (lf 8121147479) (lf 126450951569419)) (node (node (lf 2885984291) (lf 1008923971389489238) (lf 2885984291) (lf 2885984291)) (lf 1663051) (lf 3178785) (lf 126456320278586))) (node (node (node (lf 9740061023700435124228) (lf 1116992771199516712) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125925) (lf 6789068428839538032652) (lf 130303739125925) (lf 130303739125925)) (lf 66526963769429) (lf 3359083)) (node (node (lf 1812111379) (lf 954862084565925940) (lf 1812111379) (lf 1812111379)) (node (lf 1387139475112869924) (lf 6789149504627947126816) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 135805726941351) (lf 100059182333963)) (node (node (lf 88521223397517) (lf 918839884616663104) (lf 88521223397517) (lf 88521223397517)) (lf 855786745484361882) (lf 16712130745) (lf 125354795368476)) (node (node (lf 55528357437477) (lf 1026943867859796064) (lf 55528357437477) (lf 55528357437477)) (lf 15906480331) (lf 3457325) (lf 119860995244116))) (node (node (node (lf 95118293082253) (lf 1008922871206674472) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 6125039685380314759180) (lf 3154468903) (lf 3154468903)) (lf 14832853205) (lf 3424633)) (node (node (lf 117108525670547) (lf 864791191529979958) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 6789194543922755797030) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 62129856929895) (lf 1116991671687872519)) (node (node (lf 2080595991) (lf 9150620994035402981440) (lf 2080595991) (lf 2080595991)) (lf 12819292335) (lf 794689) (lf 16643981352)) (node (node (lf 56628540153895) (lf 1103483074916057126) (lf 56628540153895) (lf 56628540153895)) (lf 15101190349) (lf 3473723) (lf 136354072559706)))) (node (node (node (node (lf 1335429) (lf 819740901605031964) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 738678302235164680) (lf 26940786647049) (lf 26940786647049)) (lf 14698569923) (lf 3490125)) (node (node (lf 1187975) (lf 819749697698054188) (lf 1187975) (lf 1187975)) (node (lf 62126769446953) (lf 7453277320681902964756) (lf 62126769446953) (lf 62126769446953)) (lf 7181475939) (lf 14228217940)) (node (node (lf 963857191810515078) (lf 100063075188790) (lf 963857191810515078) (lf 963857191810515078)) (lf 35737953558569) (lf 2023635) (lf 1035945568885194763)) (node (node (lf 123708011454623) (lf 9150593983432754987092) (lf 123708011454623) (lf 123708011454623)) (lf 15235375299) (lf 3195157) (lf 116560447045686))) (node (node (node (lf 4630683653) (lf 837764092583575592) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 792726996127137800) (lf 837765199679471754) (lf 837765199679471754)) (lf 48934106488855) (lf 3342687)) (node (node (lf 2214731789) (lf 8412724198492798189612) (lf 2214731789) (lf 2214731789)) (node (lf 3691405347) (lf 6272640667264605274138) (lf 3691405347) (lf 3691405347)) (lf 130307497681061) (lf 16643981323)) (node (node (lf 8043618172539944263818) (lf 981886980865081402) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1531963) (lf 7986667575) (lf 1117019160754192486)) (node (node (lf 12013838499) (lf 1035945569556414550) (lf 12013838499) (lf 12013838499)) (lf 120410416455883) (lf 3211559) (lf 116561118134336))) (node (node (node (lf 221195) (lf 1026922976333217832) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 7453151215494289850380) (lf 130304007577741) (lf 130304007577741)) (lf 1794139) (lf 3506539)) (node (node (lf 12013707411) (lf 981883682330198068) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 7453313356075991760928) (lf 101716973740197) (lf 101716973740197)) (lf 2040037) (lf 119856096297000)) (node (node (lf 121506840682637) (lf 954868681635692608) (lf 121506840682637) (lf 121506840682637)) (lf 96111964126363120197550110) (lf 1941725) (lf 11543085096)) (node (node (lf 99517413499043) (lf 123152819372128) (lf 99517413499043) (lf 99517413499043)) (lf 1062970472097464460) (lf 3391797) (lf 14227947604))) (node (node (node (lf 112710479093893) (lf 981902372551442472) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 6789149493632830849036) (lf 7449468967) (lf 7449468967)) (lf 15101305037) (lf 3187075)) (node (node (lf 117110136348821) (lf 8265096208204882935862) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407757334) (lf 828753595465138214) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16040911055) (lf 100064887177270)) (node (node (lf 6375596055) (lf 954875278705459276) (lf 6375596055) (lf 6375596055)) (lf 35738356228145) (lf 3260675) (lf 136350985551916)) (node (node (lf 88859811120685952352403462) (lf 720652908340805640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15101173905) (lf 3277119) (lf 15033303136))))) (node (node (node (node (node (lf 286725) (lf 136354743648356) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 720657306387382280) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6107603027) (lf 3195205)) (node (node (lf 7527046280383705464964) (lf 123152416636968) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 5682272796012252938260) (lf 16040468655) (lf 16040468655)) (lf 8265136760400524181660) (lf 1105960)) (node (node (lf 954862087049461892) (lf 8486466144289054965814) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 8781478932684030279718) (lf 135802102669479) (lf 135802102669479)) (lf 974931) (lf 105562176880704)) (node (node (lf 10671579287) (lf 1026932872743518284) (lf 10671579287) (lf 10671579287)) (lf 106115691389089) (lf 3227913) (lf 116560312827956))) (node (node (node (lf 1335435) (lf 954848890426392604) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 765702099425329160) (lf 58827831877675) (lf 58827831877675)) (lf 48933972254741) (lf 3490133)) (node (node (lf 1433739) (lf 837764095804915756) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 6125057705276382412822) (lf 106114751783085) (lf 106114751783085)) (lf 15504007363) (lf 15033524320)) (node (node (lf 50031738724379) (lf 8486421110491804434490) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119913) (lf 1108019663920054450) (lf 1035951066443415563)) (node (node (lf 864779649745649808) (lf 1117009263874408532) (lf 864779649745649808) (lf 864779649745649808)) (lf 11953868503918561476612) (lf 3293463) (lf 12214730806))) (node (node (node (lf 188423) (lf 1116987273641295912) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 5534689831825006821388) (lf 26941055082509) (lf 26941055082509)) (lf 135254360342678) (lf 3457381)) (node (node (lf 11879456909) (lf 1116987273641852972) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 6494019610548032061466) (lf 12550856883) (lf 12550856883)) (lf 13208400242012121219110) (lf 85769423388683)) (node (node (lf 18143888236557) (lf 1026922976736215098) (lf 18143888236557) (lf 18143888236557)) (lf 1414162721943142426) (lf 2023639) (lf 136348770959472)) (node (node (lf 12013887651) (lf 9150593986731289870426) (lf 12013887651) (lf 12013887651)) (lf 981897982156300426) (lf 3457321) (lf 126456722931776))) (node (node (node (lf 1400971) (lf 1008911876090232872) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 6272568601973985820684) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1558295504352788506) (lf 3391859)) (node (node (lf 12013756563) (lf 1026919678603984948) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 747687704002871332) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1630363545428901930) (lf 918828887084204043)) (node (node (lf 990878240020267148) (lf 981890279399964736) (lf 990878240020267148) (lf 990878240020267148)) (lf 12953575607) (lf 2015422) (lf 13690830888)) (node (node (lf 125905692565637) (lf 125351842627684) (lf 125905692565637) (lf 125905692565637)) (lf 6375989319) (lf 3359031) (lf 125358687682646)))) (node (node (node (node (lf 548875) (lf 16643981418) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 693636807732150280) (lf 26940786663461) (lf 26940786663461)) (lf 14430150867) (lf 3260743)) (node (node (lf 385041) (lf 126451354222632) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 6789122476433113088020) (lf 12819226791) (lf 12819226791)) (lf 12913148743045081579550) (lf 12080734260)) (node (node (lf 10256632915856606773254) (lf 9150566945342316298294) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 828759094365454384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 679987) (lf 1026932871938015243)) (node (node (lf 53328528777233) (lf 1117004865827897420) (lf 53328528777233) (lf 53328528777233)) (lf 106115624272032) (lf 3244301) (lf 125356405981236))) (node (node (node (lf 1597603) (lf 1008892085954936860) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 909817289648668680) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 134155184283858) (lf 3359067)) (node (node (lf 1695879) (lf 918828889500385324) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 6789149499130388987926) (lf 97318457409680) (lf 97318457409680)) (lf 55531981545509) (lf 868363)) (node (node (lf 120407194837147) (lf 8486457139288823463994) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184567) (lf 2007221) (lf 125351842578443)) (node (node (lf 1008911880453062800) (lf 981902374027870294) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 12027736550504384708614) (lf 3375389) (lf 117660227125306))) (node (node (node (lf 1368199) (lf 954863182198259752) (lf 1368199) (lf 1368199)) (node (lf 1351106279510409228) (lf 6124985642184786214924) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 53332287348821) (lf 3408231)) (node (node (lf 1450129) (lf 8265006135112823734324) (lf 1450129) (lf 1450129)) (node (lf 12550824083) (lf 6789140497428692369440) (lf 12550824083) (lf 12550824083)) (lf 16577847527) (lf 94567328481320)) (node (node (lf 1279038238836817932) (lf 102262098444346) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 104466155454618) (lf 16577650871) (lf 117658213859356)) (node (node (lf 29139809902627) (lf 119854284488794) (lf 29139809902627) (lf 29139809902627)) (lf 42336231399437) (lf 3309867) (lf 117661435084876))) (node (node (node (lf 42333143932933) (lf 1117004865827602472) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719399) (lf 6272586616372495335436) (lf 3288719399) (lf 3288719399)) (lf 990912328639266970) (lf 3252619)) (node (node (lf 46732801187861) (lf 8264979114614571089974) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930791) (lf 7453277329477995986980) (lf 34638441930791) (lf 34638441930791)) (lf 15906480301) (lf 94567329038380)) (node (node (lf 2214846487) (lf 1026926275673751616) (lf 2214846487) (lf 2214846487)) (lf 12819325111) (lf 991297) (lf 15301640232)) (node (node (lf 1026915284114751620) (lf 1117019159479058534) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1958095) (lf 3359035) (lf 136353804124246)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548240924) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 720660604922314760) (lf 26940786663433) (lf 26940786663433)) (lf 14698602707) (lf 3260747)) (node (node (lf 647215) (lf 136347495825448) (lf 647215) (lf 647215)) (node (lf 35737416605737) (lf 6494001592850987663380) (lf 35737416605737) (lf 35737416605737)) (lf 15101296800) (lf 12886007872)) (node (node (lf 118209782145171) (lf 9150611981338590085174) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 2007251) (lf 1035944469373550603)) (node (node (lf 10625756967207516225552) (lf 9150566961834990714964) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 4765294659) (lf 3260687) (lf 136351522422836))) (node (node (node (lf 2483101701) (lf 85769424027676) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 91264163037192) (lf 783720904639398026) (lf 783720904639398026)) (lf 1761367) (lf 3490139)) (node (node (lf 7600842271574581133446) (lf 9150548925446248644652) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 6789122479731647971354) (lf 3691421747) (lf 3691421747)) (lf 195719848296484) (lf 1138800)) (node (node (lf 120409073868947) (lf 8043744288718243676218) (lf 120409073868947) (lf 120409073868947)) (lf 136351858475188) (lf 8121147447) (lf 126451354222603)) (node (node (lf 2886000675) (lf 1008923971792142422) (lf 2886000675) (lf 2886000675)) (lf 58829979623499) (lf 3244321) (lf 12483166266))) (node (node (node (lf 1188972292462395396) (lf 918836583665713192) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739125901) (lf 7010429357724455305228) (lf 130303739125901) (lf 130303739125901)) (lf 12691900407449987498068) (lf 3391851)) (node (node (lf 1812127763) (lf 8265105214304626065460) (lf 1812127763) (lf 1812127763)) (node (lf 1387139475112869908) (lf 765699903489130528) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 16711999717) (lf 102263909990440)) (node (node (lf 86322065875085) (lf 9150503900445091135552) (lf 86322065875085) (lf 86322065875085)) (lf 1564735) (lf 136905708437688) (lf 126454307012636)) (node (node (lf 55528894308389) (lf 9150612004428334268512) (lf 55528894308389) (lf 55528894308389)) (lf 13758980237) (lf 3522861) (lf 123159530176596))) (node (node (node (lf 112710479126669) (lf 116555346772008) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 6789122472035066576908) (lf 4228243499) (lf 4228243499)) (lf 14832853197) (lf 3449251)) (node (node (lf 117110136283283) (lf 9150449851752004452406) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 792724798580326438) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 62129856929871) (lf 1116991671687872523)) (node (node (lf 4228112411) (lf 105560633327680) (lf 4228112411) (lf 4228112411)) (lf 12819292319) (lf 3162371) (lf 117659287601196)) (node (node (lf 88858040197222780681601030) (lf 134702523154488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1843407) (lf 3506491) (lf 125359358771296)))) (node (node (node (node (lf 1597573) (lf 9150404801462079504412) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 747685501624123400) (lf 31338833158153) (lf 31338833158153)) (lf 14698569875) (lf 3375445)) (node (node (lf 1302673) (lf 9150404810258172526636) (lf 1302673) (lf 1302673)) (node (lf 62125695639569) (lf 828743701202665492) (lf 62125695639569) (lf 62125695639569)) (lf 7181492323) (lf 14362402902)) (node (node (lf 963870385950048390) (lf 1116992771199942710) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524816023607) (lf 2023603) (lf 1035947767908483083)) (node (node (lf 106113677893777) (lf 1035944470044786772) (lf 106113677893777) (lf 106113677893777)) (lf 124258908455107) (lf 3277077) (lf 117659958689846))) (node (node (node (lf 10000375941) (lf 864785690750451752) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 828759092217905160) (lf 1417261) (lf 1417261)) (lf 52232641372183) (lf 3514795)) (node (node (lf 2214731785) (lf 1008900881645305900) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 6789149501329412243482) (lf 12282405043) (lf 12282405043)) (lf 15906676901) (lf 16644137080)) (node (node (lf 8043618171440365453450) (lf 9150566947541339553850) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 34638576050203) (lf 2040055) (lf 7517061131)) (node (node (lf 15235063971) (lf 9150621006130030886998) (lf 15235063971) (lf 15235063971)) (lf 120410282221763) (lf 3227943) (lf 117660629778496))) (node (node (node (lf 352267) (lf 1035930175722176552) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 666609716570521612) (lf 130303739076749) (lf 130303739076749)) (lf 52232909840411) (lf 3539307)) (node (node (lf 14161191059) (lf 9150566944242804670516) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 6494001601647080685604) (lf 101716973740181) (lf 101716973740181)) (lf 16644882660) (lf 125353386082344)) (node (node (lf 121506572181645) (lf 9150539929242110165056) (lf 121506572181645) (lf 121506572181645)) (lf 11732417495893935505438) (lf 16376496348) (lf 12080021544)) (node (node (lf 125905692565667) (lf 1117015860944126048) (lf 125905692565667) (lf 125905692565667)) (lf 1695823) (lf 3424565) (lf 14227996756))) (node (node (node (lf 112711552835717) (lf 117655261069352) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 6789167508031340363788) (lf 7449600047) (lf 7449600047)) (lf 15101304989) (lf 3219847)) (node (node (lf 117110136283269) (lf 954863184077553718) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957911) (lf 828753595599355942) (lf 101717107957911) (lf 101717107957911)) (lf 16040911023) (lf 1116992772475125814)) (node (node (lf 6375858207) (lf 963882477960216652) (lf 6375858207) (lf 6375858207)) (lf 35738356228129) (lf 3318163) (lf 100067638165556)) (node (node (lf 100617059360931) (lf 738667307118723080) (lf 100617059360931) (lf 100617059360931)) (lf 1843345) (lf 3309887) (lf 136354475212896))))) (node (node (node (node (node (lf 548869) (lf 15435956326) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 738671705165299720) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6107619411) (lf 3162439)) (node (node (lf 7527046286980976582794) (lf 123152819290152) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 6125012668180596998164) (lf 11745452199) (lf 11745452199)) (lf 53332690034775) (lf 1138728)) (node (node (lf 954862087519248516) (lf 963870383332311094) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642841239) (lf 6789194546121779052586) (lf 105015642841239) (lf 105015642841239)) (lf 974899) (lf 105562445316160)) (node (node (lf 12819095707) (lf 1035940071998275660) (lf 12819095707) (lf 12819095707)) (lf 106115691323553) (lf 3260681) (lf 117659824472116))) (node (node (node (lf 1597579) (lf 9150539909450900865052) (lf 1597579) (lf 1597579)) (node (lf 58827831894059) (lf 792723697592205320) (lf 58827831894059) (lf 58827831894059)) (lf 1531272257522516036) (lf 3539285)) (node (node (lf 1695883) (lf 837764096207568940) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 6272631657866327261206) (lf 106114751766673) (lf 106114751766673)) (lf 15504007331) (lf 15301927012)) (node (node (lf 85232590831888008332066826) (lf 918836585679126586) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 66524816023593) (lf 2040053) (lf 123152819290123)) (node (node (lf 1008894837821505680) (lf 8265123247394833252438) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 11953940561512599404548) (lf 3326231) (lf 136351656640566))) (node (node (node (lf 319495) (lf 1008905279020367912) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 5682263784414951669772) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 135254360342678) (lf 3506533)) (node (node (lf 1187981) (lf 819754095744565300) (lf 1187981) (lf 1187981)) (node (lf 12282388643) (lf 6789167515727921758234) (lf 12282388643) (lf 12282388643)) (lf 13208400238163494748198) (lf 85771236016156)) (node (node (lf 15944730714125) (lf 1026922977138868282) (lf 15944730714125) (lf 15944730714125)) (lf 105015911276699) (lf 2023607) (lf 10469310492)) (node (node (lf 15235113123) (lf 1026940569324912730) (lf 15235113123) (lf 15235113123)) (lf 981896882577490058) (lf 3522857) (lf 12885770304))) (node (node (node (lf 1663115) (lf 105560632983592) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 6493929530858903093260) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 120960977617098) (lf 3424627)) (node (node (lf 14161240211) (lf 1116991671688314932) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 765702102512386084) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1630361895557480490) (lf 1026915279751708683)) (node (node (lf 990879889489035404) (lf 9150566950839874437184) (lf 990879889489035404) (lf 990879889489035404)) (lf 12953575599) (lf 1949886) (lf 14227767336)) (node (node (lf 125906229436549) (lf 1117018059967430756) (lf 125906229436549) (lf 125906229436549)) (lf 7449731143) (lf 3408183) (lf 126458199326806)))) (node (node (node (node (lf 286739) (lf 16643981424) (lf 286739) (lf 286739)) (node (lf 31338833174565) (lf 738672804676943880) (lf 31338833174565) (lf 31338833174565)) (lf 14698586323) (lf 3293511)) (node (node (lf 647185) (lf 1117019159478976552) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 6125057704176870785044) (lf 16040452263) (lf 16040452263)) (lf 1843297) (lf 12214919222)) (node (node (lf 10256777031044682629126) (lf 1008906379606097974) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 9076653869361651925142) (lf 1666396739890462770) (lf 112157300195339)) (node (node (lf 53330676293661) (lf 963886876006727764) (lf 53330676293661) (lf 53330676293661)) (lf 106115624206496) (lf 3162383) (lf 126455917625396))) (node (node (node (lf 7158066364012550996100) (lf 9150593952646429409308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 90165859352584) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 134154714497172) (lf 3391835)) (node (node (lf 1433759) (lf 954857686519414828) (lf 1433759) (lf 1433759)) (node (lf 105564995960976) (lf 747680006079299606) (lf 105564995960976) (lf 105564995960976)) (lf 195719848542276) (lf 1138794)) (node (node (lf 102814874558611) (lf 954865382698156090) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 2023543) (lf 125353654616164)) (node (node (lf 1335331) (lf 9150566962934502342742) (lf 1335331) (lf 1335331)) (lf 12027736550504854511622) (lf 3440925) (lf 123157785346106))) (node (node (node (lf 9740061023700435124228) (lf 1008906378532012072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292645) (lf 6272559594774731063308) (lf 97318390292645) (lf 97318390292645)) (lf 66526426882133) (lf 3457383)) (node (node (lf 1204243) (lf 864790092018352180) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 738678305724858400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16040911015) (lf 98965106622504)) (node (node (lf 1279039888305586188) (lf 1116994970223198266) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 104466155389082) (lf 2039929) (lf 119857237147676)) (node (node (lf 55528088969251) (lf 1117012562409242714) (lf 55528088969251) (lf 55528088969251)) (lf 182524098199564) (lf 3375405) (lf 13691125836))) (node (node (node (lf 42334217805837) (lf 963886874261880872) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 6493947545257412608012) (lf 4228259887) (lf 4228259887)) (lf 120410617757850) (lf 3375481)) (node (node (lf 10182836931262867980292) (lf 837769593765707830) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772698647) (lf 792723700276658212) (lf 31339772698647) (lf 31339772698647)) (lf 130307430383788) (lf 1116987274916986924)) (node (node (lf 4228128799) (lf 9150611986836148224064) (lf 4228128799) (lf 4228128799)) (lf 12819325103) (lf 925793) (lf 868392)) (node (node (lf 1026919682161262724) (lf 136347495825514) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 16040714443) (lf 3391803) (lf 125358956118106)))) (node (node (node (node (lf 1138821) (lf 774704905331245084) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 747682203089190920) (lf 31338833174537) (lf 31338833174537)) (lf 14430134467) (lf 3375437)) (node (node (lf 81605370723245044590002182) (lf 8264952087519248678956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672361) (lf 6789149498030877360148) (lf 62125695672361) (lf 62125695672361)) (lf 1859683) (lf 12885426187)) (node (node (lf 118209782210711) (lf 1035927977370370102) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813353) (lf 2007219) (lf 116555749425163)) (node (node (lf 106113677910173) (lf 1008922871877861460) (lf 106113677910173) (lf 106113677910173)) (lf 5033746499) (lf 3293455) (lf 102266795671606))) (node (node (node (lf 4630585349) (lf 1116978477548781596) (lf 4630585349) (lf 4630585349)) (node (lf 837765199746654346) (lf 909818389160312840) (lf 837765199746654346) (lf 837765199746654346)) (lf 52232775721031) (lf 3277151)) (node (node (lf 1187857) (lf 8265123224305089069100) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 6272631660065350516762) (lf 3959857203) (lf 3959857203)) (lf 15906676963) (lf 16643981319)) (node (node (lf 6862900449933387776138) (lf 963872581952913466) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 136352328261814) (lf 7986798679) (lf 126453166243942)) (node (node (lf 11208532131) (lf 9150593984532266614870) (lf 11208532131) (lf 11208532131)) (lf 99739700883462732043010058) (lf 3277089) (lf 136351925076026))) (node (node (node (lf 1188972292932182022) (lf 954865381221548072) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 97318390243469) (lf 666609715228344332) (lf 97318390243469) (lf 97318390243469)) (lf 1549291054346977364) (lf 3441003)) (node (node (lf 10134659219) (lf 963869283820683316) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 792721501253402656) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1892581) (lf 112155286634507)) (node (node (lf 121506572230797) (lf 7896161332227578953792) (lf 121506572230797) (lf 121506572230797)) (lf 35738356244535) (lf 2007277) (lf 10469900316)) (node (node (lf 55528088969221) (lf 1035951067114553440) (lf 55528088969221) (lf 55528088969221)) (lf 130305886871693) (lf 3309873) (lf 125358553464916))) (node (node (node (lf 112711552868493) (lf 116555749425192) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 738667310608580620) (lf 7449468971) (lf 7449468971)) (lf 14832853149) (lf 3473785)) (node (node (lf 99516339626117) (lf 918834387058524214) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 7453277330577507614758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 62129856897103) (lf 1116991672963498036)) (node (node (lf 6375596059) (lf 1116998268758081600) (lf 6375596059) (lf 6375596059)) (lf 7084410014100092207262) (lf 3187075) (lf 123156845821996)) (node (node (lf 88859811084653856798556166) (lf 666609712007053320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1843405) (lf 3522875) (lf 126458870415456)))) (node (node (node (node (lf 1204359) (lf 837755300114546716) (lf 1204359) (lf 1204359)) (node (lf 31339370061833) (lf 792721498568917000) (lf 31339370061833) (lf 31339370061833)) (lf 8043744303020015894674) (lf 3391829)) (node (node (lf 1433745) (lf 7822257251347178405932) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 6051225692985136201750) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15504023779) (lf 14362435670)) (node (node (lf 963870386419851398) (lf 1116992771199991862) (lf 963870386419851398) (lf 963870386419851398)) (lf 66524279136297) (lf 1859795) (lf 119854284357643)) (node (node (lf 123705863938193) (lf 9150621005030519259220) (lf 123705863938193) (lf 123705863938193)) (lf 55531042021443) (lf 3162391) (lf 123157516910646))) (node (node (node (lf 11074117765) (lf 954857684640038952) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 96761721257992) (lf 26941055131685) (lf 26941055131685)) (lf 103367511432038939215151126) (lf 3375461)) (node (node (lf 3288473609) (lf 1008900882047959084) (lf 3288473609) (lf 3288473609)) (node (lf 12550840499) (lf 7453232287984164061210) (lf 12550840499) (lf 12550840499)) (lf 1099008066820260004) (lf 85771235426332)) (node (node (lf 8043618172539877081226) (lf 1008908578629353530) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 32439015923739) (lf 16712130775) (lf 9329049706)) (node (node (lf 11476983971) (lf 1117010363385987158) (lf 11476983971) (lf 11476983971)) (lf 120410416439491) (lf 3260711) (lf 119859653066816))) (node (node (node (lf 614411) (lf 102261695397928) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 666609716973174796) (lf 792728653582860428) (lf 792728653582860428)) (lf 1558297154224275530) (lf 3285391)) (node (node (lf 10403111059) (lf 8412724202890844700724) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 6789149506826970382372) (lf 99517816152213) (lf 99517816152213)) (lf 61030076604459) (lf 125351036780555)) (node (node (lf 720662262378037388) (lf 8043744292016778559552) (lf 720662262378037388) (lf 720662262378037388)) (lf 11732417495893667069982) (lf 16577847487) (lf 12214255656)) (node (node (lf 125906229436579) (lf 1117015860944175200) (lf 125906229436579) (lf 125906229436579)) (lf 5302214727) (lf 3473717) (lf 136353669906516))) (node (node (node (lf 112711552966797) (lf 119854284357672) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 7453250294686092181516) (lf 11879702699) (lf 11879702699)) (lf 14832804045) (lf 3416479)) (node (node (lf 810733704834072708) (lf 9150539923744552026166) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091751) (lf 7453313359374526644262) (lf 105015777091751) (lf 105015777091751)) (lf 131407076245678) (lf 918836583665713163)) (node (node (lf 10805829787) (lf 1008918473831350348) (lf 10805829787) (lf 10805829787)) (lf 35738356162593) (lf 3547567) (lf 102266661453876)) (node (node (lf 127005338427555) (lf 765688905285599240) (lf 127005338427555) (lf 127005338427555)) (lf 123159128408208) (lf 3350935) (lf 126459138850916))))))
set_option maxRecDepth 524288 in
private def p19638 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7de02381f683f3011c0fc4113808a044a087c045021d04460228110876f017c1db407180b201c2117c05d045d0ee602f83b88c5b19d431646298cea18a2300c6750c85163e33d858e8bef18042fb45e38c02178a2eac6010ba9171e30085c68c4b18f4312461b8c7a186a2d8c63d0b61194e33086588c9f198432746458cc219122bdc6810af5192e34086528c771a0432545ff8bfe18ea31bc65f0c6d16de32f85b68af319f42bc46058cfa1812287c66b0a1d198e334850e8af7198c28740158af600522bcc57900292fa619e817504ea0d6a5b5c04716d52dfe06a804516fd2f9e02080fe975f01345d74b5f8a7e2d7a5a2c065168915d603285748c07019430142df80820b7a1e0c067078102260308088810b018404242e78a5a0b9a101c04d04050f0e03383c2878f019c1e3420b809a082a103c04d040d0816026820484130134104423b80ca08ea119c065046508d603282348473019411c41198096046208fc04b023d0486025812081070184041408180c20202043c061010d0476025811c8237012c08d44bf8a5212fa219c52b086510be295842e885b14ac21644318a5610c2172c52d05c90ba629682e885c714b417145558a4e155209cc063027104de0318136827b018c09e4b358a5a2cd2587c04d161d2f961488ba497c706045bbc04b16ed2f8612585df0ba719842e94bdf89d215725eec04b030204625edc4ed04c1030613780c106fe0a7a31cc56f032917f631c85fc970301345ed4b1f81920a04156466d830202d22cac065163d025e2ca80968b430a14157459d8cbe16722c9c043012e010c2c9866d0b422e025edc4cf04092f66303858097af16a43044bd58cca193233fc3970cfd2f4e06680b48b7316e404b4b6b84e62daa5e8c0cd179d184e304867d0c252f3e032827f01690f1603383c4979b03240d34b8f812e2e3c08743c980ce0f225e5c04d050202d25e4c0a1178f02cc1564bc585e2003a5e1c0a1055d16662cc8096978308f41564b99813a02bc156467f89be0ee22c7c58f012d08de11b81f68ccb19fc332850e96eb06e41334b3180822cc22e0c169013a02bc1af8379055d003e0218b990c7217040fa800f000a2dd25ccc0430b1216945cc45b98b7207e22fdc65f0bf52efe04e80af055d2dee00a809716f615e22e6c6390b992ef60dc82629777035c5b646118bfe18425aecb5d174d16462c88096970706dc5c1458d8b0a1632115c33d04552ee6203848708c12d8e0268b62976f01741154bb581920e245d845ef8cfe17ba086c043017a05b40c8810d172216d25d9c0c9055d2ec614082ae8b97018406282570b952ebe14082028b8b177c33085c496c70a045b1462f8cfe18ba339c6750ce5165e2cb80968c3f19fc30f4bad856e0b525d5c2b706852ea60d0838e974f0adc1694b678726030c5b34ba587da02d25d1c12517192db6025818916d92e3615b8b8c8b9319ec2e44ba18b6a16163368584973b011404b8b8f02252e361698b57068517b634085ec96e3143c5b8863e8b9700fc04045bb80ba011c0da8b9d045a16ec2dec67d0b9516e65c685bc8afb06841c94577808e2e72029c5b90b8215dc2be85810c1e014a5c4c593012d014e5c480528c1719b43054b9f8b8218e43074b9d836a07da5cdc397087a0ec25c5c04517152e66027800302192e5e022810c972b019c1f580b497272e3c04b4b8b9716025a5c8c66d0b412e3e2d08b8d8cda164a5c5c595166e04322ebc57d0bad2e2600383aa96cf01840ac8b668b3f19ec2cf4b87808a00d405e8b85809e2da604b8b690b012e0e146804d05fe080a2d5c65f0b552e0610182eb02192dfe0b9810c96fb19ec2dc45a98cfa16a2303c67b0c0d2dee33e859096f3064404b8b690b6504ee031813a96ef035c08c45a38b46197c2df4b75821a013c5b9c59f0cf616022cdc67d0b352dc6340866283e301940f84b6f8afa170232ac67f0ca92db61808118846f170404b857d0b2d07c6144823683d707ac00d81f096d706d40fa4b698cf6163a5b3c03d01012d96026828d16c706dc1014b61803a00b40f4413f80c604fa2f5c52b08fe10b22bfc57f0bd52d5e5ab85ec96bf14ac2aa41c38382070c292414b824a052a5aec6710bb719fc2ed4b5b8a5a0af41724b598a82149c19685548bcb1a042f24b578d021762333c405085118b6333850e8c4319d431045ad8c5a1a042d646358a7a158a2fac6350c7a17d25aac61d16a71a043164b5188fa058a5a7c461169b143c31886750ccd2d2e1a6834f059608d25a4c5af0bbb19d42ee4b47805200ac2544b45838e0a2c11a4603851208ca2bac28704690e96202840b074a0054301867b0ae92d0e2018426968306ec0dc8350967f0d341a8806503720a2411a4b3d86c60d3216fc2df01b603fa2fcc67b0bf12cee05080b1034d2ce63068b378cbe168a59ac2bf05c52cce0dd81bd0a492cc617080fe965f037420f4b2d8a32147c2224b2b8a8a26da0d6c0d7020106a60d6809d03512ca6276855c964f149c29e8554889303241c482ae8887112428d8442964b124c2ae4b2383ce077c0174b218906157258fc28b046d2c761da84e48c8319fc3204b1b8a2a13b458cc47b0ab92c5e1da8464962b0fd41fe80b496272c4c4cc844f13692c4e2288453131d2c462088413005d2c3e0df828704150c7618e832710a1) (ReplayFast.packedGroup 6 0x1a9637686a50d821b1c0af8a0d0ad2019403187210e7e04941128ac7063e1b82361c4f10acd1b060af86ed0d4a019c032872908e211ec55c82250e161b0c36083b5195e2c2a385c22500ca018c53e870b158e0c7c36c4a7d80ce0184032806f14fe29f41da831f0db52ae62b4873e956f0e84331c6630c4a109a546c6250cc52a265468a89028a294a550c4711419057e0af86b50d791bb62b486ec8d6b15a435a4a9f89622a1632285de94df0ad416a469b80c2018c34d470b8d8204943854a1983a632ca50bc2ad071d2836033806308d51b1e2b486c68d5701840328063024a01bc55b8a6f047e29b2352c06100c61ca434dc47d0342058a0afc69b065e057c0d0869e8d43126c11284e28d3f1a942b786b48d370294012820300460cbc602801701fe1a6c542868318a21a4455c832f0d1a1a4c34386a1024a1a7c50b8687002e00940318aa1141a07cc10886ab153e13540f74a17862a018c50b8a19158210e45614a1985e208445c64a1780c2018c50b89f905e2052450c838514292a16341869b1572008c00b832f01fe02940128203062a30143488a850d252ae6033806308e6330234dc32f0d362ae4348469b8d061a34076869a95731a6c34186930046005c19780ff014a00941018315180a2ae4542c2b900c61a3435082d5024a17645428a870bda0bc41a14ab9865e019c031846b08e21a9415c83150d1a0b542f0862518ee32c434f466988520b54313c5e30c4d057e0308023002e018c334815e956f0184032806314d22adc1208ab89983103c2364cbf844a2aea65ec407162d30160518c04997713242924cb980c2005c03280250aba30ce61982648be708941a284e30ca617ca65bc645095d32d60e98c789967126c2584cb180ce018c20a846e8e5315ac2b487288bdf17bc2f34caf863e1afa656c52d0ab932ae29f855499530a1c0df8204994f2dcc5cb4ca58502328a0e2c1c5038e1492651c1b704090ee61ef83970762184c1dc4ca187c60e5c26183b0993f130c1d74c9d830e0d2409b4c9b819232660c180b4992f0e24155423384fe093c0dc8232992b060c141838706ed324e0158c8716220402647c04b088512ce24d84b285f70cdc29f8c8b0aaa323c17d853f1916060c0d28351025e2f7422142fb8a7e01942b08be508850bce179850705f5324629f8444991f0afc1984c8d80820412645c1830b39322606880d5148d2e3e0228b8e990f12942a58524990b0a9c276807704c5320e13581b3047e08b25c9c16d17260442640c18706920a241bb4c7f8a820cac2aa42b1818a0212155c2b1013e0aaa63ec361058a0d2a63dc48300fe059a63cc499096131de201844d085131d631d863e98e711e42164c71882a11a2083c0d9026d040e0838019020531be207842c98db12bc635c6010cad095612a855c98d3031c0424c678bc60b4a632c521097d317e2398c5e98c70afc1a84c618c3e19042578509084d317e207843098bb078c1734c5b857e0b9a62cc54d08953146206842e989310342184b5796ae2eb2614c4770e7304cc23444a1894612840174735881e119a38ac71518921cd2399c519097d1c5638a86330ca613c4399805f00ba1392392c19f033202d238ec0fb05cd1c6e14884fe8e2b314439287150e361c7439c84670a3615942b082911851315e076814c98ab175412547398e6a31241f784ff05221ce42b2471b80b6017c2328401080e1c6c2a284408e2b016c02f847108f21c74621871498a70adc1a24c518ade1cd2627c28b037208d2626c05f00ba311a625c3630ac919ce33986569893158439cc53d0ad21ce2623c49b09cd31161f784fe98871014232460f808e183c3058b6f1712002c0fb4c4180be0f8c2c74c3f80c2030c05a4c3d803207a25eacbd5098930ee170804103dd30e61d58bd9009d30de022843d0c7a2ce40894c3584de0dfc1ad4c338a5a14a40f74c3184de0dfc2cb85fd06b530be23e8166985b00dc1d58bd900a130ae1428c2987da13fa613c41508cd30960c280df026d308e2a285629843061408c4c1f882a11c42334c1d81b205fc0a88136983704dc09d80e708cd30660c083870355305e06682ac982b11fc295855c982712042ae4c118a8e1582607c28307b30e0c603425b84b60f62606c387180d302e316863108bd0aa614182a898130af41714c07819a0aba602c0230231300e01480fe980315142b2458d80a201c62c6807097ff0624141838306020dda5fec285055119b6025866c97f702bc0d24bf9881a17aa5fbc39507512fd621a811a97cb06240258be497e70bbc5bf4bf1821e168c0fd4bef966607b25f6c5270ab92fae21e8112970f17dc287459d970e0dda00ac59d00292e7e19d8376973715ec2ec4b878522158233ec3010cf92cc659281aa87b30f6404246818196069a0adc15b0ab919fe0278b7316fd19f65b6811f01c20d4433dc377052219d62a285608cd709742ae4669820a12040b1466181ae2cc232fcb9f0755164e0268592846f011c11b45b9808e16e21d2c4090749014e02480528cb305b45c3422b80ba08aa321c05f0cfd18f61f08b9a8b7709cc2dd404f8086013a02ac04300a90146021805080af010c02b41f5808e07d2116c05d0459049e02d81268253016c09443ad80920eb21d5c04907550ea602483a8876301241d843af80920eba0fdc04703f5)) (q (ReplayFast.packedGroup 6 0x159a66ac125188533060c280df0271327e33885db0c3e0b54286842895470d8c5514b2f965e149264dc4190a492d562028c4316aa109a3a5c0ed0e9516b62d68c5698ab14442ae40ab804202ac11d48cf8c5a195c27348cd919a15c42b988e0919b23342b788ce986f0c645374c338c5a195a610c17f01692e4e0228b928ea303b43a84c198ad2276a3afc319064a1d7a576c1bf050e08ea551c5670aca150c5a74a41866a0e32516c453089a2362339c67309cd1c1623e87048aaf155c619491b817a064a3a0c17b186d1ce60648c188e6f085c551472b808e330238ac17712351c4629587368e1f0f9c64f470d8506326a115c2750455190e1ef86428c7b012431e46cb88ee1b2a30dc4730c351c0e14284488dff060408d46eb8a8a18ca373c0df1841096e063825a8dcb0afc1a545138996144a36bc6ad0dae021236fc3c5078600b41cc873904711b5e00d801d046a02cc1e140538986014a365c13308d51ab604f80a1046a00b41e1424984921aca345c68b145a0854576468b841a0844520465d8a3a0d2a124c2490d15196e0ec824a84930924356461b82663352124c05f00ba09243754501836e080a124c24900be016432d861b079d092602d805f00b2017436584eb09d21c3c38886e50cba139437784e709e21c5428585430ac6140412485cf0bda0d142b886ff0e05197602c805d0cba175412482970dad1b2e365805900ba1c3427686e70e5a1cac3a08249052e1b7a3a0c05f00ba173c32586eb89ca1bbc278873b0e291b2e02c805d0d961d0439e86eb189a076462a865c8e8313b438846cb8d96016402e81d90496173c3258c4d19da126438a856909b21d02676c05d00b207641258ced0ba11ba60ea84b08d971b2c276870f189a126c32b86010962075436b46cb8dd2313424d86570c0212c40ea86ca8dff0d8c37f4ced8c0212c2675c281041133a6014801903dd339e0db8206812b0e5401b821705de01542c0860716fa0eac04a81f899cb148c1884ce396e6014217dc38505f5338615f834c875b0e541d64cdf818e021a060c23f01812d3e1f7828b09fd014e5a78052904306d44104cdd8a8a10542204cdb88f210c266cc8030f9e0e843ee4989933e0e844c44cd7836209e40fa4cd5881e11a2661c4a7005d15d60df857495c32b8410a8cc299a730441bb4cd181be2db2289c5190a26147c0e18ccf850208124b8c4c312e133362418166999711fc2184cc9880a109a663c2eb190133160bd843d021d330e1088aea998301740da85789963147c2184caf88fe3122638c549089531b633b8c3498cf1ae461cc5690d6130d62818550985b148c28e844a978b06d411b4a85950a12d22bbc2730aed2e3609982c506992de629484e916412d462a8857b0cdd2856306860b166e2e24004810e940b14b45904a0384f22f124fdc5db05b102a6054809b03550ede1cb83b693f327e450289f7028a280a4fcc9f913f6051c50a49f98292050c4fc4b4f8026001461c4b0b893212ba582c47519592bd6275855c954b10ec5524af1872a30b2570cae104362bd2563cb9b05a5290e106821114851a963528c7895870ad40ea849918f214e45b84ac188ee04cc0b04abb86c60e3a55cc4770ab92a8e10a821115d129fe27581e318ca0b8a351c6b10ade1a8a53ec16f1869014e02981f694db06c44b8c27b03ed259605880a1035525860b7837d16f124862a3856292371174094411382e60354089482184e607ea382c163185e1bee06c813e8df30fbc1cd83c28c67103422045f78ca618ca283c11b0625140e29885330a6a141c281856b0ad215b4536865d0bee29f44b08c0106aa1be437d872306c6242c477847118e2048c1a146fb98020d544b288f308e231c41b681230686248237ccc010cea0a441aa86f90e0a25c438388f309f60dd41b680b512ea24841a08343044a048c09288a9104201cc23e872502c51be6600867505220d54391836906c6245c37d86f911de13ec1a08343016a246c1128123024a068c44d881b00e62d42536ca6d14fb243c391896894db29b44b0c9070e462582536cc010cea13c41488a6d14fa1c8c1b489170df61be427d80b5123613841da83fb11ed29f65368c010cea0a44278870512e21c1c47984fb06ea02d44ba84e1076a0fec4a94a6d8cea13c46008a7d06ca259460f8a6d12e929f633a84f11216307c48d8a6d876613823ebc5e30cf215423a9c78d0ea603b43eb4a0d809a081401280b48e870ae40928b4e8e77150c2b04737881a1ca62a685248cd3126c25745058a0a141c33447238a8e0d942b247218ab61c4e0b18161007a0212385c49b18da138237ec2c301ea0b9a37bc49b0c7e192c27046ef89e6127427046e389da01fc13146e182be1b842aa853d0dc3029401282030d22057c053806700ca137434984ff0dc61bec37087370e8a1cfc18f81f315e22bfc26f8b048dc7029401282030ad21cec37e86e30e861bdc0f984f3062e2c12376c49b0d9312c4352cc670c911a4e030806509d6078c13246918d261a440af8b268d3f14f42b246918d3e1a6c34886a502be301437786c90dda11ec3858a0d0e451c2e377869b0d920294032802500c604943a18225158e2a8c177820315751bb6389806f0dda08943a146ed80c201940318a6d024a2a8439146c783e62f52360c02504051a9635285690df5) (q (ReplayFast.packedGroup 6 0x118444e88e2916315ac00a88b11b0214ac45ac40d116923262ee82d901d610c2458c5751b0222c4230889d167a1e542b7812313822ee4318880d080e126c6bf891e916b0d8c2a28b45184522c623080150c361fca44ec0150de703ec1738d811aea0d8c0dc834a8c43143c2f182d3062e222200ac09b002a188437986f58ad2274a379c56b0c43005404d8461100910fe5b88c78802b00542a28d44838f15cc455410b99fa35da00acd81169604cc2ba8015021610fc6a081c70c4226cc45888d51206269c24d81d9056a0c642028ac68c43005421f856913b60054085843f0ad2071c4708403089e15d46a0849b121e0ad418c8b50874719bc2a841c79b0215d400a843f1a82042c5a5813306c614b415f86e51aea06e40e38d83166a0b9c18a80eb0aa219c430f83a2887f005423087fc874710a42028d00873f0ad418c8ac682171f5400acd810aea2d2c099812308c205042b5856f021622d400a87ed169604cc091880d0806126c4e88bb90c6218046bf889c821715ac3ef401591b2237437a86f311ce23245168403090e2ee424d853b11d210fc318839f0746042c310862d002a31da45acd81169604bc099812306c6118429682bf0dca35d401681b9083e0b9c0e280eb0a861fb463b86230c3a19145a988b51772220465a89ca9b07113c3f14d7b8c82187c6598d7b0851360623089689ab30cdc59a47f58fea15bc401442b8c4e10aa6a2cc4b1a7d11866ac8d3e887f10fc23046c98a7a155418a86c89a7f34fc6a2407b80f633326bfc2b50a7618b26bec12302c135ee07581cb05cd35e62408d389aef126c2714d6983b21bb26b0c49d0a7213cc314c1f3098910fe314843e99eb0fc467a4d5d8bee13826a1c02d083d33b61b7863505161b92664c42b19de19a259fc4ef0ab923a66b48d5c8e4314f46a146df866232aa272c3a1199233bc25a409b89ca23a415f809b16960d8c3728d7519da06e41738151071e0ab4050856709fe1b5e2a18c4a8d5b0cdc17244e58a7a312c04dc09b1a8906ae20186628137026c26d88e88137026c5bc81ab0d5a048c2b7856b09b625a41b186e50446274427289ee8d5b136c6b041ab96f20afc0998b3f166a0d4467085290e4211dc23586df0dae1ab405881aa8e4311dc09983850aba1c8435686ca9a0310042018d01134d35d61b186e519da08d2273c4f11a2913964c683b509ca26942fb8b1c89cb139c272849d09e227b46b9c5430ac535c620b8d009adf105c2924d6d81ee079c1734d698c6218846644d13856a074468948e991d204cc6b0c96916970d8c5a548e99ac235a447488e29ad335846aac56b1aa90aee2788560802b0aec00a80ee9ac335846b48d6b938a15bc4e84d698ad615a44e14d619ac2359e6a487fc9ac315ac2b489db1abe2de46b0840512d226041da8d630c62177448788bf056a0c6416981d1110d2d365a68b169acb15146254d639aa211926b0c09b19f5357e39189689abb10142304d5b82c205940618084963b101458b48cd852e091a191c323064a1d8a190c3210ee502a66a6834a813712040548b79013602a458e88cd1ab314f46254d57878a0fbc68a40a98902355c15f80fb05ca10c40548d05066d355e58e8d570ad623a62b788e89aaf238c6aac56911c135460918d088153146c625409b857e03ec17284311a960b9c19784110826079c591809b015235426a9c78b08a21e1a6a8c08502cd353e0318065069d22e62068d008aeb34d40978d350aea04ac08d48b591722ee445a4d4d85960b340174d4b80c601840b24d47894607220d5c1ab02c52d2e1a7834d00ca14745a54b1d963a352c29e8d469a1334246254d4b963a15ac6a4c56f101d351e6258d3f8ae615bc3e44cff99fe0f6a58ec61b16392cae13f8234963b30cc2948d471a7e2de46a2836318961a7c32e85670a5e150c59589c513ba24444c1822309e22c744ec4d478a36312c6a2c7fb0ae21f026a1c3310aa930ce2b487fa963b0ad458e8407093a30ca5a5c36316960d3c14585629a8314cc29a89028aeb0b141b685470aea0c4a69fc2c519e60db42a38b4586962d142924d3d86321e7a69dc1d105a534e6206842c9a6f2ccc0f44d35858a0db41a64aa3858a0db41a546298c5218c2286caa30a1934460ec8d109a6721a42b988889a6300ac00e80fe894f152c25385248aeb15d41a54d2f86a20d3414482349a5b15242924a9f953e0b62695c473081e010421844b3874212ca694c405135f100c4d74b5587422d52689c31705a531861d08c60884f344c31184269a4f2964692c43d14bd348e08c844a8a1b0d8c32e44b381da14342594d21874212ba68fc51b0ac9347615a85390af5227644e81d91965346e15a82d29a33152c1884d1789362a7a68ac53d0ac1344e32286689a2307544204d0f858a0d841a64d0d8a3611a2323c03f0105143632386490bc6189416b850d0855342e20e813508d1342628e8b3c9a0f0fac1e14d0586da340e2a3856498870e845a1465d8cba15922d6c5ad188534062a2852499ff0fac1e44cfd8cae180433445f58bea0d1267dccfb0ade15a44cd4cfb933215ac4d2496992d215c42b6896b8ae6277a4b4c96b0ad615a44b4496b92f215bc4b54cf984fe08ea623c653188d33de00e81ee92eb15b44ba4cf587f202d2679c36d124133c623d8bec99df18943234ced8516) (ReplayFast.packedGroup 6 0x158222fc3b51aba117a2e7c4ed1641138e123822509c6173a500c49d080e34724ffc06100ca098c030801700ca009427581ef04bd0bde0a38a728213042417b49fd93fe318c4fe823f1401318e1208243144d2f5e05280a30d220dda0a2c14503251c2638485710e8928ee032806318c5289631e8bd70e2927fe4ff8a25048a28ea32bc407076a35fc32b84e0996311fc6588d9c8157099413380ab179d37de13280c50105344625181dd1b39237e2b58569121d22ee2b787fc8e931df43cd80ed0e91225e192876c8aaf15ac3b545178a2e0094032801700c22a042ab8690908f211c46f81d3112d220e68888bb03a2220a328c50b05a515fe2bf86509beb181c3154def9bd21fda5a4cbd91b4d15662ac8c010cea12541488def169137ce24c8b7196e212ba6f8c5690f2537be2888515030211126bbc79503b22012684c4530ff5111e28885150096111a1a2c2b7044a0d12314c5390c5117162e28d76984b05fc6844c138a56304a237c1d5062e0ad4376444b88de30942254ded86c60e2a1a0c355068137a63fd84d91bd137ae01e80889bd315a43fe4c5998b200ba6f3c415073137960f982b905e90b361a882dd059a04126f1c55b02c5008601680250042006c0544de18a5611cc2ae4db98ab6098a55ac4811b7129c612882aa8293052453881471569377e06c80dd08d13776240843094d70bb46ee4149829229c20a1c149028629aa6eec27903f10e761de839c80a70f9c0294ddb851608ea6cfc53903e6367a545c0cb09292a1e5268a87028a2a2a538ca75028629c26ecc395036a0f9c32f488b8ad2222a6ebc56910a137562b488608d831b0405a4dd385c20e4a6e6c0351b990c161048205060a070a087c0d5021d37460df8b808c0707143014dcf899614926e6c21b009d372e0188050868701bc3bd41f785720d0a0d8c1b103ed37260df82870405363606f8d8c846f003400982368e9b1ef40c7874c9b8f144c65284be9b8b011402382f89b8711c42344dc181ae04726dfc28f041136f60c4811e94df03b45374dbb8a3e11a2574c52d15d136e6588842c9b6f0ca45ad4db5865230226d9c17f026d36c627682aa9b5f055409c4dad80862e12366c06500c2097c3664dab85de085c5b54da987ca2fda6d3c3df072e0ea22c6c3cd0b19246e248817112352fae0bd8bea9b4b0d542b24da3817e013a614c51b185136861f381b10cbd2ee60928bb89b3f0ae41ab82f49b3b13a425f413188ee04c2637c47318dd1bfe06b86fe992700b464945c184fa1702618c16f186119f60c4867c942b011450a465f8986197c4b842a5854e0a9405a4d9b86c60e3c1538b4a9b3314f42b082910d3d365e32084b489fb150c27e85629b2b30ac2b34b4981962e920a5c14b16922eb26c9c0e5027136460d18d6e9b1f0eec2334d818aca35be1b483670169326e1f68560991b099c13282a504750f6e030806707b5316662c8c9a990f146c28e80e889a7134c2924c2f834230ba611c17f027d2c260b3816301b2323220bc2c9027d0c9e20b839c864715346b7432186423604191832695d30af46434247844a091a573c33915d12a0e20884309503018c032835094ef29dc5848a8304862bba53bca77047e09145404a7794ee090457341318262308a6c6c1850235362e0dc82389b130afc1724d87830e04fa61ec029187934f669e878a81a3034408743c1851208ea116c4df04590e661cc83c09b0b0c4418681890235360e14682049b030c8c3c04729857a1ca24d7c33d0ec1118623089af132928f609684689453152c62c85248c9700cc02844e38c96138a39bca3d14521cdc56f4d7783a208826bac1d1174d35161888d4181c6149264dc54d19353406078802e99fb0cdc1714cc385820b0c0174c59858e330a51ecc591479330e164802e98ef0a3c1024c59843608345194b3f967e1f2a51ecaf30e6e28f2167c2cf0a490c863ca83210f950c9e193875c97db1f2c3d3831b0ee523b608b8c588e4b11f45f640db81b603742924705856e0ad447640738e4a02d40398704984710742344c198ad22c4a5a2c47d0ab92cfe3dd844f0f791f863e9844f0fc12b1e20d83c2950b1f6c22787e88de7008c37943d387a61572516c5750f9526ce54282d2934f0c5c3b942fb88fa0bea4bac47d167d257e2b48974920700540d083631481239e2b4880a91c7101420189ac90f7100c43d48dd856a35a2464c6710aa122a62b68569115122d62b4856d0f9122c6202840312bd1bd62b489a08de7005c0828d4a833f067c600410b8446042a17dc1a10929067e23e8cab092a067c17d44278806109a095c37102560d32310c52d167d186e1fb80148aeb15c44074461880a101c4c8409b87f60fcc05a4015802a026c2ba84610dea27522fbc5f7162d15d62b5801508c2026c168c56f13cd005600a848105a2148c2308d8108620b1415f83631696054452042d191620b442308c1913b90b4600a8d810a5622d430d8569116215d445f86f30c3622c469e861b1162350437981d90ad2126c00a8d8109020b4423083630696088c31088c90ba2091c14988d9866a0e2a310c401073e243a30dc0151b0214ac45a86f31162118446081d9002a186c4e2849b136e101c2ba89110a760ad431048d5894a330a44ec61d0851129e253802e8de7005444e856911621bcc470489d9162)))) (q (q (ReplayFast.packedGroup 6 0x29621bec0df148e016c13b817504f629340238e150b2e2dbc1be84d1898629621bec35504f6293407080df005203041858a4f10420bac08f430b869a08ea13dc0df148e016c07180e104ee27c413d82eb06160c24181852514aa294c0ba8a590092134c2688a61135e2bb41f38a4f067a144c2cb85fd17d20de41bd837d14a22ecc524451395da293c00f8023018202dc05a83eb13ee296c28984df10bd285619d823a89f327c4060811f0a92373a269c029040909ee014820284ef09ec1348029040629640158023003e006413d84d314c209dc5278aed1a9a09f452a8349061203a420e836104e2294413484f914b62f0c1e444f98056008c00f801904f6134c5308277149e2bb46a6827d14aa0d2418480e90832107452282eb148e033c52f845d087a1d0427c89aa935f0b2406f83090699134e13d826900522e02268c4d109a509ee00f8a4d04e709ec53080c107da09ca41dcd15066d1cae060811a8cff046c522411384f610f426181128cb3328c6e641918b02181c2c18c0f14aa296452b8279072a070452781b50e56033c0c8828514c20f9c26183aa832307045278c0f14aa161c2db85810b9203046038c1708920de411e8a49176e08ac0b7833b148e25840c841c184fe07022e0c2151b45152e1428ba4845b0e541f384c1075618442c58037035e29241168a4d031232ec528422d806e0e541f384c1075618442c5822d14a202fc028422d806e06bc5da8a48835f02f4028418993ee033406089f1149a062410b821114a6292c64b8389032b09645984189949a13044fb818914a6112413f8a4f1bb2295a0c4c3e7031229ac536857714aa292c5278283038106262e18b7d0c2216041d5800700a9061652781af04ee08b20b4cca91499044650a83a8818327dc0608a55030606240c38a49148a322452f80bd14ae296401b8ce3198903060608a4d02d202bc13c8111148a06140c08a4714be292402d80bd0b82294432c854b0b6606522a5c0c1149a011c0b4854a8cb30de460345c1822229140c08a49017a297c0b4837f0b8206560ca849114b917060888a450302292405e8185148e016c52f80c1149a09e402381690b66152e2c7823387ca2962088c0c1149a0bc40b482331a4e0442119c0c1149a0bc413c8169015e16942fe8b6f046608545288c07075f0de41af4233818229341788169015e280c66b8b6b017e292c5278a510383093c60b40d5817e27da060c9f7077203540c08a49017a0614523818914aa0ebc04e80af009e16042c485c90bae07041018dc9035e06dc5278a4b018208ac5e08a50838303540c08a49031229541d7830314a60df4391876281ab29144fb823301a906fe5278a4b14a2097c11f883a81ab29240c18a5514be05fc52380af037e080c71282eb14c22dfc1f4827d0b4a03542fe80bf0b8106fe524818314aa05fc52383af038206fc4d78a4e846708cc7108a60846727dc05e83af02d2385432c867f0002000c01a8b8b149609c413b854b14a208cc527467f875e196405e81690cfe013c0048ca68cff010c1d78169017a196433f8b85148e09f40c38a54875f02bc4fb83af19460824525821b184e29445228e1d180d0ebe4fb84c1099e298452c83e7075e29140c08a49017a388a1d7c4cf14c229641f38e27075e297a713c9f7013a02bc10181b71496086c52882af1c3b27dc10e8a53043629441c483831c3a29221d7ca59087a13040b482eb0222169c30883ae9c4b02bc5c043ad875a295a4d7c353135d122e21b8da9091618dc30645c18b8229421d7c43d075d19661758dc9149e09dc02e80af040606dc52589f71c2a196270ec9f7017a02bc70e82eb041213042678a5914c20f9c711caf114ad38764fb80bd14aa38845308e1d14b1388605880af1c3f133c27f4e1d82d209f41f38d25142a2e4c02e8e1b801a293c1d884c11951152e05785011946152c26785629b9b37345254e199b9201745274593849e0ab206ac0d500b605a4057859286d70bac101423396c60dac1194e17819a29425f8c4c1050e293c0228bd10c160ebc52c41fb8012002c5f8411383f6168c0894e1587d2297a0d8c2110361384e0b6816f1c2329141848a549a8303846a04e0f82322912705c435087a382a706c1111489374619d8961828204da1adc37d02de017413a809712c217ec0a08be906b6291c19d813697a3017413a8b8884e709b41398a5117a2293a613c21d0422294c1818a4c8a27087c2898a508d83013c1dcc03714ad07fe134826b04da09c45278a4d1ba22982090c1ff038206fc0db825f069630340df81b704ca13b42ad81c106a2097c52781ff040213040168029009a059c09c845b019a341c3608a5f14b6309c1f6812114c2291426f843d0771382e0908a449c130f9452f4bc580ba2f1265dc21513ed2eae0be8a5e96b7037c5238b5782ee297a544cb57175513362668cba94cf0b8c5ad8a63808204020e3c1c7118105260a48a88947b12642634243817a0642120c241048608fc533424194c6090455449e388ee28f24c4c98913c5381e6548ca504c900465c78a1500220ea2702c351030e0d2a701c76b0ec6063c3a34e0181ca04da6ffc40d1a590e7e29a839e9bfb03ec2408d4a9bf7100c22784289bf313a423f83da9abb11e42194c63802e00940f747078ada15a43834b2186520d941874a7389fe) (q (ReplayFast.packedGroup 6 0x30345244045819a152a009c06714b60f7c52c400594b2382452f8029008e2934022828d06d6011c5268045051a004c522817b14b210f40028a4704ee033c04b8b9d00ba293c06fc34915d9025e01480de808b011c526802914aa025c02280d514a20a0406fc12909820812022ca5501be29640678013148a025c5f585a70c222e440238a4d02f610f40028a4701ca011413b8029173a2f440068a4f07620a1c260820b0a8e0c3a06fca59019e004c522809717d6169c3088b91008e29340bd843d008a09dc06f8b9d17a2386a06fc005148e039c4f880d514a20a0418284c10251025e0238a4d012e294406a82eb002629140bd8a59087a00a41038bf10405011e0098a45008e0bc40898a54808f04d45288a59008e298426180df002629140bd843d04ee033c09481fb1739044e09a8a51008e004c52282eb05de294c1c1883a81bf29640098a45019e09fc1418a4f14aa0bc406f8bea808f04d45288285008e0014523802b0052017402f8a4f0226296a023c13514a20a141858046826b04d44fb4177898632ec00f413581aa004c522817b14b210f40028a4704ee00ac0148215003e130c530804700ba017c5278a5b0516044e1f7823b026a0f22023c013148a09dc0bd8a59087a033c5c7401f8c1e08dc1d84005808e0014530801f004603041428bd3000a0fb45304047800a29841f68a59002629145288a5f087a03540b9827700b601141be85990bfe00ac246845b08ba05da002c047149a004c522817314b209dc26183e7000a044c52880d5037e27dc178818914a9044e0028a59008e29340098a4504fe0a0c5278a55036a0bc40898a5e800b29640238a4d0986004c52280cf003e008c060822f000a02dc06a8129016a294417882ef07d629545298a5f14b60e0c5cf8a24800b29641f38047149a004c522817300b6011413b859716de09ec5288cbb12e227dc0028b8484f7004c5228047149a06fc1778a5305e20f6452a41bf837e2962117ca5907ce011c52684c3002629140b9805b04ee033c1758b8b025329640098a45019e007c01180c1016e02d41f58a5f0e82296a023c0290252011c06a8ccf14a1011e094837d0052011c117412994b200a4094828d04f6080c1758e09045d09ee2608a5900262914067801f004600a406080b701aa02d452883eb175e297c52d82eb0e8104a60098123190e00a409480d514a22ebc1408c0705920c3c4fb8389017a2922094ca55099e04a452c8a61037f0f9c0df422f94b206fe0098a4500b605cc06782771a4a2e72094ca5914c20f9c0098a4502e6016c0228277019e00ac01482eb012e294406a82031b9216440598a4f0b520cf4094845b0792134c52d418985060a245288a4f01aa08545e2412782f6297a06fc5a31041025e140802906d5011e175820680272964093801314c20a3c526828b149e09dc1428a51008e037c523829114aa0cf406a8b5b00b6033c0c481290b56382404b4189824e004c530828f149a0a1452889f70312160c1dc85c08313116c093801314c20a1414880e101be0a2c1a98a4714aa293c19e801914a20a3c5268cbb037e06d413b89f7016600ac01485bd0c0a08ac117823d03da0f242558a5b14ae0e5c1da8037074d004e5ad812701be291c02d827700262944140827b06ba27dc52c8a4d008e0f9c2c880bd031229221aec127002629441408a4d01be291c1418a5504fe293c19e80e106a6296426187b284f7037c5238127002629441418a5504fe293c19e8281149a06d45ad80b304ee033c01585bd0b5208bc09484df08b605de1e48a5a8027296406f8a47024e004c526828d14aa0a1c527833d16b6035402d827713ee010c1f380970bf605dc529837b06b905de07080e300520c0c27c8206802732ec06a8a5f07d22d6c02380df148e016c13b8b890c16165c5b780c114b2130c4b885b900260bac1d88435023d05d60658a48824f05d452d812701be038c015848882eb05dc53086150046007c0608127016a02dc13d8a4d008e037c523805b04ee033c01483e314b2130c0658a4902d6025c5e285ab14be05d452741778c2a008c00f80c1024e02d405b827b149a011c06f8a4700b6038c13b80cf005600a452f81770912296c1f080970b561c5419d823b149e2f1426084fe8c2b008c00f80c1024e02d413d8a4d031b32ec70b4127824e295413d8a4d01be038430a818d0c6e32ec52889f7042e294c1a88bfe8c6f18540c68a4f07ba02840938a5504f6293406f8a4704ee008c5f28a5914c2297c2618177178918560938a5513ee02fc05e8a5114920fd439c4513842e303c529418d81be291c5ab83eb01be291c02d827707ba09ec5268047012e16ac06780290319134e38a8a5e831b297c52d8175942a1c52093c0df148e0384067802906aa049c0ba85ab09a60fbc0c68a5e89a7037c523802b01c2038c0ba85ab06aa033c0148a5f0912063652d8715067a0632244c3c9078611d42344175824e0c2c06f8a4702ea09ec526804700b609dc04b837d8466297a185c01f0046030405b8ba4824f037c523817506aa0384067801f004600a40608a6106fa02dc05a83eb14b2297c52d845d024e1854321818d8616293a093ca5f07d6296c22e808f0b5618dc09384890282123c0c68b3b14910df653080df148e05d413d8a4d008e016c13b8e151712182c1be84350e1e) (ReplayFast.packedGroup 6 0xdf44fb800900022934001800505fe294c10f821d14a2292c0db804714ad001600389f716ca292c10d8e168007014c0048001149a00140098a45000e02dc4fb8043170a000c01a8b8b14960bac00f400580ba016c52780df148d000600580090026291400380b7009629440078379000216042c38589000a16dc2eb8a49054605b431c40018016001c05b89f7009e014c000804c800b2df42cf8013148a001c4fb8005070a06745298dab17e6044a007c00b0012004c522800f024e0132029c013015901360058007016e27dc021858f0b02015a007c013148a001c05b89f700ba016c0488a4f148e331c007404b819a001a005c18d000d00260038e17001227dc005821b042a013452581b71499002e00380b713ee004c5228a5502f2002c5018a4c801700244fb800b006a292c00fc1b7000e027c101400b8026291452a817913ee010c00380b7170a002452a8013148a001c04f805d0002002c527801f149606e4026804b0b022df402985011499014e17881f4809b001c04f89f7042a080c526404b800e02dc02789f6803f00240098a4514aa27dc10d801f149a0bc4369401f9c32002652a80071c2e007c02d8a4700120bac0098a4502f2001c4fb80050182032c524837f172e04342d281410bfa039200fc2eb002629140bc8007016e27dc021858f171216cc5c88013148a05e400380b713ee010c00280c1019603345248a5116fe0dfc6188a471ba2090a009c007019a29645288013149a05a421a8a5f04da27dc10a800707ca007c0b88174803f001c05b804b003d004e5288007016e27dc00280c102320c0c529821f00261604360401394a217e4060800502320c0c529830914aa0dec13782eb14be02541af400794b2001406080070126014a003c0050182001c1758e0f024e019a003c04d149a012c4fb8013042a09b40fc8b7d0b02170c308806701aa0014060804f000e0ec421a811b015b049c5224067800a0304029c05317ea019a025c4c30095019e7048013009a293413680d502ee012a029c0530097012c5304053802601345268a4504da03541f38d2502ed0136026828d14aa0a1c527828f14c209a400980d513ee019c52580ad043e294c52c8a57045a014a056c287149e01741468a55051e298413480d513ee296452b83e7006e2eac6d6406780ba010c01a821b047e06cc02785810b1217242eb8c83176e019c14f835909ea163a026c04d01822e5452d8a5914be004c00280c1009629840568271072e0f7c02f80d513ee010c00280c11712165c30585fd019e18f41d88a451c160c0c18482eb14a629541bd835e819f09c406a89f7008631042c084c10cb102b604a817b1c1d019e1358188802729440d88a59009629840568013149a295c1ca89f714ae00dc1f383ab019e184410b858b037d004e0258a61002603040268bcb179e019c5278a5b09be1aba056c0ad14b2295c1ca804b14c20f9c0d889f700860eac067860b0a2604841578a55149209fc05e8128824327dc06089f104220aac0ca8a4a819f0f9c32f8da1036a292c0e08a4e815b2ec4526409784fe164a009ca590166004c15781b1012e29344fb80cf149202f41ee80ad00860014060804b07d609cc5308a5f14b605c402f8b890c16328431e84350cfd033e1bc89f707120e1c5298a55042e09e41768a6b0b7e17ec52f817d06bd025e5e3855b1c0e133c5308bc7047a06c41ee80b307d6297c04b8a5a8027296405980cf055a0f7405989f700860014060823d030a0abc1288259149e292c02e81b3042208745268a5308920e0c524816714aa02f40b7801304ea165c6758baf0b9a04841158134830b27c42ae40cf94b206c41ee80b300960fac53082ad14be296c11e8097149a070c52581c1149e137c2dd4097872e025c1d886090c1a16f459b85fb030a0bac04a80cf1c1906165d78dc90309033e04a80cf061209f452a4097887a025a0e1c3971b41025e04b8a44837f06bc5298389149106c60d88a4d0096134453041b189820a046528ca919d6301c156826509d62d6426e4191838608120c4c23f05410396072813682d300143954135826e291a04ac17b02fa3842009c0bd05d6010c00280c1012a294409a8a5300260d6a09ac09514a209d402e80bd05d60c0c52280131a4e2e4a009c0cd01820f740098bca812b384c05e82eb012a0ee4028409586fe160404a85f901cb0cec53e4095800a03042c085870bf216dc5f4824312c2291a029c3e704e2035404a8a4f00ba03945268cbb00a5039652e8b8319ce29541818a45087605e4008409584e2035404a8ca901c904a6527816f17a1025602981688097012c52880951492297452c8a5714be08cc0b884910915044e5278c9d148d039665d8a4c812b0fb406080cb13ee039410a80951499039606a83ed0252044c527858101ca00145be857716d613041758bdd148a0bc438d8a54825327dc06583ed00ca0a2c3368a4514b2297421d805717b2369c52d8b4f09820eb2072ca4d01ca027c70f411380ae27da072c0c1012b0a3c2678a0c809730ac52c84cf149a27dc2608a57006e012c5298703181e292452a80bd035e09e42c0819116fa06c4525404b806e0e540608217012a015452285810096181c02280130755033e1758309180e0ebc52a4097800a03045fa40478502296410284c1099e298470a8af1017a))) (q (ReplayFast.packedGroup 6 0x317c218841302c9182615b8d68870f0e1c2b2427384e61592302c36517ae17222ffc4ff0acd15fe6c38564832b15140ca41658afe0592139c2731b0d17f609f81628bf70cd42be4595855e097a0f8c59503e2158a2fcc0fb0a461ab22fbc403087d0ede0c282e6865b0cb41db43e5865a0f921d5c32d07550ea619683a8845f0cb41174323865a0c8a072c32d01c917be19688d482f70cb40bd410d865a0432022c32d0089001619680048baf0cb451444a1865a12822eac32d1b0117361968ab481530cb405442a5865a0a922e4c32d1add170e1968d908b830cb4661409b865a026a039c32d00e516fe1968cf484df0cb413745bd865a1c322ddc32d187d16e61968b22816b0cb405a45b3865a2c52017c32d005d16ae1968b108b53195432645a786da30021b8c3710d3d0c36196853d061916962768cac8b472ca430d459f9b862b1c235443f893214dc21f459d983611aa2ccc32d008a15f22cbcc611191164e1968543036236020fbc12503ed0f6624e8a8c851308ec6ed82890ac504460888cb280af151c02b41118222192219fc49b076a10141d083d91886198c311833f188d090e196856506d2360415282428b2303ac44e44e787420ed4273870a8b1f0ed41d082bb0e1516260148d428b070cb4550830c8a1b312c28d84710a1a119a2bfcc2302cd15de19680f71a01156606b811a8a97350408d451383c6099a280c4e909f311ec65644f596a62ee2271c40303d9123624682e689bf03ec38e85231bb9134e07d848d0e39134654a8a0b04222a42261c68b15c62bdc10d8a36894f14ac22bc4790ab90cb661c86b9065a0c5459341ab893206aa219c06f04990cb66338b27191e10cc22b832f065a136434e86990d1e100c26d86a909861a12219c6a30866155428d8c72886713643548457065e11e426d8b59094e134436e86d10d9e126415a8d1d0bb210cc16a44d188ae0cbc26d8b59094e1a3c261c68915861a9a253c40118e61a8a248c2111555115e22b86b0891b148c218448b89d6304a02ec07f00b9022e045805089132dcc087445f81f6377429182e488af15c434a42138426289a116c3a1045910ce07584328893086c51c401f8c7e19242f685d50bc6007a223c3ef0ac1105e2b7895081cf039c6ad43e79106211a1f2c063184104462ea8246802301bc000400d8022003408843e38e0e1c221efc96f0ae2279a1eec56b13a50f661da8b5487930a5414d88c4877332cc3228c6c876f2c442184323864631621d8cd8318ee24821d7c40712b10eb62b48928875714941d4c41d083600ba1abc91f12f20d5c4a84299912a211414c8868874f1274279845e87372c4c4ef89c1089a26921c4c44f0fb90dfe1f783c2868f061c1a38e0086fb2d742a8437b86c60d2a1b5c75701da1e4a1afc79b0f4e113c3ce435d9672043a1adc84f10a6114c426427f84fe184c6d34359880e04940fc4353814202c40d2434986e613f21a2c5eb0a3e3672143c6270ccd07de0fb85ef050d0cf624f80128677018412f431b840a32a4140825e84d3148428f811501d1011e023828d04d10c463e980ed0f110c3e54581a509290c362b0822f8aca08bc24a430b8ae22542184c7df0eb203b43ca41f786ae07da181c931103e03b446542f1830e051a177c7fb0f92063c3ab42ed8df2119a175c56b0ad226d20c6c18d08d90a8e2b7898c817705ac05d422f819608ba094c03702510a862238558853f14ac6ff428b8a8e2c82143c31b1b3d09fe1ef83b6812711ec049427b89da2c1213cc4711b1d09de05c8dca84eb10dc6d4427388e61cd2061c159018503560a880d484e31034639426f804e324a136c2c91a8909ae668867c82e714b439441458632269a05dc0bb0289043e0b9810e84d3146c6724251851a0822116c499089e08b20dfc499037e33bc69042458b9e0052121c19d072508b61168b42848308040e4423d8566199211bc0eb1af908ce24c8628845f0fb4002422d996e188a115c40f1a562fba105c1bd097230ea101c1d103a623920c4c189048229920ffc49f1a5907ee0998d2e83230c3c188828d032107e61da85f709c107d609281f680af0d9402b41ed857219920e1c1d90c82176c32884b0837f113462141b5874206d20b6c16d032506de69884a9168e006c07f41b5856e26ca0d9c4cf1b7d06c62a1819589f615820c6c467027906260348241154e09145584185803600a4080417d813e2fea0bdc0f701e223520bbc7550fb203b43c7417587ca124421b83a91bea115a0b4c5430ac9051e2ce8564811f18242c183a9011e014209acdc117763002094c91b174206ba093c041007e0592090c3a11991044e6f2857f0c51043615e8ae9094d039625081e30025037e06c813881ab03640bf81388187030c067c03d01050306037822503e629e2056c1d5153d025663282e68127144459440918122024c50f821115a1024e10d820d143902465658a1b042a2b22040c029003207b2033c39b078d014e07b805280bb13b41334057857a0ca41c5838d163e0c32029c1e118b5013e1b28c00809b30643fe87df089a1fb2025c2c5082d011e28d8523061d00d62948af4803f0adc0ec8345044a196c0a382d6802713ac25f400f889e310a005c1e101fa0b9a004c0c70101001e279849d09c500161488c98800703646d740018002012c0ff8a508003) (q (ReplayFast.packedGroup 6 0x26f44cf844d13b129f62b8856f0f810d461768aa1075508c623b8c2902660d446dd8231075525ce4b987a68f370544543879a92e71edc15c8a90875f22ac47a897312aa248c1d7896712ee14e438a41318262148c28e8a7c95231e9c3e888090fda1f7c29c87fd8932100c55b43a7901e1f4440487ed0fe61ff44068407090e0e9a546c57112e511964f7898d123e2704462883913a211944a84a8b89e60d62543c51b1b852a0e1bb856494fb15fc6e1496b92d625e253cc41914db2db42b24a6b8276061c2b24a67918a29962b888aa94c715c44aa400999fe00f40044a6189522cba007c9871376003c4ce46c195421b02423c5690ada140c42383be94bf340c34a8c1108e20dcc622859c94bb146c60e8dc2922f15a448b4a5b9a5e037c05782351c0929666ef810094af278c05a46438ad2190a52ac389101d063e0c78758949b03f4526408582ca021404e813e94a7100c6f94a519bee0982527c4711a1529362d58c72831f1ff40c787ca9497326c2ea4a49901e10fe2b789b7128224444ea89c513b20ae4203843e948f15ac3fd49f98742269217bc56b1865085e24e8112829313cc17b4143829227e410b8142908715a44214a45894214924b8c9711125282633a83ed0e35281e503820d1411290e3b8856f0ed51cd62e48734947315a44464a37922228be2b7891e8b97172c5b34a298ad21d5231ec5c10c79289e5058772889311245218a2f042a2bba224caf908922b92340cb250d0121062b58840944b203450fc56b0ff128762b4889094372d8c5b2838a803b00ac00e8100942b0e1c24a4a0b8ad21dc2501c09f015e069a47bc56911ed27de44a856f111127c62b788c093cf203c2b78dee843f087c10e821715b91bde37b8cb2814f029c3ec873a86530ca451d815e936713a460a49af8ade1fda31ec63d05c9269e6de856492e321b41da888092df11c42cf43d985720f623e3c9590f8d25b606583fe92c30b8c17280410359256e14284fe92b320344abc32f164d254e4f7856f13b924a62a38582865b0cb46584273882609ca196cdf908fe13a45418cff007e0cb4688800892431a542a384711a0a15842ce83ef0786167c48dc02b026d241623884948ccf01940308264812b199c0758094847b1544338849b047a35ea387c49d080a1c3a239c4731a7123ce27585291571165e18f8596912f078c44b48e1989e159a458c543068e149244bcdfb01d6225a1d7c8b1075d235624d8b7085970b2c11888cf86a2381406f48c989d632b244ec1e3112f317429080129043078c4104423884619a22fcc48101f617e4218488383aa346a14fc49f053d217e3e185711005213e1328cf904cd211e4ad859712a51d2e3a587ba9077081c39b436b86d61f72416cb4512d120ae23e881e8e17207c053871a8b771474385417d82fa16ea410c6fd01ca004c290800a860b02e4182481f8a8a08ba302c3630c09168e24185a2868f14741a344d39bfa134a145c2bd051510462088cca822714e408940ad864a02b2086c52d0219163615e8a66860b00e42c6422b8a5608aa140c28106092066347880881cb1a4c07240a99a9e02a23d5c7ab089e1eb2408c56907110d1e29183471b8519f62a1867c8fb313ec2ea431d8ad20c7233ec5ef0cf912962528d708fa701d466643af875e255a3cdcc8b0ac9039e0d0847d185e03640b140db8ab6149406d80e6873b129420d839c8cff027433f47898ad6243a3afc0fb1ab91d563d2831f0ee10ac612b82b0823b04746e0841319b50c7618e8867063e23ca1c4c3890fd51d062a185828ca315a4328473981da37ea39acd95071d1cae1fe85928e5315ac470471b98021c6c33a45338a6614d448345f3856a23ba17bc49d0be5050e543814305ee2aca38ac49d0e1f0ed42fa46f983720b02298c5310df115262a486328e1b1d7c3ae446d88da10540988d228e17148c220470985c60ba407b85c08e0f0cdc6c443b785c60b940408a6285830b041db47038ad620622fac2b90be91be629985351209191e2b5882a85db11c417645b98c8e0982176c51905d9134e24080fb1506134c21884130b711b762768c14868f0d1c2b246d38ada1d8a368c52909d22c622bfc57f025a051a367c4e91609000608180008d83158423883a9188a119a025cd8d00960c4a176c51f05da158235cc26504c21ac606280ce8d4732a4351465b8a8e0db45518ca90cb51abe06d81008d5b00fc02081668d5334243ee451389d6144a353c51906251a8e102828104c11a7604f80b307fd1a662b588108c8f191c13146958a8e0dd42b2468f8fb2113c3f3468988e21572342c019010919fe0cb8477025a1c4a236c41513c506360c680d908d919f62d585248cdb15ac1f34663912e1e322ebc52b0b56175a32fc373016909be00e826e8cb70af41898d8d19c118f607e863c827b036409e46598ad6275a328c56b1059190e3fd84510fd518f607a802e8b0711c42c143bf8ad215b44b6427988ce09e41df8d068c730db45c643dd8ad20f72136c26d1b0918de06c81008c5301fc24181628b4b11ec2d24465857208942324627890e1d0a258ccc10625007e24d801f0961188e3188b168beb08944674465876a101c09285f508c908be11785608c2b150c2f78524891b10c42468413082207840ed802e8c27159c0c18cd28c1f0d4c27f460b8902) (ReplayFast.packedGroup 6 0x634104841712a60e9c2cf82b9035613b45828461100a0ba41cd849b150e13cc36341ab874e0b441518378831b003c1d3859f03ea138c00385a50bfe20343db818d100a1fbc238859d07661e9c15c81ab101e08b440c41ab8b5206ac11689bd1312109a2d4c99f134a08b637785a91ac106363db852d09d61a2423083a71012127404a85f71211025615c81f3093a2f54279880e801f02542718c19012a237c271859f012a0824003883719f614c418f82b9001e15442768b050cde191c0c642098b3e07d4271800709d6078c53f804d041211241c187330ac9025626e800709c6167c11685a50a6214b427581e314fe1a2418a85f10b56189c1af85510ce2187c44b80951201189e31388190fc210141a3462783c613ac2a886710cee187c3278897012a26a46b089ac8b5720442b485310aa219c43178993149216aa2f8c1e309d614c454285510ce2187c3ed8095112e26aa116c5a50f5614c42f8822d0ffe189c316c56911dd189e18f85510ce219dc32786271286318449246279ac21ed2116c92f128a249c4a5822d126d17c6298852d09d6078c53f8689062a154433886770c3e193c2f88627112e025449a4627926223ac6b0892c8be324bc44b89368b3f1dcc2ab8dd7000e16942718a1d0a6217c42cf888b03ee189c201856910f9189e15c88d507421d922cfc59f10b517c650e852d09d629fc34483151baa07dc2c8834714711646202887a868f12740f685690ce20e2461a41f78ad221da0fac96909c6001c2d281f5068e11c419b82e305ca078452c41f5916a0e9c230859103ee17c424e81f5121223c42fbc81d123e23e4545890c83eb0c2c15c81f48be32a344f641f583e612745ea862d09e617c40fa4591916a0ca2271c007095b208426e44878ad2275a21fc56b11f50a8e15c839b19f615bc15189d9136e0e845294379857233ec1688379035727b44e089f903550de62b782a313b21ff44db42d185a22752007c5510ce2187c2b483dd18c2003c4be849909c50d5e4e7890885d3105c313846106ae0c541bc8a37074e0ae421f89d90bee12640e5857b0b220ba21abc37906ae179c3268a37074e35ac32c843f887e15bc4e0443f874e35ac09284870e8623a424c84ad087e27b232cc2b9111227644db81f30932131c17c843d0e850d5e1d3862f06ae12640f68909121a2ee44884627874e11844cf899b104e23fc4c886271329105e20b89408c8f14c42a8867119f619643238499105207b43814829880a100c41446598a621544338862f0ad2238c32c81ed121e242c5dc89068cb3126432c48378ad215ac49f47ff8ad224c23f7c7a7074e118415c8973103212645b887df07421f423d6c56911f918762b4886a8b9715a4401459f90ae217442c822d10a914762b489468a0315bc4a044f588a21eb2223c43905f10e9e1d389090a6e24621d3c5390a7626f2196c1110f6d06363f784050af6200424e87fe800f001c28e8a2d0d2215941b38a730142292a0a1c6d112d1030662f832c800f06341d383b701820e9c0a1818d05c6072c22380eb0d9e0f6427a839b000e20da27accfb12a634a4003842913a2277c4a889c1107213d430e43d98a6215ac2b48a1f19f6237c417893f13ae238c1ec40c1888e14040c6814305c6172c0e58a1b0b3e362c06089f6906f26fc4ee844d134503061518953000e23144a889ed123e030441c47758eea155a417c2eb1bf633ea3bac31f11bd0e9e1d389b309b90e9e26e859f088e063417183a70c6f12f46f0459f888e0bda0fbc8b5123a25dc0fb88368a03111c4b44465920a29742c1444789ba06340a18a2d0d220b8c02081df149a18dc080844701ba370a223c143145a1a440c682e303be2934280844708ca05260a4880c888f28a454a432994062252146c77708a21dd2104cceb04120a34417418d89ba23040a186d1066e0ca400e83150bfe041c0c68a95153e25620c6c471031a167c235851b088d0ca619482e10dfa03f452684a118e6146c0f881c9041236fc55549cf889a2442313c4990c4d07de4a789cf03ee27aa555c28d0ac5280e2b888688287050c26e41e786d204da0a1c14303ce0b9c34188c185ee359a003c56f000e2302417ca03071d1a0e29684bd0d110de641c856f105d0a8e15189828287018c01280610132028c3708207034a0cdc34381430d05079e172833705ce072c0f382f7101e1dec4ac856f000d079e26e81e705ca0cdc1bc83150a022a543e38a9f88ca05263ac88090f6e1e9c3f981490ef517fe05780b106d217fa54aca950ad2295254ac5310aa219c431785690b56239c3f883b50f9d29264d083b512f516ae3ee87f10f6a33543ab41e785ca2a5417381cb062a079c5248643153d079e17381df03ce16ac2174007911227644a08297000d2a9e1c28564953f14c42b485510ce215ac320888713a6275c65a88be952b11e466d851b045d28b645a8a2c9523266c1d089829057028c41549cb923e27044f789a503ea0ae4201853b09362e1a178c1b10a860bc219fc3df0aea23d44aa89631246259c4bb8b3f12ba14ec19f42f188e2167c17881688f37120c3cd84948bef27642fb89b6906700740c28a6086af20cc4de89cb17722762185c30b124507d641c895106ae247c0fa89d082930ae4092814885530aa42b3418d831a0f0c058810708d127e64fc898c950f))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c00340a792aa04844ae409592aa25dc1da896680f7001c19b8b35004a078c26e4025800e0afc19b8d89119e2cd40dc8a5a800f050c012854508da001a012c0fb028609ec04a8543000e03ec0a180250d221b3c3958131039601ec2b087d9033a374c1498de90ad620343bd832d100901ee1ce823d0d22150c23b817b0b8201ec093819d014e0f920bdc2e50a86158427d81690baa0e143e94131800e050c04a80250d2203ec2a181f1073a08f4384813102f615dc16e81c903661582098c2e70a46278c2df4025800e03ec0a188b5066e17e4012879b02620b920a4c1271ab503ee0a1800702be073c003814308ee065407d804d038e075c6a4814883af06540e78007028611dc07d804d038e0b4207dcdfd01f612320e7c14315420bc426e81c7800e050c23b88c9032b050c003819508ee18820cac4d7012905264cd89d513ba26dc5488426812b13740ca800702860524269815f13ee105c0e38a2f038e33ec1d389530ade27b404a89c0838f0e9c48889d9133627744db8095880602520cac4dd000e0524269814302be20dc2b487550ad614c44da890f1332275c4ed8403068d057e2a2846c8293001c17d800702860cdc098846505c9050e0a4880f029222ec0a182fb000d0526514815f02920fdc46f414983ea14b40a1800702be2de42e783cb045a08240ca85570292287c0e3849b057214d461a83b90ce219bc0e981d7039e190432a81ed0bca19a46268dc5074a15ac45b41498aae14d450f81c70292074c1dc422d87ee057a104c00702be2de426e41f5800e057c5bc83f707b906562a18a050a5a173c5bc848301f6117c0ca843102ca0f5c1398aa702c1063601f82b082bf15ac0c68de902bd071e2b486a8832b020437e418d8286001c34d872b02bf137426b8143000e14b40af84d3031a13ac2ae889d14fe03ac0ae8513070615942a283d8831b057c00384d30735057e00381430dc206343af852d168a14c4275847d034206540e3815f0412245c0fa868f063e30d4338861f0c5e15a447189c9130e10a411b8b16841315a44f441f58ad226720afc15f03ea1e8c47b849d06be15a444d890b0eaa08941da8673186907d618f88e70ad2238c1a3415f82be15a44bd415f8f5a1bd42b4849d131e264c0af88ae838f0eb4370818d0a5a2d1427581950ffe18b423e81a1063e15a44a6893b1272113c61a86710c3e18bc6fd8237163906566ea8a390c3a14c40ca8dd70b2214c4421856911221c5443f419590ea20fc426887110de12740afc3b5080e17d20a1c969000e22d40a1815f0a862fb419b852d168a16940f88db10329057e4b481c7000e17e445a815f067d071e26b8142832b07d4194414389ba050c0038195038d00960268024838f001c19b845f116a29fc2ba83ae832b25a40afcc01105619ea012cd3317da25ac19b82ab038e0a5c58640178df20a22003c007145a00941168bf9032a005c0118c0502be0404172852318e106560038a2d004a10541168357101e135c4028195101a0aec104877286af001c516841505ed0aee2a284ed0baa0a9c642807716ea0a2211ec36709f9052645288a11146227c202823c804b001c51686e1031a0d5c26e8a2d000e08b41bc8545004a0a2415d856902910d5e523880e8577078c53f8bdb07061592116c22d101e28b4003822d082a22ea116ca2d045a0d5c00384150ad21aa428182ba882b0634602844286af001c2a4822d09b90ba61b485b2845b28b4003854505d2009426b82070dc20d5c1bc8289090a29ac4648415089608b44f689ef13a2231448f8951107207cc0928cbe845b08b42b78910845b112c2b789dd13b2260c4e283b50459112e447885310c6224c43c888112e2211429c849d080a17d220aca2d000e151426b86e106ae0ba41bc848511920e6e2b482c18f1214d42b58a1f19f622fc4eb893f13861c3c4c04025804a077c1ab82c086f3151420a86750aca0a4427f83ef08950d5e296840d18a203f407a85bb14890ba6600818d0d262f5a0c6cc0106d219d414885b2801f0a5c4554007831a001c00784c113cd003e00780070b4a0ba455082f18e560bc2174c2e9031a001c00785a509ae150c27a837906ae203427185430736163c3f944f5929e24cc49e892b0b1e2522271c5a50fa10e6e38c872a86af0d5c4e54379800e135c0c6880485d3001c007818d104211e41cd854305d20de42718745045d138e00785a50a5a001c17683578ae20d5a1bcc379000d0d5e1ab88f487371cc439583de85db103c17688b086f31af439543578572298c411896312ee259c29d849b024a101c5a642e98e021cac18542d18ad214cc15dc56b0aae237c67d89d30b2e26020c6c007031a0bda151c4f50f5d063645a86b50e55003e0c6800f0546001a104c20913e10636003818d145906ae15d81ab14c90aee4628951107227bc4bc89d1044a049414a8ac483570a5c2b88823124625dc0d589668547135c402880f0ee61dec406820983a60a5c088850083eb203c1858571115625dc14b8225160d06fe15588451126218c40a8299110206ae11281251589003e00381ab09ae150c15d88df0c8614d41ee800f0ce2195441b856b0ad2287c35088be835722d40c6c6910e55003e3ba8550800f138c003800f031a08240d588ff121224644888357122a06fc174827b11f106ae00384e3001e) (ReplayFast.packedGroup 6 0x143a06bc56900ae22d400b86510e52153c53780ed0ad6177c2f088871302276c2e985b10c4a20bc06b88bf00de074462b824b024608945a5893e81af14a4275855d09ae12146b28378815f03b42158a6e814f10143f840a590ee29bc409405780ae0bda04ac335072502161aa8108810315ac44c40778ad615a445f40738a6a1f5c6894057916a005c2b48d5d18e6140c07584010a36104c26b805700e611e450a40738a9e1d5419a80ff003620ea02bc8511092223444882b5186e12745cd40538e1a0c7c025c3250ef9011e15b88ee804f15ac69e402594a2033c04f823a804712c41a640178a9e005600a8d5f000d005600b8007002a151c34a802306da34d431c85a71ae6133c0254023800e151c15e852d0046169401281e103b60d4400a8023002e06c40038695069201cc34d83e2804b008c00b800706921a546da80a50b65008e00a802307ee14b44ba402389ae005e00380170b4e196a00bc4dd002e2de400a401789ba001c01181e300ae25a401181df03c600540038547057a35b4296847d168a1a5425d852501b6005c170870b0ab2011a00bc0251a96005a012c14902ca00fc0424023800e151c011836d0ac9008e26e8007002a008c275852d1b6a20b2007c00f0531008e003807709ba005423e870b000e151c00a852d168a07c423e82bd05ce03dc171871d1a060dcc17f8d470d8208bc2968023096e149200bc4a10755005600380170b4e005200bc01700a600542678674802f02bc0298007057a025400b82e112c2346200bc01500a6001c6db8027015e076c0f0809512d236dc29682bd094a151c34a83490b4a005c490802500c202641578db9061d009e053801500a602bc6c58081004e001c02b8c010b1a09ac2214027800e151c15e829f081a009c07e8c50815f00540038053057a02bc28f852d099a19d2057c007002a05cc00380150a8e302453c8442814f135c02940958dd60052029ca090029009601783230a8e09a408a813b06ea0c4a00ac0070a8e005415e865b06da34d46c68313099e33ca00ac015000e151c15e852d012a014c012804105c21abc4b084cb1a3101de6da8968804b00940298007099e3042012c0a7000e36d400a8095030a151c15e810d004a13b45ed826500fa01dc08082af01ae050a012c0071b6a25a40038db5012a009400382bd002a025402980a71b6a13e427485470d2a156468c8315030a043408380af182211ec2ce83b3033a370c06e832914ce0f7c0e981b2815f0aac0ce81ab037d029e0038db512d2001c00a809518120c546da805301d6248426b8025108e11841ef880f101a15c40534053812a00540038547057a14b4029804105c204044b080dd0321014e00a8095030a001c2a382bd1b6a014c07a84ed0d4613746ce810d0a3e2f6c057826501ae01dc1898373055d03d60038015012a06141d880071b6a0aac0298015012a061411c812f0a8e0af42968a5f09f213a44194053802a02540c2805301ea081418d809f019d03d60038053002a02540c28547057a043407a84dc821b0f0411d81ed062503d627586b880a7001c00a8095030a0ec400a8deb000e36d404a8547057a14b402980dd01ae0c4c30182ab004a05ea029c007002a02546da82ab030a08e40978695125204dc0e38052812b073c36e852d000e0af400a81d704de073c07e80f5012a0b840ed81f50c7902560038db512d214b400382bd002a075c13780fd01ea073c6da80a5021a103c2f785d704020f1c120813d08ae29c445a830b041215c4411886912ce025409281fa841327bc44a883913a2263409283b503f71a2c55f40a580ca018404c80a50b2907d6051811b05160f8a057c4ed0a8e0af42968c0917b6099414080c5055e02bc1b9850683db02bc2ac41d7895a073e003805712d2001c23c80570d2a0c3a013c52d17dd008e0118027083d05ee53b817a83930a343bd41c7804a11220d9c4f1000e151c15e84cf1b0a0c540ce83df0dee27bc2b887c6833b15b461a86710c8222a42b4895f077e286443340478a3e0af4296826d008e08120cac3750cbd05ee4548a6682870dcc189412f809a06a42248e03025e2b3c56a823f15ad04be41e856d1089039634e8c0680a71b4c0df4025967e15c452a4015800e36dc516400b8fe60ed43e84007800e0afc0058b3d004a04bc00a80531896150c07284dc82630fb42b34015800e009400a800b05f60092095c5690ee5009600382bf00160dec1b180250256094c127838f0a5a3094340412b800e002c0128121024f1b5c26e412186c6004c28c8564804b001c012800b06c604aa07dc5691301009600382bf0016316c01288c080f72b8451a820d147d00961b18b3d0a1a037c06a80af013a285a005c007057e28ec296800b004a33f409984771682049c11881fa804b25a40038a3b00f604840f0800b03b60ea401282bf0a5a293c30a84dc80f7009400382bf01f601ea095c8e10dc903ee012800700163564115854309b901ee19b83b6804b25a409086830015003e1e489790792003a005c9690016009429685a3000d0096003852d00162d1415f8cfd025628ec012825306960dbc2d940258a5a002c5a284ef12d2001c15f800b19fa14b425e8b448017001c07d80250242010403d852d0a860b2c00586af09921cea005c2bf147614b400580f50cf904866ac800681f7)) (q (ReplayFast.packedGroup 6 0x15a42b588df11ba22fa02bc15f1aa9012e0b9854f0096020467d8057014e04e2040c04b1aa9015e24d854f01021c0a025c04b01ae024c02583631a9e035c09e80d700960d8c2868d4f02ad012e0b9804b00ae02b409c856b08de21cc053c2b50a6a126c53780a70bbe176432284230af504e62378698815b015c02581730e0610fc24d854f010303b405380ad06b5015e6aa804b81ae0204276817308f6015c025846f165232e40fb82b50a6a126c0a4856905421faa02bc08101ae11ec2768173093604e465c817b00ae14d42b488cb033a235a09cc569118d02060b98139028606ac040846f108106ae6b4856b0e09050e6aa81398d22035c09e80d708f61a440b9849b028630d409c86710caa0fec2c985ff0b3a0ecc1dd84e10b921b0a0cec2b9029105ee23d881e8127024c6254173943e057e1fb80d6827b04f40a18569115e029c40b413d81ae11ec0e186710a0604f42a841578272050e23d813d903e204209cc569186a234c46d8671080a187c1b5842881af12ac2a7801501ad0436015813881f715ac07d40d781ae043409e80af039623dc15a85690dda262a09ec31911ed035e06b810d916a014c6f881d1015e072c2b4854f021a14ac23c81eb0aba09640a18c6f024e1a9437689e9027a150c6d24127856e17ca086c0af039615a43d282b51a361bb42ef8645096a0e844d04025804a213a057c8b5015e36d400c80fd9be20c9450540af94520062055c0e71539029618b888280e714ac45c406386e20052026cced0029011e48d8d0680331c8c0238019009a0d8c0df8073054e325407e84fb00c501ce02681bf0abe0064023854f002a27fc07e84fb066a090a031c36306d2172403180611bc602aa026c16901f90066009804700e60134057836906c6006405240af8a9e005446c8bc902d2256a026c0730026011c2a780150cfe13bc6098ab90a2e02bc0af804c815f0cd42cc40738026011c2b3836300e602962778c130a9e00546aa80a507b901ce02380af0ace0d8c1b4801980e6031c63480770032361a057c013008e13bc55c85110ac1013619a804d13e9029605281d50ad61c140ab8d3b0dda177c4bf89970c8a0432052c1ab108215ac6b4888480df34342b040478e46011c2ab804702f6153c00a88df039e3552023c013008e222c03781270ad22144430881310d602943758c6f112221f443f849b080e04946bf8622814b204c43b80a50742177c05786450a1212ba093c06f06c63594286856709e215a443f885110d621f4448849b0cad01be2a780150339011e0378127036607542b480470f461cfc15a86a50e5627a2023c1d508de011c376413d906a25345d189cc824f153c009812680df01bc2a78015002604f40b981bf09e215a428e872f122627940e9835506d2085c4f081b10b860a9404a41d382d203a20dfc0130e7603a20b9cd650a1a05cc2788569130a244c4dc89c713ca195c24e86d713c105ce1b1856680df1c8c0b9806f037e07462ab88df039f11bc50f41bf8a9e00546aa4157913211bc45e406f82e6055c34880fd0a8606cc0df81cf0a560bb4535884303b215a4430881310d621fc037812519be29a20e7c84303b215a443b8861036a21aa0dfc543037e11e411741bf82e6153c2b481d5037e070c3388c3514aa06c460081c787fa18120dfc8ad114e06d445741b38a9e00546f841ab856a0adc425419d8ad221220abc54f02ad05ee00983dc82e7004c1ee8723002604f42a7801502ae222c28e8569118627944c288311226080c689822500de2f820abc3630a1a2d2c0a18b99027200a400c802b165602a20a4c44f08062d420a1c015066a37b209ec54f002a15a4472413b8d3611f413c8a5682271fe422887e8821b15ac1d083e7096903f600980e98a9e1372073c56906d5004e00988b4804b00f401240db86221d3a042cae100f628aa03cc68500e501de0d0847d0e25004e391801280e7068423e80e70bf9004e00b80530026012e2b487a48027036c2ab804b0026036c03984811a72190a039c0130096036c07e848b00e601da009c5690226004c02588b501fa0ad42a782fb1626135c67d853508a6276c4e189d7080a07cc24e8bd509e219d2009c04b116a0434275852901fa14d42a8866f0bca0ad4090855d0026147c29085190946127c64686e102ae057403c80e9010a1592089c10d11e6012a03cc4eb0946128403c8c8c821b15a408980db021a153c26b82c0822703f406d811300e604be2b48cdd1625044e06d8076821b153c00b804b120622d2084c2fb1169041e2028d62820313ac2948b4481fb005c6aa80db916a0bec02540d78ad2234202bc56911a5012e02b80170e1a035c02b80170095035e02b8319002e0c7c3ae40a781da141464f855080af15a43d280570ad222d400b85290a9e029c43b88d312f633ec06b84eb0d12264c52480db09ae267206dc2b5134214d40f9849d01fa263c20380db1a3a0e8a07ecd650cea30043ff84f106aa044a06dc4070cca302c2f3844681af20944d088af1a2601bc0e885df0ba6092c111822512621b5c5a5850d06f617fc6c940a7802e15a43c985691016015c2b480d70eae029c29a8a6f0bc619e42a880ed0bc218946fd84d701b6282443e88b311c626ec0e880f5893a0e7a06dc4710e160e22053c5350a5213ac3448a6f0bc60ad40098497014e) (q (ReplayFast.packedGroup 6 0x3bc57981cd02b62b7c01f825a806300ec01b8ad300a2124c5818031006e2b4c0c0803915fe000c54b811f02321b9c6248c1f01c22af4172845d01b500c601b8ad3006200ec0c087230349014601b8ad30076060401881a680772ab457e803915fe000c54b8a330066014401d8da680a32ab457e843d160500ee3068611166e162c04580d0806f00ec01c8aff15f62c0c1f0817100be00dc519403b8076010e5818afd086e2c0201dc08d1466000c54b8afb007600e457f8b0307c201442c0860717ee2bf201bc043017a2da401b40399606018c53d8b01146600e405f8af307aa063457e843700062a5c0578afb084a065c13a4063960628cc05c803994662c040018a9700662bec02885810c0e09d457e400380062bf201bc037035d000e01c83f7000500e60188039019e29ec5808afb146609dc2c08607031100e657d803914f605645698155157a05ac0018141091e28cc01b80bd032616d42c2805080732bec01c80b9146500e6580814100e22ab406a8a33157a00e4001848f00c60c1413b83cb15fe161c1f585b701762b4c5f186ff0a9a379c22040d58282054456980d5146501c60ba80710c1a062457e40718282000c2478b370b6e043c0b68abd02a22b4a031c277017201c2001c00307d600c41ff800313e6018a001cb0114662bfc57e800314f6061c06e400395f628cc001814102b22b4c06ac1291605000e01e80d5035a2bfc57d8031155a2c0457e8a33087600dc0ce80dd1b4e29ec3068611019e2cdc2c583cb021e06bc13f8abd15a6116c0bf8002833b2bec01b8141060a29ec0ac815515a62af424481ae82eb10e458140d581aa06742108b0115fe28cc57e81751605067606a803107d60ffa0bac397086e05d406e8ad3018629ea0cbcdf508b1035657e8b01084203545698afb072a05d458140dd969209da06acb0115f617ac637840d01aa1bfc5818abd155a10e41ae8274816f040c07f80dd085900c605b80c714f628cc0188051160216043038afd15f6062613a8b02830f10dc5814111856e0764659822502221bb431f8293062a17b41a0838a830b1104221841917b901360268448813711ec28a851108d215842b281870522026a0b2c5710f25057600d8c0281ef1ab40f440f1852e07cc2e28d1281cb075446685d10bba180469d850b0dd10366048877281af017418e8bec8123035c39b407b8b122cca031c3d107a501360b2804d00c6083403d843b1421018e515843b141d0136570821b042a2a9200ec2dd003a2a046e082e10aa61364197852d02be013403185b301ca0244122819701e2055c06c844881e303dc170852d030a05540ae8255059902462d98a430352112404882ef0356059414d87c1089a1eea072c04d02f629ca00ec01d1b820b842a9832f01e2290c26c80e502be11240c4808701b303640d881650331062607284490d3a065c0ce8165036203640c4818483630a5c14a87c8833b1fac2b787e2832f25944b64189818e0ffc0588a82830b099c12f8de319021592078c01d0aa60cbc23e80f1092905960b2843b1552124450940f18e4a03c40ac819681cb14b415585cf01c903660d88778803b13642a98185040e370417084db065e06742b28c0f01b206a400e81850a5a112404882ef035612a414486af007a097c0c481b18ade1dda0d5c74d0fc5067626c8553003a061416e84db0a5a160c530418993fa062421d8ae083331fac2b887bc832f15fc6f18199028d05ee0598bc282e70a0c31a416580f62baa0afc2511b7e18d20abc763029315c43b841439962004a09ecd770ef504e60f18c088237360c63b8634822713ac427410589d632a41028dc7013e16e207cc0f9071903ee27584a303ba12fa079c56f1361021e29385ce80231dec3e881030612021c008875880bb0174079801481f32f341c5405d80ba03ce2a083150aa9036606c88870ae2219206cc5730ec5035e06b821f0426288a06bc219041e087451840ad8a962d1c08d40a79a621042049c5cd01f23772040c56f100d01e62b887c4803f076400f4075838a2942032c06500c2098a02ec7230641015e2a7801501f9012e032833a803322d4003c01700a6001c00c848300ae14ac5948019000e012c02e85650a8601742a7813111b2256c2b3405d800e01740cb801906ce015c29585a30d2216fa02ec07900ae00645fc8019000e015c29585a300ba0d9c2a784ab066a0e4c1568075199a03cc33680a680bb153c1518113039218246a94057800e0064241809309da3154625848309da315402b83870101015e371805700b9020624184ed00fe31ec0b180d90101024e0038093095600642a784830de6065c26e823d0b7d024e2a7809500f203341b382ac81032c24082801b109d01e62a78a4080971a6c0d083fb0b260fcc39a4019800e153c25580190096072c67480790102024c29584810cd6029c30580f903de06f40dd80730c85029e2408c35077219c43c889fb01d6317c0b240938a9e0064255804b00f202040e58d550ad215ac07d8cfb036a24fa040c36311b2093c32e40798956012c00c80070a9e01e460982590bf501e600384ab009600642a78078805b00b467b4079834211f419a8b0904ae15f203bc07700f204fa02bc1b90511012e0f58018800f001c02988b50096001e2a780068097035c025852b08fe2ca40af817300ae) (ReplayFast.packedGroup 6 0x1a7a014c38f00522db203cc53f16b20612014c02919d2081c048407789b6010c593832f062a2d640758c5102ee1d241b58753001a01da021c4d9008601e440389af16b2067a03cc04309b21f9a021c07700f2136c02180810ef1010e593831516b2021402180871a7635d415987a100c60394111837a810f010c2ef8645196a1e82042c7a51a26177c3228cb5100501e603b8b27062a2d6429384db00f235e404088030b9e02141aa87a503aa14e415a81f305ea33646cb85e6810b1e9466c808b09e218d2040cb2709b601dc18a8081001a1a7c0f982b50a722c9c18a835505ea17a43278d611001020617d8b59010101e626d80790fd500360f982b50a7212640ea86e90c7e19242f2863b0b8e0bd417c84c5147a08840bc827d09ee0a74006407996b201e417d80818ade1e7a03cc07700f20bec079407989321ba431f863b1ac21fa203bcb27065e00da036c0810fed01ae00c8039986a19c42ed82d91be1006632180390032172a01cc811002e012408480708033006439188b480572eb43d74009814e002200bc06b07ee005403b806b09b6021400f802b002e0b840e58087065e0cac18a8005011a01b403c808f093231e431f863b00721e643de87b90f7e35740f985390f76131c1d084e508762aba01ccc790c7e18ec2f2829b0fd61fc43d287cf0a6e35743ee838100721392047c7c30536200a036c085002a01dc26d801703960cbc03c806d18f2217a036c01f002e072c00a8077065e0cac18a86490b8e08840f9806d0f490236015844280f301e4403408589b20052015c077002e0b6c00a853d065614b44d38a6d01c619d4014802b0a4a133425c84a8802f00540358077010e0cac002848f0a9e005c21086eb09be04741fb808507ea024c6398399003a023451d86cd0d7e1b6c36a86ab0db1023600b8015011a01aa042c06b0132027c04e85b2803b1124042804d08aa18ac3038da70985005e00a80770a7a01ac00e8523058629b46488087065e0ff400b808f0127005403b832f181e168431a409189a2281c10d8215151d007600a80770656007417381350885007603b801506560074173408f809a0662043c01500ee0cac26c815e80ef2c9c00a406f850a05ca036c5710f3101ae00a8b27065e34fa031c06d00c6007c4ab806b09b21eca035c06b0f6200dc0ea8c790c92178c05287230f2d01ae03584db0f6d01b63db806b8ad21ed2031c7a90ae21ed2024c3450025011e048801f8ee2289c00f87650d0e15bc3b5808d000a1da429e80470eda1d9c2c7876e803f055c5058773003e1d6c2768cf11485007e50587730a7a007c6258760803f012400b8037008e1db43a3801f0edd0126023876d0092186c3b080170eb61dbc088803680931dc42b480870ee5005e00b814912ae1d8a00bc0170ee5011e3b884db0255010e18b80f0807f03b40928da5151100c62068092805b0ed4092814b15122eb40b785df0bb217843298b530bda16c458b846318a6053428484090816089c114806d00d613841f48b7a801f15c43a540058e82241449480050d3e00c426e40058196060c01f8aa1001e001414883ef06ee1b2c0d2400f830600c4021803f08e234542b080150a36119c6e18c81008e02cc0d28063001e1b8c12f802d0785003e01f8d15002a003a023c5610a36370c01f8aa1009202d2021c03f1542010c0bd85bc8087032423885650ace146c142846707de011a018c03f08e200c4064803517fa0aa2018c03f08e2010c235846702fe146c0a380310ac204cc3074043807e010c68a8a2c80c7054c0be404981660d4c099861280870fbc02184fe808f2a841f280051a3e370a021c0311b320a3c01f88b5002a11c462a8333097a036201fc049007e0684238850d0336167455085c30aca146c6e18db300560f0c28883d2807f012401f850d08e2010c031806f0ace0da430283fb008d018e02180490a1a11c4031809d07f6011c4b74063807e0124302869f002a01dc031839080ef00fc1428c16808701dc5d485650ace0a14066804280ef012401f81c6809300fc28684710166028405883eb07e60fb4024859c807f14342388077007e023c23383eb007e2a8404d80b6807f01dc550812d007e0d9c2d9409b88e2026c59440b788e2143403b808f08ce0f0c01581371b6602742c98734811f146c20e81e70ac901de2388dc308d601bc20d8b1b06fd00fe5d48131054900ee16c82d700ba0ad43d34037807600dc3c6403b8f2615a426d8794807312640f984c708760bca01bc037095600e43c1879307ee00ea01cc78d007e01dc3c2868d007202343c540778a7a01dc26c878e811b11e4186408b846631d4585407789320e84690863f0c76022c3bf83630ac613c404680770ef90236551810b0f21022e391863b09321df429c82b90af6100c3c3867509e201de119875c80e311e46ae8041016d011e0238c1a8017002c40640638e460cd2011c2c5004501563e883430eb1014e29481fe80030c24000405180ba014c3ca81450f4d01262b080770087146c09d403f9be21e5201dc56f0f1500e62b78792806f05943c0403388f602ba007c8b50556003c0f5813d06422b9a018c56105221592001ca3300062a5c01980310282010c01c8aff15fa0e5c024803715a6017c4f980dd1b4e023c53d86110b36054c2c58abd00aa192c06980bf0af2)))) (q (q (ReplayFast.packedGroup 6 0x1544337854f0ad615a46aa8a2511be002c1758a01138500360b186fb02cd001e074805502d20d94003800d00b20fdc024405988863014395400d801a05a202ac6d701d1012600b80190cc602bc0e58011802e30d433885690bb60042006c365001900ae3918007005600141ee401180221e4a023c019002e015c61a86710ca2187c2a782eb19f61ce46aa402b8a52015401584bd157100ae00b8049020600142a7805b00b203f454e8335008e341401540598092001402c405b800a04ba02cc0170ad635543a887d480ab14a4009847517bd012631b8048802b009c00b8015186900ae33885db0ad600aa00dc5b91bb6006c04180228083010400b8d3680a72d8461e841e808f22d402e804f0a0600642a8403b81da0a1c16b402d805a1fc200ac56b0ce2176c00a402186c6005c08080208063017418c890a805f0fdc009402d805a15a400040219752068423e81c1004203da016c571007e1efa00ac0370e0a01b2008c1270061002e2b584868007005c34f80508003359c00a803b07ee014c002800b00061dec02a802d0612040c0088001013e028404480c5078a006c54d8a93046a08fc54c402d80a60fdc0018055000a002c3f987d10eb220342ba87cb005a14241e7861716a62c5c09181251696018a016c05307ee000c02a800500161fcc3e885750f96005401b82710fda101c1e786191afe1c8c3d3400387ee00143f987d100a61d642ba87cb101a1af4016802f100a126c40780030fda101c395880909e60d640fc8d5100c500be23c8034805b00bc00287f307ee1f440298759007620342ba87cb002a00dc35b87df0612011c402805109d600b403180590bba29bc16a87a705660d846878c7d097e0cf46548cc10d4d011e3ef8053002a0fdc3e88759101a00dc02384b280a715d417d87ca807715d43e5801500be00ec075805309da016c03f8c2e80b7129c18440538396005401b80530c92178c02d80530c92178c01d85750f96017c0e58015006e019418484a704a6096463e87a71a360c546f6406580a618fc5a987d1007603ac02f85750f96203423e81a1185e0584560825d02461fcc6098b1d0fbd014e0298805039632cc406403b901a014c40281cb002a00dc68b803a80bf014c00a81ea80b7018c0288ba680a7014c29484bd002a15745a284790611014e0e58015006e014c2ee803a80a7005402984eb00a2016403186d1005e005401b85290d121fcc40686b70fa200b45a2875880b315d43e5852909d61a243f986310da2129c00581070fbd014e3188529039620342ba87cb002a1dec02980630da21f4402c8b4508fa068402d80691bc62c24091813304e21fcc65e87ec80b715d43e581a10ba209341498aba80b31f443bd85d10b5e15d43e5875900aa10cc0a7829303162aea029c77b0ba2203440781cb048e0a5c3b9404783aa1dca017c02f00b21cb400b86f1008e07543b8404780b200bc39680530e7900be294805900b61c7c00b86f1005e15ac1248727094e2d1438b80470d89016e017800500b215ac39340598ad200ba029ccb318d63132017c02f0d2e15c4359404780b6017c02c85ac807b00146ab402f807e1aea015c02b006d0096054810d069d008e5de8266801b001c1ee400398a2000c6bc82df0a9210d4011800d09ba12e403940239af231446378003004609c45fc8025005e34c41e3833701ae06a445a800b031e2b6a017c02318a2000c01285490959009636f82e11955000e011840d004a00f400186df19561bf45df8119005d000e01185491a72156c5fc8c511af200943588265161e09c401e8c6f066e000c2dd82e2800734c41e380d70d62000a01ec0251af22fe42a48c51086a003415380cf09ba03ec0908112804b34e42ad8d7917f231440118549081a31bc295826104ce2c3c067809d16ee011c01782670186033c04e80df1b360092017cc91066d00962a2802480471524011806509b9009603a8024804700f4206854d18a235e401186610889008e6bc8473104231445fc803d005e1c44251840d00a613ac032854d0d4600940118361067100f601787110946103402984eb00ca153402e852b02722fe46288c7308e635e40c88067022a03fc25c8105007a0094625800280eb006c03a4065805e15342068d391af217ac6288c6f0ab631fc5af871102ba082c0128077036e132c03240778a9a014c3518065965a2eec011403185a61e4a017c02f058e0b14032402f80620b2416382c5057a1484206847f09da0f6c03b8caf005e03fc1938629077a01e2018c2c5058e00c40328077881a13b403e8ccb0082213a032c40d085a156c2408c5105be0092018c271058e019403b8031035101de03b8065058e00c203bc077185901960518271010213ac2458bcd00c9020616382bd1a72156c0f7866680f30b2416288ed027d01de08b830705fa03e2036c2d3006d000e05781a90672063c0018ad9159a288456d8a7504220f3443640438e46136c4b4403f964e00fc0e584d909b6154c593832f006e010c62580630fea0adc364849900d9010e593832f09b600fc631869f1b320ba201fcb27003e003421a8b590a7a269c26c815f01020132014c03f0f5d003600f84d909b62c9c014832f062a2d6401b879d0fce1f9400687ea805300a429f863280532c9c5ac844300ee0cbc021810300f2136c01480818706) (q (ReplayFast.packedGroup 4 0x5c015800b16f2004c004802f008d0026274847f0012050a009c00700162de400b8c3d00262f9c0604013804e001c006852900561c8c25c80308017002c3758019000e009c39180130023072c02b80108017003464d80270e461a44003800b0026072c00685290056005c00a85c300721c6c03d802108fa03da01cc00b004e1c8c34880150b860da42a78017007219d402280948073001c24f80270e46004c0068529005600c2010c0170a06008200ac0070016009c391801303960034294802b002e158c6008015093e00c200ac53112b62ea4010400b805600540038017007200b426b800b080a15ac3ea4015804e001c0098017039600342948039002a00642068041085d00e602180068063005c61e80308017004c0e5854f1aaa289446f80f5001500c603d8053059d009e625800d801a0142010c0190ad21e4c0938021009200c418c803b11f900863c9801900720df4181400d80b6001c02a8013004e150c015847d00421ab42ff8c690019014600380550026072c01385450a36005c0288479086203ac02b806a80a3001c02a85450a9e005c028805880b7009c2a2800700aa004c0d0854f002e014403880598026072c00b801901ce00e202ac0270da2001a024c7930632206a013c547002e009c00b802b0a8a150c2a380190a5e) (ReplayFast.packedGroup 3 0x446548017006e007c048800f06d5004600b8102801b14f400b80c70aca34541f681950661002e025830c8013013400e87cd0fca139c3f44003801202b2000c03f00060002004c527000f000445a80038006001c01a82f700660794080802b00121c8c00583630dae0e3c2ff82a7012e0092005c00b0032001c001803505ee0044019400b85ee013c20a40098006001c17b81010da213ac0d187230012359433a8c01192a006a004c00700060bdc01a8723002e153c19a810108f2040c07e80190155000e003800b0012009c368802b16f200345fc83f907e200b43028003002e153c2b5865119f600a46aa4009800e))) (q (ReplayFast.packedGroup 2 0xc01e8008802330041808442801f046c0fe8a0c801b002c00b84db03d5002e01f8b2700160184006400b9a2a002c24a8b270a7a159460780170ab6008c6dc8d99007e08ec682872080170fb40058017092636641868c6309aa13fa005c00b019a002c037803f055d002e005855b08fa11e413084d9007e) (q (ReplayFast.packedGroup 1 0x60008a7c800b00043e44003964e00fc00b83310022007c005803f05562c9c00b83310d2a0034002802d0a7a153c24784db09b20fdc1fe83f5001e) (ReplayFast.packedGroup 0 0xc00087fb0ae60012001c003000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19638 : (runProg 6 (evenMask 217) (s19638,get4 s19638 0) p19638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h100 h104 h111 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u98 := (R u116 (R u104 (R u100 Z1856 100) 104) 116)
  have u108 := (R u116 (R u104 (R u100 Z1861 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s19638 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,(R Z6720 u68 68),Z958,Z958⟩,Z2083,Z3620⟩,⟨⟨Z294,(R Z5170 u84 84),Z294,Z294⟩,⟨(R u71 Z1161 71),(R Z6978 u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 Z2393 126),Z3881⟩,⟨⟨(R Z488 u76 76),Z5473,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1373,(R Z7593 u108 108),Z1373,Z1373⟩,(R u64 Z2887 64),Z4416⟩,⟨⟨(R u71 Z736 71),(R Z5735 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u64 Z1615 64),Z3351,(R (R Z4786 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4988 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z992 u52 52),(R Z6783 u68 68),(R Z992 u52 52),(R Z992 u52 52)⟩,Z2136,Z3710⟩,⟨⟨(R u71 Z322 71),Z5227,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1205,Z7175,Z1205,Z1205⟩,(R u121 Z2541 121),(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z545,(R Z5518 u120 120),Z545,Z545⟩,Z1405,(R u121 Z2962 121),(R Z4640 u120 120)⟩,⟨⟨Z800,(R (R Z5783 u117 117) u120 120),Z800,Z800⟩,Z1729,Z3425,(R (R Z4807 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5066 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z6833 u68 68),Z1079,Z1079⟩,(R (R (R Z2236 u99 99) u108 108) u111 111),Z3776⟩,⟨⟨(R u7 Z342 7),Z5296,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),(R Z7328 u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2613,Z4080⟩,⟨⟨Z652,Z5570,Z652,Z652⟩,(R (R Z1469 u30 30) u61 61),(R u121 Z3048 121),(R Z4715 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5814 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1919,Z3505,(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5112 u84 84) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),Z6900,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R Z2318 u46 46) u61 61),Z3830⟩,⟨⟨(R u65 Z427 65),(R Z5400 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R Z7494 u99 99),Z1328,Z1328⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4180 u84 84) u120 120)⟩,⟨⟨(R Z701 u94 94),(R Z5622 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1580,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R (R Z4754 u12 12) u76 76) u84 84)⟩,⟨⟨Z907,(R Z5854 u120 120),Z907,Z907⟩,(R u7 Z1992 7),Z3569,(R (R Z4868 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4896 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),(R Z6735 u68 68),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u57 Z2100 57),Z3644⟩,⟨⟨Z298,(R Z5176 u84 84),Z298,Z298⟩,⟨(R u71 Z1169 71),Z7058,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2425 u63 63),(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z493,Z5479,Z493,Z493⟩,⟨Z1384,(R Z7639 u108 108),Z1384,Z1384⟩,(R u57 Z2945 57),Z4464⟩,⟨⟨(R u71 Z748 71),Z5745,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1649,Z3357,(R (R Z4791 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5021,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1041,(R Z6796 u68 68),Z1041,Z1041⟩,(R (R Z2159 u46 46) u58 58),Z3719⟩,⟨⟨(R u71 Z327 71),(R Z5244 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),Z7204,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2556 u117 117),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z625,(R Z5539 u120 120),Z625,Z625⟩,Z1421,(R u126 (R u121 Z2996 121) 126),(R Z4664 u120 120)⟩,⟨⟨(R Z807 u76 76),Z5791,(R Z807 u76 76),(R Z807 u76 76)⟩,(R Z1787 u36 36),Z3443,(R (R Z4813 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5085 u84 84) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6886,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R (R (R Z2240 u99 99) u108 108) u111 111),Z3783⟩,⟨⟨(R u71 Z368 71),Z5325,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),Z7398,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u116 Z2640 116),Z4116⟩,⟨⟨Z663,Z5575,Z663,Z663⟩,Z1487,(R u121 Z3058 121),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z859,(R Z5829 u120 120),Z859,Z859⟩,(R Z1923 u117 117),Z3517,(R (R (R Z4835 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z5125 u84 84),Z247,Z247⟩,⟨Z1129,Z6918,Z1129,Z1129⟩,(R (R Z2344 u111 111) u125 125),Z3840⟩,⟨⟨Z436,(R Z5415 u120 120),Z436,Z436⟩,⟨(R Z1340 u94 94),Z7512,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u126 Z2815 126),(R Z4239 u117 117)⟩,⟨⟨Z705,(R Z5635 u120 120),Z705,Z705⟩,(R u127 Z1589 127),(R u64 (R u62 Z3275 62) 64),(R (R (R Z4760 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z911 u84 84),(R (R Z5863 u117 117) u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,(R u7 Z1997 7),Z3577,(R (R (R Z4872 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4914 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,(R Z6751 u68 68),Z973,Z973⟩,(R u121 Z2117 121),Z3651⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5187 u84 84) u117 117) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),Z7084,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2461,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R Z518 u12 12),Z5492,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1391,(R u121 Z2949 121),(R Z4543 u120 120)⟩,⟨⟨(R Z779 u12 12),Z5759,(R Z779 u12 12),(R Z779 u12 12)⟩,(R Z1657 u128 128),Z3384,(R (R (R Z4795 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5044 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,(R Z6807 u68 68),Z1054,Z1054⟩,(R Z2187 u98 98),Z3737⟩,⟨⟨(R u71 Z331 71),Z5278,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7227,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z4038 u12 12) u76 76) u120 120)⟩,⟨⟨Z632,(R Z5548 u120 120),Z632,Z632⟩,(R (R Z1441 u76 76) u84 84),(R u57 Z3020 57),Z4688⟩,⟨⟨(R u1 Z814 1),Z5796,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1791,Z3456,(R (R Z4820 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5099 u84 84) u120 120),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1106,Z6890,Z1106,Z1106⟩,Z2248,Z3792⟩,⟨⟨(R u1 Z389 1),(R Z5370 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z7412,Z1288,Z1288⟩,Z2652,(R Z4130 u84 84)⟩,⟨⟨Z679,(R Z5584 u120 120),Z679,Z679⟩,(R (R Z1498 u94 94) u125 125),(R (R Z3095 u52 52) u58 58),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z875,(R Z5835 u120 120),Z875,Z875⟩,(R u104 Z1952 104),Z3530,(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,(R Z5149 u84 84),Z269,Z269⟩,⟨(R u7 Z1139 7),Z6922,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2377 126),Z3859⟩,⟨⟨Z472,Z5429,Z472,Z472⟩,⟨Z1358,Z7568,Z1358,Z1358⟩,Z2825,(R Z4303 u120 120)⟩,⟨⟨(R u7 Z714 7),(R Z5644 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u127 Z1595 127),(R u64 (R u62 Z3279 62) 64),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120)⟩,⟨⟨(R Z916 u84 84),Z6030,(R Z916 u84 84),(R Z916 u84 84)⟩,(R u104 (R u100 Z2057 100) 104),Z3593,(R (R (R Z4880 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4959,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,(R Z6770 u68 68),Z981,Z981⟩,(R u121 Z2125 121),Z3674⟩,⟨⟨(R u71 Z318 71),Z5215,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1197,Z7112,Z1197,Z1197⟩,(R u57 Z2509 57),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R Z540 u76 76),Z5501,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1398,(R u121 Z2955 121),Z4584⟩,⟨⟨Z788,(R Z5771 u120 120),Z788,Z788⟩,(R u65 Z1703 65),Z3390,(R (R Z4800 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5054 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u117 117),(R (R Z6814 u68 68) u108 108),(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2196,Z3756⟩,⟨⟨(R u7 Z335 7),Z5290,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z7309,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u116 Z2590 116),(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z647,(R Z5556 u120 120),Z647,Z647⟩,(R (R Z1446 u76 76) u84 84),(R u57 Z3033 57),Z4703⟩,⟨⟨(R u65 Z843 65),(R Z5804 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1897,Z3498,(R (R Z4827 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5106 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R Z6894 u99 99),Z1115,Z1115⟩,(R (R Z2266 u12 12) u36 36),Z3806⟩,⟨⟨(R u65 Z418 65),Z5388,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z7445 u98 98),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u116 (R u100 Z2700 100) 116),(R Z4148 u84 84)⟩,⟨⟨Z689,Z5609,Z689,Z689⟩,Z1556,(R u126 Z3205 126),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z882,Z5845,Z882,Z882⟩,(R u104 Z1966 104),Z3563,(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,(R Z5155 u84 84),Z290,Z290⟩,⟨(R u7 Z1146 7),Z6959,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2386 126),Z3864⟩,⟨⟨Z484,Z5462,Z484,Z484⟩,⟨Z1365,(R Z7584 u108 108),Z1365,Z1365⟩,Z2838,(R Z4358 u120 120)⟩,⟨⟨(R u7 Z722 7),(R Z5650 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1606,Z3319,(R (R (R Z4781 u12 12) u76 76) u120 120)⟩,⟨⟨Z942,(R Z6715 u68 68),Z942,Z942⟩,(R u104 (R u100 Z2069 100) 104),Z3606,(R (R (R Z4885 u12 12) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z6732 u68 68),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u57 Z2086 57),Z3632⟩,⟨⟨Z295,(R Z5172 u84 84),Z295,Z295⟩,⟨(R u71 Z1163 71),(R Z6988 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z2394 126),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z489 u76 76),Z5474,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1375,(R Z7594 u111 111),Z1375,Z1375⟩,(R u57 Z2939 57),Z4427⟩,⟨⟨(R u71 Z739 71),Z5736,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1637,Z3352,(R (R Z4788 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4989,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z6793 u68 68),Z1023,Z1023⟩,Z2138,Z3712⟩,⟨⟨(R u71 Z324 71),Z5229,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1207,Z7176,Z1207,Z1207⟩,(R u121 Z2542 121),(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z599,Z5519,Z599,Z599⟩,Z1407,(R u121 Z2963 121),Z4644⟩,⟨⟨Z804,(R Z5784 u117 117),Z804,Z804⟩,Z1732,Z3427,(R (R (R Z4809 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5070 u84 84) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R Z6835 u68 68) u108 108),Z1082,Z1082⟩,(R (R (R Z2237 u99 99) u108 108) u111 111),Z3778⟩,⟨⟨(R u71 Z362 71),(R Z5300 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R Z7329 u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2632,Z4092⟩,⟨⟨Z653,Z5572,Z653,Z653⟩,(R (R Z1470 u30 30) u61 61),(R u127 (R u121 Z3055 121) 127),(R Z4716 u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z5820 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1920 u117 117),Z3506,(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5113 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),Z6903,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2319 u46 46) u61 61),Z3833⟩,⟨⟨(R u65 Z428 65),Z5401,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u94 94),Z7495,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R Z2741 u54 54) u61 61),(R Z4184 u84 84)⟩,⟨⟨(R Z702 u94 94),Z5623,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u127 Z1583 127),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R (R Z4755 u12 12) u76 76) u84 84)⟩,⟨⟨Z908,Z5855,Z908,Z908⟩,(R u7 Z1993 7),Z3570,(R (R Z4869 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z4898 u12 12) u76 76) u117 117) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R Z6737 u68 68),Z969,Z969⟩,(R u57 Z2102 57),Z3645⟩,⟨⟨(R u7 Z304 7),(R (R Z5180 u84 84) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),Z7069,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2426 u63 63),(R (R Z3987 u12 12) u76 76)⟩,⟨⟨Z509,(R Z5485 u120 120),Z509,Z509⟩,⟨Z1387,Z7646,Z1387,Z1387⟩,(R u57 Z2946 57),Z4524⟩,⟨⟨Z758,(R (R Z5747 u117 117) u120 120),Z758,Z758⟩,(R (R Z1654 u94 94) u128 128),Z3359,(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5037,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R (R Z6799 u68 68) u99 99),Z1044,Z1044⟩,(R (R Z2161 u46 46) u58 58),Z3725⟩,⟨⟨(R u71 Z328 71),Z5245,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7216,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2560,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨Z628,Z5540,Z628,Z628⟩,Z1424,(R u126 (R u121 Z2997 121) 126),(R Z4679 u117 117)⟩,⟨⟨(R Z809 u76 76),(R Z5792 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,(R Z1788 u36 36),Z3446,(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5088 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6887,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2241 u99 99) u111 111),Z3784⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5337 u120 120),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1279 121),Z7400,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u116 Z2643 116),(R Z4123 u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5577 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R (R Z1495 u94 94) u125 125),(R u121 Z3059 121),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z864,Z5830,Z864,Z864⟩,Z1924,Z3519,(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨Z262,(R (R Z5145 u84 84) u120 120),Z262,Z262⟩,⟨(R u7 Z1132 7),Z6919,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2345 u111 111) u125 125),Z3841⟩,⟨⟨Z440,Z5421,Z440,Z440⟩,⟨Z1341,(R Z7515 u99 99),Z1341,Z1341⟩,(R u126 Z2816 126),(R Z4243 u120 120)⟩,⟨⟨(R u7 Z707 7),Z5636,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1591,(R u64 (R u62 Z3276 62) 64),(R (R (R Z4761 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z912 u84 84),(R Z5864 u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,(R u104 (R u71 Z2007 71) 104),Z3579,(R (R (R Z4873 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4918 u84 84) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z975,(R Z6753 u68 68),Z975,Z975⟩,(R u121 Z2119 121),Z3663⟩,⟨⟨(R u7 Z315 7),(R (R Z5188 u84 84) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z7089,Z1182,Z1182⟩,(R u104 Z2495 104),(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z519,(R Z5496 u120 120),Z519,Z519⟩,Z1393,(R u121 Z2951 121),Z4548⟩,⟨⟨(R Z780 u12 12),(R Z5765 u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R Z1658 u94 94) u128 128),Z3385,(R (R (R Z4796 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5049,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z6808 u68 68),Z1070,Z1070⟩,(R (R Z2188 u98 98) u108 108),Z3738⟩,⟨⟨(R u71 Z332 71),(R Z5282 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z7294,Z1235,Z1235⟩,(R (R Z2585 u54 54) u58 58),(R (R (R Z4039 u12 12) u76 76) u120 120)⟩,⟨⟨Z635,Z5549,Z635,Z635⟩,(R Z1443 u76 76),(R u57 Z3021 57),(R Z4695 u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5798 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1871,Z3469,(R (R Z4821 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5100 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1109,Z6891,Z1109,Z1109⟩,Z2254,Z3801⟩,⟨⟨(R u1 Z392 1),(R Z5379 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7413,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2657,(R Z4131 u84 84)⟩,⟨⟨Z680,(R Z5605 u120 120),Z680,Z680⟩,(R Z1499 u125 125),(R u116 Z3106 116),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z877,(R Z5840 u120 120),Z877,Z877⟩,(R u104 Z1953 104),Z3531,(R (R Z4860 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,(R Z5150 u84 84),Z287,Z287⟩,⟨(R u7 Z1141 7),Z6933,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2380 126),Z3860⟩,⟨⟨Z473,(R Z5440 u120 120),Z473,Z473⟩,⟨Z1362,Z7578,Z1362,Z1362⟩,Z2826,Z4305⟩,⟨⟨(R u7 Z716 7),Z5645,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u127 Z1597 127),(R u64 (R u62 Z3280 62) 64),(R (R (R Z4766 u12 12) u76 76) u84 84)⟩,⟨⟨Z926,Z6410,Z926,Z926⟩,(R u104 Z2058 104),Z3594,(R (R Z4881 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4963 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R Z6779 u68 68),Z982,Z982⟩,(R u121 Z2126 121),Z3677⟩,⟨⟨(R u71 Z319 71),(R Z5219 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1200,Z7122,Z1200,Z1200⟩,(R u57 Z2512 57),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R Z541 u76 76),(R (R Z5503 u117 117) u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,Z1399,(R u121 Z2956 121),Z4603⟩,⟨⟨Z794,Z5772,Z794,Z794⟩,(R u65 Z1704 65),Z3413,(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5059 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u117 117),(R Z6818 u68 68),(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2198,Z3757⟩,⟨⟨(R u7 Z336 7),Z5292,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1250 57),Z7320,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2593,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z649,(R Z5563 u120 120),Z649,Z649⟩,Z1447,(R u57 Z3034 57),Z4704⟩,⟨⟨(R u65 Z845 65),(R Z5808 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1899,Z3500,(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5109 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,Z6895,Z1118,Z1118⟩,Z2295,Z3808⟩,⟨⟨(R u65 Z421 65),(R Z5394 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,Z7447,Z1316,Z1316⟩,(R u116 (R u100 Z2706 100) 116),(R Z4160 u84 84)⟩,⟨⟨Z693,(R Z5614 u120 120),Z693,Z693⟩,Z1574,(R u126 Z3207 126),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨Z895,(R (R Z5847 u117 117) u120 120),Z895,Z895⟩,(R Z1975 u98 98),Z3564,(R (R (R Z4864 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨Z291,(R Z5157 u84 84),Z291,Z291⟩,⟨(R u7 Z1148 7),Z6961,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2388 126),Z3866⟩,⟨⟨Z485,Z5466,Z485,Z485⟩,⟨Z1366,(R Z7589 u98 98),Z1366,Z1366⟩,(R u127 Z2868 127),(R Z4360 u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z5714 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1611,Z3323,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z943,(R Z6716 u68 68),Z943,Z943⟩,(R u104 Z2071 104),Z3610,(R (R (R Z4886 u12 12) u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4892 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R Z6733 u68 68),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u57 Z2089 57),Z3633⟩,⟨⟨Z296,(R (R Z5174 u84 84) u117 117),Z296,Z296⟩,⟨(R u71 Z1165 71),Z7037,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2396,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z490 u76 76),Z5476,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1376,Z7596,Z1376,Z1376⟩,(R u57 Z2940 57),(R Z4458 u120 120)⟩,⟨⟨(R u71 Z742 71),(R Z5740 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1638,Z3353,(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5018 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z6794 u68 68),Z1032,Z1032⟩,Z2151,Z3713⟩,⟨⟨(R u71 Z325 71),(R Z5231 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,Z7202,Z1210,Z1210⟩,(R u121 Z2547 121),(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z609,Z5537,Z609,Z609⟩,Z1409,(R (R u121 Z2964 121) u125 125),Z4655⟩,⟨⟨(R Z805 u76 76),(R Z5786 u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,(R Z1734 u36 36),Z3428,(R (R (R Z4810 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5071 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z6884,Z1088,Z1088⟩,(R (R Z2238 u108 108) u111 111),Z3780⟩,⟨⟨(R u71 Z363 71),(R Z5310 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z7332,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2635 u52 52),(R Z4111 u120 120)⟩,⟨⟨Z654,(R Z5573 u117 117),Z654,Z654⟩,(R (R Z1472 u30 30) u61 61),(R u127 (R u121 Z3056 121) 127),(R Z4724 u120 120)⟩,⟨⟨(R u65 Z854 65),Z5821,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1921 u117 117),Z3512,(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5120 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),Z6905,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2320 u46 46) u61 61),Z3835⟩,⟨⟨(R u65 Z430 65),(R Z5405 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1337 u94 94),(R Z7497 u108 108),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R Z2743 u54 54) u61 61),Z4211⟩,⟨⟨(R Z703 u94 94),(R Z5629 u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u127 Z1586 127),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R (R Z4757 u12 12) u76 76) u84 84)⟩,⟨⟨Z909,(R (R Z5857 u117 117) u120 120),Z909,Z909⟩,(R u7 Z1995 7),Z3572,(R (R Z4870 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R Z6748 u68 68),Z971,Z971⟩,(R u121 Z2112 121),Z3647⟩,⟨⟨(R u7 Z305 7),(R (R Z5184 u84 84) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),Z7072,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2427 u63 63),(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R Z514 u12 12),Z5486,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1389,(R Z7693 u108 108),Z1389,Z1389⟩,(R u57 Z2947 57),Z4531⟩,⟨⟨Z773,(R Z5750 u120 120),Z773,Z773⟩,(R (R Z1655 u94 94) u128 128),Z3375,(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5039 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R Z6800 u68 68),Z1046,Z1046⟩,(R (R Z2183 u98 98) u108 108),Z3733⟩,⟨⟨(R u71 Z329 71),(R Z5265 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7217,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2570,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩,⟨⟨Z629,Z5546,Z629,Z629⟩,Z1427,(R u126 (R u121 Z2998 121) 126),(R Z4683 u120 120)⟩,⟨⟨(R Z810 u76 76),(R Z5793 u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,(R Z1789 u36 36),Z3451,(R (R Z4817 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5092 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6888,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2243,Z3786⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5345,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1280 121),Z7401,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u116 Z2644 116),(R Z4124 u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5581 u117 117) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z3060 121),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z866,(R (R Z5832 u117 117) u120 120),Z866,Z866⟩,Z1931,Z3524,(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨Z265,(R Z5146 u84 84),Z265,Z265⟩,⟨(R u7 Z1135 7),Z6920,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2346 u125 125),Z3854⟩,⟨⟨Z459,Z5424,Z459,Z459⟩,⟨Z1346,Z7516,Z1346,Z1346⟩,(R u126 Z2818 126),(R Z4244 u120 120)⟩,⟨⟨(R u7 Z710 7),(R Z5640 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u127 Z1592 127),(R u64 (R u62 Z3277 62) 64),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5866 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u104 (R u71 Z2013 71) 104),Z3589,(R (R Z4874 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4919 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,(R Z6764 u68 68),Z976,Z976⟩,(R u121 Z2121 121),Z3666⟩,⟨⟨(R u7 Z316 7),(R (R Z5190 u84 84) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1193,Z7096,Z1193,Z1193⟩,(R (R (R Z2503 u108 108) u111 111) u128 128),(R (R Z3998 u12 12) u76 76)⟩,⟨⟨Z535,Z5497,Z535,Z535⟩,Z1394,(R u121 Z2952 121),Z4571⟩,⟨⟨(R Z783 u12 12),Z5766,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u1 Z1663 1),Z3386,(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5051 u117 117) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R (R Z6811 u68 68) u99 99),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2189,Z3739⟩,⟨⟨(R u71 Z333 71),Z5283,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),Z7297,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z4040 u12 12) u76 76) u120 120)⟩,⟨⟨Z644,Z5551,Z644,Z644⟩,(R (R Z1444 u76 76) u84 84),(R u57 Z3022 57),(R Z4699 u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z5799 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1879,Z3471,(R (R (R Z4823 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5104 u84 84),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1112,Z6892,Z1112,Z1112⟩,(R Z2263 u36 36),Z3803⟩,⟨⟨(R u1 Z398 1),Z5383,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z7430 u108 108),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u116 Z2694 116),(R Z4136 u84 84)⟩,⟨⟨Z683,Z5606,Z683,Z683⟩,Z1553,(R (R Z3120 u108 108) u128 128),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z879,Z5841,Z879,Z879⟩,(R u104 Z1954 104),Z3534,(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,(R (R Z5153 u84 84) u117 117),Z288,Z288⟩,⟨(R u7 Z1143 7),Z6936,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2382 126),Z3861⟩,⟨⟨Z476,Z5441,Z476,Z476⟩,⟨Z1363,(R Z7581 u99 99),Z1363,Z1363⟩,Z2828,Z4307⟩,⟨⟨(R u7 Z719 7),(R (R Z5647 u117 117) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u127 Z1598 127),Z3317,(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z938,(R Z6554 u108 108),Z938,Z938⟩,(R u104 (R u100 Z2061 100) 104),Z3595,(R (R Z4883 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4964,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,(R Z6780 u68 68),Z984,Z984⟩,(R u121 Z2128 121),Z3707⟩,⟨⟨(R u71 Z320 71),Z5220,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1201,(R Z7133 u108 108),Z1201,Z1201⟩,(R u57 Z2518 57),(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R Z543 u76 76),(R Z5504 u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,Z1401,(R u121 Z2957 121),Z4631⟩,⟨⟨Z798,(R Z5780 u120 120),Z798,Z798⟩,(R (R Z1706 u98 98) u99 99),Z3417,(R (R Z4804 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5060 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z6829 u68 68),Z1076,Z1076⟩,Z2207,Z3763⟩,⟨⟨(R u7 Z339 7),(R Z5294 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),Z7322,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u116 Z2599 116),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z650,Z5564,Z650,Z650⟩,Z1461,(R u127 (R u121 Z3045 121) 127),(R (R Z4711 u117 117) u120 120)⟩,⟨⟨(R u65 Z847 65),Z5809,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1902,Z3501,(R (R Z4829 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5110 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z6897 u108 108),Z1121,Z1121⟩,Z2310,Z3809⟩,⟨⟨(R u65 Z422 65),Z5395,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,Z7490,Z1317,Z1317⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z4166 u84 84)⟩,⟨⟨Z696,Z5615,Z696,Z696⟩,(R Z1577 u63 63),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R (R Z4752 u12 12) u76 76) u84 84)⟩,⟨⟨Z897,(R Z5848 u117 117),Z897,Z897⟩,Z1977,Z3566,(R (R (R Z4865 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨Z292,(R (R Z5162 u84 84) u120 120),Z292,Z292⟩,⟨(R u7 Z1149 7),Z6972,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2390 126),Z3868⟩,⟨⟨Z486,(R Z5470 u120 120),Z486,Z486⟩,⟨Z1370,(R Z7590 u99 99),Z1370,Z1370⟩,(R u127 Z2869 127),Z4364⟩,⟨⟨(R u7 Z725 7),(R Z5722 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1612,Z3326,(R (R Z4784 u12 12) u76 76)⟩,⟨⟨Z954,(R Z6717 u68 68),Z954,Z954⟩,(R u104 (R u100 Z2074 100) 104),Z3611,(R (R Z4887 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R Z6734 u68 68),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u57 Z2095 57),Z3642⟩,⟨⟨Z297,(R (R Z5175 u84 84) u120 120),Z297,Z297⟩,⟨(R u71 Z1167 71),Z7055,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2402,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z492 u76 76),(R Z5478 u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1379,Z7633,Z1379,Z1379⟩,(R u57 Z2941 57),(R Z4460 u120 120)⟩,⟨⟨(R u71 Z745 71),(R Z5744 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1640,Z3355,(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5019,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R Z6795 u68 68),Z1038,Z1038⟩,(R (R Z2157 u46 46) u58 58),Z3715⟩,⟨⟨(R u71 Z326 71),(R Z5232 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,Z7203,Z1222,Z1222⟩,(R u121 Z2548 121),(R (R Z4026 u12 12) u76 76)⟩,⟨⟨Z621,(R Z5538 u117 117),Z621,Z621⟩,Z1412,(R u126 (R u121 Z2992 121) 126),(R Z4663 u120 120)⟩,⟨⟨(R Z806 u76 76),Z5789,(R Z806 u76 76),(R Z806 u76 76)⟩,(R Z1735 u36 36),Z3430,(R (R Z4811 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5081 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6885,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2239 u99 99) u108 108),Z3782⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5324 u120 120),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1276 121),Z7333,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2637 u52 52),(R Z4112 u120 120)⟩,⟨⟨Z657,(R Z5574 u120 120),Z657,Z657⟩,Z1485,(R u127 (R u121 Z3057 121) 127),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5825 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1922 u117 117),Z3515,(R (R (R Z4834 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5124 u84 84) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),Z6906,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2342 u111 111) u125 125),Z3837⟩,⟨⟨(R u65 Z431 65),(R Z5413 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u94 94),(R Z7508 u108 108),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R Z2744 u54 54) u61 61),Z4231⟩,⟨⟨(R Z704 u94 94),Z5630,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u127 Z1588 127),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R (R Z4758 u12 12) u76 76) u84 84)⟩,⟨⟨Z910,(R Z5860 u120 120),Z910,Z910⟩,(R u7 Z1996 7),Z3574,(R (R Z4871 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,(R Z6750 u68 68),Z972,Z972⟩,(R u121 Z2115 121),Z3649⟩,⟨⟨(R u7 Z306 7),(R Z5185 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z7082,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2454,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),(R Z5491 u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1390,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4539 u117 117)⟩,⟨⟨Z774,(R Z5758 u120 120),Z774,Z774⟩,(R (R Z1656 u94 94) u128 128),Z3382,(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5040,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,(R (R Z6802 u68 68) u108 108),Z1049,Z1049⟩,(R (R Z2186 u98 98) u108 108),Z3735⟩,⟨⟨(R u71 Z330 71),(R Z5274 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7219 u98 98),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨Z631,(R Z5547 u117 117),Z631,Z631⟩,Z1433,Z3018,(R Z4684 u120 120)⟩,⟨⟨Z811,Z5794,Z811,Z811⟩,(R Z1790 u36 36),Z3454,(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5095 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1103,Z6889,Z1103,Z1103⟩,Z2245,Z3789⟩,⟨⟨Z387,(R Z5349 u120 120),Z387,Z387⟩,⟨Z1282,(R Z7407 u108 108),Z1282,Z1282⟩,(R u116 Z2646 116),(R Z4126 u84 84)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5582 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R (R Z1497 u94 94) u125 125),Z3071,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z868,(R Z5833 u117 117),Z868,Z868⟩,(R (R (R Z1948 u40 40) u46 46) u54 54),Z3527,(R (R (R Z4856 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨Z267,(R Z5148 u84 84),Z267,Z267⟩,⟨(R u7 Z1137 7),Z6921,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2347 u111 111) u125 125),Z3858⟩,⟨⟨(R Z461 u12 12),(R Z5428 u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1349,(R Z7518 u108 108),Z1349,Z1349⟩,(R (R Z2821 u117 117) u120 120),Z4248⟩,⟨⟨(R u7 Z713 7),Z5641,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u127 Z1594 127),(R u64 (R u62 Z3278 62) 64),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117)⟩,⟨⟨(R Z914 u84 84),(R (R Z5869 u117 117) u120 120),(R Z914 u84 84),(R Z914 u84 84)⟩,(R u71 Z2019 71),Z3591,(R (R Z4877 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4934 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,(R Z6766 u68 68),Z978,Z978⟩,(R u121 Z2123 121),Z3671⟩,⟨⟨(R u7 Z317 7),Z5201,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1195,Z7097,Z1195,Z1195⟩,Z2507,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z538,(R Z5500 u120 120),Z538,Z538⟩,Z1396,(R u121 Z2953 121),(R Z4579 u120 120)⟩,⟨⟨Z787,(R Z5770 u117 117),Z787,Z787⟩,(R u1 Z1672 1),Z3388,(R (R Z4799 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5052 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1073 u117 117),(R Z6812 u68 68),(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2194,Z3754⟩,⟨⟨Z334,Z5285,Z334,Z334⟩,⟨(R u57 Z1242 57),Z7308,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u116 Z2587 116),(R (R Z4041 u12 12) u76 76)⟩,⟨⟨Z646,(R Z5555 u117 117),Z646,Z646⟩,(R (R Z1445 u76 76) u84 84),(R u57 Z3032 57),(R Z4700 u120 120)⟩,⟨⟨(R u65 Z840 65),Z5800,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1893,Z3472,(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5105 u84 84),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1114,(R Z6893 u98 98),Z1114,Z1114⟩,(R (R Z2264 u12 12) u36 36),Z3805⟩,⟨⟨(R u65 Z415 65),(R Z5387 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7440 u108 108),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u116 (R u100 Z2695 100) 116),(R Z4147 u84 84)⟩,⟨⟨Z687,Z5608,Z687,Z687⟩,Z1554,(R u126 Z3204 126),(R (R (R Z4748 u12 12) u76 76) u120 120)⟩,⟨⟨Z880,(R Z5844 u120 120),Z880,Z880⟩,Z1960,Z3550,(R (R Z4862 u12 12) u76 76)⟩⟩,⟨⟨⟨Z289,(R (R Z5154 u84 84) u120 120),Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z6955 u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2384 126),Z3862⟩,⟨⟨Z483,(R Z5461 u120 120),Z483,Z483⟩,⟨Z1364,Z7582,Z1364,Z1364⟩,Z2831,Z4308⟩,⟨⟨(R u7 Z720 7),(R Z5648 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1600,Z3318,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z940,(R Z6713 u68 68),Z940,Z940⟩,(R u104 (R u100 Z2067 100) 104),Z3596,(R (R Z4884 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4976 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z987,(R Z6782 u68 68),Z987,Z987⟩,Z2131,Z3708⟩,⟨⟨(R u71 Z321 71),Z5225,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,Z7174,Z1203,Z1203⟩,(R u121 Z2535 121),(R (R Z4016 u12 12) u76 76)⟩,⟨⟨(R Z544 u76 76),(R Z5506 u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,Z1403,(R u121 Z2961 121),(R Z4639 u120 120)⟩,⟨⟨Z799,Z5781,Z799,Z799⟩,Z1720,Z3422,(R (R Z4806 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5063 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z6832 u68 68) u99 99),Z1077,Z1077⟩,Z2212,Z3775⟩,⟨⟨(R u7 Z340 7),(R Z5295 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1268 121),Z7326,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2611 u98 98),(R Z4052 u84 84)⟩,⟨⟨Z651,(R Z5569 u120 120),Z651,Z651⟩,Z1464,(R u121 Z3047 121),(R (R Z4712 u117 117) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z5812 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1908,Z3503,(R (R Z4830 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5111 u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R Z6898 u111 111),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2316 u46 46) u61 61),Z3823⟩,⟨⟨(R u65 Z424 65),Z5397,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z7491,Z1322,Z1322⟩,Z2735,(R Z4167 u84 84)⟩,⟨⟨(R Z699 u94 94),Z5617,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1578 u63 63),(R u127 Z3255 127),(R (R (R Z4753 u12 12) u76 76) u84 84)⟩,⟨⟨Z899,(R Z5850 u120 120),Z899,Z899⟩,(R u7 Z1990 7),Z3568,(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,(R (R Z5169 u84 84) u120 120),Z293,Z293⟩,⟨(R u71 Z1158 71),Z6976,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z2391 126),Z3875⟩,⟨⟨(R Z487 u76 76),Z5471,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1372,Z7591,Z1372,Z1372⟩,(R (R Z2874 u117 117) u120 120),Z4379⟩,⟨⟨(R u71 Z733 71),(R Z5734 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1614,Z3339,(R (R Z4785 u12 12) u76 76)⟩,⟨⟨Z956,(R Z6719 u68 68),Z956,Z956⟩,(R (R u104 Z2080 104) u120 120),Z3613,(R (R Z4889 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19638 ok19638)
