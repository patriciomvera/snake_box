import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s23668 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026919680415924276) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1008906380545622070) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 7231979435594699227144) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905372803303) (lf 8560181059691454447664) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 352267) (lf 837755296893321244) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 8486511190180933402696) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 8560181039900245147660) (lf 1695823) (lf 1695823)) (lf 8523800663)) (node (node (lf 14161240211) (lf 1026932871938015272) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 1103490769484300296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2040033) (lf 96767089967126) (lf 2040033) (lf 2040033)) (lf 3227925)) (node (node (lf 8043618172539877081226) (lf 918833285130879028) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629418) (lf 1103509465343000646) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 57731139018789) (lf 91270471270436) (lf 57731139018789) (lf 57731139018789)) (lf 3490135))) (node (node (node (lf 1204363) (lf 123154362794048) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 954865384040333370) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 6051198665889813790732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15973761194) (lf 122058139484216) (lf 15973761194) (lf 15973761194))) (node (node (lf 112710479093893) (lf 1116978477951549468) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 963886876946251860) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 6789122476433113088020) (lf 14430150867) (lf 14430150867)) (lf 1121531563521933496)) (node (node (lf 117110136348821) (lf 1080989262411497512) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 1103489670777962516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999920078253867162) (lf 6051252716781923729434) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277089)) (node (node (lf 8117414157133615939732) (lf 954862085505450036) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058221) (lf 6124985639985762959368) (lf 12685058221) (lf 12685058221)) (node (lf 61029942616103) (lf 108862657576996) (lf 61029942616103) (lf 61029942616103)) (lf 3539303))) (node (node (node (lf 4630683653) (lf 109960223506504) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 1117009263874179136) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 110514274869385) (lf 6051252709085342334988) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507124957360) (lf 108864805060676) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1302667) (lf 1116991671687872552) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 9150593986731289870426) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 8560117993903508357140) (lf 117112149942421) (lf 117112149942421)) (lf 925793)) (node (node (lf 1319063) (lf 8264961094718503436332) (lf 1319063) (lf 1319063)) (node (lf 101717107859607) (lf 1103490771094913056) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 8191183115727181119514) (lf 53332690034775) (lf 53332690034775)) (lf 3260721)) (node (node (lf 14966595743) (lf 1080962875072053300) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 84671522357256) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 7305766428382346068006) (lf 131407143297191) (lf 131407143297191)) (lf 3219847))) (node (node (node (lf 1122439) (lf 1117019160754192486) (lf 1122439) (lf 1122439)) (node (lf 57727112241161) (lf 1080989262411497536) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698520779) (lf 6789194529629104635916) (lf 14698520779) (lf 14698520779)) (lf 2023635)) (node (node (lf 10805715081) (lf 119852807749672) (lf 10805715081) (lf 10805715081)) (node (lf 11879678096) (lf 9150666049822886068324) (lf 11879678096) (lf 11879678096)) (node (lf 15101255893) (lf 8191048005539336503318) (lf 15101255893) (lf 15101255893)) (lf 3227913)) (node (node (lf 50031738724379) (lf 8412679162496524402732) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813353) (lf 1103489672254357546) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101321437) (lf 7010591498306157215776) (lf 15101321437) (lf 15101321437)) (lf 3227975)) (node (node (lf 10805813393) (lf 1035927976698970166) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 7010510420318724866056) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 8560118005998136262698) (lf 66527500755017) (lf 66527500755017)) (lf 9328656424)))) (node (node (node (node (lf 286739) (lf 837769595577647158) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 1080963974583681078) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 8560145008904202862600) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388489) (lf 7305766438277950718008) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1400971) (lf 85770363207708) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 9150611991234194735176) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 130851279847436) (lf 6375989319) (lf 6375989319)) (lf 16712130791)) (node (node (lf 10182836931262867980292) (lf 1026937269984591912) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387139475112869908) (lf 1103509461182251016) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232909840411) (lf 8191183113528157863958) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 15944730714125) (lf 1008905279020466228) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648939) (lf 16443621486) (lf 103916399648939) (lf 103916399648939)) (node (lf 1603336999258325028) (lf 7305703376888051138596) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163))) (node (node (node (lf 1597587) (lf 136348502523968) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 1035930177333149754) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466154191170060422) (lf 7305577262904345001996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13503521126143398363182) (lf 8781695115361749106744) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7526974222789667537028) (lf 94566456066088) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511117) (lf 1117009264277127252) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 90169885884436) (lf 14698602707) (lf 14698602707)) (lf 16376365244)) (node (node (lf 10256632915856606773254) (lf 1117019159478976552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 1103469879702585366) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 7305631313796454940698) (lf 15101305051) (lf 15101305051)) (lf 3227943)) (node (node (lf 2214846491) (lf 963869284760207412) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 8559955857719852957704) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 7453250308979743342630) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 981902375839809622) (lf 13221568645) (lf 13221568645)) (node (lf 126455045701766) (lf 1080981565829988416) (lf 126455045701766) (lf 126455045701766)) (node (lf 15638012101) (lf 7305631306099873546252) (lf 15638012101) (lf 15638012101)) (node (lf 974947) (lf 111063962566726) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 963870381587218472) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 1080983765792981082) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 108861583835156) (lf 1761367) (lf 1761367)) (lf 3187075)) (node (node (lf 10805747849) (lf 900814488306450476) (lf 10805747849) (lf 10805747849)) (node (lf 100617327796375) (lf 1103478676735262756) (lf 100617327796375) (lf 100617327796375)) (node (lf 105785658228184424395685918) (lf 7305793443383040573466) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3473717)) (node (node (lf 12819095703) (lf 7896044233139708969014) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 87970057289736) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 8560145025396877279270) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 9060024331))) (node (node (node (lf 1122313) (lf 136348771008632) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 1117019159478976576) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 8781442889593360089100) (lf 1679437) (lf 1679437)) (lf 1728691)) (node (node (lf 1204243) (lf 131948912050216) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1117024657439916144) (lf 3691421747) (lf 3691421747)) (node (lf 16711950551) (lf 8781370837496880168982) (lf 16711950551) (lf 16711950551)) (lf 3195149)) (node (node (lf 120407194837147) (lf 1026915281496997932) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136297) (lf 1103512761998884906) (lf 66524279136297) (lf 66524279136297)) (node (lf 1859683) (lf 104464342564896) (lf 1859683) (lf 1859683)) (lf 3457353)) (node (node (lf 1008894837821505680) (lf 900819989488533558) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042086981) (lf 93467615510536) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227529) (lf 127554758180906) (lf 62129454227529) (lf 62129454227529)) (lf 125353654517800)))) (node (node (node (node (lf 1138821) (lf 100064887291958) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 963872580610555962) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 43435608825923) (lf 8191237149027105013768) (lf 43435608825923) (lf 43435608825923)) (node (lf 1117020816129425608) (lf 7453367412465659838520) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 80999653353768227677749252) (lf 7896161312436369653788) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1080973870188331080) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 6051225691885624573972) (lf 14966972619) (lf 14966972619)) (lf 16577781943)) (node (node (lf 12147925139) (lf 117656200593448) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 16442818572) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610379350219) (lf 104463671476246) (lf 122610379350219) (lf 122610379350219)) (lf 3195163)) (node (node (lf 86322065875085) (lf 1116991671687970868) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844221098) (lf 5903588682303826657288) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 125909316706469) (lf 7305739405685070168100) (lf 125909316706469) (lf 125909316706469)) (lf 3391845))) (node (node (node (lf 872488965) (lf 8456241163) (lf 872488965) (lf 872488965)) (node (lf 30239321546787) (lf 1008916274136809536) (lf 30239321546787) (lf 30239321546787)) (node (lf 57729259987013) (lf 8781325796003048243212) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194319) (lf 108864402407486) (lf 16175194319) (lf 16175194319))) (node (node (lf 253969) (lf 918833285130780712) (lf 253969) (lf 253969)) (node (lf 846773498580123788) (lf 9150593984532266614870) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569875) (lf 6494019607249497178132) (lf 14698569875) (lf 14698569875)) (lf 14093884494345342271550)) (node (node (lf 12282159251) (lf 136347898544168) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 1103489670912180246) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 7305658335394219212826) (lf 15101305045) (lf 15101305045)) (lf 3522857)) (node (node (lf 2080595991) (lf 8486511179185817124916) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705591) (lf 5903651732698609958920) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608643239) (lf 96768163708966) (lf 128108608643239) (lf 128108608643239)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 1117015862219309152) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174565) (lf 1117012562409111616) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044945627757707400) (lf 7231862344203410636812) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 811059) (lf 122059347443786) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 100064014286888) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688749) (lf 9150621011627589025888) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134471) (lf 122055723565076) (lf 14430134471) (lf 14430134471)) (lf 3252619)) (node (node (lf 1220745) (lf 1080958476085624876) (lf 1220745) (lf 1220745)) (node (lf 7010591510958326464662) (lf 16443015204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025162911) (lf 6789140497428692369440) (lf 123710025162911) (lf 123710025162911)) (lf 3408183)) (node (node (lf 53328528777233) (lf 9150422830154240180278) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 6493992579054663139336) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 108862791794726) (lf 1908841) (lf 1908841)) (lf 954848891969896476))) (node (node (node (lf 9740205138888510980100) (lf 85770363011100) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57728186064937) (lf 136347898544192) (lf 57728186064937) (lf 57728186064937)) (node (lf 112713566560397) (lf 101164465455116) (lf 112713566560397) (lf 112713566560397)) (lf 2007253)) (node (node (lf 5570224147) (lf 954873077803057192) (lf 5570224147) (lf 5570224147)) (node (lf 12550840499) (lf 1103466580228128776) (lf 12550840499) (lf 12550840499)) (node (lf 2040023) (lf 7305658333195195957270) (lf 2040023) (lf 2040023)) (lf 3162383)) (node (node (lf 102815008776339) (lf 1116987274044571692) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023593) (lf 1103490772705525816) (lf 66524816023593) (lf 66524816023593)) (node (lf 15369789635) (lf 8560172043696106668064) (lf 15369789635) (lf 15369789635)) (lf 3375445)) (node (node (lf 2886000675) (lf 9150548930943806783542) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 7305703361494888349704) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139051561) (lf 7305739412282139934768) (lf 57731139051561) (lf 57731139051561)) (lf 136348770959400)))) (node (node (node (node (lf 1138823) (lf 1026922978950807610) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 1116994970222854202) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 8191264170624869285896) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040878251) (lf 8191246182614638837816) (lf 16040878251) (lf 16040878251))) (node (node (lf 112709673787525) (lf 9150548916650155622428) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292645) (lf 1008918475173527628) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 7305604288900155785236) (lf 16040845519) (lf 16040845519)) (lf 1693419988264484920)) (node (node (lf 12147990677) (lf 1035951066443415592) (lf 12147990677) (lf 12147990677)) (node (lf 103916265447573) (lf 1103475377126588436) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245066907) (lf 108861718052886) (lf 122610245066907) (lf 122610245066907)) (lf 3440925)) (node (node (lf 103914654638221) (lf 900818889976905780) (lf 103914654638221) (lf 103914654638221)) (node (lf 855786745484361882) (lf 8190984947447971807240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1099004218327990436) (lf 7231979450987862016036) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539301))) (node (node (node (lf 1409392645) (lf 1026930675532202056) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 954875276826345536) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477237857281687620) (lf 7010456379322219577356) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1974385) (lf 127556100358206) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 1008905279020367912) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 1026938371241181270) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647124) (lf 7010555462912068419604) (lf 186922681647124) (lf 186922681647124)) (lf 1040449)) (node (node (lf 7896026205551422750854) (lf 9150395803058917769260) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957927) (lf 1103489671180615706) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803997) (lf 8560081968405024210970) (lf 14832803997) (lf 14832803997)) (lf 3440941)) (node (node (lf 6375596055) (lf 1026919679543509044) (lf 6375596055) (lf 6375596055)) (node (lf 12819316894) (lf 6789095448238279049224) (lf 12819316894) (lf 12819316894)) (node (lf 135805324288199) (lf 101166210285606) (lf 135805324288199) (lf 135805324288199)) (lf 3473785))) (node (node (node (lf 73735) (lf 1117018060974129252) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 1080987063388209216) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 6494019602851450667020) (lf 120410416455883) (lf 120410416455883)) (lf 2007267)) (node (node (lf 3288604689) (lf 109955995140136) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446953) (lf 1117015861346893920) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430036119) (lf 5903651740395191353366) (lf 14430036119) (lf 14430036119)) (lf 3350935)) (node (node (lf 1515681) (lf 900814491930394668) (lf 1515681) (lf 1515681)) (node (lf 9076653869361651826838) (lf 1103483074916057126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 8781415878990712094752) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3350935)) (node (node (lf 10625756967207516209168) (lf 963870381587300406) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15235342531) (lf 90169080578056) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498665) (lf 7010555475006696325162) (lf 57731273498665) (lf 57731273498665)) (lf 94567328481320))) (node (node (node (lf 900799099506311300) (lf 819740898383806492) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 8265105225299742343240) (lf 1400875) (lf 1400875)) (node (lf 112713499443340) (lf 7305793435686459179020) (lf 112713499443340) (lf 112713499443340)) (lf 8121147495)) (node (node (lf 14161191059) (lf 1080973869248479272) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 1103475376321282056) (lf 12282388643) (lf 12282388643)) (node (lf 1745097) (lf 6494019608349008805910) (lf 1745097) (lf 1745097)) (lf 3293455)) (node (node (lf 6862900449933387776138) (lf 9150404814656219037748) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622837) (lf 16443228222) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 130852622024736) (lf 15504007331) (lf 15504007331)) (lf 3490133)) (node (node (lf 15235063971) (lf 8412724203990356328502) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 7305739390291907379208) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500509225) (lf 7305766433879904206896) (lf 66527500509225) (lf 66527500509225)) (lf 1026915282369413164))))) (node (node (node (node (node (lf 286725) (lf 1035926879402246196) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1026920779055136822) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 7305766411889671651336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789404873) (lf 127555160834096) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 614411) (lf 837755301054070812) (lf 614411) (lf 614411)) (node (lf 12550774955) (lf 1008916276150272072) (lf 12550774955) (lf 12550774955)) (node (lf 5302214727) (lf 111060070252556) (lf 5302214727) (lf 5302214727)) (lf 7986798679)) (node (node (lf 7748434236364146507923) (lf 1117004865827602472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1103492968507588616) (lf 1482805) (lf 1482805)) (node (lf 2040009) (lf 8781442895090918227990) (lf 2040009) (lf 2040009)) (lf 3162391)) (node (node (lf 1286173) (lf 954862082686713908) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 16443326538) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603338648727339076) (lf 8560036937906308562980) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359067))) (node (node (node (lf 1335435) (lf 123151745286155) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 963872583295090746) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 6124985642184786214924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973564586) (lf 127555697705016) (lf 15973564586) (lf 15973564586))) (node (node (lf 112711552835717) (lf 94562295316520) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460059277) (lf 981901275455766612) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698586323) (lf 7010483405318030360596) (lf 14698586323) (lf 14698586323)) (lf 2007261)) (node (node (lf 117110136283269) (lf 1117018059967332392) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 16442884116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999920078253801626) (lf 6125039693076896153626) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178789)) (node (node (lf 8117414155484147122316) (lf 8265105214304626065460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 7305577260705321746440) (lf 12685058205) (lf 12685058205)) (node (lf 57731273252903) (lf 127554355527716) (lf 57731273252903) (lf 57731273252903)) (lf 3244399))) (node (node (node (lf 9463472261) (lf 1117004866834595916) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 116556688949312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012103) (lf 6125039685380314759180) (lf 15638012103) (lf 15638012103)) (node (lf 16175186096) (lf 111063828348996) (lf 16175186096) (lf 16175186096))) (node (node (lf 1695883) (lf 98964502642728) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 1008926171754922074) (lf 7449468971) (lf 7449468971)) (node (lf 14832804037) (lf 7305766418486741418004) (lf 14832804037) (lf 14832804037)) (lf 925761)) (node (node (lf 12416376969) (lf 819749698637578284) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669479) (lf 16442982432) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701915) (lf 8560117997202043240474) (lf 69825498701915) (lf 69825498701915)) (lf 3309873)) (node (node (lf 10671579287) (lf 1116991672091082804) (lf 10671579287) (lf 10671579287)) (node (lf 35737953509409) (lf 8191047997842755108872) (lf 35737953509409) (lf 35737953509409)) (node (lf 135805189808295) (lf 7453340380972290916390) (lf 135805189808295) (lf 135805189808295)) (lf 3416479))) (node (node (node (lf 1237127) (lf 126453166358630) (lf 1237127) (lf 1237127)) (node (lf 31339370061861) (lf 1117018059967332416) (lf 31339370061861) (lf 31339370061861)) (node (lf 14698537163) (lf 7010555458514021908492) (lf 14698537163) (lf 14698537163)) (lf 2023603)) (node (node (lf 11879456905) (lf 123151745286184) (lf 11879456905) (lf 11879456905)) (node (lf 16107577516) (lf 1117018060370149476) (lf 16107577516) (lf 16107577516)) (node (lf 16711868629) (lf 6493974572352735019030) (lf 16711868629) (lf 16711868629)) (lf 3260681)) (node (node (lf 85231410240267290920763402) (lf 963864886713696300) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524279136309) (lf 1103490771766001706) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101321377) (lf 101165807632416) (lf 15101321377) (lf 15101321377)) (lf 3260743)) (node (node (lf 15100813469) (lf 1116992771199598646) (lf 15100813469) (lf 15100813469)) (node (lf 46734412161093) (lf 7305658325498614562824) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500754985) (lf 7231979454286396899370) (lf 66527500754985) (lf 66527500754985)) (lf 109960491499560)))) (node (node (node (node (lf 548883) (lf 100064886784054) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 1116992771602710582) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 7305793433487435923464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803273) (lf 104465953177656) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1663115) (lf 7822320292945868685340) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 9150620998433449492552) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 6493929535256949604372) (lf 7449731143) (lf 7449731143)) (lf 16712130775)) (node (node (lf 10182981046450943836164) (lf 1117009263874179112) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11363446580124630417428) (lf 1103466580496564236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1558297154224275530) (lf 8560117995003019984918) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293463)) (node (node (lf 18143888187405) (lf 1026919677798383668) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399583387) (lf 1103512766159634536) (lf 103916399583387) (lf 103916399583387)) (node (lf 1603338648727093284) (lf 96768029491236) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342687))) (node (node (node (lf 1597603) (lf 136347495432203) (lf 1597603) (lf 1597603)) (node (lf 1026919682161262724) (lf 1080966173606936634) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489772093574) (lf 81373255860236) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13503584177088541343790) (lf 7305793463174249873470) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 7527046280383705464964) (lf 819754091852234792) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 9150566962934502342742) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134467) (lf 7305658332095684329492) (lf 14430134467) (lf 14430134467)) (lf 8523735103)) (node (node (lf 10256777031044682629126) (lf 126452293746728) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638441930791) (lf 1103473178237517846) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832853205) (lf 87971265249306) (lf 14832853205) (lf 14832853205)) (lf 3260711)) (node (node (lf 2214846487) (lf 9150566944242804670516) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244535) (lf 6493929528659879837704) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214755541699262988326) (lf 8191120071929467584550) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359091))) (node (node (node (lf 10000375941) (lf 1008923973604081750) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1117010363385823296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490495625) (lf 87970325725196) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 122059079008326) (lf 974931) (lf 974931))) (node (node (lf 927828394321723526) (lf 1008906378532012072) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1450033) (lf 1117012562812010586) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 8191246162823429537812) (lf 52232641372183) (lf 52232641372183)) (lf 3195139)) (node (node (lf 12416458901) (lf 918828887084367916) (lf 12416458901) (lf 12416458901)) (node (lf 105015642742935) (lf 1103483074781839396) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195735) (lf 107762474844186) (lf 123710025195735) (lf 123710025195735)) (lf 3506485)) (node (node (lf 14966579351) (lf 8264979114614571089974) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 8191075019440519381000) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 8781505954281794551846) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9060220939))) (node (node (node (lf 40134925950981) (lf 819740897712603164) (lf 40134925950981) (lf 40134925950981)) (node (lf 57728185999397) (lf 126452293746752) (lf 57728185999397) (lf 57728185999397)) (node (lf 42336231399437) (lf 7010591487311040937996) (lf 42336231399437) (lf 42336231399437)) (lf 1108019663920054450)) (node (node (lf 1543675923) (lf 136347495432232) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 1103458883646619656) (lf 3959857203) (lf 3959857203)) (node (lf 1843415) (lf 6789140491931134230550) (lf 1843415) (lf 1843415)) (lf 3244301)) (node (node (lf 102814874558611) (lf 8855473077860397006892) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953542185) (lf 16443113520) (lf 35737953542185) (lf 35737953542185)) (node (lf 6913040483) (lf 8191210140623480274976) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 1335331) (lf 918834387998048310) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 8191120055436793167880) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129454227497) (lf 130853293113386) (lf 62129454227497) (lf 62129454227497)) (lf 126452897726504)))) (node (node (node (node (lf 1204357) (lf 102263910039610) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1008908577555349562) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47833655337027) (lf 108860778528776) (lf 47833655337027) (lf 47833655337027)) (node (lf 1117024664621465800) (lf 107764488110136) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 81000833945388945089052676) (lf 8486457122796149047324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 1117002667207360584) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714443) (lf 6125012668180596998164) (lf 16040714443) (lf 16040714443)) (lf 16577650871)) (node (node (lf 99516339626131) (lf 1117012562409111592) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 1103469879568367636) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610379350171) (lf 8191210135125922136086) (lf 122610379350171) (lf 122610379350171)) (lf 3244315)) (node (node (lf 103914386186389) (lf 98964502741044) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221082) (lf 6493884492663606050824) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108474179749) (lf 101166076067876) (lf 128108474179749) (lf 128108474179749)) (lf 3424613))) (node (node (node (lf 1409359877) (lf 9329164352) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 1080973869248479296) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 6051225687487578062860) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058063) (lf 8191246185913173721150) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 385055) (lf 954862082686615592) (lf 385055) (lf 385055)) (node (lf 846771849111306380) (lf 1008923972731666518) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8043744303020015894674) (lf 93468420816916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1040505)) (node (node (lf 12282224791) (lf 810742495222071340) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855654) (lf 16442900502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305037) (lf 7453232287984164061210) (lf 15101305037) (lf 15101305037)) (lf 3162411)) (node (node (lf 4228112411) (lf 9150593965840568942644) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 6051225685288554807304) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805726957799) (lf 8560081975002093977638) (lf 135805726957799) (lf 135805726957799)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 123154363039840) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 119855223881792) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 6789149493632830849036) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 127556905664586) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 102258876825640) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 1035951068054077536) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038151) (lf 127553281785876) (lf 14967038151) (lf 14967038151)) (lf 3260675)) (node (node (lf 1515669) (lf 1116987273641459756) (lf 1515669) (lf 1515669)) (node (lf 9076653869361651925158) (lf 1103503965503078436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708973774) (lf 90170691190816) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522871)) (node (node (lf 10625612834976808796176) (lf 900819985864589366) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 6789140484234552836104) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243941) (lf 8560181054193896308774) (lf 62129454243941) (lf 62129454243941)) (lf 963856091224653852))) (node (node (node (lf 79791760605864921497911300) (lf 9150359765465805717532) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 9150503904843137646664) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793849485) (lf 8560117989505461846028) (lf 121509793849485) (lf 121509793849485)) (lf 2007221)) (node (node (lf 10134659219) (lf 1008916274136809512) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 1103469878763061256) (lf 12148170915) (lf 12148170915)) (node (lf 15101239497) (lf 91269531746326) (lf 15101239497) (lf 15101239497)) (lf 3211535)) (node (node (lf 120407194820755) (lf 819754092523339828) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639157) (lf 16443179064) (lf 12416639157) (lf 12416639157)) (node (lf 15369789603) (lf 108862389141536) (lf 15369789603) (lf 15369789603)) (lf 3391829)) (node (node (lf 11208532131) (lf 963870384271835190) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 96766150443016) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642313) (lf 101166881374256) (lf 66528037642313) (lf 66528037642313)) (lf 9060728872)))) (node (node (node (node (lf 1204359) (lf 1035930178205564986) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 102263037624378) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 122054918258696) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040681643) (lf 8560181064089500958776) (lf 16040681643) (lf 16040681643))) (node (node (lf 95118293082253) (lf 963856090620674076) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511147) (lf 9150611993433217990732) (lf 103915728511147) (lf 103915728511147)) (node (lf 5839167571) (lf 84672327663636) (lf 5839167571) (lf 5839167571)) (lf 16712130793)) (node (node (lf 12147925125) (lf 1117015860944044072) (lf 12147925125) (lf 12147925125)) (node (lf 101716973625493) (lf 1103478675661520916) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245001371) (lf 111060741341206) (lf 122610245001371) (lf 122610245001371)) (lf 3178785)) (node (node (lf 103914386137229) (lf 9150503893848021368884) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107381) (lf 5534689829625983565832) (lf 12685107381) (lf 12685107381)) (node (lf 1099005867796758692) (lf 104464611000356) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3359079))) (node (node (node (lf 2483134469) (lf 1035937874786959432) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 1117004865827602496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101532526851584983048) (lf 7305604284502109274124) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7584161841) (lf 8560289153779092930622) (lf 7584161841) (lf 7584161841))) (node (node (lf 1187975) (lf 1026919677798285352) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 1035945570495938646) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 96766955749396) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 991345)) (node (node (lf 10805764245) (lf 810742499382820908) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091751) (lf 16442933274) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832738461) (lf 7010591495007622332442) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 6375858207) (lf 9150620987438333214772) (lf 6375858207) (lf 6375858207)) (node (lf 12819284126) (lf 7231817306008113594376) (lf 12819284126) (lf 12819284126)) (node (lf 128108608413863) (lf 8191183122324250886182) (lf 128108608413863) (lf 128108608413863)) (lf 3506553))) (node (node (node (lf 188423) (lf 1117018061242564708) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 1117015860944044096) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 6789167508031340363788) (lf 13893214411) (lf 13893214411)) (lf 2007251)) (node (node (lf 9731940489) (lf 112155286831144) (lf 9731940489) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 8855473108646722584676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118211661586583) (lf 6125012669280108625942) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 1515657) (lf 918828890439909420) (lf 1515657) (lf 1515657)) (node (lf 9076653868811560468630) (lf 16443031590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926440472734) (lf 7010555469509138186272) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3547567)) (node (node (lf 10805829789) (lf 981884780365217846) (lf 10805829789) (lf 10805829789)) (node (lf 14161633475) (lf 6272640657369000624136) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642343) (lf 7305703380186586021930) (lf 66528037642343) (lf 66528037642343)) (lf 98965375057960))) (node (node (node (lf 1138699) (lf 7896026204447548293148) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 963880279876485192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120960038027404) (lf 107761535320076) (lf 120960038027404) (lf 120960038027404)) (lf 8121147479)) (node (node (lf 10403111059) (lf 1117002666804314152) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1103478674856214536) (lf 12282388627) (lf 12282388627)) (node (lf 2040021) (lf 93468555034646) (lf 2040021) (lf 2040021)) (lf 3326223)) (node (node (lf 8043492070650799079562) (lf 819754096684089396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136351858475188) (lf 16443277380) (lf 136351858475188) (lf 136351858475188)) (node (lf 1859779) (lf 6494001601647080685604) (lf 1859779) (lf 1859779)) (lf 3539285)) (node (node (lf 11476983971) (lf 8486511180285328752694) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 101164197019656) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789404901) (lf 7305793455477668479024) (lf 132506789404901) (lf 132506789404901)) (lf 1035922481624170540))))) (node (node (node (node (node (lf 155659) (lf 1035926879670681652) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 8855473083357955145782) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 104462731952136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835915977) (lf 130853695766576) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155211) (lf 1008892084880932892) (lf 1155211) (lf 1155211)) (node (lf 12550758563) (lf 8486529204579442917448) (lf 12550758563) (lf 12550758563)) (node (lf 6375989323) (lf 122055186694156) (lf 6375989323) (lf 6375989323)) (lf 7986798647)) (node (node (lf 1220629) (lf 112158642372648) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 16442785800) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117015867253227720) (lf 7010591492808599076886) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3211543)) (node (node (lf 18143888236565) (lf 963869282075672628) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559979) (lf 16443490398) (lf 105016045559979) (lf 105016045559979)) (node (lf 1603338648727339044) (lf 6789167521225479897124) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391835))) (node (node (node (lf 1597579) (lf 125353654517824) (lf 1597579) (lf 1597579)) (node (lf 810742502000967812) (lf 1008908579568877626) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7896134315035445444742) (lf 6789068428839538032652) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15168258218) (lf 130854232637496) (lf 15168258218) (lf 15168258218))) (node (node (lf 112711552966797) (lf 1008900880973791272) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511141) (lf 1008922873220038740) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916739) (lf 7305631310497920057364) (lf 14295916739) (lf 14295916739)) (lf 2007229)) (node (node (lf 7822230220957683957892) (lf 125352782102568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 1103503964429336596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990912328639266970) (lf 6789122479731647971354) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195173)) (node (node (lf 8117414157133615890572) (lf 8412679166894570913844) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12684992669) (lf 81372987424776) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 6789167522324991524902) (lf 61029808136231) (lf 61029808136231)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 963886877550231636) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 1008923970718318656) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512009) (lf 6789122472035066576908) (lf 13490512009) (lf 13490512009)) (node (lf 132507124957360) (lf 122058944790596) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1302663) (lf 837769590141796392) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 1026940570264436826) (lf 4228243495) (lf 4228243495)) (node (lf 14295802005) (lf 7305793440084505690132) (lf 14295802005) (lf 14295802005)) (lf 794689)) (node (node (lf 1237129) (lf 837764092986343468) (lf 1237129) (lf 1237129)) (node (lf 105015642841255) (lf 1103509462792863776) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701911) (lf 8191210137324945391642) (lf 69825498701911) (lf 69825498701911)) (lf 3375413)) (node (node (lf 12819095707) (lf 7379535399074901999670) (lf 12819095707) (lf 12819095707)) (node (lf 4362477601) (lf 6493974564656153624584) (lf 4362477601) (lf 4362477601)) (node (lf 9076870068535266394310) (lf 104464745218086) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359103))) (node (node (node (lf 1368199) (lf 136348502573176) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 125352782102592) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698504387) (lf 7305703363693911605260) (lf 14698504387) (lf 14698504387)) (lf 1859795)) (node (node (lf 11879587985) (lf 125351036977192) (lf 11879587985) (lf 11879587985)) (node (lf 16107577488) (lf 9150666050922397696102) (lf 16107577488) (lf 16107577488)) (node (lf 1761493) (lf 7010483406417541988374) (lf 1761493) (lf 1761493)) (lf 3293449)) (node (node (lf 85232590831888008332066826) (lf 8412724198492798189612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35737953558569) (lf 16443064362) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304993) (lf 8560118000500578123808) (lf 15101304993) (lf 15101304993)) (lf 3342663)) (node (node (lf 123705863938193) (lf 100064014368822) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 91268592222216) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273269289) (lf 8560172049193664806954) (lf 57731273269289) (lf 57731273269289)) (lf 117656804573224)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981884783653765174) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 900822184887844922) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172896167501956) (lf 7453367386077380771848) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1117024664621465828) (lf 8191210153817619808312) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155085) (lf 9150485866255372320796) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 1035937873914544200) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 82473304375316) (lf 7449862223) (lf 7449862223)) (lf 16712130743)) (node (node (lf 10182981059645083369476) (lf 1008923970718318632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387137825643986964) (lf 1103469879031496716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275482) (lf 8781478923887937257494) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326231)) (node (node (lf 1279039888305586188) (lf 1035926877187342388) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911211163) (lf 5460866824533992112136) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474425541) (lf 8560081973902582349860) (lf 128108474425541) (lf 128108474425541)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 136348770959424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1116994970625966138) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 6493929530858903093260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110621361578709332299202606) (lf 107764890763326) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7527046286980976582794) (lf 98960341893160) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846773498580123812) (lf 981902374967394390) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134419) (lf 91269397528596) (lf 14430134419) (lf 14430134419)) (lf 8523604031)) (node (node (lf 10256777044239291965446) (lf 1117024657037197352) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638441930775) (lf 1103475377260806166) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832853197) (lf 6272640667264605274138) (lf 14832853197) (lf 14832853197)) (lf 3309863)) (node (node (lf 4228128799) (lf 981883683269722164) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956091) (lf 7305586267904576503816) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407277777123) (lf 6789194543922755797030) (lf 131407277777123) (lf 131407277777123)) (lf 3391859))) (node (node (node (lf 11074117765) (lf 117657073336406) (lf 11074117765) (lf 11074117765)) (node (lf 126456052375686) (lf 117656200593472) (lf 126456052375686) (lf 126456052375686)) (node (lf 128106595131529) (lf 6789140486433576091660) (lf 128106595131529) (lf 128106595131529)) (node (lf 974899) (lf 127556637229126) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 1035927976698888232) (lf 1187857) (lf 1187857)) (node (lf 26941189365801) (lf 8855464099248444571744) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104422856248672326) (lf 8560181044298291658772) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3219847)) (node (node (lf 1319061) (lf 1026915279751872556) (lf 1319061) (lf 1319061)) (node (lf 135802505322663) (lf 1103489671851704356) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195727) (lf 108861986488346) (lf 123710025195727) (lf 123710025195727)) (lf 3522869)) (node (node (lf 14966841503) (lf 8412553067204515938358) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 6125057697579801018376) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266164902) (lf 7305793449980110340134) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 126452897726475))) (node (node (node (lf 40134926016521) (lf 1008892084880736284) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 1117024657037197376) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495237412451287052) (lf 7231952416195958210572) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2040053)) (node (node (lf 1812111379) (lf 8456241192) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1103463281693196296) (lf 3959873587) (lf 3959873587)) (node (lf 16711868617) (lf 90170020102166) (lf 16711868617) (lf 16711868617)) (lf 3260685)) (node (node (lf 120407060603027) (lf 1035922480751755308) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023605) (lf 1103486374658949176) (lf 66524816023605) (lf 66524816023605)) (node (lf 15504023779) (lf 7305793446681575456800) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 2617548835) (lf 954863185017077814) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 6789194527430081380360) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500738633) (lf 7010591507102250238000) (lf 66527500738633) (lf 66527500738633)) (lf 126453166161960)))) (node (node (node (node (lf 1335429) (lf 900822189384204346) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 1026922976333267002) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 8560181037701221892104) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621449416) (lf 8191237175415384080440) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 81000834017446539126980612) (lf 9150539909450900865052) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 9150539935839179931724) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972615) (lf 6789095454835348815892) (lf 14966972615) (lf 14966972615)) (lf 1117028512710705334)) (node (node (lf 117110136283283) (lf 119855223881768) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 1103472078591655956) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733373595) (lf 8560145016600784257046) (lf 121510733373595) (lf 121510733373595)) (lf 3277083)) (node (node (lf 103914386186381) (lf 8265042163909842763828) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844155546) (lf 6789032397843495747592) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1099005867797004484) (lf 8560118002699601379364) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3457381))) (node (node (node (lf 2483101701) (lf 918844284475113544) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 1117002666804314176) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259986953) (lf 6125012663782550487052) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 8560181067388035842110) (lf 16040911055) (lf 16040911055))) (node (node (lf 647215) (lf 963869282075574312) (lf 647215) (lf 647215)) (node (lf 846773498580074636) (lf 8486529212276024311894) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 8191120062033862934548) (lf 1744981) (lf 1744981)) (lf 1040497)) (node (node (lf 14429905047) (lf 7896017206044386557996) (lf 14429905047) (lf 14429905047)) (node (lf 93696104703966975552176150) (lf 1103469879971020826) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101304989) (lf 91269800181786) (lf 15101304989) (lf 15101304989)) (lf 3244331)) (node (node (lf 6375596059) (lf 1008905281033994292) (lf 6375596059) (lf 6375596059)) (node (lf 105015844192414) (lf 6125012661583527231496) (lf 105015844192414) (lf 105015844192414)) (node (lf 131407277777095) (lf 7010591501604692099110) (lf 131407277777095) (lf 131407277777095)) (lf 3408249))) (node (node (node (lf 13221798021) (lf 123153758814219) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 1026943867054456896) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175202411205714526218) (lf 7010510422517748121612) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1666396739890462770) (lf 127558247841886) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731785) (lf 1116994970222805032) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672361) (lf 9150666047623862812768) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577716439) (lf 130851816718356) (lf 16577716439) (lf 16577716439)) (lf 3285391)) (node (node (lf 12416458889) (lf 94566456229932) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925142) (lf 1103509463061299236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8265145767599913156766) (lf 91270202834976) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3359035)) (node (node (lf 10625756950164884652048) (lf 918834384642506806) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 7010501413119470108680) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 127554489745446) (lf 66527500755045) (lf 66527500755045)) (lf 1035913685262712860))) (node (node (node (lf 9740205152082650513412) (lf 9150395794262824747036) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57728185999369) (lf 9150539933640156676168) (lf 57728185999369) (lf 57728185999369)) (node (lf 121509793800333) (lf 7231979437793722482700) (lf 121509793800333) (lf 121509793800333)) (lf 2023543)) (node (node (lf 10403094675) (lf 1026930672914726952) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1103472077786349576) (lf 12148170899) (lf 12148170899)) (node (lf 16711950549) (lf 8191102048734865047574) (lf 16711950549) (lf 16711950549)) (lf 3244303)) (node (node (lf 120409073901723) (lf 8043600170231632674868) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297269) (lf 1103503966845255736) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892579) (lf 122056528871456) (lf 1892579) (lf 1892579)) (lf 3424597)) (node (node (lf 11476967587) (lf 8265123229802647207990) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 8560081958509419560968) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642281) (lf 8560118009296671146032) (lf 66528037642281) (lf 66528037642281)) (lf 9329164328)))) (node (node (node (node (lf 1335431) (lf 102263910547514) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 900822188511789114) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 127552476479496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15235375275) (lf 8781541992974418231352) (lf 15235375275) (lf 15235375275))) (node (node (lf 112710479126669) (lf 9150566931048665137180) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 1117004866230616140) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 6051252713483388846100) (lf 6107603027) (lf 6107603027)) (lf 16712130745)) (node (node (lf 14295670933) (lf 123153758814248) (lf 14295670933) (lf 14295670933)) (node (lf 103915996881045) (lf 1103483073708097556) (lf 103915996881045) (lf 103915996881045)) (node (lf 120410684874907) (lf 127553416003606) (lf 120410684874907) (lf 120410684874907)) (lf 3211553)) (node (node (lf 6936696433977169445004) (lf 8265096207105371308084) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107373) (lf 5682263782215928414216) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 107763145932836) (lf 1892455) (lf 1892455)) (lf 3408231))) (node (node (node (lf 4630618117) (lf 1117002667811340360) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 112158642372672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 7453178237092054122508) (lf 13490512069) (lf 13490512069)) (node (lf 132507192074417) (lf 8781650082664010203198) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302673) (lf 1035926877187244072) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 1080981566769725526) (lf 7449485359) (lf 7449485359)) (node (lf 186922681532436) (lf 8781442893991406600212) (lf 186922681532436) (lf 186922681532436)) (lf 991329)) (node (node (lf 10134659209) (lf 6863008545114027376684) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091735) (lf 1103472079396962336) (lf 105015777091735) (lf 105015777091735)) (node (lf 8265136760400524181660) (lf 7231952423892539605018) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522861)) (node (node (lf 10805829787) (lf 1035926878798266420) (lf 10805829787) (lf 10805829787)) (node (lf 105015844192414) (lf 7305604282303086018568) (lf 105015844192414) (lf 105015844192414)) (node (lf 131407143526567) (lf 8560118003799113007142) (lf 131407143526567) (lf 131407143526567)) (lf 3539321))) (node (node (node (lf 319495) (lf 125353654730852) (lf 319495) (lf 319495)) (node (lf 31338833174537) (lf 123153758814272) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410282221763) (lf 7305676342096147333132) (lf 120410282221763) (lf 120410282221763)) (lf 2007219)) (node (node (lf 10805715085) (lf 116553870213160) (lf 10805715085) (lf 10805715085)) (node (lf 91882494649641645491191824) (lf 9150621013826612281444) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804653068439) (lf 6789095455934860443670) (lf 135804653068439) (lf 135804653068439)) (lf 3178761)) (node (node (lf 828750302433935496) (lf 9150539918246993887276) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1515577) (lf 1103509463195516966) (lf 1515577) (lf 1515577)) (node (lf 1004422578034032798) (lf 96767761055776) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162439)) (node (node (lf 123705863954589) (lf 1008906378532094006) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 6494001586253917896712) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243913) (lf 96768432144426) (lf 62129454243913) (lf 62129454243913)) (lf 100064886702120))) (node (node (node (lf 106507) (lf 8264961085922410414108) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 8265123239698251857992) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990904631520952460) (lf 8560172032700990390284) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121147447)) (node (node (lf 14161207443) (lf 109959619084328) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 1103483072902791176) (lf 12550824099) (lf 12550824099)) (node (lf 16711950537) (lf 8781415873493153955862) (lf 16711950537) (lf 16711950537)) (lf 3178773)) (node (node (lf 8043618172539944263818) (lf 837768495193604148) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 1103503967650562116) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 6789149506826970382372) (lf 1859747) (lf 1859747)) (lf 3359063)) (node (node (lf 12013854883) (lf 8855446061760190873654) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 8560117987306438590472) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835916005) (lf 107763951239216) (lf 136904835916005) (lf 136904835916005)) (lf 98965375156276))))) (node (node (node (node (node (lf 548875) (lf 1116991672963498036) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1035927978309894198) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 8191210127429340741640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803301) (lf 7231979461982978293816) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1269899) (lf 1116978477548437532) (lf 1269899) (lf 1269899)) (node (lf 837764100167843978) (lf 8855464086054305038408) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 127552744914956) (lf 7449731147) (lf 7449731147)) (lf 7986667575)) (node (node (lf 46732801187861) (lf 1008922871206674472) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387139475112869924) (lf 1103503963624030216) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1794139) (lf 101165136543766) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 18143888236557) (lf 981883680853590068) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 16443572328) (lf 105016045559963) (lf 105016045559963)) (node (lf 13134550210374361710628) (lf 6789194542823244169252) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3440987))) (node (node (node (lf 1335443) (lf 126453166161984) (lf 1335443) (lf 1335443)) (node (lf 1026919682631049378) (lf 1026922978078392378) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486430125394151096454) (lf 7010429357724455305228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 8781650079365475319864) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 1116987273641295912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 9150611997831264501844) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 87970862596116) (lf 14295916691) (lf 14295916691)) (lf 1810621)) (node (node (lf 1237015) (lf 1080990361923141672) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 1103466581167652886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999919527894007962) (lf 7010483408616565243930) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162407)) (node (node (lf 1302559) (lf 9150548929844295155764) (lf 1302559) (lf 1302559)) (node (lf 851282596235411612) (lf 8191020976244990836744) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 108203214782563847118798918) (lf 7010528451209908797478) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309935))) (node (node (node (lf 11074084997) (lf 1035944471588290644) (lf 11074084997) (lf 11074084997)) (node (lf 100066766635142) (lf 1035945568885194816) (lf 100066766635142) (lf 100066766635142)) (node (lf 128106595147913) (lf 7010483400919983849484) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175136944) (lf 127556503011396) (lf 16175136944) (lf 16175136944))) (node (node (lf 1695879) (lf 100059853537320) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 1035947769519194202) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 107762072190996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371)) (node (node (lf 1515671) (lf 837764097147093036) (lf 1515671) (lf 1515671)) (node (lf 105015642841239) (lf 1103473179177041956) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451415) (lf 8560145018799807512602) (lf 69825364451415) (lf 69825364451415)) (lf 3391797)) (node (node (lf 14966579355) (lf 7822257256844736544822) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 6789122469836043321352) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 8191210143922015158310) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707))) (node (node (node (lf 1630343) (lf 136347898544139) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 1080990361923141696) (lf 57727649128485) (lf 57727649128485)) (node (lf 8043708269824413548682) (lf 96766418878476) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859763)) (node (node (lf 792721505079361672) (lf 126450682822696) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1466419) (lf 1117019159881777254) (lf 1466419) (lf 1466419)) (node (lf 15101255881) (lf 87970996813846) (lf 15101255881) (lf 15101255881)) (lf 3178765)) (node (node (lf 85232590957989897477251082) (lf 9150611975841031946284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 66524816023607) (lf 1103509463463952426) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709958095008) (lf 7231979448788838760480) (lf 123709958095008) (lf 123709958095008)) (lf 3408201)) (node (node (lf 15100813457) (lf 8265042165009354391606) (lf 15100813457) (lf 15100813457)) (node (lf 55531042054213) (lf 8560036922513145774088) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642341) (lf 108863060230186) (lf 66528037642341) (lf 66528037642341)) (lf 123154362794024)))) (node (node (node (node (lf 1106053) (lf 1026920779927552054) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 954865381221597242) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 107761266884616) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 8560145035292481929272) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217805837) (lf 8412634117704157593628) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 9150666034429723279432) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 8781325800401094754324) (lf 13893198023) (lf 13893198023)) (lf 16577781975)) (node (node (lf 10537312403) (lf 1117010363385823272) (lf 10537312403) (lf 10537312403)) (node (lf 1387139475112755220) (lf 1103483073171226636) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1558295504352788506) (lf 7305766419586253045782) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162395)) (node (node (lf 88521223397517) (lf 1080962874132135988) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816351084699) (lf 5682227753418909384712) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108474425509) (lf 7010591500505180471332) (lf 128108474425509) (lf 128108474425509)) (lf 3375461))) (node (node (node (lf 1089541) (lf 9060728896) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049348) (lf 963880277192015936) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 82472767504396) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 8560172060188781084734) (lf 16175194343) (lf 16175194343))) (node (node (lf 7527046286980775231620) (lf 900818886352863272) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 8855446079352376918102) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 8191102047635353419796) (lf 14698569923) (lf 14698569923)) (lf 69826438225983)) (node (node (lf 10671546515) (lf 131949851967528) (lf 10671546515) (lf 10671546515)) (node (lf 31339772698647) (lf 1103483073842315286) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853149) (lf 7010510430214329516058) (lf 14832853149) (lf 14832853149)) (lf 3408169)) (node (node (lf 6375612447) (lf 8412724202890844700724) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956087) (lf 82472499068936) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108608643271) (lf 7305703377987562766374) (lf 128108608643271) (lf 128108608643271)) (lf 3506547))) (node (node (node (lf 13221601413) (lf 1117015861950873696) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 1008926169741606976) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012041) (lf 7010501415318493364236) (lf 15638012041) (lf 15638012041)) (node (lf 811091) (lf 130855172161606) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 1116992771199516712) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 1026943868799320160) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967038163) (lf 111060607123476) (lf 14967038163) (lf 14967038163)) (lf 3227907)) (node (node (lf 12416360585) (lf 1035922479140831276) (lf 12416360585) (lf 12416360585)) (node (lf 135802505322647) (lf 1103490771363348516) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195679) (lf 127553684439066) (lf 123710025195679) (lf 123710025195679)) (lf 3359031)) (node (node (lf 1318945) (lf 8486340043499488362550) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 6272631650169745866760) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 107763280150566) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85771235622940))) (node (node (node (lf 9740061023700435124228) (lf 1116978477548240924) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339370061833) (lf 131949851967552) (lf 31339370061833) (lf 31339370061833)) (node (lf 121509793849541) (lf 7305739392490930634764) (lf 121509793849541) (lf 121509793849541)) (lf 2007269)) (node (node (lf 1812127763) (lf 918844280247222312) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 1103464381204840456) (lf 12282405043) (lf 12282405043)) (node (lf 1761481) (lf 7010510428015306260502) (lf 1761481) (lf 1761481)) (lf 3293453)) (node (node (lf 120409073885339) (lf 9150666019036560490540) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119913) (lf 1103489673193881656) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876195) (lf 107762877497376) (lf 1876195) (lf 1876195)) (lf 3457357)) (node (node (lf 2885984291) (lf 8265105215404137693238) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 7231916385199915925512) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500738601) (lf 7231952435987167510576) (lf 66527500738601) (lf 66527500738601)) (lf 136348502523944)))) (node (node (node (node (lf 1597573) (lf 981886982677020730) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 1035930175722225722) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630151028807) (lf 111059801817096) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040878283) (lf 108863999754296) (lf 16040878283) (lf 16040878283))) (node (node (lf 95117487743109) (lf 8265105201110486532124) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351106279510409228) (lf 963882478899740748) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714439) (lf 7010456383720266088468) (lf 16040714439) (lf 16040714439)) (lf 2039929)) (node (node (lf 10537312389) (lf 1026943867054456872) (lf 10537312389) (lf 10537312389)) (node (lf 103916265447589) (lf 1103473178103300116) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610245066955) (lf 107762206408726) (lf 122610245066955) (lf 122610245066955)) (lf 3293467)) (node (node (lf 121506572230797) (lf 9150485879449511854132) (lf 121506572230797) (lf 121506572230797)) (node (lf 846779546229620890) (lf 76974940848136) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1099005867797004452) (lf 8781478931584518651940) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3506533))) (node (node (node (lf 4630585349) (lf 981894679258415176) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199971) (lf 109959619084352) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259970569) (lf 6789095450437302304780) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957436235982) (lf 8781541996272953114686) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81605370723245044590002182) (lf 981883680853491752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 9150611998930776129622) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647172) (lf 8781415872393642328084) (lf 186922681647172) (lf 186922681647172)) (lf 1040481)) (node (node (lf 118209782210711) (lf 8264952087519248678956) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091763) (lf 1103473178505953306) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832804045) (lf 8191102050933888303130) (lf 14832804045) (lf 14832804045)) (lf 3309867)) (node (node (lf 4228112407) (lf 9150611980239078457396) (lf 4228112407) (lf 4228112407)) (node (lf 12819316918) (lf 6493947543058389352456) (lf 12819316918) (lf 12819316918)) (node (lf 131407277777063) (lf 7305739406784581795878) (lf 131407277777063) (lf 131407277777063)) (lf 3449251))) (node (node (node (lf 1105927) (lf 1035953267949748324) (lf 1105927) (lf 1105927)) (node (lf 31339370061863) (lf 1035951066443415616) (lf 31339370061863) (lf 31339370061863)) (node (lf 12175256455500754599946) (lf 91268860657676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023669)) (node (node (lf 3288473609) (lf 102263037575208) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 1080987064327864416) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967038103) (lf 8560289130689348747284) (lf 14967038103) (lf 14967038103)) (lf 3318163)) (node (node (lf 1319049) (lf 9150485875051465343020) (lf 1319049) (lf 1319049)) (node (lf 9076626847213796245654) (lf 1103478676869480486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708973726) (lf 6494019613846566944800) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3391803)) (node (node (lf 10625756967207516225552) (lf 954863182198341686) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 7305649318299359805448) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 6789194546121779052586) (lf 57731273498697) (lf 57731273498697)) (lf 1116978478555529244))) (node (node (node (lf 13490069641) (lf 6863008536317934354460) (lf 13490069641) (lf 13490069641)) (node (lf 89464347826477860678582308) (lf 8043744296414825070664) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 120960038027460) (lf 7305766414088694906892) (lf 120960038027460) (lf 120960038027460)) (lf 8523817079)) (node (node (lf 12013707411) (lf 1035937872303685672) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 1103473177297993736) (lf 12550856883) (lf 12550856883)) (node (lf 1843413) (lf 8560036930209727168534) (lf 1843413) (lf 1843413)) (lf 3260687)) (node (node (lf 120409073868947) (lf 8264961099116549947444) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622839) (lf 1103509464403476536) (lf 16711622839) (lf 16711622839)) (node (lf 15504007363) (lf 127554087092256) (lf 15504007363) (lf 15504007363)) (lf 3473749)) (node (node (lf 12013838499) (lf 981884782781349942) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 7010591485112017682440) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129453998121) (lf 7231979457584931782704) (lf 62129453998121) (lf 62129453998121)) (lf 837764098019508268)))) (node (node (node (node (lf 1597575) (lf 119856096297024) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 918836587021303866) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 130851011411976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973761226) (lf 111063023042616) (lf 15973761226) (lf 15973761226))) (node (node (lf 112711552868493) (lf 1008892086894460956) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 9150548947436481200212) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107619411) (lf 6125039689778361270292) (lf 6107619411) (lf 6107619411)) (lf 16712016057)) (node (node (lf 99516339626117) (lf 1035953265466703912) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 1103486372243030036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999920078253867210) (lf 130851950936086) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244321)) (node (node (lf 8117288054694580748428) (lf 9150539922645040398388) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 5903624711100845686792) (lf 12685107357) (lf 12685107357)) (node (lf 61029942616135) (lf 8560172045895129923620) (lf 61029942616135) (lf 61029942616135)) (lf 3457383))) (node (node (node (lf 2483200005) (lf 1117002668079775816) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 1008922871206674496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 84671790792716) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175186152) (lf 8781695118660283990078) (lf 16175186152) (lf 16175186152))) (node (node (lf 1695889) (lf 1080962874132037672) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1117010363788755030) (lf 3154468903) (lf 3154468903)) (node (lf 14295916741) (lf 101165002326036) (lf 14295916741) (lf 14295916741)) (lf 991297)) (node (node (lf 1237141) (lf 819749694476828716) (lf 1237141) (lf 1237141)) (node (lf 135802505339063) (lf 1103483074513403936) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 101165404979226) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 12819112095) (lf 9150666023434607001652) (lf 12819112095) (lf 12819112095)) (node (lf 35738356228129) (lf 7453178234893030866952) (lf 35738356228129) (lf 35738356228129)) (node (lf 127008828350631) (lf 8781478932684030279718) (lf 127008828350631) (lf 127008828350631)) (lf 3187075))) (node (node (node (lf 581639) (lf 1117019160485757030) (lf 581639) (lf 581639)) (node (lf 57728185999399) (lf 1035953265466703936) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980291) (lf 8781415867995595816972) (lf 13758980291) (lf 13758980291)) (lf 2023651)) (node (node (lf 11879456909) (lf 117653516058664) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 1035953267077333092) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 7010456384819777716246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211529)) (node (node (lf 1269787) (lf 954857687458938924) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 1103483075184492586) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843297) (lf 8781442900588476366880) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 15100813471) (lf 1026920777310011446) (lf 15100813471) (lf 15100813471)) (node (lf 8338874188302428700867) (lf 6789149491433807593480) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243881) (lf 101166478721066) (lf 62129454243881) (lf 62129454243881)) (lf 102263909990440))) (node (node (node (lf 221195) (lf 819740902544556060) (lf 221195) (lf 221195)) (node (lf 10994520702000933650442) (lf 981894678385999944) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120960037978252) (lf 108861046964236) (lf 120960037978252) (lf 120960037978252)) (lf 8523800679)) (node (node (lf 12013756563) (lf 954875276826345512) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 1103486371437723656) (lf 12550824083) (lf 12550824083)) (node (lf 1843401) (lf 7010555464011580047382) (lf 1843401) (lf 1843401)) (lf 3195157)) (node (node (lf 8043618171440365453450) (lf 900818886352961588) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 16443293766) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 7305658340891777351716) (lf 1876069) (lf 1876069)) (lf 3408215)) (node (node (lf 15235080355) (lf 9150593966940080570422) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 8781478916191355863048) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608659657) (lf 108863462883376) (lf 128108608659657) (lf 128108608659657)) (lf 963869285364187188))))))
set_option maxRecDepth 524288 in
private def p23668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc0b3423f80ba08fa121c05d048508f602e823c84830174120412b80b604aa096c05b0259024e03e809284ff020413f44578106115a3b5c7b70f251b3e3d886ce8e031ec438046f18f7e1bc2363c7bf0d8d1d6e3df876a8e9b1d6c3a6473d8eb61cf2398c75b0e611e063c687808ef31e343bc479b8f521e7a3b7c7a90edd1da63d487688f2b1ea43ca46d38f8e1b4a3c5c7c70f351d663ac878a8f131e243d347218f4a1c82365c7c10d951c963e087248cab1ebc32a46d38f561952006c6d300191b3e367800c8d971b2c00646c78d8e0032782c0d500b23c12761c05d1d853b76077805b1db93cfe0d48f3e9d370e6c74d4e8981123a22233c08b08cd02be04280ae8157021405545978cde165a191c67306450c963398324848f0194123424b80ca092a124c06504910936032824c850f02241434e5d81123972213c067084d04e603181388153021405440a7810a029a056c0850159165633785948b3719bc2cd45998cde1662263c671098d01e60308078864319cc19043278ce60c9a18fc673063d1a8633686a0894f021c253417b810e05ea0bcc08702f105fe043817e8853019c214442b80ce10aa212c067084939f63398e7c9cef0f5473b4edb808e39a21e2c1a9078a3b6a782cf0500dd3cfe03f80ed030a058a79ec57b00593b6e06b81851e0a3b6a14ac2950e921cee3d4873a833f035c76d419d833e1a9c0ce4ef79dee074a77ec1b300ba0cc477e442d80ce10b279dc5590ab612a42924f3983920ee2387c7bf0e1d3cde1978257118d04a607581289e6b00a42054f3395861ae45274f318262040a797c1f304513cb607182e49e57018402380789e531adc444414382860d6a788c05d1e213bae223807891033bac04a487790ee0ebc440480986fe202440e83af10253c9e3ae86dc9e4b169c3d6879c9e473bdc0eb4ec3857e3b0a3b6c75f0f821db2790c08901951bde16f80ca816f02dc37b812a9e3f01940654f1d817e0b82396c3310e593c6e05f82e49e3300c404a47358dc21cd278bc05902551f0e1d581d28de31bc405b47ad8f861eb432a48c5875a231278ac05904a600d4037473f8dc21cfa772c0d504b20ae43964ecb8d8a0752396c0591dca1e24396823b0012000c7654ee580b21b943858ee49da302dc76881d69e270a241704f1181de06c4040837f0662058c77e8f0f8e0e1c4a76bc00d016e3b5c36547378f121cda786c1f505611d963ac87649dd73bac05b4f0b809a0a84784c1f504491bce37980b69e0f037c1704f059dde074a781c1f304493c0602c80cf012201c477fc6e10dd53bf6077812884f70dfc13d4efb810209ea3abc7c30ead3be602c80d50356074c0948ef78e0e1c7a377c7370f121bba77ac0df054e0b82776c08501be0a9c77647858f861e1237cc6f9016d1dce3e187729de70bac183438385da0ec41c14ef18932156237dc0db0df53a761758e9c8e671efc3994eb39d6625c2394c7b10e513bbe38f86e18f621b8276dc05d04b23b6a74ec3071d3a0e0a3aac7c70ea90ef606483bc8dd31f043744ec58caa3b143c74eed809a029a775c6f10f7e1b9a37dc0850086029a36cc765016e1b6437d46f58dea02da3b0c7b10ec13ba61e584cb08453b9e02d86d49dcb01bc00081289dc703bc36a4ee183723b7e02d81288e871bdc05b46d58daa02da383c7b10e0d1bde38387b10de91b5636a86f68daf1b5c3a147038f7e1c0a364c05b0d913b1e02d803501aa3b0603780b71d821b7238ac7a50e291c260e283b88dab1b5438481288e4f3b1c3934edd836204a276dc03300dd3b663df87268e231f04388475d8f7e1d7276bc7c10de53b5638d81d49da7074c05b8ed19d821c6a0bec08702f93b3e1dc86d1817a0b82366c1bf07711b2607780b70de21bcc37a86c90d9a1b4438d87110e0e07540b2854102553b3638487a50e553b2e094806f1d931c0c763c7bf0db91bfe3e086fe9d8b1f1c3d547238e4608be0f78211860a00fc1084227844e00541174ec383e208ea760c7bf0de13afe45386b311513af603281f3048d3aee03281f304913ae629f85669d6f02f41dc4eb58d663ace35f89549d63005c757c02b0449060604381808ea703241dc46db8db61d4a74ece9d0ea907fe0fe81ff0cd53ab609a83569d571ed43a3c7c30e8d3a963398ea49d531a0c753c41909993a9617783209d4707341dc4ea19cf200b274fc39f02323a7a3a7c7c70e9d3a7e33682f106f20c8274ec7c70e893a6e33882f1023a0c8274cc49d09711c6638c87758f6e1dd274bc7710f071f1c3c14e9581ca0b82749c4cd1d231dc43bec7c70ef93a3e296846108ed3a3624d84b69d17004c01484049d1307d414f82868aaf0f542ab4e87873a0e5a742c0bd017e1562741c7631d031e943844e7f884e16be2d785b90cd539f61cd82f1063d39ee06180c7005939e60fb81f90cd539de033848f084939d631f8e738932032a738c0f9096539be299847a9cdb14cc23f4e6b817603140f44e6980c2038c03c444d80c2113403c4e678222085c01645578116123c23345538aae03242a94e658446086c0164e638a7639861d286a89cbf14ec3544e5d83f60a1a3c8c7c30f21396e29986a88f8b1f1c3e244a7820205ea252c4a5094e00b245fc21f117d38f617683ab070138ce71e8e330b4a371a72cc23506ca09da72bc4190871) (q (ReplayFast.packedGroup 6 0x92401180ca831b023c0c650438942328e349866a8c97192c3268ca2a08314d42b34fe186e63f8281fc3e71f7d3a267448f4ca05f15b48174fc98b2e165402a8fc8a07b0bd408a83248e330fbc1fc802c831b063438c84ba9e6b004c79a503b84160b4c14b5039809e02ba7adc08b01123d6a81bcfc50f31181634486050d4140d60428089043e0aca819cde118e60a346fa50318116022432f8624a05f17fc2ca484d8416162a425c8491096150c426502d985e11ac68b502b8d121a82689ce0d1a260cbc6e350298046091a80ec5332039195632a8779096d328629d847a992b18bc3204c25994232540c38c24a04f161480fc7950e91308664e8187184120064008209041e1fa2400c7db0416200280ec08b010a11ea61cc08b010e14ac61c4e919d2212e2651c4b90612325e3a6877a9873128c29247cf8f9e00840608c39027116b62d6866a987313c4409c82d0d7221a2408c7950b05202e1058fd88f9f1f3c409902710220eb440547cfa03e1f3c06083b5203e204c01081390116021c61c90290952135c2934c47984e407261cc021018204e40b084eb010a021c61c80c1017207a4693818b027e325a613cc271946062462350298d7e207a813c3ab076220ca80ed01d1a4d1f3e35f87cea04b00c40388eff0f19408e35f86b31065408641686c510a1407e0428087027e05040ce481d8316061461f4813903a204a80ecc97031630e2613c185030e309a40ec6b91039406e0fd82489d9310dc136858111e924267648ede91ff013c05548f1921223fc1f288f0a033192432784cc8edb0804101866a88af120c1e584230eda115a80bc195054602ba80ac05d03da1b1a21fc3cd087d404e04184850de106ee16281bb0de9404608d8326a01f037c14e80aaa01b07141c68178a0170394804c1bf0195401e07281c10195401624b842aa0070a645fac1f5050d2f9e5f38bf504ba36ca5f3c27104ae09bc5f34ffd8d763ff2548c6bb0d662a42800cfff20021ad435c8a6ca0032ba43618a709fff1aec3598ffd8d7e29ba7fdc0551e9d3fe679080cb010e0e5a377c28d0ddd3bee0f886ef81221bbc77d4ff78e2a1bb40494ff5836203bc0b14ff3851a067c77f80909fe303fc0c040b780b602da7f7c7351df53fb60f88efa9fd701540164fe98aee3f9e348866a9fcb02fc124801500f103ee0e180fb02713f8e269849508551036247840c8e8706ac3a1812c9fc30bbc1d183209fbf0e341434fdd81be02aa7edc53b014a06927ecc56b0b093f5e3c885849fab04641904fd38a621aa27e8c68d0c0e1a827e7c4a90a413f3607a8178881b0f5421344038806005c2064fcb809e11c47e4c3cf08093f1e3038fa09f8b1d341834fc38cce16627e0c2f1072d3efe3b987910b06193c25b4fbd843e0c927ddc6090b293ee609a869309bd3ede34983548eeb1dd425b4fb58cca165c2ca805507a210127d9c2ef06453ec61fd85989f5f1a4c09a83549f5b0a0c7434fab8ade187a7d4c52d08c2147a7d3c57300593e962b98571005907961ce86a883bb07940ee80ca9f470a0c3104fa18ade165a7cfc28307213e7624e850e890f020c24386f09f37004c1124f998a5a14927cbc1d31ea602426a2c04f01510c6e18d80510455338667081b11f2d33866708cdf03723512670c1b7036606ec6704f97836a06cc6894c63857a0b246314f958072016c0688f9102523e4e38186e69f23062c0484f8f8aea187a7c6c53503493c9e01b8433083e3c9c0384f8b808602a27c4c1c301f605e228cc519094d3e1e1968ede9f0b02447a981d49f0703fc17881789f03038c226c04908993dfe1e081ad1e093df60db83311dbd3dee26b81389e7b011c22780789ca315f479e4e499ca212247244f798a721aa27bbc2a90d513dd61ec83d70cd53dce29984769ee310d42d180750e4e08f27b7c8810809142e24e850a9edb0efc782423b83da3c54393823a9ed70bbc18f4f6981da3d4221fc43f084d3d9e77f80929ecb15bc2ca4f6187720eec1cf8f6084ff0dfc160870f0e663d94004827e9ecb0dfc0d981629ec70eec7b0c2f7072d3c4e78980909ebf07347394f5d8c6e3d6e2ba86249eb318c40654f5781e604e27aac1d501263d4e374871c9ea300fc18281089e9f22042044347869e0d1c3354f4d8ade1892766c6ff021509061978edd1d9a0902777ceef03a93d2e17583809e9300c40374f47805608aa765c71b1d96074a7a2c5b5085900360958e8100193d0e194837a9e830f342024f198cda1aa278bc7030df93b563788ed49e1f04ac78781648c571e243154f01879a10b2775c5370d513ba61e6843f08113b9602680dd055606660cc80a69d8f164c2044e7f81de06a437586e70e0e1c3c76f816306520df41da4e67879a1022440c3d307a219aa3e3c289014d1f060378ec91db91efe370806e8e571a7c30943599d861cac7408edc86a30d4433183588d9306d436447b780fa22023d8c0671cfd1ebe0d58ec68f57046c733427b810209ea3d4c4851dd11e9e03e8f00825306ac09447a580ce3baa3cfc1ab1e2d1e4e0d58ee48f1b01f478c407380b201ca037c05900dd01d602c807480e30164038416380fe058a11dc05d0475025603e809484fb020413e416580fe059220fc05f083d024603e809088ab020c22a441d80be1072211c05f0845108602f842082cf) (ReplayFast.packedGroup 6 0x376e0d580d50e1e3b2a6d7c773096d1f4683e8005003603140bc837d00ce01946e88733058a0afc718900d1bcd1cce03180671a3201946e880d5006602ec3968f151b420b8414482a7053231fc77d8de68e5b06ac06a86e30e42421c0ea44cda0fa001406a80c50176019c03280630036003c0c1818b030a374468c8c7f1a9a06ac053817905120df42668eed053a36846f38f1503da0afc7f744cd803603140bc837d00c6019c68c80651ba237fc266819f04b21cb436e8e310e6640347f68de68f77130c20247818a5a11ea266c06700360ae416282bf1bf240346ed43b5800a13341da81850f011ebe15f87ae8f03019c63f90971a990ed635388210ace14fc2af907d000a0354019806700c60ed470b8d190f0206ac0c94781874a02ec6d744cd8d4e20842b3853f20fa00140c58ff3076b41f427b84eb0a021f443e987d7093619ec266877f0f021dcc3dd8699086e3a321c3c0c5070e0ed2853c005020a018c030815c9fe701940338dd1017600741cf83a5050e379c7f982e11bfd3fce0c580d500663fca6d7c2e1214e36ba84bc0c50176006c0078195212e029a856c70701d604a411886ce9e873d0c7ca509b817642a26d7d09b00ce36bc855c2531b1142a615482e0a14f003c00e83170449429605d82e0a12b062c84a50a38176003c15080a6a13302040f886caa12b0344049470182161c04389508b803e003c2989098a0fb01840338c129eab0eec6014eef83163d52667c665098d32b60308bc89953019c0308c13210a3072002c00500c22fec002815321152c860318061175d1736198879283273bbc0374005832600140a985cc8fdf15b42ca4005800a1ede0338ec6832710cc00280671642331a002c42f003e003c3f78005080a13140c9907d00c210bc00f800f080a13145d24193885e007c0078005080a131420387ef032601842c984e5174a01940318c8d195a32a426590a2800b00140a987ef0326018c3db84cb19191ede0c987ef091210bc80c806500c6422c21a8cd3191a32b40dc87b7185611d42388ccf1eee32ec041805700013dde05d8f7705c11ede2348031019e425465d8065195a02ec02b821505c218f41448cd5058e1eda84ac0cf006201946568057001e007412c82b9212a1edc65482890b2608a23f7c0671992054c00247e7873e05ea3acc77b0e9a0c3a11cc7ef0d7a1f9a002c005098a32fa002c061032610bc032806300ae42942448cbf17f6341c6dc84350372132c7118c49029a364c6b1803504a6035403786dd0eba1c0c096879f000a002c11c84228a931c343ac8548a14b019c70b50a384a61f92000c0d704b20ae437880b70dba000403750a19dfe3c5284fc30f203e162a84ec2530475426e16582591b5d42662998404a12f0e740bc5095857207b414887b7012a105c37587290479424e0d581d6a033007c00786710cde102210ac0bb05c9064e10a81932031420660b846b172d406603090808b4f40642d34193842a064c1f080671641064e4108215085e019c032806300ae007c00790930ac6158484a80d502a613dc70984090cde1aa40c98e171a0e34fc6dc843500fe03bc7118c491b2600d40f68f150dba1c0c36384130f3d424606a806500c6345c6e78d9d0356424284ac1531ac5424e0a98e20a1233bbc78a4cb384a6364a590c1531d8d08560338cc9211610d4669908b210e085421784331642331c6598ca9211f31242c9905b09861aa2659c065195a094c3f34215885e422c2198b21210e02ec0328063003e003c6688c8d195a331c2b18561194e03540d584f71892102465486a90afe00d40f682531e2a1b7c37187250e42085410981d506060a240c180a7074e30ac0c3828f19360e2c659508d89ee1012845c061174942263b187611d021bd4002812aa10f157c41050858862303a841c56d0b2d397e3398e5ea103054c5fd507f858a1cb283ec43519a517360338cc88b93173432f85c89643007c00786710cde10245904ec79c2e34a62198e129893007c0078ec68327031400d800f032641241cd8124987730ec6948189189130ee0c58185187541ee23a8f769763118430f4b9f818a0eea5c8c20d1de52e365c88b9f171a061c5ce4b91a0f62e440c48bb0a0f7062c0c28b8ea0f313c42ad50778ad6160a83ac49b1d5141ce0d586f084733c5436e82390de140de3bc8e8c9e4f0f247934daf80ce01940308be31aff35fc1328dae9b0301940308be51b0209946d84fd9a06e3f6239fc73f05b5214e174820d0ad63f643428ec49043208442986c5105d208635b86b9104141c634686a09fb70e947ed506f80ce019421a82611ba141b612d8bd0a0d70e6c3544e5f8746397a834c29905c1419e29786a8a0cb0194030906520ce36041308bd8a0cf0194030825504da2f92832c06500c230746ea82531b45418e12c82531b0d418610f8fc3063d417e20c8dd2a0bb15b42e5505b801e007411583a1045141660f682c704793b4e24b84268e6f11c438bc3cf08cd1c56072856303d11bbe0d683bf1da509ee0ff824680070dfc146800302c6000400486ee80071c5c38a87370dda09ec0018090a0af029c0559055873e397a829c08100fe2fa41c68bc08ddf0adc377505187ba19aa827c2bf04853c3e0d880ef030a3c3a826c0db00f1412e20080510b3141260c98fcca08f0774820504580ca))) (q (ReplayFast.packedGroup 6 0x1ede33588810f5f15e401647a38b6a3b4a3cfcd7f04b242aa379c1ab077e3bdc7c346e98922146c2ac46d587424182367c3790d4111d62bd845f0c3d0e1e29a8e60846f06b47b6421583920eea0e8c2830559064e32f86590cca024e0ff82488123013c05340578a760692002c0051041003e12c82b91d810016031805700c22ebc217809100ae064c0318093000a019400f800f006610d468e8cf302b2339c06a84f7080a31242348ced1e2a1b7436f875b0dd242546178fcb1a36120c1e584548327018c59084331a2d043632d865709bd031e24e84b6816b12746d740578122001404980c7021a07440ac80eb085e01940308057003e003c10a807d0072305c5f28bc909060f2c0d5818b01a202d42348405096a13dc27d810b03261bf438186c7046e04a205ac03900fa03ac0d580d1016a425210ac42f02b201845e48b97042a2fcc23a90191eed085621784750356018460b8483010601945f2901901d6015c06c82b9042a1b541948331180a20842af81d5030a1aa41c38bc083a31bcc007842f021a007c20284f7104102d637586e90e0e074409580b508261b3a379c0c7012605640308bc9021a11c423480c700c21bcc5cb471d8a3605ea379c1ab000a00e406890871ddd18b626f8504847706ac06c80b683a708942cc410d8122031c11d8061021a2fcc15c809302b232b406c81ab000a03ac02b8c0f0792010431687cb042a07440e990990d96060c0c58be903da2e5c8518bd88c5b08ec15c80d9018a01841e08c050c5a414c1dc462d80c2303c02083c9035608ec075805703a21ba437f90990d962fa40f6862d17b2042c08483e3060642547858b9683a31c140e886f28c5b018400d8183030a40345e0419381d602dc37884c90dfa064a10ac71f0e361c1c37881d1882a04aa086c0c7012605640028cad19521a7c08681d1042908f60c5823981a23e5a086c061213642940868b9683a301840638c0f012201840638005012632a431e8c1f091608ec2d286390d3e056465680eb07922c14354862d0bf608f40e884cb099a3a0c21141d1818e018460d856103a208e211ec061001e020403e808317d22e5c60b8473201d0746002804101220f2424582c70356015c11e90ad10b2213c37a83e503a2210c29d87d68c5b02440638005012608ec654869f02b232b403080570b4a1f343f5885f181e08f616385a509160f2402090ad0f461acc316423b80ca01845f24193821612d4282410d85120e847a140c7800a024404988210866056421780c7018a007c00d810d0a5214cc84585350ac205ec2338d6f1c8a352c72184cb0a123c3a086c4eb09ee157c2178433047610d40ac810d047a064c6b78e470d521e7c84d905b18f6062c8484193885e10cc11d84350176019400f800f080a1024234879f1baa35dc0c981830316321c7e580a71dea394c14e90651b46020c24187af1bd1064e0d580d50066064c0ea90650e3a3bd43749095190d1e7e05d82150d5217ec17083a507421e7c3db81070fa610643ea47b7908a1064423479f8ffe1064401423d806602ec032801f001e35747018dfd1b6203540d58409189215fc6c582531e2a07b40c986df0306062c3928c670f8e084a11dd01916f5043627b8435086610bc08682cb00ca09646ea8d811892373a086c0d70abe10d4019815901d6019403786dd0e0604346ea8d77170e3df40d5879303261aa471c8329030a0e1c6a7410d81ae00cc03786df0dfe1b7427584f708660564075842f00ca015c11d810d0f921f946e78d6f082a0ae4839423b81ae00cc03786dd1db21c0c075842f00ca08f480c823a847b10cc6e78d6f1b3a0ae411e423b81d6035c019806f0dba1c0c36f86e91db2157c2178065003e003c2028469047635540d58193212a061462b86a9212e34d211dc0d705723df43cf8b9f06521e4c11d8d528f3f35a46cd823d8f3e07b420c823c8e6712cc335472d8cc219a41ad409380c2024c5fd46cf807201f407581ab212a034437586e70e0e1b3c37882371dbd024e04980d71be6024c06a80cf085e02ec033800f1d8e2dcc6388d6308ea1aa4154819888eb007c00784750f75024e0488435085e019c03280931d8e2dcc6dc8e231e2a423c6c94093812210d471186dd0e061b7c048800500c61edc8538d0701d61cb40498563099a3882049c00500c6341c075842f0dfe1ba4019801f001e024c20284b50e66042a049c46908e231c40498733830639aa396c0050122018c68380eb00ca36e436f86ff0dba00cc2178057003e003c70f80830796405484c8d931bbe31242c984b50986101c0858183214611ea266c1b9099604aa048c0670122385a086c00f003a31242c9822b096a0c0c086409182b202421dace41086e39320cfc1b720fd024604880671ae50246266809120fa0014033806500c6374468c8dff0e5a067a048c7d1099a0ed483e800500ce018c68c8ddb00ce02446a6810500c6019c68c80eb01aa00cc21780bb003e003c17082e51fb61ccc726843720de390403784050dbe12d4766473380ca019c6e88b7f018a006c31e86a91c9e14bc163818106fa1cca048c06300ce024468c47d1899a41f4002806700c61f4468c8d4d1bb602467fa837d00c6019c68c80330e5a018c0338d1900ca374406a80c501763c546d082e1054e400c1448c7f1bce02447888e7f1c61) (q (ReplayFast.packedGroup 6 0x434c2b782830c421894249808b074a19bc2ab8467003e0f3c1ed85951fda25e489b86071f7618f40f282b10a72026c0cb8e87072a198c7af82150c5944de53789798cde0e1a467c8cf12f226441b288c09ff314d43544fed803e0a0c1d282f71fda3fa431b8ff90c7a44d604d82b091571a5c52c436386c622aa899c68f0b8d44c60b78524a25f278c896c6b914153546107820d114d33ae1e6842891f32f4c6758d7d1b0e363c2e68d50907b17b42f785e711f10016002883ca2571ed434c49518d7e1aec4a851298bde23a288bc3e9222d449e1f49034a24b1ae44ac4c97992e031a891c9530d7225c2890ca93223f1ae451a511d841624c288dc0bf0ab944663618ac8a083078c820511787ce29ca88ac3e70be22132889c68f0cd61ebe2bb87aea22300ac114510f94a20dac489509ba1361e3a886c77d0f65423e344908e9153083c45449f593ea0ebc56140578142015a454c8a91275442e2e8902aa1171a2484551098d1a0dd4847473d8e7a1e622d4c2350b51441e2488554a20b00ac25951039e1e162a1afc35f11c544062ca8055044943fe341849b0ca943f608c8324a1f702fc2ad44ab895619aa87cc7190b2943de33186a0a1eb0eec1c950f387c63a323b7c76f0eed3f9e00a802b080925ce337856d1fcd0a5614a8306915722ac1b38369115922ae455837112e541361b188cf919e0d7c826436386da0dbc1b188c6a1e31df475448dd86da0dbc46e50ef86da0dac48d50ed85fa0e42875c4250b9143a633b867d0cf2281a873c99306e2230a872c393072a022417e50e3810e02241ca42fd85fa0bfc01650e1810e02140d148cf919e0dac4f150df8d86277286ec37b02b93b8e02d8ee2a1b717f481550d984120c1a86bc5cb0b8e435624b8424a1a719bc82a450f82be143a3dbc02d05fa1eda868c7470efd433e02580a69c8b391472584331835229610788a48af31a442bc866aa19b012c06f80a69563151c2a18ab0a1970dc445a50a985ee42a407a8396a19309645fd50c78cce0e42862c36d06de23b2861c56d0bf61652860c371000942fe51e808f12a942f6347866aa17713dc7c250b98a56128c02a8051098d42de353853502f60e5a85ac20f041a228a859c3e91d2d42c624e83e7096d42be57186b914c542b602a84089f7f0fa47df50ab81ba029a854c2f7072e3fb40bd50a786da2392852c6570cb217127b1c17b1ec60e52851cefb1141426e24d86d2a1331afc51e48a9841a22a27d3c59b0b2e0ffc7d3509785d20c1a84ac69106ad42462b482070b2d3ca61bb8fd0910b42447948884a1231ae4362889ea11f1804350508b8c02421e1bb86a0a10b3ddc28089b4a0fb180c31f50738c4e190a837c04d015d414634b8de892b70f6c82848a5841a22924a5c95b0d72252a0e9c02b002e074a186c74d06190f7624980ca83a70f741e781d2a0cb16642cb86090809418e02680a8a0c3410c77dc6bf1df5414e3cb87990e9a1de4829830ca0b7083447650538ca612ea827c67b149941361b088eaa087228435c8886a06b28ec35c8a9ca033165c30b863e91b70dbc46d500f8ada17ec2cb48b186e222c27f9c4b102ee14827f7c3e91d193d8e0bd8f629fdb0bdc1d983909fc31b1435b88309fb717e42f0891e9fab03241dd4f979f221ae43598a509f23294c35f8aca9f172a942808de995aa1ae46f44ad594861afc5544a5994b21b0c35f86c515a929667c586bd0d7629627c5ca6d0d82296a7c2cf851f0f1af435f86b314b93e167bd86b91efb1b1456c4f7b94e21adc52d4f779eee0aee35f82ba9eef270c35c89909ee3005c1154f6d895600b27a1c1db01953c4625d8f0f8ef21e5a782c3dd079e1652184c7b50e8e1dcc184865309711fbe2fe87ee9e070dac1af88d0895b12b43354e97893a3e7474b84b69df71acc4444ef78926190a777c66d20013b3676686b90d8a2b3a766ca650d6e2952765c6b90d7e28b2552cec70d721b145524ec7947e1adc5214ad793421ae44c14a6f94de1b0c3628ad694df29bc35b86b514b129be53786c114b93b0652686b7148926d66d889b50d72262273fc3e71d1939ae02a847e9ca70ffc727c2210b31390e0de80ca9383270435a86bb1385390651286b914252b5e56b86b914b11d0e02d87429c07112c0ae47598eb212f26fcca431bd31acc5204ddb8d6629926d8c6c50d6e264a4e0c9c10d6626fa6d7c66f0d5136760de81e89b37264415dc6b31325000e15d80029b1703447c24d8183963dea6bfc2611ee106ee02e81ba9aab09748314d53886a421269ac67120851ea601c8f908f4f017c3d4433980621e9a0fec1fd06711ba60e386e88e3b071c38e4ced87463f52656c039212904a602d81288f4b038c3d2478d819e1e32590c2f1164132a62d8819298af0e8481a4c4982323f8260fc043209914660e3851897b314843348396973f1b147824b2187360e42405c5d9101523be01380130455217e06f90a8833303740cc43398672092a42cc1f30495213e2338f4c908f19a41ab4845808e3c0a421c2f107360e4a401c499039a15623ffc1f1209d1fae02881248fcb1a0c33d868115cd1f462f487d08faf1a4c34884288fab1a442b685c48fa71f4454485f511e91f462fb85f312451f361f483e711dd1bce077818701a21bca3e5c0db1f151f260fa82288f8f14a43ddc4a30a41) (ReplayFast.packedGroup 6 0x44027cdc2f106413c2e3188ef71f553b96801856f1bfa188431e8fc89c93009c7cd4def87b612ca6e6c3cf005935b61e78ef708cd35261e78598998b15bc47c8c0b802a00ac83249bd8ade188431286311343074c233496da2762a7246bc4851c910f1646186b311810a5664b8ef2832b0f6c23340639f0a13dc031409b8ade026a031c8d70cde3e1403180bb87463fe2031c0bb069e19bc05d90c31f0a0a540f1821506ba018c29a90c1010a01341128f0b0ae607cc2ca81950ace13ac0cd80ab08ee1244310896d0ab9066e05e911a832b013411281f300563c2c8628535183e3fe40ca819b1dca159c869854b0c423a3c31e86b3133e1ae451d8a3514d2292c1f18419198a35b46a48dfb1b9a0f14605495992520dac4dd429581760a541a7c56f0b310a56860804d044a00ac7c28535218202ec861866f009a08942b985950ba20a547fc8ee50ace36040268ee50ace14fc1128027040e12cc73c867512b2268434c8acb15ce270c5548a2d15260d3c55f49598d661ae45288a35132228645348a4114960d3e24e8ef321a23aa214ac04d0ba208940138f0b040e14d460f808d1ff206540cd8ee50ace14fc869854f0a9626f40ae813921e2198433a834f0a4a1184310863d052a25644d0869912622a7453882d3227637ba878c1f303ee013473c83530a2e43c24dec53f0ba2013411281f303ee3c2c103808d06f6051c8868e790a4a19d419f84610c4218f414a895913421a644988ae715262a745388abf05a6106489d8dfa852b1acc35c8a3b146a264450c8a691482292c4a983e305d6106414a8e2b06fe35224d0c7b50f661d1c3be913f1de626a44d089bd20ea266289fca291442287483a8a22a21b198428b835b21e311dc75b80aaa1df092475650d3892a109a753ca2d0756282a6fec56f0c4a07d447c445d88ba11da6aac37106ce23425f9cbf31bfa10cc6ff416982d214825e9c5a51e4d2a363178faa817702ec46bc66f073e44fa05dc0bb201e17ec46b82a70c8d274634889c592c619aa0ccc9d121a502ee05d82890332235e783864691a70eb44e248af93263bcc50d47f391b216361b688ae8aa32a342f188fc833302ec1448f070cde06641d1913e83333e140cc84f71f95066605d82891f0a190c29a858d009e19bc35481990fe61acc29a80bb0512159c24c853f009e0f8404288f9003a00ac27b8405013a032c2a8854f1f2e37a435c849d018e292c51a8a6921e21dc23f9cf850c861fcc7a648c791a2235c1d588ec8fe743143f9853501760a24027866f0d5206642b384990a7e16342e8808511f2009c01584f7080a027406585510a9e12cc3b68675118e1dfc3da869915522afc5498ae709363a9a463c7f3010a013c202809d0196153c1f087731f2e031c6f448c591a62314463484190822f4c6aa8d7ca07b269c80bc90f06d6292a75fd0cb130a23761b788de916723744c183711165397e1ab80fd0cd502ee8608f0701751abe3578e209b03133c26a8e789a6b36040ae44ad8d2612b205dc0bb0c8d23fe2cb8667063d23e614386248403044c01641218ade189478485968177430402780850cde16342c982011f960f3c23888ff017602f405f81210e6e23e469a821491f3128c47f80bd01ba02fc29c8ebf06f6093472f852109ee23e272fc5391cbd23e61dc8c1f0ab6135c47c4ebf91fe02f405f80bb009e021469ac9631a6a13dc25185390ab6148472fc1950d51283e17982f5005904861d183f50241258e17c914280c7019403148f991f2210475f42018b2616342e890c1009e02143378fab0c4a18c480d8287003a0804507853b1f62027472f86a9019606644b1835d042a40f434985050ace25b67af90ee92c700ac01390170a0a159c29f854f09661db433a89590d66257e35c895292b325c44af895912c625b434c849b221a3aa280bcf850aa2159a507c2870056013c47f8405017a037429c86a9202e14e42728f850ace157425f852490832104507409b813618828a1c2fb0059234e1d783b111a5000602e8000a1970db486541218242296a869ca190762278a81ec3571e733ce41a94aab8a8a2aaa52dd03d064a0bcc01649b394b626ca357ce250d5e382a860c3a50cde44fa420c265049e2f7a3f9c86510821fcc860882ea18b434c862893106d629c28a0cbfd1bea09646de41db893e151c7544181834a068c0ed8180a27f1aa489ec5351f09267e4cf8a40a2772a4c1f18aa8a27328dc51e83e314853ab63498eac99430294650513782320c9a7dcc66906a52fb67dc850493930eb41d789c8941f36b46aa8bec93af283c1d889d6933f242c1b5899e93a30ebc1d689d09c7b27b45108e3d148543be0e5835097cf2f9c13a827104be2f72873c0f701f219aa7a1c1e11e850d8e1b18dad04c22fb2869d0e713853fb629d847c9e071a348434e6391863c0c476497985d60ba44e5409b874a15bc33786250926026c2ca83cf1cc6419c233409b874a25e4156863d013525e64bc85931fda1fbc7c24fed92f215bc31284930c6e2f663038f8494b743bc52d836f11c526ce4d988b906e22622568c69f1c25031648d823515a1018e03180c507720d42467c4b10a4118b6496836b14d9155e33c8aba81370e9415982ad01360b921b1c25b04e62f7a10ac363119d007e1d28283003e05bc2978bd9072a065e0e68f60803f)))) (q (q (ReplayFast.packedGroup 6 0x2c2a572c189030a2c32570cae118512b6e56d8c2295c332940c38c9895b7324c0c38c9e8bbf31140c28c368bb7176c2ef8923125a174c49449279246230410788a68beb082410589b68bb717d449389210bb6247a493c5d50bce249a2fac5e30bde17d456d45df95ca2b842ef8adc95cb17642f58ae49ea717c457041d981a2062c6568f5303b140a681480caa1b300d489b4741806a01c21a1c7210e8107fe1268249068607fa755c67b0bf20dbc34c8eab21b144fe2488716a273141c0bd49118d6624423b6c76d050d337e0d68cdea26f09940375131806201c2180c02b00520c044404f2383563c8c76f511ba23636dc1988e08a2370cbc1968dc0a203011c2ca822a93130d941b08988a1df15b42fe8596a1a707ec12350c1891e0f542164f1b9e3618da395c4490e5542e62308f988e7f035c39f8072a11301541165071848a08927fcca0f005a04441904fed87360c927e7c37520e13abe1ba86a089c30dcc17784e11d5d3e7e1998335036e04aa7cdc52f1e313e4e2488466887f19cc21f4f0b9dee18c430f4ee580aa3732757c37321dd3a9e2d285a11c35398e7318ea706c20dac4f24ea793260d944bd4ea183fe092a74ec225137a0a1a6fdc48307961072101c2870406187a6ebccad1f2604a26c4c56f0c411eee29587ba8ecf1dcc3b34d858aea3e8a25cc7631d0204aa078c0f101d612e26b6c4331c8d33d6196832b19e91b4e17586d297bf2f7c2d28bf8998b0e747cf4c9785062c82605cfa30506431a560c5c104912ac6115822915570e8417783730641235e29f88d6951b02947f64a2d874644da4e2c52f226107461ce81d08f5303443d442958a520a520b6c52f02d926f61cd8f9a8e2b06fc38a46c980fe1b224d5c05b211126860238ea0909b1ddc3ca884c9337307c157498187421aa24b6c0530809257e3108e5d0b9d11f6042808b08f92386043808b0a4912b64b184ac91b704c41ab40db8cc2198c08140ab81b602aa457c57107ea1652001c0d300051f1e2cd85970ae210123e2c6670cbe0d523dec56f1f92375a3dbc6cd02b91dfe34884a51389001686080048d5715cc10c85968aaf2ac45558ac089573a9c538413789d63e12089c573181502d6016816b21c9018e34984aa803b1f942ab4005a176018c00280b5003a430c89e813707e615b42fd862f151a044c03285c8826f02d42b685fb1f922a3200ed00f218601542b685fb06ba19bc10a911b1c9243441128691048a0fcc00e802306ae0d4c2e590d7026e136c3db83b8816b02d47c283a30cde3fe22c6c6ab06e21632355c97f06de236205ac005218a44f40318f850d5639b473783e10d66078c2b384eb0a7e1ae44cf8a3514d2292c24d84611d52152c05a877e8d573e1400290c5227a1aaa358c6b321891aae359899f03c613ac35c86aa8d5b266c1b589028d5728d4534913f1496126c74687710efa3ae475445a791b626022a5d10f135513860f98eac8953261c1b788e08227403c7ad91430226399221fc2ef1fd10a562a58fce800b19bc7c281dd228600120eec39f1ff1001685d80051f0a19bc7fc83a3073e018c0ee8e6d1cde0f84230843f155225c449889c3145a2b2c1048294887f1afc52188af192e294a0eec0051f0a19bc7fc83a3073e44f477281dd22721afc4b641dd9e1615bc21f8eaf1bfa165420685d103ba29c44b8893115262b9c16984a91bf510fe2cc85970ba210fc0ee8a7112e224c45498ae713860b4c1048d89095313ac0fbc419157d077635f8a6b115e19e43a687bd0d31001689e8063134200141fd847e800b2684031913d1f0a07743378ff907460e7c359800503ee1ae451a8a690bca23aa0fbc4a30cde42e41128e790cea15bc78486210c4e07dc1038f770d7228d45348a1909c23bcc35683b10e921d144f1879b0efa12a2002c005187215bc33785990b2e0fd420085d112be3ddc35c8a3514d228646c2867f1de61d243a2879b0efa138435586ad0762278c4b184a98952292c20c85a689c33bcc3a287550f8a3a747a5815f04f21f1c310853f0c4e1ac20eec66f1ff20e8c1cf856f137a434c0448599220235b478588f9003a07742b384e1098a15740e3819c934315bc7c28063134216647368f850cde3fe41cf8dfd040e0e8c89e806321a6331435986b9227f290451a83e3147533161d18f771bd21d64082914693433e143378ff907460e7c03183e1134239bc23086b31eee1ae44a98a411432361414a8a5093433e143378ff907460e7c89e80631dca3abc4d0913f198a451e0f1819d0a36159a8a2c62f0c41434e4de900321a535b68808d6ca28715bc80785fb0c5e37f43108e5d0b91375e6fe8cc49b0b264410488ea98b7375c6c2829118b544fe2b78cc51a9316640298d489b9b022c6e641e1874604640f081a4a26707341c94113874605ac08981a29a933524832493d875e0eb449e4ca381720b82467c3ab12f517262e491331ced17862fc85e1125522be4c988ed12aa0824457416d82da233a254c4a9194543ae89990eaa27715bc807862f20061882772c66f0d5215bc1cf83a31dca33142cb81d30c7a41943108015050d446e8618eaf201d26868698f0b13423312090c56f0b2e0484886c0550b2932562fd8c949d5f01547578404a20315bc2cc85970c7a3eac1e790f19e3a119a869cdfd1e162682868c66703ee) (q (ReplayFast.packedGroup 6 0x11ec015862505461e9a3e7c0d500a6013c6648c7f214232b23d3c4030cda10241e983cf08f623e406f90568ec70154152840900560f4c1e79089073623e23b0c6470cda3e8402a82a50ec2191c7d082a50c7e08941cd86d11bfa1ef42308ef08ec33e8410d8fe71b020484230855283fb3aec7d081fd04961d7e00a802b081107f6336868d0d4209240fe80151e9d1c4660d84351c951b6628088208033408c00c44a1894242f2242c3731f650fee29b83fb08f9008e00880230455006624290210186009400c850309e21092293c2c11dcd121600c80c3004a204c27484fd084904e62e884350769006609c80191025107e6108c9084e7310469081891939006600c868d1765006600c87e10d721fd203dc0c3018230e427a84e30aa9006600c80c1018602e4814801100460eec03d87e3101e0b84112827280f701ec20f80c10186022c04384850a4a14a483c407b8116021c03d8527090b199423c407b8032030406180b92052098438883bb01160224043807b1a5a36a46d38509102e207c1d5880c80f7006406080c3017240a413087110f9e021c1dd8ce100b2022c042807b0ebe34cc6988c3519b634bc2428435019e132c16086d91bf51d7e3e780c10776098400c80c3017240a404588091b8633bc6e08509099610d441b84ed10911c4606083bb0112021c6d58dc7101234da139c26104e609b46bd46f58312310a25cc0b905c908b661d8ae08273454c09c414b8ada1a242e58ebd210504e609c8813017200442818078827312e40a580c1045a04e4430886310360ee441383ad0d1a004401185d11d5e09243f6822b17c209545ea4139845a12e40a581390ba2168c37a85d90bae1c4441f88688e230304011868d07723abc12487f50fbe20ec5f046f58182008c42e8819077220941d6824917c108b625c814b027200440448023010e1f8c17b8e87045a1bd42d187110ff220041248bcc8e2304e42d18011004608b40a585d9004609243ed87d9041e2f3237ac01100461f8c044808705ee3a1c11680b910ae20143fd820f04921fb4170906d179912e60a581390972168c43186b9104d12e6011824b018202240438bdb176a11e433383bb17c20e64404447981160224312414b8182052c23c8691077511e62ba85d10b96052c3ee86a110a1052e09c88512216051c23c814b175d11e6602808909722fa420f8c39011602140128011010e0dfc5c78bbf0dea13f42048bbb08f2354c3d346f58186030483c44b9883e30e40618025018200640458011010e12e479d855b0d4e14b427690e50816354c40a44b99872022c01280110112021c27e8529081214943348d530732205220fc0c301821564274855c8297442c60281b70b3a017c045808500f6022404384b918322e645e18beb09060dfc160841f0ebe1d8438886f51fea03440c48bcb02962e9a20fc08b18320f2c24180250022107c2178431182213ec20444b98b3a022c01280110912132c25c8763084610841e4842f181a102461c84f509c6212a3b1c08701162efc07787631d02133225cc59d010e12e45e047a788d620d225cc1b101de132c25c87a697671744843483b8022008c1158089010e0eb441287fd0fc2083441d48518ba221a442d87f10be220fe41f8d250d6e214241dcbb306fe2f3a407c089010e0e741ca47e38112021c1cd8fc08fbb030419d83ba82733d6c41d915b2062203c2ec85d70182008401182490fc62f8c276837702721f745d683311ea9203e818801100461fa41248be304aa08d45eb880f06ea08aa8adc85b0bb21fc2692c025002240746928450a063174481886a0907721843f688570be2140c41d4ccf8a6e0fec6678fb0a2b30e7414e8397038a032a8abc02d02ee43928aac56f00520a0c17f8fa31e9a3a1c249817708cd454e044808b1e99393e2008e4ea2a30a0c1ce81d10566453e06f80a8a1cf39f44de805121cd32a680d8ca90c412ae63598ab8a2970d743368673042a04d42778c1f02b9432e31e86148e7b160445d4297852e1cf42c44eff9dfe1e3280bc437086a2dec8a58b7e9e8f1acc52649af8cda25944d788dda02e0db446e49af8cda19cc4d390cb130925963368136847f07b4129823e926f22e44d7820b126d245e02a8f470811229645289650412245a8a6c651060d1e863598a008db71b6c3d047a58d4a111c3d28c1f05613b162b58ec50b05452e02a9146a29311c420551478cde19c47335145819239d28a1c66d1f0944de35c8abea2671a8c32d80c311c21552873c283050a08a22d4c6850b513ee62ca85970622015410d866b110212c40164e9386ea3f42685cdbd1a160cc47074e098b9e09ec1a2866a9b67439c0164dad809602ba6c6c2f3063d12b6256802c9b07071c8994d7d846a0bb41994d25881613cc20340d981ae03645e4431b83e60c6a652c6710a561aa264fc5290a6a05ea64cc6a7056102ae02180aa99273a3424d8e9287030ec41768380985315d48a245df9852177c0c48d24988b18bc7c74c378d4a1a8c0d04c298316177a611c18b030a30d2586ce090b4636d2585c6611f71285e5358a1707622782133c1f30696091a039c0cf00e5096e586825b161637d41278dbc84b7096c13382551b59096e6c3825b1af92c36586827104d6097c6bd4b0d961609441318db2961736346c182571b292b965728b350316) (ReplayFast.packedGroup 6 0x14c0924103879e4522079c66f0d4a19cc16f86f71e4202c604280230565006e00d81530162009c32b865d003603cc339866d16e608541ab8249065203d4319866f11de00a400986710ec22d4401a8269020610bc204872316721f0459841038cda0084074c4ff1f09008633982690fe60082058c01b0c6603540a68b42803718cc339866f11de02c458a8033003502c631980350037009c00d865d0cb604bc08181c50cae19cc336863300d206f40ae837b06b6092419481c7034e19bc47780e90d4619c405885670ec22fb4217807112122cca3b0cac10e4316ec31f401b8ce619b400d8131028e1c8200dc6730cde23bc00d8b50804319bc3368673151223ec1068996803718cc01a80e90ce619bc477801b00421bdc05880290026009c16f8b330fba1b7438187ed0fea2dfc2668b850ec212443018b830492020c1e5901516b51fd624b84430c7d1fb624080590cde19b4338840916f63b245c3863d0c222e242ce8f2716fe123c24a85bb17062e145ad81b9058e404a3eec6330052004c337866d0ce21d0478a842f07a62d6c20486110b761f665bd872388662dfa058c66d0ce60a2405880d5019e2c8c5a18b1102b2050414e8b7316662d9410a83291dbe1c0c5a882690e4518ce00982df160a01e422782df00262c1403c801b0042196432b863f0fb218cc06587dd088a172a3eec027048e04bc32b865d0cb6056c0a88355038a040a3eccb05004e195c32e82490fb21fb43b147d98fb2009c12482df160a195c32e87dd0fbe1fb6098815b06ad1f7e336867306f608545b885a316b11f7631f801300f200a424b84ef08591f6616f8013160a01e4222802704922c14339866f11de195c32e866d0fb2056c0a28b4b06ae08523ecc02704920b7c582801300f219bc32b865d0cda19cc225815b028a13bc0a883570ec208545b78b75165e2dc42c084cb15691e9e336867306f6085457e47618036008432e865b1cea072c0e3810287a70b7c21787a70ec22e1c5bd8b7f086a0f4c58247cfa0363aec1594761970e1d843d3842f0d4619bc35286710c7e2c145bd901708061c4c15987c38c3611ea3d3c7a7086e2e1a3d3c7a7170d1efe0a283568f4f10c45bf876116091d8e336867306f608545bb4761885e0b7c03c80150cae197433686730c7e2b040ad814506ae1c8610a8b728e27013c8a340b7816e26ac005c00b08391c3e1ae8cf51a251bce74381c507210d8e5f3836322811bb6868822689eb0eb41d789ca89c70ed422bc6c50d6e23b207fc0ff02f10ed647186b912390df61d788d2848327b451083ab148507fe51189f3075629320fec8ad216a23920b1c9990d7225fa03dc50100f6042e0858a370d8a2a0a085c6b90d6e28c203dc64709ea144c27d863f0c5e3f8c085837d02c610d403d81c71782073460284f503fa2f942d182c503fe1a745fd825f048107fe31f862f1fc6042c03d81cd06fa058c21a8c0509ea07f45f285a30662421c50386b913c101ee31f862f1fc6042c0b184350c8e13d403d86310db219b427180cb0dee07f406f8be50b4607fc264868b09d21a841da855900aa141c7d084570806118460b41ff8c7e18c427a807b0db207fa1bec37d0c7e18bc7f1810b02c610d45d7437d8c7e13d403d86310db2072c26b81ff86fa032a0b1c6d90c7e18c4323862f09ea01ec8038c1d1aee035437987131cea3d7c0d381cb038e38e468e8d4f0dda3b7474086e302c6321c77a8da31e2a07fc6ea416381aa00c40c381631e251bb61948331049a37520b1c0ef0dd61b9c37687070e1e1c8476e87c302c51c4e323863f0c5e1bcc34e86d90c6213d403d90071aee035433680bd05be037c27181ff190e0ed46ea803100aa014c7d08da319a6100c129818b08d23d9c03746f38c7e13d403d86310db21a84330868b0de602f41bec19b0ab615841be8f188de718fc3188647200e35dc71180d51cea3d7c0e581c71c7234746a786f3077e0cb40778ef91e46060c2af8d452172154a27ac63f0c5e3f8c08584f51aa6391c2198c1c89eb191c31f862f1fc6042c31886d901c6056c03c864701c618fc0088043200e39d47af81cb038e13d4379cd4f1c72388c68e8d770de6321a27ac4311c2638b468b8d6f1a961bcc63d410b82163932271c4f509c6156a1dac3b51f4215bc38984050ec208940908d8108c2066a3b0c3171f721aa42b08ef08e2722041888eb0876b100c20483cf1cde1e042ac407b802200948a9807b081107fe33681fd097e07fa085c63f0c62191c36c8019200e042c07180cb1ebe072c0e38c1f0769144e07183d3809201e21dacd4d02b635cc7188d1918fe1bcc70b410b8216304a1bec63f0c62191c36c84f50a9e1bdc73a80df06fa118430b816686fb39bc2018fa11d120e6c09041679f92100a085c6d90c7e18c43238019200e18bc33683b51ae6035408586a9098615840fe8dd104c2059c2ac8803034e072c718907f1a31059e13f80d50a0e14bc2968513080635347d08f4d03523bb48018c7f06fa00c40c381670f7e1c4a13fc46f0a2244fa085c6d90c7e18c43238019200e35cc1da86a70a020f4c25a84e3098a12fc2ad85531992072c0e681c70066346471885251a9a03ac30d81851bce042c13f86fc87a71a9c36c863f0c62191c00c90071ae618bc0fe8dd10ec2100c23487631b421f3c20483d3079e))) (q (ReplayFast.packedGroup 6 0x124c31243c585e23fb21acc1f303f50d061e6842486730adc19c433d8986100a19cc28b05b50c162db8eba857f16fc2e1866a853b26ac20e427d81ae4362135c70d0eca1082096ce83025909562658420847f125c216423787423a92117c065069219ac44080fd094a12ca109c4470b763f94213421180c2038c06541fb91023faa0f8c0bf0c6d07be05f807883db16cc2d641bf8bbe30920cbca1714520eac5034191940629941d58a268307060c4ef83b11429060e1d783ad139905a650b83af075a273a084c109127e25141d88954821324f44a183ab128d03ce0cc84aa80cf27741d88a1280870e74379403f9482221c0838990805f14bc0b440218a7611da00dc021005e006c57981590036008457e802f15e61e9c33786570cba19b416f814d02820d5c1aa8aef00ca06fc07989af0992010c58084cb007e2c1c57a84991d7607cc0334043808603543fa80758c2218fa01fcafd15da0c1401f84c901862bbc075805b00ca19b433884cb160e158c38a8491228a14140c18b030c06042404183cb04921bf40f586c680cf19b433889af0ec218fc2648b010c06132c2828563160d006e017866d0ce6006c1bd821500cd006e0ad802f0036019e0ab8b3e8037019c194815100c200bc00d86570cba0b7c0ab814516822ca41ab835503222cf403a8c1f0896113c4d7863f168a132c0f74075967a2c4c35186a5056606948068b3515ca3b7478b8f6880cf195c32e86a505be111460f8079002a05141ab8ac10e421f3a017c6730cda00bc194821506f62dca017c021005e2c12021c2450ec100be0a880670322056c01786a50cda19cc021821521a6091c5978b4b163a0acc5af81eb00b603ac094803f183e0204382844508961b2c5b883c916dd010e033819102b600bc03286570cba0b7c1448355032e010c03a419782b601e427f84450896113c277863f16a207c45c38b7303da065a0f8cf5f039a44ca0f7c0191ebe065a0f6cb3316fe132c4d7419784d619bc3398b2516fa0c1439e4191808e063a017c06700420a240a287a7028e04fc1a58afd15da2bfc1df81ad03222bd477a818f15d600bc11e41918cda19cc18286b11321035624b80d4831f19bc33981f30455035656085c1005610b2033c02100ce2bdc32b865d0cda19cc0ad8b590f7e0852033c021160a051403340738d6e4312033c06700420a2403980d515de2bac7ca815315d90356033815b00e501d65888b231f2a2cca039c0210cae1974336867305120d5c10a87a7161e2cbc7ca81511639019e0e780210cae1974039807500ce0d5c06a87a680cf197432c82a7053a081432b866d0ce60dec1ad863f00420a9c0c78067053a006c24b80f3038a06445778af916122bc412a83588323019c04286a30086307c0a78441005a30dc1ea84770f95063e57a80d5888a307a03ac073054e008403a815b160901d632b86590b961974336867306ae08543b187df169609544664073853a18f40108b0500e6010c3d240738cde196432b866d0b9e18442278b0480d303ac77340218cda19cc0398021053a01a41bd832900ea0cec0c780d5032218f45ad909d057e0b1c5b44191831e035403486730cda0dec03a833d06760ca4010829d00e600d400d828907a61d0436e86df0e063b643928191213a08fc05982c704a616740f68ec304262cb45b385a3025a16045b48b6309922d8424b8f00832319c43398b2b02523b7458b8b3703221f020c7c18f168501d60c78b4300d2051c599806902a62c8c0d580d500e6065c32e86570ce619b4034837b028e0d6c19480350cde03ac0948e810dc601c421783d30c2218f42dd8b7917122dfc2458074832f008414e8b64831f056403440758102149a034c01b004201a414e82df16e60504339866d042a021435186570cba1a9432d835506ae06fc78f80750e2a1b347b184630a3d01d60df818f1ec101a65b980690d46008414e801b0cae197433686710ce608542b380750f8204fc0c8819706a901d659180730cda19cc5b98269060a0f12034cb7300420a740398035003619b43388673051209a403487c12296141421780750dbe1c940f840698ce619b410a89b300e6008414e80690512060c0f7815d03222d0c134803503f62c9c0d48b9e83f706ac5cf41ef84d200d43368671027e04d4282842f00ea1b7436f8ed90dfe1c940f78b19042200247a841ef865209a401a81ef1d86084458b8b13069608dc58f41f196ca08bc591406f827e0d5a010c06f0d4a01cc10382b3003619c43398289004205340fd812500a62c440679025067244c436e81f1201a2d0c0c38b3a83e3033c03e805916f22d0c0f881ad030e2cec30d871d17122e14164848d0de107ee0c1833916210086591806f00e60b7c1448b110672060c0c5818916862cec6ce815916e613fc010406f8d4a01cc10382b3006a006c351866f0cda19c4144842f07a618f4308859d16222e24067827d16b601942dd81fb21a62dfc194843316f6100c234847b0f1a373437580530dc22c8c037826916e60d040ac8b331bae2d0a13ec0cf04a63c54393905880e701cc5a882990cde19b421783d318521842039c633162201cc5a841f1970611ac5bd407380620a6432c82891852188475d863d16b62e1c5b281f1057e098413e873500e51f0602581248207013c3378671020518ce1538b50825f) (q (ReplayFast.packedGroup 6 0x7cc123884506e60bbc4a48ebb0d22063c74e89ab1f5502ce03b81f3048e0ca450a8c1f051202cc11c82679af232240a88f9519a908e6059807703e6091c14483291db6285460f8239008e01dc03c80b903e6018475d82470aee16c4348818f1c1212941a28063163202fc60f81511562164c2fe85051cda065430f4239857a0b246318d5b1f2a054465c40b3851202cc11c82c9057a0514023807700f23aec03080b903e6091c2bb85b10d223b6c50a8c1f031e33fc6718c2d02a20d147048ab11916018c25285fd0072062c282855f1b1508e603b8edb04720514681423980ee0a240598a15183e05140a8815b19d230c46478d0d0072062c1e18238825b0514096425584aa0b0c15e8d5718b23e540a88cb084ab095415b8c5f1ab205447ca8cb684ab31a46af81511f2a32f2096c0771db604b467e82b71a0504b603b8edb05920b0c15e8cf904ce376205bc1b9099604b412a4007816e001c14e4b27835606dc6b449f180fa020c61e49d980fe3b8a4d5c08b0cd60f6c49d426b8a2e12440ca412b84d604aa44ec8a1113a151c44c496f81821f8c1dc48df873a0e42464ca4b14e2151c528467b85a60b644b744ad8cf626aa225c4a5098d018e03184ac86cf112c1b38a4b06d2237a1b3c36706ca243a43ac6bb11d1112e46489f106e2276203bcebb03e6112c03b89bf008e05440ad887505de091a592c691163d01de03b8f3c963f0bbc1b98354963b00a438e4b198cd612be25884af005926fe023822b0ada440221fc3db087d22fe8168d1a90eb40bc58c47d584e224b4474836d117d1ab643a886f06d6221a316c62d137d17163568a3a8aef1a440f987d50b8a3cbc1158577074220fa58cc1f31e5e08ac58ac3a106412c4e53686b514e10b5e49688a705ae23aa587cd011f2a319a583ca61225229b2581c4c11ce12c063f5812f0b312bfe3ca87690f36161c21d82530b552bf622384931f452be60f380e695e710641164af1887a10320d9c1b3036206ac0db8d2683672bc40d481b319c92bc666f8cd895df0e7414182b087bb0f741cc45798af2159a109c2130b7600ac1244883811239ca43cc9e713f610644f7487790ee21e44414a278ad608345134aeb8a86150453d4ae58ce23baa570c32f1a2924ee03080451b65230e45488c30416083449d445d9c523a9c6de43ed87da1172560c1411ac52ad61778ea50cd613047a74081810201f462e4a7d85063622048c47b012211da53bc63d1b11296e152864694530e948214a278bb2161a511c36b1721288617d8f30943b0a8c15585991f96189250bc37d143928560708f2a942717fc84148658d721afc43249e184f230a24efc6ab21f1273e02a85931dd1272e4f286b313c521de43b8879939621e444449cd9d1604ba0ccc6b3033121e61d88878819f033c7a4497d89d613c47c248cf919e25f24e5c3ad075621fa458c36d11610b0616282c11b4906462b785971f923a220c1c183032126be3f38524935719f433b89f2934313dc4ccc4fb1f0926062ab8aca84ab122412a44a18ce21282001c1b30005242632c89089293011c7974947819e44c200ec6970039251603089a0816b0e7c05a493f85f6397a454c303115115e629490b688bb14b422e401d8cee007217cc2f90af124f62f68fda923f29dc53f854514f91ec673b847a891f123c2068e7709a20afc3d890ea8b5b146c2d648478cc2211a484c65f0cce1d82408c56b0baa2042343c5f10d0e10642b582350b5524063428d7c9023204474648f18832324a469c8111cfd22b62b585a890d307140be486387d220447f748618ce23f4a42ec6090c8d215e2998566902320443bb48518d02324a425c5e5046a374a424c4030812013c737483f86e63fe408d8ea49077290c0838888906f0e7c7cd483587ee3eea413c6070b2d20860498356903f44944a4481b86ea3daa40cc26f17c9205e10787910e8e45342c24815885a199485c480d844e3c3411548099ca21892402c4f106f5200e225840290031acc49747fb8b6e09323fcc5d51fb11f9e0bc817f038e147a06ec0dd0fce24023fac08d051a316a3f9cf7508491fb6013802b1fce3e9c20447e791e203741f188f48f9b014c7a740dd8f9a23c2056c0dd01591f7e08387588fbb013c7a747cf8c12165a3e1c0e320d11f0624484cb08451efe1d583b1146d1e9e1328f7e801f016400741e9817203040f447a58ba2165c2ed40f981f23db236dcd7d0db616a23c6c3a1043e296a3b1c3751d491d867ba84288e833f0c192473d896212bc73247378ce6283c335473593922762159c6250566124c39b45e98aae2b622e9c5e90ba6177447a45e991ee17a448f472f80560a1a393c20d0dbe0c3a0b2c57d085900f601e80d1030e3fdc0b24725804e004c114472185060e7415947158a6e3c62382c22307891bfe3038fc700aa3d9237ec62f1b091bce7eb872e8b070fa42c146eb8c5e41f2371c2ef06e6046c19146e185de0dcc7d746dfa03e161a365c2ef06e63ab21bfce0f1bc20dfc6a146338d2e3e5a2e5ce7d1d6d170e1d08fbc855f0abc15a86a70f850f763f3839080cb022c03283dc8b5b071c883435980ca0d622c0c52d0a4f19cc4c044c3850a1c647b244ab839a156a223c2830c491116016857d050a10b6230862488430e7c3388f78883b199c32f835287a7013c6e643cb8c6e) (ReplayFast.packedGroup 6 0xa2c0ca48d385162c62257c28b095d018e1458062917f0a2c4ef483f851620fa404c28b1011130e14584c28f1b0a2c3c6473d85161cf207cc28b01f1229614590468f5f0a2c3d748658516444a39bc28b0e6d214e1458f5887a70a2c1e941fb851607ea422c28b1dc920be145900890530a2c8ac47ed851627423eac28b1f491f4e14590ec8fa30a2c7fc40b5851602d23e0c28b1e851eb61458dcc8f570a2c50742fd85160bf23bfc28b1f4d1c6614587188ecb0a2c79047438516402a37bc28b0ded1c6e1458f5e8e1b0a2c3d546ef85163992065c28b019500b6145802c84e719cc139465589361a0c2b586548db319cc1d186a88c773efc895450f8ce60bbc3f941a3874a029454681a308a6143a30fc57512bd17e62f785d511ed17ce2f188f48bd7114c85945b1804e4412203c66f080e19842d84407851611842b78625050a42e41c68e8f07160ffc1f9915687fb041c5808c2a87e30fc41fe8406871b0a2c85c81771f5211841c688090c463d7c04c87808b830a0c8638446898f100482584c68b7f02bc81c804d069d16c614591530ade15542d88e8e8b7b0e7c83345b1885a0ffc14283891631111653a91171511101e1458407217205dc22245ad8cd615de1458e508aab14b4354433b8676434a100c38d02f9047e145811f040113962198dce894b087c47f444b843e0ad2220c24f15ed108e2198d72883f0f9c2b588d2871f176442943498bb241da1a2c5290d510cae2838466863738fc6e585a31c6d0b461d280a505690b3e08c89bc859b14a42b3428b8db2219414542b7856e3642161d11b1a1d0af612b8bd0856f16946cb429f865a0cac67b429d95c23722145c28b0d6620ba146d11b1a1e0cac678428b8db220a2139c39b1cb509c6335838f0ed9099e133827115ba17c454542718bca1764544426791f6248c2eb892884ab30746b68e4c84731db4312422f8ad617c457f42138bb239620f7c2eb0e8e3bcc84887ac83b3229449b418f831e107a0c4c1d90312061c65341d9985606146254195810e390a0c7c273031606146194003830e000a096c5290a6212ca069cc7101a637ca041c5c112fa39dc7c7407780ee20f43e98a870bf2248203bc077151e3d4c49640778fa21f4c2f588fa80c3110402483cd042601a40308077010633ac21380c3049613943f6410185163132041c4410092084c03481ef079a020c27284248107420c20440778092110403c83cd088201248a38061017202fc4b18427084a09142df806280d3018402381f3031e01dc03c8247017202fc75d8069042616fc04183cd12c6018c21240838d2202e40238061137e0404177831d1eea20fa034c1f300ee091c75d808306e601a4096813d82a226f2096c04700f23adc592406980c2011c0f9818f00ee01e403480b9048e3aec2de808305de018c3488b190b6e04f411781018b2a2ac2041c0691d7616dc0f982471e0601dc75d8069010618bc059c0b314661aec51a40b38d7e1b0c547408382b6018402381f3031e01dc123807901723aec03485bd1db608ac2db89bf0166089460f8aef010502ce1fa877e810707cc03b8c1f1db6011c03c8ebb00d2089411585b7137e18bc030818f048e02e434885bd01060a241948a15016604046438d1d1f2a35da080c28906520404587812d1a0e3e54638412d878604b2080cd5d1ac618ec3ea40b383e601dc02380791d7601a42db89bf00c2063c12380b90d2216f40418329016625f40238079019a3b6c50a8151020104b63ea82710be623aa080cc8d194e32ec65f850501de0f0c2af8f22816707cc03b804700f23aec03485b7137e063c12380b90d2216f4080897d01650406030888103f619ac49d8101193502ce0238079044a26fc31780b900c2258c1e7804700f202fc05e8a15183e3d7414f81510a0a3e3407f8c9a81070d2409a8b19045d01a6034812d008e01dc03c8ebb00c202e40f982470aee16c41948edb142a307c6ff8c7f1ae605446648f9505120a3411c8de680d3056c023807700f23aec03080b903e6091c2bb8c1f142a3b6c06683290d2216c40598195025a05442ce806918ce31ec6258c8918e230ac1e481ab09160f0c075812913b23b9c791870d187e020c2af87651906108c3e084c90b5a3212034c04700ee01e475d8061017207cc1238577031e285406683290d2216c40598195025a054455885fd00fa01a46538d7901d6122c77381b9164e35d41a28b1900c6066a034c07d00ee07cc0238247065201e40668edb035607647028cbb091601a20ecc07d00ee28540f98047048e0ca403c80cd017e02f405c8c1f00c20764245826705120a3411c8dea83b306ac02d87430de23b9c26484cb0e3603ac6688cbf0786424c2af85050aaa14ac2254195831e07cc2c98f2f04562ac418d83a1156904b603b8edb028a34040a28d1f00c2011c03b80791d7602e40f982470aee02cc0968151156217f42c9815b028a017c2d88691019a02fc50a8c1f031e122c6738c2f191a341c03e818b07861bbc68883451c122c6403184a50a0a157c73681d9032a22fa096c1451a3102ce023807700f23aec03080b903e6091c2bb85b10166095411c812c84ab018402381f300ee01e475d80b9048e15dc2d880b31292164c8618edb142a08e412a82c3057a377212ac329183e095470282cf059a0b444744239808e))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c5b4418187460c9429d83a30ce619a4331866705ea2c3c11c80a108c20602608c6b9181f106452541f783ee2a4a399c7330b311eae33387ab07fe1662606c3451f0913d633084f4959b449c6f449c78a0229ba222c9c708892986064817c94ab295436186c51599295652a86c114c130063358617135d012e8a8804b0e411cce440873290d321a41a8441d92de1072542c8530c41275e25789d6911f0f8c1f3888e876315dc1d8802c949f066c2ae871b150913d63848ea30a4111e627a847891c300b4232880889eb199447043ab87d23b12033c3ab09ea019a4fac9f5149d108e5e484231add2fae2b7820517112cc62978ff09437286c17689e48b070fa4788858287230e441dd8af3872207141cb4885a00a18fa218c431166110de6238884886310c460084351c5510c621b843118052846508837c954f1ae452b4a25850e30a23f3c71d0fcd28460c1816917d6090420f81fe93e310044f849c990ee0df40ff8af302d11cd607380ca8b43378c6cc828f18e9167e2d0859f1b810f7e330865f07bd1cbe2bd83b18e5e155a1d5ca2514ba0eac50041ff83fe1cd41d889c914212a6e53486b915cd2a56359911e93af11941ef49c7952a2a6c55343af925642ba1d6d0610d72254c0478a3a848309044eb83ad075e271a54dc3e307ce2a6a54ac3e507ce2a52605c5650a4d2fb66239060961f0bc43d5872f161d2fae0b485d703051036769840d14f12fa63d688f897b716dc3104b0f8cce155c3d54981850e2dc22f4c465161d155e22f862489bf155c2f489810a822afa221c44309bd2f5660f8327056a01147344bd18d161a82568cdcf1a2e0cbc5684bcf8b2618425c8cb9116d11a3e34787af0b9d2e3626a866a831f063c5c64bcb80aa247a5e1ce2d180a10cc7184bc18e36190a5dfccc7086633225ddc489182512862ba84a0976b00a42044bb3914e17c44b346f58aba159a30fc62f0c3d063e0c782530de92e7e73b90051f552e6686987fb1b112d8668b8b61175d2e4612a825717e52e3e5c785a10b4638725c7cdb70b3e36fa5c4c34f0f5a3d325becc291b1218425b8c3cb0c412dbe3108623011615da575c05308112a0e13082751b7103460688ed08e1f1c3c6898d09066236ea12ac25517c9247e88884088a873dd473d87f284df09bc134825d1af513962a1891f15d62a0a12ac4e51ba100c60198031185504e609c825496c310cc68c449f893e2d82592cb251c452da670b8d2917f52d9e2658e1c96c71e2c3b84b6188323c925afc3e7220639fa5acce2317f610dc70949058d6624125a2cfe90f5e1fb25a0c64f0975068e74c80c7020a068a3a0ce99018e04141f0874081630224058489382c23a5a448c4ff0009222e44888930832222a59fc6b316552cf627f8928967713dc7c3477f891e1bbc3bf4b39841a425a326c3070c9a1a6259bc7ab063d2c0e10d90fc95ef08d452b49f187ea1eaa39fc2590e7d24ce29485268f1b42d40fe820b12650fee3598a3c817719cc05d41159f620fec08a8cce8be7315c45786ab0b3610043c642678be6099a3bfc48f0efd08060e282008b830e742e0482987a22c0a247c57115ed01fe03f89f087ab0f5424742b38566188236dc6850db5003e06b800e8f4f0214414414b8bfa052a01ac0350f4d130e04484c28feb0b2c3fa47d3a1c61f4a59ac6b3151d2cc671a8c09086638ba205c88100a6102a56dd00f200113063358881098225b20d1c3e103450a9e1538fdc8e7f0ae439f44a582ea129429186691b0512960ba8524832f0e84252416982d2065a37acadb18461bd46914b2f8cce0bcc17a8a1f8e323eea2f1c5e30baa17bc47349eb93d628f41d58a1e965b047c1924b2b9aaa23b41b489e496531afc3b7c6b313c911b63b7846c964f04741e241398272354c6094b2597f610d470b40f581ea43d253dc6b914f52c6672d8f84961f14a44d74043873a010c15682b10cba0e1c8314aff8f5e171a57bc3f30b290d5604f847a81fb03f41aa4ae1848a0d4a3e0c7c103492b7e2b6905d079a435a56ec14d0acd15462a88ffe956b151c64948018d76200208ac5710ae60452547c6bf217e3bea39dc73b0eed15467c384ff0aa12a362948a8c8f1b04543c64a8d8a9e159a545c1df02b92a2633786470a663e8415286a88aa315442e88a0e833f09840cf4a878c621c5a542c13306a1297e11f863e927b199c86885968bc3086c41f45518d6617842a8492b8d7e376a472c6b314d522ee85388ba8bc7297c2f188e4845300ac00b82288bf317e449285e315bd17e62ea85ef125517ce49e85f9127a17ca53cc2030c4528ce332851e942f02f487d4a0f8c5e18fa506c671094619aa4efc69701d1276628f86a30cd5050e0a183528d631a5c35849d18766032a4dfc6b313571afc4764115824604524b1cc9f0acd1f7623b87dd08f5257e08f81a491b703d40bf4115822a00b217dc2fb11b525261038ef28e1b0e841778aab06e61c3418f493b873a302a49bc929224124b669a85668a87247c2a1854714f124a635986bf146d1efe2998526834714ec0d1437d86fa274c1be87bf14190df650b83ab06fa27a2490c2b11cf2013411548ff85d21fe22f9c5f3150923de08e848491eb4204607446b98e2387c2358e129107037c1724731a03e289a109c20b10160b4c3cc873104250a2e1458882832b) (q (ReplayFast.packedGroup 6 0x37a441d83e911da083484f40e9937e03a41b48b2881d31afc1fd86bf0ede26fc2f786970d6603a4181820d05d217cc1bd8d950ff21d243ca858b07ca24a4800860314d503a634b89bf0d6622243b7867d13263e1407484ff146d03a62f7842f07ca03a41d088610c76290a074c833066a1a5c85f80e912aa0f14593820b1b5a100c62845e38d7e1a5c2f18b070dd623622d3c6970d7e2ca47bb8a6b0b4e2552203d153080d17fe2ec88ac8a3314643f345f386c22ce22bdc21f0be5112e1d0844a8aaf15ec2ab45f9874643f2021c0bd0085171687087c08b670e8c4af45258ade28720d4c5250b8900f60d4803c8b53037c3d345a7841e23fa2bec44715fa119a291c3e90b1504e609c815b1c4512be043808b0a450cd6257856f0d2e0cd2297c8e706de2632292c8b10b4d133e267837106da1f6a267c7fd06de1f82260c56f0c4a2a1c6c444af967612bc00e86b0895f00742a884ad8d2e3ddc6f483091df510c635f898f06de21d220ec79f14da2f5a059c6970d661aec4e089510166200455e8a2b05d63aaa20bc4cf0acd0fe62ad84990c8502d61fc83ef01690c26083864b06121a62159c39d05060aca067ceff019d0eb60ff837d083205a2192d151009e1c82189cd8f1b6a093c6f642c98c8608fe0ef81e710a508e647087ad095e0e2c29241818892141200ec01d18ae0604333859904720fcc3d5423983020bbc00e8c570cce16644f88fff165e165c337900f0cd2198c75083a104720c4c6a48bd51f5618f4359873284731a5c7c2801d07420c9c1ae89330d663ffc807869703020bbc87485510d321ed43b9801d18ae199c2cc89f1074208e43a08f9684731afc5214181803a0e8418f81530649048e1b98f6a803b1a5c337801d074604648a983c5064a2c0c11f86690cc60bd41a78fa103021c6416482390c261aa429781230c6a1c5a19ad00105931f3c002423f8746199c2b88573165903c61229095161604cc1dc401d803a403c7ff401d81e21a5c00e82c90f9e400200ec6b30d2e03c41b98485059216647b5823f026e1a5c7c2801d07c21a9c56e853f0d7e290c5358a3711e22932199cf1d0c850b262b9857106e612146128193083908fe47b80f181e2080e1e281531cf903c634b915301d204542a8834f07c20fdc35986bf0d7626fc59490011bd22cac50d867d201e1a6453587b50f721ecc11a87730f361d3c1998335096e3a34078864f02d20df411a85a90b563e7c16484170c561c2a074c137040608fc07490bb0e560eb435c8431159a298a205c28714ed03a610180f3076e08fc074866720022cbc8078599207233ac1d686b9152a2a6c6078c76847f080c4508a9d12e2023c11f8ae30c3a102c55483e908630edc0798c4f20723662205ca7109ee3df211fc20301d20bcc33388a1153a25c4047893114160edc0798a710d862ba4807859904962b9c81c823518a9080e59f8203217610c435984ad0bf22cac4958de90d7e08fa101c0e918320d3c7d085d1167e0f8435984ad0d321ed43b98de90d7e3a3452640e981d2004c05784c1076e03cc101840a898303a401384c1144a4002260d0bb01d2080c08886fb0645080e07490bb0052004c013856f069e3e848328e8b0bfe2602074c0e90afa36b410183b701e62b6c205c40b0e560eb4627440b91422a744b8861d011e313a101c7570afa03a408d87af04061acc59590010c5e30a4622827921a641f449b85c90ba2102a101c673069e3e845098b991fce13045f587ad0b66080a3abc11d0af91cce5958841135515f60748323076e42ec56d857d01e63e1439584ff080611146cc472b8c3a1ae44758c2b12a51876571911d12e115f61ae8431a00230a450782790ba2180c49b840b895a1acc34c87b50eae38f481f892a847f18ec51e4123850e3622074c67301d21a5411f81230862102c2be89e30c3a19ec1b2912c8cf71ae4498461d81e60edc3398f85068a0c6427f84451c0d15f659f83b71b5a19ec2be8b3518d515f63398319181910c634a80e90ce615bc1a78fa108921302091c1230aee2832074c23f064a0c8c2be861d076e1cac07980e9080610c2395c23f064a0c8c2be861d0df70edc37d867b01d210c634a86730ec224dc308815b086119ee0c182410cf61acc1f489ea8df703a4201467b830605a40ff8811048118767c2823f064a15f419186950ce616fc2b7866b0e56044c27f88f90ec214741db815913922fb22bec6a70d2a19cc27b8a0d094613e44d78c010c3a29645be863e847f08fc34a86730afa046c2bb87328afb047411fcf85064615f433d84f7076e05fc34a8673184215ec11f84ff126e099c3088403142210c46a38e351c5e1bec0aa8c27111e222a610c66b1bde18922bec6950ce613dc2be87338cd612cc2d8895b11f115f62be82868cf71a5433984f70e650b5e33d82d68e6715bc3994bf1a2a61bbc1a74a6d8f3e2f8c1278bf08cf719ec536867b184130ae1058a62984b044408d802c847f430411f862298470f8c20c8c7896070e8c1798b02854f01341534c2185aa254a42cc24b10b2363260ec161122530668a989f1069d278e53188eb13c6290250fc21b143d278e4a989e314d2292c50c82ed0d0a15ac84d880a943f1f5450f472b8ce60d1418b8fa10e560d3a425c4191095224e489890b10de224c46a4c1788c23a22609cbf30846) (ReplayFast.packedGroup 6 0xd341248b6f00560f2c11f84ff0c22099c57585171b5a11142978de518fa35c4717828f077e254a28bce6d219a191a037cfb302223dac37188f705de19cc2d6806f0aee1a9c80d824916de18942d883cb0a2e179e11f85668bab19ec475434b86961eda2e2c7f1100e0dac41645a7807a3ddc27984ff007a431407c85a709e600f486280f909ee267c01e80f90d722a54475820d16be13ac46e45a98d7223aa2d3c6b9152a17c4475454d807a40020dac6eb036914be22284031b3d13ce01e8f8489c7229c1b5895284d325740838872807b140401e4237925e1ae4474403d807a0d7413482370742048c537841f8d1a422c09f816385de058a134c50304d10af652e836b123909a6346835d09f629bc84586a109e2174415e8269083e138c4ca836b1461138e1f384e3134626c4117ce7f08321a0c11744e387ce0dac52b8a4509c3289c7878e7e883f2464486841f11e509a61348906857b042c2568457136a0d7434686a10ba213c41b582bd0a5d12b627d8aa4857b08345af4269933a0dac51f403d8a0600f478185d109f613c42a684ad02162a945af86b91565098e73f822f845e1dda01ec35d057a13ec62482ef0d1a19b42bf82071cfa3ecc3e684f1029a04fc0a88b1f06ae172c76790cf0e1229bc8458821049216c428384e30416098c134881f17262f145f78bab176e0f94077803c857b0af427d84f106ba1a3435085d109e613842a6c10b0d8a2a945af852f8d6e2932279c45711e6241c5af890c89c312b41b5899513462d7c4ce44ad946228fc5af8a448943182c35042bd8afe045c0ecc6c503b109be36086b7125d0946128826f057a2f32128c26304a209a45ee447d8d6e21b222dc0bf08b6024223aca9b093e11f423a8a94893f44dc525447d95262afc57384758bae2d7a17bc2f7198910fe33f84190a8a324a206caaf0d8a29221f8ca9d07d22aa21eac50120010e7e0988869144107de7d48bb1085a42e450b81c7051504de0fb8ae681f31a5c09b80f90aa21a5c35986bf1f0a26fc5268955041613dc6f48b5f16790bce0788b4485a319dc82741b5988a39dc30f41178afe1e3207cd0231f0e1ac41d086731cb61ac41ae823707423dac10b80f90e1a2cec34b89df1ffe065435986bf125237a45268a6b022e204207cc11100a20bbc33984e101f221920d0c52f06da0dc445e4195887e31120b1cebb06ad04e61b888b682671a4479c9094822f0f9c1f28a3881670044012840908f902860998a8a80af293c42b40218d2e015c0108075074a15fc050801b16310286650845f08b6022c05283a50a760b4405980a1101902ce1d28217023e171202bc0570bde26fa02bc02100ea15fc7c380570afe1a5c01089df00ea3e1c05d837b125202cc1db84a1044e13dc34c87b502c6205c08482771b1d043e072819481671cbc2308781188a307c30881b480af41040f184f709fe407429d839f03ba043c02b81390cba196408b809d016505ae429863e8167360c42940a18a760284735402180ea008405283a5115615fc0f184f709fe04e2010c8ab09fe20f42bf86970c2a2a4427b901d09d601d40f1802101660e8c02b8b0f123e17e2059c075115613fc2bf8a910d2e185441e84eb004213dc1bd816b073e02ca0b5c1e300ae04e47338c1f164904e629d8e6f08fe3e3422f8aea8043008473b8138821f05ac08781a0836b103459241b1836233740dc8d40836306c40da8d0881af035c5fd411788ea1884142802c80af045c02b42778d6622a20e8c02b1ee101d659f869720021a5c03a854d03a21acc35f89bf16523e143df82770c5e15d461486eb1762434c179427792aa082c535838f0ad608d43c786f304ee1e2c16590730bfd0e3e53588ed10162552179cc29188a15d43178f5b0ce614cc1398643050e3a541708015004e0bcc2b383d50d1e066a1aace350b4a372203ac697200201d40e8c5d50bda1acc35f89290dd629aa03ac0751ffd028e1ce828303a21c842ab808501460bf43e98fd50b5101d634b8f8507e2153434b857f0a6605cc1aa84ad21d20e3c4be84f3125201d43138f970d661afc5358a1b149a15ac24f438f8a9a0fc425681730d2e3e5c6f48f770d661afc594849d11da0e3c53544ad8c5e30a4321801b0536396a1aac39d0506079432e839082c71ed43b9835515ae42c40b14355935a1ae44c34173a03a14cc23083551d1e11ec027809f05520a8c3218815101205cc42943f18d2e0fc47c244a18cfa2ca21f8c4ad09e615342568ae5074e4074299857f07e21acc2d3862f188a30a4321845b07121b4474a84a10de90fc625183f11d1d0d5629684610aaa196c32c851f1f322ec40e3835510a50e3623084470b8219941c6454d8afe15322f1c2830721153634b8f850c5615342f385ed0bde178a2a6c4f7165219f43598b2b0d2e18ec6f440e983a203a400d834481d315348a88667002e15f2057c335125602bc07483fb06e22412074cf870d6602bc07486bb11ee192a35dc6bf0d6602bc1ae80e90aa21a5c3258f6b09d637a452688ed07420fa47f7884d12a9192e34b90c48c6b0fa425d40af815e18ae35f83fa8a9b1c848a88fad198a07442d48013038a05ec64f8afd0a9a118c519461d811e40ea057c61d01d21afc35989bf06e6048c37183a1015e2cd44aa820b1899187634b90bb0aa21acc34b82bb0d7e))) (q (ReplayFast.packedGroup 6 0x295c0f3c6b714d5068674f8bf4832b1cc4511418d873a15bc1418e530aae0bf42f1414d8bb215ac2d541398b6a4012096d01b16e104562d187fe80171c0c3ae84cb0912002c26640fb89de03ea07ec8c5118d030e36288ec8183434c1c840b99cb6256c1a2846680df236435c88fc80cb004c5da405f9b8e301c1308e3a80b3062443b405780b2017c5fc403d891a122c70c401180ae0194008896f0dc1004602b803d002214048a9806e80233e14060869100ae019462481e905de19cc06180b9002200f41ae84fb2116181417280790a1e454c00888251e9e304c41c40c180ae030c060806512de0bbc05c835d208a0d4c039c68d1f0901be3f4882506e2216a032c05700e6140426785c480af25f402b8691022a15b403282ef0ce601bc80790c300aa086c469835d12e607ec414893f01fa26f4034834a822b00f4032805700de44240ca406f86ba015c348806f025a4002037d0010a0201ba02bc0651892019409c8057022a088c1cf835d00ca04e40d4811503ce41bc0d082cd029a1544800818d03bf1acc35f820505f50636837859319d61acc35f818c829b01941ae81390342079c1668115029a40040d4820520de08a46f4414d8272019408a821b0b260d740d481a100ae079c16681df04920c7433983450baa044410382ef06ba054409f814d17ce0d4416586d11e3a3b3c2ae857904f2448c24f90351bd24484149873b21e50e7e0d0811109fe287c52c42cd80ae047403241e786ba019409c81a100ae045410d8223035204441d8811b84e63e1208ac1df09fe015c1ae8065027206a408a81a11cfa23dc08d87c70a9a184a08ac06506ba3dac3538139003a015c0d08115023604443ea859907c20fdc7c28add0a7e04146f481e7059a1dc425e42cd8efa1ae455f8ae720ea2a4a0f3ca3514d215d452541918fca324a02bc13900ca0bbc1ae832303be0c840d489bd034213fc0f3805720de08140c88551073e0b341b886b3031b0634535439f80ca0bbc1ae81390342077c0f38057064613dc0d489bd064213fc0c8820520de164c166837106df1acc17dca4314d629344448a37217e308c51e42cd80ca0bbc1ae81390342077c0f38057064606a44de832109fe26fc0c8c20509ee37a40c8906f0b2608a689182cd04522a4a166ca950453127c81a90611536106404783e318f1081621590050665015e17783210646086c4de81a91d76015c2c982050efe198460b839e80af1a9c7b98e6d07963bb460b845b0e5e015c32141e7834240020efc1a11f0906d61148e030b2906a61d0821f1ed5068609c80651d26271a0cac167032a42ba09cc03d02720eba0cac3711bb5059e49286b3124504e6280819480cb01cc27f803d00e614040da81390ada019416690c30bf62a2427b8167188904e603984eb059a01cc28084f306da0dbc17d81a10d06106401e81b50cde0194862813903ca077c0f381a907c63ae464941e789e6106434182fb027219bc42b853f0d52149428b8e6c827314cc29481a902720f8c55a41df80e6077c1dc81e706ba05043e2835120362a12166c0730a020b3435a90c486df13dc03941b586de13d2039c1b500e626ca1b6cebf20790bee459899e827304e42a541a18342256453442cd886218b20c4c1891a56062440e8c9a847311f4438420587e60ffc1024229889e0572102c02d04920bea0edc5730432166207ec0fd0cd501963588064827312a41b68138839f14a411c8344831b1afc4948a8f149a1064640406580ca14bc1ed850111224002056c461024101961ed84eb00ca0f6c29780ad09fe11d2032c3db09d60192056c3d507b501961ed850100ca13fc279903d0d5a063427b81a9133e431487987711eee2a6c056877d03b614fc166910e831b40f435684ff10ae13cc27b853f133e02b624d8f77040a2a6a032c52f07b6140480081e704520d7403280ad03520b8428086ad011e073c81e90c510ba190c279900509ee267c2d483e30aee126c0c64577807e041c16989a713761064632406583ce0b840f385330122077c3218ef7105e01940a083508aeb1f94478454d8ade044c832859900522fa2297c3db007a140427a451787c2324a27ac923136e0dac53144f38b1a23ec4cb836b1469138e2b78b7086df22ec1b8836f131511d634890c30bf6403c56f805520e10f6e0da8f848797013485542f38c32186c47c425b8e223952114c4e31271081675481071d2106d61ae81951fa229ba0cac03d1d9904ce4848ceb0b2904b62fe86a081f315d472e8bda80df295401ec06f01f200f4409406f89e613ac2d3806f025a1c340ca854c825b01bc27985a7007a04cc2bf872504521a4417786730aea19ac096900120d606d2099c5a706ba01bc17786731cfa3ecc371811105e62d143d7802d07b604cc72e862480df01bc279803d01f2081c27b84ff08ea37a202bc05708cd01be2d3835d1f663dac1d086a71cfa3124279803d01f215fc03783cb040a096c27a813f06a1096e35388db050e00ac12d852f0aee18c428b457794f243c4321452f8d4e116c56e8a4f03360b84321425b8bb6183416b82e304b634e44378c1d11a908161ae85a709e601bc1e586e31f6604442bb8f6b0d4e0bbc5b78625040a43043d68493005a275c28bca4f15b90f2e2d386e306ba3ecc08885771ed60e8447b8c4909e600f407c857f2036) (q (ReplayFast.packedGroup 6 0x1b4429480b9019a157438b84670d2a00a41b9801102f626f46dc805716d204fc0ac8155036200f40dd82c700fa1bc437c86dd0f12251c1e58628823f02d431e8d890c1202642b7900301cb16641e7908c816b0a4c04cc56f09d6454c3378c450c4a3eac318863d1f4216548018ebb054e0a643e180b500aa3c041e280cb0242039408f82f1073614a429884ff0aba3a2c7b78963108643d40088fcf067e388c5928551153623ec5418098878b3eac31e8fa10ade189414c86d083a715bc233871703a63c140398598871b159c20b8b8c8583004c0148e4920c90ade84c8a9c84a309446c442b1a2763252001ce0f1a8635946f08df5000631ca145cb8f08b90a1654d890f083223ea0a7ce7d029e0f12140c3db11a1022e203808a82df09346dc416584a60ada04ccbc717722e545fc818707dd022e0458098822f045c35c88c3124a25a410489b8813314b42308479102a05943128623058205d433288530a3e02640b7408b88c2022a04fc67320d5022e3c0852d0116027c2de8091013e14b4354838b1f32128c330838901be191c23b84490fb905de0cf80b18d7e045a04fc7810cb627147cc8177011614b433680890122037c04c8647188a0a1401683ed0c21022e296839d071a022c25286a9003602c415a82ad013e0a2c32140b1811614b41ce86a91b5e16041c680b105421e02058c01b0cba0e7405882b111be027c5e0408b871a0e74296851b08b2022c354839d0cba006c6c183970eca027c140408b871a116428d808b073a0bfc6c183970eca1bdc04f82b50a5a36bc2c088ee871b14b4257838c85030e7415882b508fe0a0442242f585ea1bbc3d54431802244ba216c0110d6e27921fbce391c6210d4602429d963a0a721f7c899083222320d1c49d03450f6e35b88ca87ab282c1b28a70853f0e6c834829e87972f7c5ff43b18fde43bc0a580551e810e7e21e814a873322d4105893486b32c347074185838e0a744298faa81571f2c1c380aa81db03b40c287011e7d0d2e07584cb0a921332192c6471db6165a092c6ef02490c5618a87ea85230a4406740958512025218bc60900090b36377801c858b14ec1d28dae858305dc47042b38b120a963bc8b4082ab389c5b38d0c829328540a48155064d0a7e1788390853b146c7c94275897e1022134cd771ae610d45e442299a160a7c14e42198a0e154a108c269127107667b287c88377314c6378b9517a631b20dac22716aa067e493819f0bea354449c419f924617d44b3416f8f0239bc742401f8ade007c141834f056610b4192416d8ada17f43448ebd21ad05ae371807882b329ec517412b83b2045a08ac0070c0e182449b40fb816e062444340b797862fcc0ac80b681b729445388a351496151c72240b78782108a040c14506a101ce31e82991b1101c61ce82831ec500c61ce8a7d050618f4158400b88ce15f4530400781163c140038467017e03240b540078c8e3c14149808b0cde036c374851d0a2a406400390c30ada01543f68ebd0c5e44ec61485c91fe6130a003c22920323aec15380db0a2a147414986e91e0a022c337800702da05bc01786ef2006002c3768f1d0ade3d943de866b00aa3a5410886a9209200c40388073100a06d2039c5030d2901c633780730cd5002e11082190059001e80c80db0a2a0a4c00382a51e323e12003c2292032036c28a80070da21ef47b28f8902f23f3472485910cde1aa474a83170369001e11490191d760a9c06d85150a3a0a4c3748f05011619bc7f981750dde1fac37684630ade3d9406582110cd63f2402a8e95019a10bc261803115e213bc28186950652001c03886dd0e063b6404080b701f6002c6558ccd033e330a07dccd7196a332c08a8cae816f03ac07d81291dbe06dc6b540819a3a33ec68c811519e5001e05b8baf183603ac5dd80fb0e0e2f9400380810376300a003c1b9099604ac00385a3058a302205bcb9b174e2ea45d08ba30b4602da07dc0eb1dc100c67b287ad03d62bc40a380fb00222fec0188e0b1b72385c71182c11afd01c6018807084530a4c4cc42158022085206dc56f0b2e15bc2ca8f050526022c33782cd00aa1a9c31f80db0926186c3dd852105e63f2433086690e7a12c41ac82290e5a051c5854229854a0a9c10383e104ea1b4406580e50a060e9c10a819d020a08a213ac50306f60854705425f84be09d45f0431d97ee36d41308e0e859b32947e482930a063e1206dc51b04d614447d08daf0c7e185c152808b052616541e7805501b61b4416640db854a1cdc18e86ef05c2036c26e8a1685e70bf41cc42cd8b2a01541528491052619bc2ad8d810449043e294851b021e159a149c63f0c2e13dc27f8fc884a3400c32042298482019c35b8759119e264a0fec60903fa16647c0864283fb3b6c3214117822e07f44c58209129907ee128884083430c1c7bb411f8ce607d4354839b050d02d605a87c9008e015400b81a103f6283c273811e83f7068405a87c9002e011c02a8f8509da07ec622811f94be114205ac1a10c123d940fa8089023e02d480182f30c89047e0d08609011207d47b283ef00aa3f7c31f86310c8e0a9c3a1819d023e08920d0c2290342001429a81f501121f2400b804d03c616cc113422983423e120fdc61b0c7d068633681a10c0e2fd482a84211eca1bfc2028e9f1d6106860d0822683d3) (ReplayFast.packedGroup 6 0x14943238607062e1664238809110ae1894009819b01160e9a009c38d082e13541c4876c801700243238607062e215c33785330d5215bc8a985931d1e39b47b982ab009a029c22f819b071a360417a8224801315bc8a9800b1e160024009804d008e007c0398a8d0e69007e2b780090016005c785915308ce3eac11f856f0012004c02a801700163c2c233801f1bfa00c437f8c951d76011c026822310ba13ac215915301ce085402b8bf304aa108c5b4814706f62d8419489d10f2602dc47a83fa806315bc004801300aa165437f83170016325475d804700a20134111801f002e21742758f0b0856454c039809901ce214c54684671bfa08548908b6906f62744018818501f500c62ca831710ba159c06d85310baa028405b8b908027002c8a98643047e13ac005885d192a15bc785842b00121bfc19a801504922a6c2cc80490b2e0c5c0728401009e014c00f80170026454c073803d030a159c294817f0baa1c1420e807f0141007e00f8030807b063c142822c80630024110800b0ade166402782b50d4e454c2f38642803f002c00482210ade166402783350dfe0ad451486a70092005c42e8e4f12da007c337838700263c2c8a98519006207040c4403195f2032a004c00b10ba3254275856f0cde00f43038009015601e405e80e1112213dc03e844b006201640cd834502b605440a282151d4602e42cc90651d160f442f440b99d763a2465f8351053a177c43b8e0a80b3112c30388910ace056c0a881450a5232641dc817d203608541a880591c1501f6004800b10ba00f427b8607112219bc0558c9509d601f419a859303bd01f6004800b10ba00f403c8607112219bc27580b900fa066c1a283a70016217401e80090ade01e40708c9509d601f40cd815b09ee181c44880b905822c0454d866f01563c2c21582150baa03447848cbf1e9a084401f829d05a606fc1f78df081a313dc2b791530cde166408981ce80fb0024005885d007a01e407084f70ade181c44880b905822c0464a8a9b017a19bc0558f0b09d6159c4b1815b0a5201f410a8599037e0f8444a889911420fbc44e88508173002405c815b027902e6005885d001200f403c84f70172181c448856f0cde02ac7858dfd20c2038406880290222119c0c48529053a159a068c0e1017a05e40a881888173053c2a640a194e6255c446808f14ea0b041fe899680af21744944009807a002c303885d126e00f4303800b10ba325427580090a62015c19a80a1153502d605a841d0ba902d66088136814332542b7811304920cd4785842b0baa107403fc419093d015e00580090c8600f4303885d09d614c42b285610a5214d43538c950ade3c2c21591530abe164c5f984231c8a036402b85bf01ce214c03e807f0c360284609831106e602dc57983b681430dbc06d407f843616fc21181af17e615bc75d82550572017406c91530c4a37f446b80a107be01fc0a9813f16d2058c6098f3716c101fe5f982b900ba036421189bd028e0dcc5b0807f04022f0c05b85cd066223d44ea40a1805a30940b8807f831201fc76a407d9d623c244274057843e0a240058c950ade3aec42e84eb1e1610ac2c9825517e6181c337855f042a2da40a9837b028e0ca45b08793174a03ac7ca8f23172e02dc150833f066e02e47a64009807a181c005885d192a13ac2b78f0b085619bc31c855f0d5202d42b1831700ae164c75d8bf304aa108c06c82b900120a2410f81e5042a3a247518b69053a051c05b81b303ae0d0c16e40098016217464a84eb0ade3c2c215859317e63aec12a82b900ba03642118607062e190c8a9855f0b7e039c38d88531786069c0e381cb07822d842e68331172e01f427b80d103ae3c8c17d871f001203bc359872904862ef420d8a4a80af00f4303800b016a0c5c3218563192a15bc8a983350b32015c05085bf01ce214c2a784c1203607ec2ea40a180ae02d427b866f03ca149c2b78599007a181c00583170ac63c2c42e84eb20ca3a2c4e6892d01420f442f4855c80af15bc2cc8335007a181c00580b5062e158c33786a910ba13dc0a981131d162e2402b81e5054628a428c818880af02d42b184f7022615bc2cc800b10ba3a2c5c48153007a181c18b853f0cde1aa464a84eb0b7e15341c4838b1ede062433a805681cb21bc1f7841c816b454c2f380998016190a039c00b22a60b2201ec647001713fc04c800b0ade00f405a80e50c7a36240398f08807b15bc01e80bba21a3e8201ec4eb013239dc01e866f03ba1bfc009800b0ade157c2fd863d195208546c481fd1f4616fc74a8f1d05c2074c0668529068a043c2b38385071214fc13581150cd6131c33a869516020ca40c480570b262da45e182550846051c0d681d516c21c7c3838efd02522efc5ce4057866a166454d8899112a0f841f78c92807b004c00a80990ade19bc02b88450b2e102c1c3803c80af15bc2cc859500e6102a01ec6ff0026005404c856f0cde21141e980530b2e0cd431e840b1b120a6c1a286a902fe410c2b2818880170264275856f22a602ec05a86070c1217ec31e8ca91cee00f400a8013002e0b345f88a9b07a6014c382840b0a4e24cc00585c304fe1c5c17783bd01e638cc44e8c0b188d00f605a856f0c7a07f46c484eb0132182473b86070bf632a405d866f0c72453c08f828305e2027c1cd8f1d05c2)))) (q (q (ReplayFast.packedGroup 6 0x1d541c1815f02c20a540b7413380fe1404766835d0a02423c024836503d213c4280804906ca3b04024850109f60d9476380490a02140c08580a18d0e2d8c73f404d814201343058214809b0124026807f06d20d941ae898b132225fc84784f1131a2614343879d0ee639fc27d898281430d74050908f04290286050850304290286008824d0092013403f836906ca0d744c58991131a25fc2f88bd1046a2614442905e80ff01241b48365009a00441ae807f1322423c3038bd1131a093428189850266212c4bf407f80fe02460028f8480ff0014024836500220d74847860717a209340cb8503040a024435b807f14ad024651b8a6b10962932024c09108620dc4024801113be274a048c5030092004404889e88093028402486b30861012628080488143012400880a70a020f52024c011009a01244bd804903120284217801106ba28244f2908f140e17940c786070d9e2f440cb824d0266197c4f989430b2a10640c6418f8022062402484fb13da0d740508a09211e281c50184f107ce08bc4f9404983120284217801106ba012427d86b713fa2a944ee908f13f6179433f818f13f213c41f389ef10f2098a0c7c35d211e004430386cf17a2065c12681330cbe21e44a08595031b374c169825d1c02144c60a4049809a36c4024418988621acc05384308143004436090de809b0284026836106d610b2026c3030a0201320b7c0110312276c1b589750d7205ba0c4c36906ca061e528850102521adc799412994a618cc5658129030e29fa0b7ca530c662b2c0b7868d025229fc1ba84a1223105be48a89f7031218cc565812914fe0de43028ac7046a05ba0c4c36514a504a67c881290d1213c427d8aa3031a422c300801f0d9e0624562418d959214040c74129958e063456284f1155a13ec20c8683122a04a45514191831a2b1448a820b158e179427884fb155a2d7c551418d958e2454217818d1592181c78184f1049a27dc55681331095063e3608ac2831b1b0c529418789fa061a077c3a106f203ba0c4c9ad1f2e24542818a7f07ce06244fb908b09e22b1c2708aac831324542f987490f2a013c5138ac6830f1b14561418598b61fd41478d8682e3136c15f416b9e5605aa0b6c16d0d7e05c20bfc8af0af905ee14184e282e305b4359883082db05b441586b910cd05b62808fe110461ae442a41638736058c54d837510361d8c20f8163138e2a6a0b1c6bf03ce295c47285011535030617880c082b3154400886990c9a1924813415592420ab20a7c36316b201ba0a5c019010a0224043837f20661fda09ec5931ff504de10683e906161d243a587950565047e08f83991349047e106811e82530f9c13141258d72291a08fc20912c1045613282908227439c801410f821e095c864410f903236e207dccb317f503de1d0821f063d03c62b585f3041a176481340ef90b236e2072c107041a0c3c39382a50e95036e344869d02662c9206cc6b5046d007e861839f003d03460928b36818b0f4413a40b98ada064a05bc01106cd02d60088e62815703dc18a40098cf20022053c01116550286008904c80af19a4078401f8bfa015c861801f07ea0ec204cc31d04be302412e8dc881231ae44e94073809a140c03990c3201e436c0a58805079a05b203ec0a713b901ce0488073136a01f41bd84f1013202ac55280a10d061a144f740a19c820284278888512f21aac12580b5076e031405b80b9121a17941aa40c58ad2193c413859503de081c1f087511de624043a59037121902e605b890d0bca1b6a05bc49b21fe1b4c1f087451292166a05ace41014213c446588790bca0edc71a40ab80e601f427d837a814f1ae450040a189e2279c479815915021a14480875103de126c256409980e602842cd8595044215c41d4806701320e743e940a1936a01cc03e837b09e23f1c033839d07c20ea410382210132237c3e982e707ea2a943ef80a11f8a1dea050c067018e3a344fa8837112d01fe518884b148901f6355824b1b723e1c03e86a10cbe1a2c413807f0b29026614c864680ff1aac03f83b700ce09443188f0106b202465538ad280ff15bc8a98447108a06348aa40738c0e17ec4d9837b00e6076c1258db900fa1e8435f8af711c501f606289fe80e717ec3038593049a36e4039833513fe08d454d4073866a246a02cc6fd0561015e300900f091e05b2027c601141d0136024801111960d7c45c4049802226244ee836b12ed00f61ae828c80630de4516401f82da420a00ec53303c9004e1db815903fe0fda005c9090b31002633f8683157d00168a980050592004c74a80058016002433785330d52217c005800505c2004e33780090a661aa42b78a89053618f43104005801214cc23d846110ae39b40cd800b05be00241f983ff0ade20d433785330d52454c274838d000a0bd417e83a6801713ac00486430016004c299847b08c20abc30d84530ade16641f983ff07c23ec43238607062e20d442b8c951e1614fc33786a922a6066c2ae844d0e36071c17983a7003a2a6c449801f07de22640c88894803f062418c81fb0ff600446b18c71030e34fa009c0090ade002c2cc83f31f62191c3038317106a215c64a8fe30cde14cc3549153183e11c429286250122406c009819b01160a1c013801f059a2a6c05a9120803f002433785330d5215bc0058fb1106a) (q (ReplayFast.packedGroup 6 0x1ec00d8077170d01ee3388965013219b433784690a0a19cc113807b011a2d440cf86b1015e02ec5b940db813219bc056c66d0ce602b205dc6a503c6054c7c640b196fe0264012866f0cda19cc21a8b87015b185400d822702ee2d42037c66f0ce60a24113806e814f1c4c23b406f851201bc03dcf07162101be03d866f0512029c0468673015a01cc03740ad813219b433889650a0a1a8c33786a50ce63a540a98567034a02b420180af033e11145a640ad813219bc33686150c7a18444b286a30cb2195c32e86a50ce21ec423f847b0b9e019438e80f906760e4a03dc289015a19bc3398b55016201ea056c0990cde19b42e88077141e099a053cb65051e2d4204dc6b3014d026627f914281031974352866d16da2dd46c18f8701e501ee337866d0ce606d2039c66d0ce60852037c1171695019e0a88157183e06fa012c025126d017e62d81850202318200fc93104162b8a009c0051f0a001e281860700f6181c78184fb0c0e13c400f8503110a026c040824d00e61b441dd80050cde15bc74a8013000e3ed40908f4d017609c41bc805f00ce036c1348049077e115c471406780de01247118a8317f5017e1fb809900dd004e04d80730c0e13c400f8503110a020412686d10776001400983f700de026402f8379015a1392009c607091e3d941f0809b00e615bc37f8fa109f613c400f8503110a020436883bb1946001403386cf06f21bbc0888661137a07dc009837c80cf3d941f08fa109e224f47248f09015a0f7403381fe81a3030c48e408981120c6a05dc6071f4201cc09088431bf9004e00983f700cf0df4120816900ce042412d843f0a82064204dc6070c8d01ce2b780ed0b2e296c039866f0aaa13ec04d80ed0a06165c7e480ba80e713ec039809b01da165c2ca80051e3214f423780bb8c8e400c7a6409b81da19bc0f280d10a6e14ac0bf407380e61084068407381da3c0c162859509f613c42cb821f017601cc355866f0a06007c192840504920c0434e809b20060d8c22b407381da001408e80d10ade165c10f807281a319bc0f2856f01da16548a980d108de111a08ec0ed115e04741ce8ca50e2a15bc2be411d81da15ec00280739e5201ca085c0390d8a08f2076c00517b103462b7915505063d3445f8fc8818b049455d40b98d7202d2044c59f06a9021e7e7860b000502166fc85011549020676d85130b35018e0028ffe80c3154400886990d7e1acc34b90011f0a001453282d100c23ddc82d815880c3139c001400d82da0032007c16d001d015e0b68ed680ab05b411d400182da0002029c16d202900ce0b686c6805b126425540199c26164c6c940038032000c012c5010215006600191211252000e1b98011000600945b4816b003201a40a889bd1d6e020200ccfb302a2000c012801116d1000e0168053005a04fc0088373005a000c0a28055189219cc55589bd15622f2c3e48f8903f212d427d8141018a0be41a3861104ce2ff46608d6506fe350c01980ec800700b41b982ef000604fc190400380060f3c1cd8e8900a600b2001c02d00220dcc0d4813100060e6c00c8053827e121200cc59300a61bba001c37303520bbc00883210246178409d8593010e0224042801912de328c001405392de328c0a5402d80a6015c75b816b00220dcc01686910d1a1a4c01280611649015e01686910d1a1a4c02b80618c22184c5e7800511ee060202bc37306a200b4348868d0cbe004402b85131c4601a432387a480a700b4348837300a60184124835080c300b4346869106e639f45e78163004a00441a6828b00ae05ac289864703e1015e1b9802500222c92029c02b00c500b61b982ef0ce62c7c1ab896f005a0e6c73e888103e620fa016cb1f06e60bbc1ab896f0ce63adc366816b02ba047402987cd0222220420280b90dde00b43bf866b00ae0184413812c80c302443094025804a0f343eb80d100c204cc09a8373163e25bc61287b6826b04cc01283cd0fae0bbc33981350262150c02a86e28267009409980d1079a1f5c1778373026a0d04675875315c1018606883cd0fae0bbc0b580611d6e050a099c3cd026603441e687d70ea62c7a099c427084a091436540d18fc60e6c1e6883f079a018e01380150fc60e6c1b98c491d3626f40688408804b04dc1ec83d7002e00a4012802b05de19cc00883731eea018c5a2868d085602fc0b58b590266184407b8204826f0dcc09b415f937e175209bc7d7026e05ac05f8427084a057c2e580690d95057e17786731f6e05c41a9413785de19cc0088b59026e057c2d785bb1616211c0e480b70771057e0af87a305de184421380f70665057e3eb82ef0ce6442421484d909a2208209bc9c700222d643eb82ef0ce6184c30a856d12e616ec07b893f16160b8c4b78df3059a0b5a099c68d0b72184a026c3e9041a012409b86510ca616247878634809301241b28369026601345894133809a271a063c0bd19da0b3c59881e0816f04fc4de40a180fe0e8459b82170fa101fe1d0821d2021013602684ff0311013609990bb00fe01241b483650266298c51a804d0ce629040af818d01420d147bd40a1826602dc03f804906d20d9453183e702de232406380a10ee22a6c3c18c4508a6142a0c6c4eb031304cc7c2415f8be201241b4836514e20e8c1d0839b110e254c50c820b222a2d7c3c78a4b1f0a) (ReplayFast.packedGroup 6 0x141c25941278a0e05f200ec4610039048e0ba801c8227119400e41018a2a0072074c4b100390356294801c80b70124480400d80b60032058c04902c9026e02483128117006c64b40719d960482021c5890ef619441864021841a019200dcf8509fe008400d8647073a023405880050506190c02186690cc60bc406a4043872e129c04d86108037008400d8283008500861ce80b1003a2184046801b000a008403880c9076607240e281cd011608541bd80e90226040479a812f10060572089c4ff024d03a61ce80b1011a006c002846703a203a2045c07107660b7c14f820280e30e74058808d000a0eec038839d02460dcc5558113215101c61ce80b1011a006c002807111de03a2010cf850d9a1594045401f8042007a099c021153504c601083f0825b008489141298042127a093c02108890496010903481e70084079403f804200fa090c0211431047e0108a3a823b00844a94117804229c2065c02115b102be0108a0a815b00844e140758042221a032c02111d5018e2eb802480c302440bd404d809a25ac16c894e809b0b4c16a8a6680431a5c7c2806312560134010801100e90086026807500ca008403080af0a72032c026406180c21ed43c88551015a0194103858b07ca13e40124065809a019403acf87000201d2032c6971bd2154403087b50f2201941038523015b1afc01083fa80cb01843da877313be00940568065003902b60268021015e0e9405640218d2e00848004065a1624142010c6972176277c012802100c21ed43b9804d0d2e3e1c0b9801d216237a2026c0651d6a01346248117009a00442a88817057501362bf804c822f15fc3da8061009b277c0264065822e09dc03282ba822f019403a80610f6a1d1c3c8855100221a5c2c2865103410196032807500c21ed43c886bf1ffe1bac359838e822b0f8c012410d8a6a022a081ce570049040670a8e110a1234f207cc20f061d03b67038df70786359a073c6c301c73b042808f47149501960018064800300041c340db800204f206ac00102a9032e0008e608177000483d40938002024a059c0010ec102c60008344815b000483340a78002150a04ec0010fe5026e00081ec813300044a2408d80020772045c00103c9020e000827a810300047ba407780021aa2039c0010cd501be296801c80cb1acc02680131ff9013635f8f8709ee026c012892b010a01342f680210c760fea026c6770cfa279201ac5451c1900be2ee8024805b000482a401d803a18cc0c3402387ce009200ec6b90251006e00e80018002056c0398b72800300d4777801b0c860004011802f09fe00b2017c04d00463bbc00d802f0a7e195c32e866d0ce60fe40e5821506b60dec040404d89fe000201ac4ef000100be0008eef00361a9432386430c060c1480d82ad00de2d42000cb050002008c777801b0c8e190c26981388003009400087230cde19c42018b7a800300943ec8b7f0cde19c435180b300463bbc00d80010ac6190c017884917060f1c241804d006a2d42026c66f0ce6074201ac01b16d611a413e86dd0eb61152017cb4300362dac011866f0ce20f3c0818aeb215a2c440738b2316a21c6c0c5803516f10006338866f08d2008c00d866d0a0a135c5b58b3300022e0c1e78103215a2c4408a8b508003006c5b58eef0c86191c264866f0ce2019435180b308a6120c23d804d0b6e00bc5ad81a700010136337866d0c2100be01184991dde1a8c32d85590196022c04e89ae8047008c599866d0ce6051c10a8b728047049c777801b0c86191c33786570cda196c0118443021a16d430840239dde006c32186470ba219bc336867300ee008c11388ef03a20c14144808301320db45c28b7f011a01343178611085e00bc336866f156e19cc4d38671153e081c777863900361fac44c81070fbe2bb458d8b1707d61cfa017c01b0c8618c432c86570cba1a94336865b114a137c01789d910a6186c89a404d8cda19cc1b6866f1572029c3598671091206e43398aa113521af41a5804c814f19c433986b313522a5c010806115420c2444d865b0f6a1dcc3c28fa9034604a2046c66d0119026600d8eef0c8e190c339866f00ee07440418b8509962dfa041c4971e8901de777801b0c86191c33786a50cda19cc041809900ee16dc80d80d5055a05dc5a984cb169d026600d86470ba219b43388099014e02b44858a9b0ad6218c481866d01322a6c00d86470cde184432186a30d4a19cc49880b116a611240cf84770c360ab2058c6830ce219b4485849b0ce6230400d86430c4e191c2e884cb0a8e3c9448982eb01162352056c01b0c8e19bc04c866d13be1842053c66f0cda059a04cc01b0c5e190a041ceef0036190c323866d010616dc03b808c810719b4041808d9222243a041c01b0d4a01dc80d82ad16a219bc339811e80f71ae4042407780ee01ec57a8259168d01ee132844080ef006c57d8b4904a62d5a037c66f0cda19cc0bb401b80f601bc04c80250cde19b403b801b0aa22eca03dc07b013219bc33690cb170d01ee03d809912ca19bc3368673010618441338b091716038c03c8015002e09242148b5d1702169454d86b102b62dda041c0990cde02b404c86590cae171c04190a480f7259404c80b11cee1a8c03d80a70f6101ee03d80db013201bc337866d170e01dc00d894a80f7036c04c866f0cda))) (q (q (ReplayFast.packedGroup 6 0xc705401180220eda001c0010006008400dc08714dd000e000801f21b600040018025003e001c00d80fd009205a401a84b905c63c6c050821f0daa03bc1e680b0806b006c07e8003004a09340248db904b237ca001c0010a06000a018d0db0001009600d80fd00922fea00fc0010036008400f8169211e29ba00fc00109e2000400e801b030603f427d81ff0d0616741d6856b02720904011849b096e1ddc3ca87690f36161c01282530299007628180008037000428180108007000c1bc80008007000460f8003074600c408c81491e56031c0ce4003800213ec60f800300220edc00d801d1e5601e42268015008a01fc19383230d4e199c23f859902ae007c07f86d1048e0a1c01a80fd0212012402f4035813603742d080ed1145007e000801d00f201140ab8501183e004400183b7007a10da00ec00109e2000407080cd017a006c008869b02a2140450b801d007e0c8c58a8069006a049c0bc80e9003e1c9201ac0010a02285c0a88003028a03840668c1f00220edc01a403f800214040a88003028a307c00883b70cd23e0c0418035807a311c01a870f0586122411c80491b7234ec6b08d0504661b2201ac00300220edc43d887d10d621fc0248034807b004400180fd10ee0124033401d800202fc082842a803700040a890f700022f44280800300220edc19180691e563b6c32386a1017e285c0a286890c6e10ac00d81351c46012407e80891199006e0018011076e08a4387813b018a05a416184cb1a2100460008379137a008405b815100020de400e801100060e6c060803d1baa347400d804b1c3500f600083790022000c1cd80c1007a00fc0258be500362eba01fc00106f20074001839b01822fe45f1801b175900f60008379003a000c1cd80c1027a374468c8e1700370cbc00d40218a02000200ec00106f200040088bd100020bc41cd831f137a0144008800301821f8c00e8689085610a46759005017e03247ea802907223cac14f90f51eae07641b1814f0c8a03dc11b809f0ba6327c114801a803b0204059809d21aa032407a8afe802300041cd82f100061a7c34d831f137a014427881110022029c0fa83908023000434f89bd02a20bc41cd831f0d36004400e8114803f163c039401d803a0004280801a803b0004178839b06ba0c7c4de869b0022000c060813f15a200041ae89bd027e054408884f10d360e6c00180c1003a0cbc00f814117c9007e000869b09e20d744de811102a204fc00182f10736030400e832d065e37147ea809d1ba10076178839b06ba0c7c4de8051000603045d78141003a00f459081f5014d007617880031faa027468c401b8092000c1404011898a036a004c9b50d6e1ae452b89dd01e2238a000cf8509ee00048004005825e0072000c011001200047bb8f851bd21ae40108005218a1dec1d7874d003e3b2c00d808d025a02b407c401f9f0a00141d78a2302bd00460048001010a045c6cd801f024225f40948f8509361a0400283af00421dc43bd87550da61d342b58133185209e47a5801101e500864be8e8d0251004600283af003e04840008d9b00220084779401f810a006c4be80e3093604740008d9b00123e1400283af011a083c01f9053008612ea004cde91f0a00141d784ff0045000600f801b1bd2016c09280091d963e1400283af0742006c0004009803e37a402d81251f0a00141d783a100360484000c077011600040049061188a05842f5405b8f7e3e1200fc07100b604b40af86b91f0a37a429982731d961b648518005003e0ebc047813304260244057405b82b601ec0428071012e048408e80650416045c03a808f0266202c7c2878f0e9e1d5402d89cb012313fc001408f988a114c00e81611f3a1e1c375876b004604e42c5407b823601c60af809701220ebc04c807b0146047c08e807512fa04a424d808f07d201c4099856b0bb2218a038cc450dd6114c236807081471ae404cc09702be3acc85182b7011e2b5408b82d30d8a032c00283af003e04c430e82970e72193c3ba4097a27a1b6202dc3290332048402d838113c204ca045c0d500ed00be7468767026e00bc0a94061a05618044e34059a116271a025ce23027a2fea00dd0010036203c02c810d073a022c14182f70b8224ec66283950c6219a433182ff0096025c03081bd0386048c051855701324372051c1d10655018649d8631101e214c37b806115dd025e3188283073a0ab4051872105be01dc04b81008097400400d82f7198a04341ce80a90146012a054c0ab10c23e1204bc0a9002e0caa030c28311be0bfc1ce83950b8202f404b913902260bf202cd00100b201820adc15b1f0904567098bfb0282385a082c60114dd01c60428115096d002689e813300e205740b2816302be0fa424e856b0d4e17641a485830f1e41844be8129020a1e0c0b080090a1a0eac2a382e705da0c841b980ae82cb3e14299812482c73e142988de882bb03547c2408d811a3e12086c10d1f0905660ac8e1e82b700141d7410780461952056c0ad020e428a019c0330dcd056671085091a7d055635c80e2826b04ec4668135140904ee017813b046d009621d802482a710e4012414b882600920a3c4150049050e2088024828310cc012406b80d60092036c06d004904f621a80248277179401241398be2009209bc419004904d62fb8024825f) (ReplayFast.packedGroup 5 0x13c427d800d017e3cac5fd80151c2e39dc24a84971c3e38941638fd51c161abc00b803d021e01b403582611be6121c7118ef505c21b9c4e78c7108d6025200ac001000a003405f8f2b17f6081c27d8003081e012c0a081150032245a006c001000a13c400d80310856385c00681150b26012a006c00109e2002c00d80310856385c0038db900ba05140a88c1f02ae3cb46838cbf18e2034c6b18df301d600e40d582b9002a00340a1814b00a900560a28d0702ae358c0d58151197e307c638803903160014023800b1b72000c0f5822505123e546c582310029003602b81470019006e000800b1b72017400284f109f6000c48b81d1044e384c21282891c2e04541e4814502a2307c0ab80471a0e32fc6388d63045603ac02087a903d600ca00bc1b7035a00465608d068017000400280611d75001600080170016004486d800709e23e845cf869b1c2e001409b8df3009a0004005801121b6364c165824f04ca36e45fd901b1335005e0008011002e13c400385010819005e00084f101cd001600080110016436c27884fb069e144c07d8db9203609240498f4d004e00ac0028fe680170004008800709e208dc07380010022001c86d82370a0213ec2788015154a246409b802f1c2e0f840054015803e0002008c0011b261404001812b1b260a240088df3002a31c401d801717f605140a881571a0e32fc6b1818b0356042c6c5401784ca00fa00ac289183e2fec1328015002e01840004017846e183c2e98e22802b00045fd827d0dca1b5c13280d70c72423c19c82db1bbe0ae480d8db880230004278801118e2307c06f82a9002e03ec6dc807705ca423c00a8249067a00ac00d40178002307c27d80251106005600080a505521404278908f1e3202ec0378473022a0864215842902b203240149138802300041448d9309e200ec008908f05be010c0a2815102ae144c03c8d07197e358c7098015002e03ac3d4824908521b9c6dc8e170792014a021c00109e213ec5fd803f01f636e4124802b0ebe006a008c0010512364c27d8f2d17f600fc13680fb1c4636e430785bb022a0164008403f800213ec0128469019d00f601080d0805b1b140008a6f000e2b3c0168139123900b600084fb000200d44da82bd14de001c5678aa5004600f448e820d01ca227c0168a990a461e5c3cc87790e9a0c1c32984b6807b00045378007159e2a940118035136a390448e8001000e2b3c52e8195009e2b4a01ac00106f2000a012c40301ba384a00fc00704dd006e214811480070004010801b003e000c35b80490185007e001804900420ed2001c0010a06000a008c001048e436c3af40038022)) (q (ReplayFast.packedGroup 3 0x2c001800500122794362802100f900262ce80210011001600e9085001e00144be8154800b008c031856b007a0834002400fa10a0ba4083400d8026001a005c9a11f15001636f800b212d000e002800280170d740014007804229ba000c04f000100161bb80008007001c00280030171001e00380050006012406c80b4800f00040038503211e25f4071800109f614040428ecd00463a343bb876903d2018c08140058002140c00280151c2d001600084f11cee005c0058db9000a13ec00680bf0902125424b8f2b1c422fec78189cf1c2600dc008800f1be641a43114011837206bc00840178002002c6dc805d000a) (ReplayFast.packedGroup 1 0x1d006a008400086b9005900060108007000600140008a56800b00040f38003800600340108ecc8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23668 : (runProg 6 (evenMask 217) (s23668,get4 s23668 0) p23668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h40 h64 h76 h84 h87 h96 h104 h108 h117 h118 h127
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23668 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4292,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z5493 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z6848,Z1758,Z1758⟩,⟨Z2697,Z7716,Z2697,Z2697⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4966 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z5688,Z1054,Z1054⟩,⟨Z1977,Z7020,Z1977,Z1977⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z431 65),(R Z5142 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,Z6002,Z1282,Z1282⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z7243 u40 40) u104 104),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3415⟩,⟨⟨Z651,(R Z5341 u96 96),Z651,Z651⟩,⟨(R (R Z1469 u30 30) u61 61),Z6646,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2576,(R (R Z7496 u40 40) u104 104),Z2576,Z2576⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4442 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z5550 u127 127),Z909,Z909⟩,⟨Z1790,Z6887,Z1790,Z1790⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7760 u40 40) u104 104),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z291,(R Z5056 u127 127),Z291,Z291⟩,⟨Z1108,(R Z5760 u127 127),Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z7072,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3119 u128 128)⟩,⟨⟨Z485,(R Z5180 u84 84),Z485,Z485⟩,⟨Z1337,Z6138,Z1337,Z1337⟩,⟨(R Z2344 u125 125),Z7293,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3472⟩,⟨⟨Z701,(R Z5381 u127 127),Z701,Z701⟩,⟨(R u126 Z1544 126),Z6735,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2620,(R (R Z7547 u40 40) u104 104),Z2620,Z2620⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4510 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z942,(R Z5615 u96 96),Z942,Z942⟩,⟨Z1848,Z6932,Z1848,Z1848⟩,⟨(R (R Z2926 u118 118) u128 128),(R (R Z7798 u40 40) u104 104),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5086 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z5821,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,Z7135,Z2171,Z2171⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5215,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1375,Z6322,Z1375,Z1375⟩,⟨Z2402,Z7359,Z2402,Z2402⟩,Z3548⟩,⟨⟨(R u71 Z740 71),(R Z5416 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,(R (R Z6774 u40 40) u104 104),Z1614,Z1614⟩,⟨Z2658,Z7598,Z2658,Z2658⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4704,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,(R Z5640 u96 96),Z980,Z980⟩,⟨(R u117 Z1905 117),Z6982,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z365 71),(R (R Z5119 u84 84) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5860,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u108 Z2269 108),Z7185,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3353⟩,⟨⟨Z609,Z5279,Z609,Z609⟩,⟨Z1396,Z6462,Z1396,Z1396⟩,⟨(R u108 Z2481 108),Z7444,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3645⟩,⟨⟨(R u76 Z795 76),(R Z5438 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1712,Z6809,Z1712,Z1712⟩,⟨Z2674,Z7650,Z2674,Z2674⟩,(R (R Z4140 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4316,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,(R Z5507 u127 127),Z875,Z875⟩,⟨Z1762,Z6854,Z1762,Z1762⟩,⟨Z2704,Z7734,Z2704,Z2704⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4990 u96 96) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z5696,Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R (R Z7030 u40 40) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z461 u12 12),(R Z5151 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6022,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2310,Z7254,Z2310,Z2310⟩,Z3427⟩,⟨⟨Z657,(R Z5345 u96 96),Z657,Z657⟩,⟨Z1478,(R (R Z6686 u40 40) u104 104),Z1478,Z1478⟩,⟨(R (R Z2585 u54 54) u58 58),Z7515,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4462 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R Z5580 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1815,Z6894,Z1815,Z1815⟩,⟨(R Z2848 u53 53),Z7768,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z295,(R (R Z5072 u84 84) u127 127),Z295,Z295⟩,⟨Z1116,(R Z5788 u127 127),Z1116,Z1116⟩,⟨(R u121 Z2121 121),(R (R Z7090 u40 40) u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R Z514 u12 12),(R Z5185 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1341,Z6174,Z1341,Z1341⟩,⟨(R u126 Z2377 126),Z7300,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3501⟩,⟨⟨(R u7 Z707 7),(R Z5389 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z6746,Z1553,Z1553⟩,⟨Z2635,Z7572,Z2635,Z2635⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4592,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5622 u96 96),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u108 Z1858 108),Z6939,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u57 Z2939 57),(R (R Z7818 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5093 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5836 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,(R (R Z7153 u40 40) u104 104),Z2189,Z2189⟩,Z3318⟩,⟨⟨(R u76 Z583 76),(R Z5235 u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1381,Z6358,Z1381,Z1381⟩,⟨Z2426,Z7370,Z2426,Z2426⟩,Z3568⟩,⟨⟨(R u71 Z748 71),Z5422,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R (R Z6788 u40 40) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,Z7603,Z2662,Z2662⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4732 u127 127),Z141,Z141⟩,⟨Z984,(R Z5645 u96 96),Z984,Z984⟩,⟨Z1924,Z6991,Z1924,Z1924⟩,(R u121 Z2963 121)⟩,⟨⟨Z387,(R (R Z5124 u84 84) u96 96),Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5872 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2274 108),Z7201,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3373⟩,⟨⟨Z629,(R Z5302 u127 127),Z629,Z629⟩,⟨Z1403,Z6490,Z1403,Z1403⟩,⟨Z2507,(R (R Z7456 u40 40) u104 104),Z2507,Z2507⟩,Z3656⟩,⟨⟨(R Z808 u96 96),(R Z5453 u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1729,(R (R Z6824 u40 40) u104 104),Z1729,Z1729⟩,⟨Z2678,(R (R Z7680 u40 40) u104 104),Z2678,Z2678⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4368 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z885,(R Z5512 u96 96),Z885,Z885⟩,⟨Z1766,Z6860,Z1766,Z1766⟩,⟨(R Z2716 u84 84),Z7742,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z268,Z5012,Z268,Z268⟩,⟨Z1088,(R Z5706 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z7054,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z469 76),(R (R Z5164 u84 84) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1316,(R (R Z6082 u40 40) u104 104),Z1316,Z1316⟩,⟨Z2323,(R (R Z7260 u40 40) u104 104),Z2323,Z2323⟩,Z3443⟩,⟨⟨Z683,(R Z5350 u96 96),Z683,Z683⟩,⟨(R Z1495 u125 125),Z6716,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2596,Z7524,Z2596,Z2596⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4467 u96 96) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z919,(R Z5591 u96 96),Z919,Z919⟩,⟨Z1821,Z6916,Z1821,Z1821⟩,⟨(R u117 Z2854 117),(R (R Z7777 u40 40) u104 104),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5077 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u118 118),Z5800,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2128 121),Z7107,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u76 Z522 76),(R (R Z5192 u84 84) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,Z6202,Z1358,Z1358⟩,⟨(R u126 Z2386 126),Z7325,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3515⟩,⟨⟨(R u7 Z716 7),Z5398,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1566,Z6764,Z1566,Z1566⟩,⟨Z2643,(R (R Z7583 u40 40) u104 104),Z2643,Z2643⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,(R Z5630 u96 96),Z972,Z972⟩,⟨(R Z1867 u104 104),Z6951,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2946 57),(R (R Z7834 u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5101 u84 84) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1186,Z5845,Z1186,Z1186⟩,⟨(R u108 Z2217 108),(R (R Z7164 u40 40) u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3322⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5244 u96 96),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1388,(R (R Z6382 u40 40) u104 104),Z1388,Z1388⟩,⟨Z2434,Z7401,Z2434,Z2434⟩,Z3574⟩,⟨⟨Z773,Z5429,Z773,Z773⟩,⟨(R u65 Z1694 65),Z6795,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,(R (R Z7613 u40 40) u104 104),Z2666,Z2666⟩,Z4082⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4920 u84 84) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z988,(R (R Z5652 u96 96) u127 127),Z988,Z988⟩,⟨Z1957,(R (R Z6996 u40 40) u104 104),Z1957,Z1957⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z402 1),(R Z5128 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1268 121),Z5966,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7220,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3382⟩,⟨⟨Z637,(R Z5312 u127 127),Z637,Z637⟩,⟨Z1412,Z6542,Z1412,Z1412⟩,⟨(R u121 Z2541 121),Z7466,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3707⟩,⟨⟨(R u1 Z823 1),Z5479,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z6832,Z1743,Z1743⟩,⟨Z2682,Z7690,Z2682,Z2682⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4400,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R Z5519 u96 96),Z897,Z897⟩,⟨Z1773,Z6871,Z1773,Z1773⟩,⟨(R u117 Z2758 117),Z7751,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z286,Z5027,Z286,Z286⟩,⟨Z1103,(R Z5737 u127 127),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z7061,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R u76 Z478 76),(R Z5173 u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1326,Z6122,Z1326,Z1326⟩,⟨Z2334,(R (R Z7273 u40 40) u104 104),Z2334,Z2334⟩,Z3454⟩,⟨⟨Z692,(R Z5362 u127 127),Z692,Z692⟩,⟨(R Z1499 u125 125),Z6728,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2611 u118 118),Z7531,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4492,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,(R Z5598 u96 96),Z935,Z935⟩,⟨(R (R Z1839 u40 40) u44 44),Z6923,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2878,(R (R Z7789 u40 40) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),(R Z5081 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5806 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7119,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z545,Z5206,Z545,Z545⟩,⟨Z1369,Z6262,Z1369,Z1369⟩,⟨(R u126 Z2393 126),Z7351,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3530⟩,⟨⟨(R u7 Z723 7),(R Z5407 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z6769,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨Z2647,(R (R Z7592 u40 40) u104 104),Z2647,Z2647⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4686,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R Z5635 u96 96),Z976,Z976⟩,⟨Z1899,Z6971,Z1899,Z1899⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z5115 u84 84) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1200,(R Z5852 u127 127),Z1200,Z1200⟩,⟨(R u108 Z2224 108),Z7173,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3328⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5257 u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1392,Z6410,Z1392,Z1392⟩,⟨(R Z2451 u127 127),Z7433,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3613⟩,⟨⟨(R Z784 u12 12),(R Z5434 u96 96),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1701 65),(R (R Z6801 u40 40) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2670,Z7634,Z2670,Z2670⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4953 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1023,Z5673,Z1023,Z1023⟩,⟨(R (R Z1973 u104 104) u118 118),Z7009,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z422 65),(R Z5135 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z5982,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z7227,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3388⟩,⟨⟨Z646,Z5325,Z646,Z646⟩,⟨(R u76 Z1436 76),(R (R Z6582 u40 40) u104 104),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u121 Z2548 121),(R (R Z7482 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩,⟨⟨(R u65 Z847 65),Z5488,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,Z6841,Z1754,Z1754⟩,⟨Z2686,Z7698,Z2686,Z2686⟩,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4294,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5498 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1759,Z6849,Z1759,Z1759⟩,⟨Z2698,(R (R Z7725 u40 40) u104 104),Z2698,Z2698⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4978 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5692 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1990 7),(R (R Z7022 u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z436,(R Z5146 u84 84),Z436,Z436⟩,⟨Z1288,Z6006,Z1288,Z1288⟩,⟨(R u108 (R u76 Z2288 76) 108),Z7247,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3422⟩,⟨⟨Z652,(R Z5342 u96 96),Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6654 u40 40) u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7499,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4443 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z910,(R Z5558 u127 127),Z910,Z910⟩,⟨Z1791,Z6888,Z1791,Z1791⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7761 u40 40) u104 104),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z292,(R (R Z5060 u84 84) u96 96),Z292,Z292⟩,⟨Z1110,(R Z5767 u127 127),Z1110,Z1110⟩,⟨(R u121 Z2115 121),Z7073,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3205 126)⟩,⟨⟨Z486,(R Z5181 u84 84),Z486,Z486⟩,⟨Z1338,(R (R Z6150 u40 40) u104 104),Z1338,Z1338⟩,⟨(R Z2345 u125 125),Z7294,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3488⟩,⟨⟨Z703,Z5383,Z703,Z703⟩,⟨(R u126 Z1545 126),Z6741,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2623,(R (R Z7559 u40 40) u104 104),Z2623,Z2623⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4546,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R (R Z5616 u96 96) u127 127),Z943,Z943⟩,⟨(R u108 Z1852 108),Z6933,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z7803 u40 40) u104 104),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5087 u84 84) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5822 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2173 108),Z7138,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u76 Z580 76),(R Z5221 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1376,(R (R Z6330 u40 40) u104 104),Z1376,Z1376⟩,⟨Z2404,Z7360,Z2404,Z2404⟩,Z3550⟩,⟨⟨(R u71 Z742 71),(R Z5417 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1623,Z6776,Z1623,Z1623⟩,⟨Z2659,Z7599,Z2659,Z2659⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4708 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z981,(R Z5641 u96 96),Z981,Z981⟩,⟨(R u117 Z1911 117),Z6983,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z5120 u84 84) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5862 u127 127),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u108 Z2271 108),Z7191,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3355⟩,⟨⟨Z620,(R Z5284 u127 127),Z620,Z620⟩,⟨Z1398,Z6466,Z1398,Z1398⟩,⟨(R u108 Z2487 108),(R (R Z7448 u40 40) u104 104),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3647⟩,⟨⟨(R u76 Z797 76),(R Z5441 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1723,Z6811,Z1723,Z1723⟩,⟨Z2675,Z7652,Z2675,Z2675⟩,(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4320 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R Z5508 u127 127),Z877,Z877⟩,⟨Z1763,Z6856,Z1763,Z1763⟩,⟨Z2709,(R (R Z7736 u40 40) u104 104),Z2709,Z2709⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4992,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z5700,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z7042,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z462 u12 12),(R Z5155 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1312 u58 58),Z6038,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7255,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3428⟩,⟨⟨Z663,(R Z5346 u96 96),Z663,Z663⟩,⟨Z1481,Z6710,Z1481,Z1481⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7517 u40 40) u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4463 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z914 u84 84),(R Z5585 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1816,(R (R Z6896 u40 40) u104 104),Z1816,Z1816⟩,⟨(R Z2849 u53 53),Z7769,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z296,(R Z5073 u84 84),Z296,Z296⟩,⟨Z1119,Z5794,Z1119,Z1119⟩,⟨(R u121 Z2123 121),Z7100,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z515 u12 12),(R (R Z5186 u84 84) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1346,Z6182,Z1346,Z1346⟩,⟨(R u126 Z2380 126),(R (R Z7302 u40 40) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3503⟩,⟨⟨(R u7 Z710 7),Z5395,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1554,Z6753,Z1554,Z1554⟩,⟨Z2637,Z7575,Z2637,Z2637⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z5623 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1859 108),(R (R Z6941 u40 40) u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2940 57),(R (R Z7824 u40 40) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5095 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1182,(R Z5837 u127 127),Z1182,Z1182⟩,⟨Z2207,Z7155,Z2207,Z2207⟩,Z3319⟩,⟨⟨(R u76 Z584 76),(R Z5236 u96 96),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1384,Z6362,Z1384,Z1384⟩,⟨Z2428,(R (R Z7372 u40 40) u104 104),Z2428,Z2428⟩,Z3569⟩,⟨⟨(R u71 Z749 71),Z5424,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z6790,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,Z7604,Z2663,Z2663⟩,(R Z3923 u96 96)⟩⟩,⟨⟨⟨Z157,(R Z4906 u84 84),Z157,Z157⟩,⟨Z985,(R (R Z5646 u96 96) u127 127),Z985,Z985⟩,⟨Z1931,Z6992,Z1931,Z1931⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u1 Z389 1),(R (R Z5125 u84 84) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5954,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7205,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3375⟩,⟨⟨Z631,Z5304,Z631,Z631⟩,⟨Z1405,(R (R Z6514 u40 40) u104 104),Z1405,Z1405⟩,⟨(R u57 Z2509 57),Z7458,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨Z811,(R Z5463 u127 127),Z811,Z811⟩,⟨Z1732,Z6826,Z1732,Z1732⟩,⟨Z2679,(R (R Z7681 u40 40) u104 104),Z2679,Z2679⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4372 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,(R Z5514 u96 96),Z887,Z887⟩,⟨Z1767,(R (R Z6864 u40 40) u104 104),Z1767,Z1767⟩,⟨(R Z2717 u84 84),(R (R Z7743 u40 40) u104 104),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z269,Z5016,Z269,Z269⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5707 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z7055,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3060 121)⟩,⟨⟨Z472,(R Z5170 u84 84),Z472,Z472⟩,⟨Z1317,Z6110,Z1317,Z1317⟩,⟨Z2325,Z7262,Z2325,Z2325⟩,Z3445⟩,⟨⟨Z684,(R (R Z5351 u96 96) u127 127),Z684,Z684⟩,⟨(R Z1496 u125 125),Z6720,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2602,(R (R Z7526 u40 40) u104 104),Z2602,Z2602⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4468 u96 96) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,(R Z5595 u96 96),Z922,Z922⟩,⟨Z1822,Z6918,Z1822,Z1822⟩,⟨Z2857,Z7779,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z314 7),(R Z5078 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1127 u118 118),(R Z5801 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2131,(R (R Z7113 u40 40) u104 104),Z2131,Z2131⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u76 Z525 76),(R Z5195 u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1363,(R (R Z6214 u40 40) u104 104),Z1363,Z1363⟩,⟨(R u126 Z2388 126),Z7326,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3517⟩,⟨⟨(R u7 Z719 7),Z5401,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,Z6765,Z1591,Z1591⟩,⟨Z2644,Z7586,Z2644,Z2644⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4670 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R (R Z5631 u96 96) u127 127),Z973,Z973⟩,⟨Z1871,Z6961,Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R (R Z7835 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5102 u84 84) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R Z5846 u127 127),Z1193,Z1193⟩,⟨(R u108 Z2220 108),(R (R Z7165 u40 40) u104 104),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3323⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5245 u96 96),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1389,Z6390,Z1389,Z1389⟩,⟨(R Z2448 u127 127),(R (R Z7406 u40 40) u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3579⟩,⟨⟨(R Z779 u12 12),(R Z5431 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),Z6796,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2667,Z7616,Z2667,Z2667⟩,Z4086⟩⟩,⟨⟨⟨Z164,Z4935,Z164,Z164⟩,⟨Z989,Z5661,Z989,Z989⟩,⟨Z1959,Z6999,Z1959,Z1959⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z415 65),(R Z5131 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5970,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2279 108),(R (R Z7222 u40 40) u104 104),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3384⟩,⟨⟨Z638,(R Z5314 u96 96),Z638,Z638⟩,⟨(R u76 Z1423 76),(R (R Z6550 u40 40) u104 104),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 Z2542 121),(R (R Z7469 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩,⟨⟨(R u65 Z840 65),(R Z5480 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R (R Z6834 u40 40) u104 104),Z1744,Z1744⟩,⟨Z2683,(R (R Z7692 u40 40) u104 104),Z2683,Z2683⟩,(R (R Z4186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4404,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R (R Z5520 u96 96) u127 127),Z899,Z899⟩,⟨Z1782,(R (R Z6875 u40 40) u104 104),Z1782,Z1782⟩,⟨(R u117 Z2761 117),Z7752,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z287,(R Z5028 u127 127),Z287,Z287⟩,⟨Z1104,Z5741,Z1104,Z1104⟩,⟨(R u57 Z2086 57),(R (R Z7063 u40 40) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u76 Z480 76),(R Z5176 u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1328,Z6126,Z1328,Z1328⟩,⟨Z2336,(R (R Z7278 u40 40) u104 104),Z2336,Z2336⟩,Z3469⟩,⟨⟨Z695,Z5371,Z695,Z695⟩,⟨(R u126 Z1533 126),Z6731,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2612 u118 118),(R (R Z7534 u40 40) u104 104),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4496,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z938,(R Z5606 u96 96),Z938,Z938⟩,⟨(R Z1842 u44 44),Z6925,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u64 Z2896 64),Z7794,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5082 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5810 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7123 u40 40) u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u76 Z573 76),(R Z5207 u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1372,(R (R Z6274 u40 40) u104 104),Z1372,Z1372⟩,⟨(R u126 Z2394 126),Z7353,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3531⟩,⟨⟨(R u7 Z725 7),Z5410,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z6771,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2649,Z7594,Z2649,Z2649⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4688,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,(R Z5636 u96 96),Z977,Z977⟩,⟨(R u117 Z1900 117),Z6972,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5116 u84 84) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1205,Z5854,Z1205,Z1205⟩,⟨Z2230,Z7175,Z2230,Z2230⟩,Z3339⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5267 u127 127),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1393,(R (R Z6430 u40 40) u104 104),Z1393,Z1393⟩,⟨(R Z2452 u127 127),Z7435,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3620⟩,⟨⟨(R u76 Z785 76),(R Z5435 u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1703 65),Z6806,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2671,Z7636,Z2671,Z2671⟩,(R Z4128 u84 84)⟩⟩,⟨⟨⟨Z194,Z4957,Z194,Z194⟩,⟨Z1044,(R Z5679 u127 127),Z1044,Z1044⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z7011 u40 40) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z424 65),(R Z5136 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5986,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z7233 u40 40) u104 104),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3390⟩,⟨⟨Z647,(R Z5326 u127 127),Z647,Z647⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z6610 u40 40) u104 104),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7490,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3715⟩,⟨⟨(R u65 Z849 65),Z5489,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,(R (R Z6843 u40 40) u104 104),Z1755,Z1755⟩,⟨Z2693,Z7705,Z2693,Z2693⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4296,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,Z5500,Z859,Z859⟩,⟨Z1760,(R (R Z6851 u40 40) u104 104),Z1760,Z1760⟩,⟨Z2700,(R (R Z7726 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4984 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1067 117),Z5693,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1992 7),(R (R Z7028 u40 40) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z440,(R (R Z5147 u84 84) u127 127),Z440,Z440⟩,⟨Z1302,(R (R Z6010 u40 40) u104 104),Z1302,Z1302⟩,⟨(R u108 Z2289 108),Z7248,(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3424⟩,⟨⟨Z653,(R Z5343 u96 96),Z653,Z653⟩,⟨Z1475,(R (R Z6678 u40 40) u104 104),Z1475,Z1475⟩,⟨(R (R Z2582 u54 54) u58 58),Z7502,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4448 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z911 u84 84),(R Z5571 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1813,Z6891,Z1813,Z1813⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7762 u40 40) u104 104),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z293,(R Z5066 u84 84),Z293,Z293⟩,⟨Z1113,(R Z5773 u127 127),Z1113,Z1113⟩,⟨(R u121 Z2117 121),Z7075,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3206 126)⟩,⟨⟨Z491,(R (R Z5182 u84 84) u127 127),Z491,Z491⟩,⟨Z1339,Z6158,Z1339,Z1339⟩,⟨(R Z2346 u125 125),Z7297,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3489⟩,⟨⟨Z704,Z5384,Z704,Z704⟩,⟨(R u126 Z1546 126),(R (R Z6743 u40 40) u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,Z7568,Z2632,Z2632⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4554,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R Z5618 u96 96),Z958,Z958⟩,⟨(R u108 Z1853 108),Z6936,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2929 u104 104) u128 128),(R (R Z7809 u40 40) u104 104),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5088 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5827 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2177 108),Z7145,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5222 u96 96),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1378,Z6342,Z1378,Z1378⟩,⟨Z2407,Z7367,Z2407,Z2407⟩,Z3563⟩,⟨⟨(R u71 Z745 71),Z5419,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u64 Z1626 64),Z6782,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2660,(R (R Z7600 u40 40) u104 104),Z2660,Z2660⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4730 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R (R Z5642 u96 96) u127 127),Z982,Z982⟩,⟨(R u117 Z1914 117),Z6985,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z5121 u84 84) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5866,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7193,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3357⟩,⟨⟨Z621,Z5292,Z621,Z621⟩,⟨Z1399,(R (R Z6474 u40 40) u104 104),Z1399,Z1399⟩,⟨(R u108 Z2493 108),Z7451,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3651⟩,⟨⟨Z799,(R (R Z5442 u96 96) u127 127),Z799,Z799⟩,⟨Z1724,(R (R Z6813 u40 40) u104 104),Z1724,Z1724⟩,⟨Z2676,Z7665,Z2676,Z2676⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4340,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z879,(R Z5509 u96 96),Z879,Z879⟩,⟨Z1764,Z6857,Z1764,Z1764⟩,⟨(R Z2714 u84 84),Z7738,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z247,Z5000,Z247,Z247⟩,⟨Z1079,(R Z5701 u127 127),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R Z7048 u40 40) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z464 u12 12),(R Z5158 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6042,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7256,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3430⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5347 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1487,Z6713,Z1487,Z1487⟩,⟨Z2589,Z7520,Z2589,Z2589⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4464 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z915,(R Z5586 u127 127),Z915,Z915⟩,⟨Z1817,Z6906,Z1817,Z1817⟩,⟨Z2850,(R (R Z7771 u40 40) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z297,(R (R Z5075 u84 84) u96 96),Z297,Z297⟩,⟨(R Z1124 u118 118),(R Z5795 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2125 121),(R (R Z7102 u40 40) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3221 64)⟩,⟨⟨(R Z518 u12 12),(R Z5190 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1347,Z6186,Z1347,Z1347⟩,⟨(R u126 Z2382 126),Z7320,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3505⟩,⟨⟨(R u7 Z713 7),(R Z5396 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1557,Z6757,Z1557,Z1557⟩,⟨Z2640,Z7578,Z2640,Z2640⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4620 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5624 u96 96) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1860,Z6949,Z1860,Z1860⟩,⟨(R u57 Z2941 57),(R (R Z7825 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,(R Z5097 u84 84),Z334,Z334⟩,⟨Z1183,Z5840,Z1183,Z1183⟩,⟨(R Z2210 u44 44),Z7156,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3320⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5241 u96 96),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1385,Z6370,Z1385,Z1385⟩,⟨Z2429,(R (R Z7378 u40 40) u104 104),Z2429,Z2429⟩,Z3570⟩,⟨⟨(R u71 Z751 71),Z5425,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z6793,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2664,Z7605,Z2664,Z2664⟩,Z3955⟩⟩,⟨⟨⟨Z160,(R Z4914 u84 84),Z160,Z160⟩,⟨Z986,(R Z5650 u96 96),Z986,Z986⟩,⟨(R (R Z1949 u46 46) u54 54),Z6993,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5126 u84 84) u96 96) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5958,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2276 108),(R (R Z7210 u40 40) u104 104),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3376⟩,⟨⟨Z632,(R Z5306 u127 127),Z632,Z632⟩,⟨Z1407,Z6534,Z1407,Z1407⟩,⟨(R u121 Z2535 121),Z7461,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R u1 Z814 1),(R Z5472 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,Z6829,Z1739,Z1739⟩,⟨Z2680,Z7688,Z2680,Z2680⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z888,(R Z5515 u96 96),Z888,Z888⟩,⟨Z1770,Z6867,Z1770,Z1770⟩,⟨(R Z2718 u84 84),Z7745,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨Z270,Z5019,Z270,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),Z5715,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z7058,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3069 u127 127)⟩,⟨⟨Z476,(R (R Z5171 u84 84) u127 127),Z476,Z476⟩,⟨Z1322,Z6114,Z1322,Z1322⟩,⟨Z2330,Z7263,Z2330,Z2330⟩,Z3446⟩,⟨⟨Z686,Z5356,Z686,Z686⟩,⟨(R Z1497 u125 125),Z6721,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2607 u118 118),Z7529,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4472,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z5596 u96 96),Z926,Z926⟩,⟨Z1828,Z6919,Z1828,Z1828⟩,⟨(R u117 Z2863 117),Z7780,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5079 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u118 118),Z5802,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2136,Z7115,Z2136,Z2136⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u76 Z529 76),Z5199,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1365,Z6234,Z1365,Z1365⟩,⟨(R u126 Z2390 126),(R (R Z7327 u40 40) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3521⟩,⟨⟨(R u7 Z720 7),(R Z5402 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1600 u87 87) u96 96),Z6766,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2645,Z7588,Z2645,Z2645⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4671 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z974,(R Z5632 u96 96),Z974,Z974⟩,⟨(R Z1894 u53 53),Z6962,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7846 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5113 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1195,Z5850,Z1195,Z1195⟩,⟨(R u108 Z2221 108),(R (R Z7166 u40 40) u104 104),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3324⟩,⟨⟨(R u76 Z589 76),(R (R Z5246 u96 96) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1390,Z6394,Z1390,Z1390⟩,⟨Z2449,(R (R Z7418 u40 40) u104 104),Z2449,Z2449⟩,Z3589⟩,⟨⟨(R Z780 u12 12),(R Z5432 u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1698 65),Z6797,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,(R (R Z7625 u40 40) u104 104),Z2668,Z2668⟩,Z4102⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4950,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z990,Z5670,Z990,Z990⟩,⟨Z1968,Z7001,Z1968,Z1968⟩,Z3018⟩,⟨⟨(R u65 Z418 65),(R Z5132 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5974,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2280 108),Z7224,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3385⟩,⟨⟨Z641,Z5319,Z641,Z641⟩,⟨Z1424,Z6558,Z1424,Z1424⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7480 u40 40) u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3710⟩,⟨⟨(R u65 Z843 65),Z5481,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,Z6837,Z1746,Z1746⟩,⟨Z2684,Z7695,Z2684,Z2684⟩,(R (R Z4188 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4420 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R Z5531 u127 127),Z907,Z907⟩,⟨Z1787,(R (R Z6876 u40 40) u104 104),Z1787,Z1787⟩,⟨(R u117 Z2764 117),Z7753,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z288,Z5034,Z288,Z288⟩,⟨Z1105,(R Z5752 u127 127),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z7068,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u76 Z482 76),(R (R Z5177 u84 84) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1331,Z6130,Z1331,Z1331⟩,⟨Z2339,(R (R Z7285 u40 40) u104 104),Z2339,Z2339⟩,Z3470⟩,⟨⟨Z699,Z5375,Z699,Z699⟩,⟨(R u126 Z1535 126),Z6732,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2613,(R (R Z7541 u40 40) u104 104),Z2613,Z2613⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,(R (R Z5607 u96 96) u127 127),Z940,Z940⟩,⟨(R u108 Z1846 108),Z6926,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2911,Z7795,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z320 71),(R Z5083 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5815 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7127,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u76 Z574 76),Z5208,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1373,Z6294,Z1373,Z1373⟩,⟨Z2396,Z7354,Z2396,Z2396⟩,Z3534⟩,⟨⟨(R u71 Z733 71),(R Z5411 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1605 u87 87) u127 127),Z6772,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2652,Z7595,Z2652,Z2652⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4692 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z978,(R (R Z5637 u96 96) u127 127),Z978,Z978⟩,⟨Z1902,Z6975,Z1902,Z1902⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z5117 u84 84) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1206,Z5855,Z1206,Z1206⟩,⟨Z2234,Z7178,Z2234,Z2234⟩,Z3351⟩,⟨⟨(R u76 Z593 76),Z5275,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1394,Z6442,Z1394,Z1394⟩,⟨(R Z2453 u127 127),(R (R Z7439 u40 40) u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3642⟩,⟨⟨Z788,(R Z5436 u96 96),Z788,Z788⟩,⟨(R u65 Z1704 65),Z6807,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2672,(R (R Z7638 u40 40) u104 104),Z2672,Z2672⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4959,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),Z5680,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1975 u118 118),Z7014,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z5137 u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5990,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2285 108),Z7237,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3412⟩,⟨⟨Z649,(R Z5339 u127 127),Z649,Z649⟩,⟨Z1447,Z6618,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7491,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3716⟩,⟨⟨(R u65 Z851 65),Z5491,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,Z6846,Z1756,Z1756⟩,⟨Z2694,(R (R Z7707 u40 40) u104 104),Z2694,Z2694⟩,(R Z4264 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4308,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5502 u127 127),Z864,Z864⟩,⟨Z1761,Z6853,Z1761,Z1761⟩,⟨Z2703,Z7733,Z2703,Z2703⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4989 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u87 87),Z5695,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u7 Z1993 7),(R (R Z7029 u40 40) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z459,(R Z5150 u84 84),Z459,Z459⟩,⟨(R (R Z1310 u30 30) u58 58),Z6018,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2295,(R (R Z7252 u40 40) u104 104),Z2295,Z2295⟩,Z3425⟩,⟨⟨Z654,(R Z5344 u96 96),Z654,Z654⟩,⟨Z1476,(R (R Z6682 u40 40) u104 104),Z1476,Z1476⟩,⟨(R Z2584 u58 58),Z7512,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4452 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z912 u84 84),(R Z5576 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1814,Z6892,Z1814,Z1814⟩,⟨Z2825,Z7767,Z2825,Z2825⟩⟩,⟨⟨Z294,(R Z5071 u84 84),Z294,Z294⟩,⟨Z1114,Z5777,Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R (R Z7077 u40 40) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3209 126)⟩,⟨⟨Z493,(R Z5184 u84 84),Z493,Z493⟩,⟨Z1340,Z6170,Z1340,Z1340⟩,⟨(R Z2347 u125 125),Z7298,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3498⟩,⟨⟨Z705,Z5388,Z705,Z705⟩,⟨(R Z1547 u96 96),Z6745,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2634,Z7569,Z2634,Z2634⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4570,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5620 u96 96),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1854,Z6937,Z1854,Z1854⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R Z7810 u40 40) u104 104),(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5089 u84 84) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z5831 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R (R Z7147 u40 40) u104 104),Z2187,Z2187⟩,Z3317⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5234 u127 127),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1379,Z6350,Z1379,Z1379⟩,⟨Z2413,Z7368,Z2413,Z2413⟩,Z3564⟩,⟨⟨(R u71 Z746 71),Z5421,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,Z6783,Z1659,Z1659⟩,⟨Z2661,Z7602,Z2661,Z2661⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4731 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R Z5644 u96 96),Z983,Z983⟩,⟨Z1919,(R (R Z6987 u40 40) u104 104),Z1919,Z1919⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z386 u104 104),(R (R Z5122 u84 84) u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1235,(R Z5868 u127 127),Z1235,Z1235⟩,⟨(R u108 Z2273 108),(R (R Z7197 u40 40) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3372⟩,⟨⟨Z623,Z5301,Z623,Z623⟩,⟨Z1401,Z6486,Z1401,Z1401⟩,⟨(R (R Z2504 u104 104) u128 128),Z7453,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3653⟩,⟨⟨(R u76 Z802 76),Z5447,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1726,Z6816,Z1726,Z1726⟩,⟨Z2677,(R (R Z7668 u40 40) u104 104),Z2677,Z2677⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4348,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R Z5511 u96 96),Z882,Z882⟩,⟨Z1765,(R (R Z6858 u40 40) u104 104),Z1765,Z1765⟩,⟨(R Z2715 u84 84),Z7739,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨Z267,Z5006,Z267,Z267⟩,⟨Z1082,Z5705,Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z7052,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z467 76),(R Z5163 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6062,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7258,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3441⟩,⟨⟨Z680,(R Z5349 u96 96),Z680,Z680⟩,⟨Z1490,Z6715,Z1490,Z1490⟩,⟨Z2590,Z7522,Z2590,Z2590⟩,Z3775⟩⟩,⟨⟨⟨Z35,(R (R Z4466 u96 96) u127 127),Z35,Z35⟩,⟨(R Z916 u84 84),(R Z5589 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1818,(R (R Z6912 u40 40) u104 104),Z1818,Z1818⟩,⟨(R u117 Z2852 117),Z7774,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z298,(R Z5076 u84 84),Z298,Z298⟩,⟨(R Z1125 u118 118),Z5799,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2126 121),Z7104,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3231⟩,⟨⟨(R u76 Z520 76),(R (R Z5191 u84 84) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1349,Z6194,Z1349,Z1349⟩,⟨(R u126 Z2384 126),Z7323,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3509⟩,⟨⟨(R u7 Z714 7),Z5397,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1560,(R (R Z6759 u40 40) u104 104),Z1560,Z1560⟩,⟨Z2642,Z7581,Z2642,Z2642⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R Z5625 u96 96),Z971,Z971⟩,⟨(R u108 Z1864 108),Z6950,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u57 Z2945 57),(R (R Z7826 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5100 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,(R Z5842 u127 127),Z1184,Z1184⟩,⟨(R u108 Z2216 108),(R (R Z7158 u40 40) u104 104),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3321⟩,⟨⟨(R u76 Z586 76),(R Z5242 u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1386,Z6374,Z1386,Z1386⟩,⟨Z2431,(R (R Z7390 u40 40) u104 104),Z2431,Z2431⟩,Z3572⟩,⟨⟨Z758,Z5426,Z758,Z758⟩,⟨(R u65 Z1692 65),Z6794,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,(R (R Z7607 u40 40) u104 104),Z2665,Z2665⟩,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4919 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z987,(R (R Z5651 u96 96) u127 127),Z987,Z987⟩,⟨Z1955,Z6994,Z1955,Z1955⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z398 1),(R Z5127 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5962,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z7218,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3378⟩,⟨⟨Z635,Z5310,Z635,Z635⟩,⟨Z1409,Z6538,Z1409,Z1409⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7463 u40 40) u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3675⟩,⟨⟨(R u1 Z817 1),Z5474,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,Z6831,Z1741,Z1741⟩,⟨Z2681,Z7689,Z2681,Z2681⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4392,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,(R Z5516 u96 96),Z895,Z895⟩,⟨Z1771,(R (R Z6869 u40 40) u104 104),Z1771,Z1771⟩,⟨(R u117 Z2757 117),(R (R Z7749 u40 40) u104 104),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z285,Z5022,Z285,Z285⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5724 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z7059,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3071⟩,⟨⟨(R u76 Z477 76),(R Z5172 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1325,Z6118,Z1325,Z1325⟩,⟨Z2332,(R (R Z7267 u40 40) u104 104),Z2332,Z2332⟩,Z3447⟩,⟨⟨Z687,Z5361,Z687,Z687⟩,⟨(R Z1498 u125 125),(R (R Z6726 u40 40) u104 104),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2608 u118 118),Z7530,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4484,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,(R (R Z5597 u96 96) u127 127),Z928,Z928⟩,⟨Z1834,Z6922,Z1834,Z1834⟩,⟨(R (R Z2876 u87 87) u127 127),Z7781,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5080 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5805,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7117,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z538,Z5201,Z538,Z538⟩,⟨Z1368,Z6242,Z1368,Z1368⟩,⟨(R u126 Z2391 126),Z7329,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3524⟩,⟨⟨(R u7 Z722 7),Z5406,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z6768,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2646,Z7590,Z2646,Z2646⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4676,Z88,Z88⟩,⟨Z975,(R Z5633 u96 96),Z975,Z975⟩,⟨(R Z1897 u53 53),(R (R Z6966 u40 40) u104 104),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z5114 u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z5851 u127 127),Z1197,Z1197⟩,⟨(R u108 Z2222 108),Z7170,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3326⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5256,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1391,Z6406,Z1391,Z1391⟩,⟨(R Z2450 u127 127),Z7423,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3591⟩,⟨⟨(R Z783 u12 12),(R Z5433 u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),Z6799,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,Z7633,Z2669,Z2669⟩,Z4114⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4952,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z992,Z5672,Z992,Z992⟩,⟨(R (R Z1971 u104 104) u118 118),Z7002,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z421 65),(R Z5133 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),Z5978,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7225,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3386⟩,⟨⟨Z644,Z5320,Z644,Z644⟩,⟨(R u76 Z1430 76),Z6562,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2547 121),(R (R Z7481 u40 40) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3712⟩,⟨⟨(R u65 Z845 65),(R Z5487 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,Z6839,Z1750,Z1750⟩,⟨Z2685,Z7697,Z2685,Z2685⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4440 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R Z5541 u127 127),Z908,Z908⟩,⟨Z1788,(R (R Z6877 u40 40) u104 104),Z1788,Z1788⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7754 u40 40) u104 104),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z289,(R Z5041 u127 127),Z289,Z289⟩,⟨Z1107,Z5759,Z1107,Z1107⟩,⟨(R u57 Z2095 57),Z7069,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u108 Z3117 108)⟩,⟨⟨Z483,(R Z5178 u84 84),Z483,Z483⟩,⟨Z1336,Z6134,Z1336,Z1336⟩,⟨(R Z2342 u125 125),(R (R Z7286 u40 40) u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3471⟩,⟨⟨Z700,Z5380,Z700,Z700⟩,⟨(R u126 Z1536 126),Z6733,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2619,Z7544,Z2619,Z2619⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4508,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,(R Z5610 u96 96),Z941,Z941⟩,⟨Z1847,(R (R Z6927 u40 40) u104 104),Z1847,Z1847⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z7796,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5085 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5816 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2164 108),(R (R Z7132 u40 40) u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5209 u96 96),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1374,Z6310,Z1374,Z1374⟩,⟨Z2401,(R (R Z7357 u40 40) u104 104),Z2401,Z2401⟩,Z3547⟩,⟨⟨(R u71 Z739 71),Z5415,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1612,Z6773,Z1612,Z1612⟩,⟨Z2655,Z7596,Z2655,Z2655⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4702,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z979,(R Z5638 u96 96),Z979,Z979⟩,⟨(R u117 Z1903 117),Z6981,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z5118 u84 84) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,(R Z5856 u127 127),Z1224,Z1224⟩,⟨Z2241,Z7179,Z2241,Z2241⟩,Z3352⟩,⟨⟨Z599,(R Z5276 u127 127),Z599,Z599⟩,⟨Z1395,Z6454,Z1395,Z1395⟩,⟨Z2454,Z7443,Z2454,Z2454⟩,Z3644⟩,⟨⟨(R u76 Z791 76),(R Z5437 u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1706,Z6808,Z1706,Z1706⟩,⟨Z2673,(R (R Z7647 u40 40) u104 104),Z2673,Z2673⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4965 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5686 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z7017 u40 40) u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z430 65),(R Z5138 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5994,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z7239,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3413⟩,⟨⟨Z650,(R Z5340 u96 96),Z650,Z650⟩,⟨Z1461,(R (R Z6634 u40 40) u104 104),Z1461,Z1461⟩,⟨Z2560,Z7494,Z2560,Z2560⟩,Z3718⟩,⟨⟨(R u65 Z853 65),Z5492,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z6847,Z1757,Z1757⟩,⟨Z2695,(R (R Z7713 u40 40) u104 104),Z2695,Z2695⟩,Z4278⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23668 ok23668)
