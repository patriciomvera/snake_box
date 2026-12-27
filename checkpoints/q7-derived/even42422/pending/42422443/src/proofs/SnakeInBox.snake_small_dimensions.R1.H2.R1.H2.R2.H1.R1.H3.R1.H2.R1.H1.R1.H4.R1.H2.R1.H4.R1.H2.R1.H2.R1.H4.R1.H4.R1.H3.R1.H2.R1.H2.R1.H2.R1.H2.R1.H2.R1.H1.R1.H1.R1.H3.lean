import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s27224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 734172510832263184) (lf 1062960569982353482) (lf 57349)) (node (lf 88859811120685952419553314) (lf 1080949679992864796) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102158438020456222141603906) (lf 1098953083654496264) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 846751500763168776) (lf 16577880243) (lf 16577880243))) (node (node (lf 6198790635083801870468) (lf 136352529055840) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583834153) (lf 1116992774689718326) (lf 7583834153) (lf 7583834153)) (node (lf 8120885273) (lf 122606686879780) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658419772) (lf 1062963868517138444) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7748434236364146507923) (lf 1134986279256850448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 8855301948771138011194) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 1004418177033715754) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 891803990382395428) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569877) (lf 963853889584152600) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736546106338197510) (lf 138555109113976) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 1062958376529264710) (lf 15772246187) (lf 15772246187)) (node (lf 3342667) (lf 936839988132839462) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 864774695835664408) (lf 1204363) (lf 1204363)) (node (lf 2751782921) (lf 6862972514117985091624) (lf 2751782921) (lf 2751782921)) (node (lf 8929206032956583854226) (lf 108864469516300) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 846751502910849032) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 909820593553129611) (lf 7822176171160722800656) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1548467) (lf 1409120) (lf 1548467) (lf 1548467)) (node (lf 1126021967331868874) (lf 122609505796132) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1007735) (lf 1062930883167944724) (lf 1007735) (lf 1007735))) (node (node (lf 86321931657349) (lf 7895963151853741735960) (lf 86321931657349) (lf 86321931657349)) (node (lf 139100906021037) (lf 117660629778496) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638241477) (lf 1062972119552196658) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 882808885621522468) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 7895963154052764991516) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 1117009263874277460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 1062972121162809418) (lf 16980484325) (lf 16980484325)) (node (lf 3539291) (lf 8560199070791429079082) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221568645) (lf 1080956280485314600) (lf 13221568645) (lf 13221568645)) (node (lf 96218878664843) (lf 864783493874843688) (lf 96218878664843) (lf 96218878664843)) (node (lf 7852433477) (lf 129749620613132) (lf 7852433477) (lf 7852433477)) (node (lf 16577880279) (lf 81370034634764) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 95667175669776) (lf 11745222795) (lf 11745222795)) (node (lf 12282290327) (lf 136350985551968) (lf 12282290327) (lf 12282290327)) (node (lf 12839366271999406669852) (lf 860285396503117862) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1958111) (lf 7453331363877431509012) (lf 1958111) (lf 1958111))) (node (node (lf 12282175639) (lf 1135001674298916888) (lf 12282175639) (lf 12282175639)) (node (lf 516143) (lf 981890278326222912) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 891820484734795844) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 1062958370958917668) (lf 3244337) (lf 3244337))) (node (node (lf 2214830105) (lf 102265050841116) (lf 2214830105) (lf 2214830105)) (node (lf 15839346884) (lf 1135039055815114848) (lf 15839346884) (lf 15839346884)) (node (lf 16040911023) (lf 122609640112210) (lf 16040911023) (lf 16040911023)) (node (lf 3342691) (lf 7748515319844572790844) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208417415) (lf 1335392) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 8855401018067335692328) (lf 1433647) (lf 1433647)) (node (lf 134154714382484) (lf 1004410478975811604) (lf 134154714382484) (lf 134154714382484)) (node (lf 16980599027) (lf 1098976173398310924) (lf 16980599027) (lf 16980599027))) (node (node (lf 114359947894926) (lf 117657408552976) (lf 114359947894926) (lf 114359947894926)) (node (lf 12953395353) (lf 8855364992568851546158) (lf 12953395353) (lf 12953395353)) (node (lf 942181) (lf 1062954526560845862) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 7748569341049868779540) (lf 17249050817) (lf 17249050817))) (node (node (lf 3959660571) (lf 9298023787849274884120) (lf 3959660571) (lf 3959660571)) (node (lf 1728707) (lf 136353669906516) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 1062957277017636932) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178821) (lf 1099005860212703268) (lf 3178821) (lf 3178821))) (node (node (lf 864779649611399312) (lf 131951865233436) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1712209) (lf 882780300131205128) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014928) (lf 1099005867393450088) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3228021) (lf 8707908141265799938108) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 548869) (lf 837759150552727568) (lf 9002956978249003581520) (lf 548869)) (node (lf 127005338443943) (lf 9298275991627431346204) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410953392339) (lf 12818087948) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 1044909887320260616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 756688309946753158) (lf 7084234350616960499728) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1369155862459121680) (lf 1116994973712973882) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 8120967193) (lf 122607492284452) (lf 8120967193) (lf 8120967193)) (node (lf 139105067245805) (lf 129749620588556) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182728842672787832836) (lf 6862891440528599253016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 136351925076026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 1062942977796333610) (lf 7315726437) (lf 7315726437)) (node (lf 3260685) (lf 1044926379994693668) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663781805736280076) (lf 981868288093667352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486173319) (lf 1117005965339394126) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441600868458) (lf 1099000917913403462) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3211601) (lf 9002956955159259398182) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 107212585041944) (lf 1089541) (lf 1089541)) (node (lf 7046766629) (lf 7895990182247599030312) (lf 7046766629) (lf 7046766629)) (node (lf 5704933445) (lf 122609103093772) (lf 5704933445) (lf 5704933445)) (node (lf 16712114389) (lf 8707800026287440527368) (lf 16712114389) (lf 16712114389))) (node (node (lf 1206980094371930122) (lf 9150341744470226436112) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 16443138197) (lf 113261241172046) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956382669815962) (lf 6376095780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 7674593213570546450452) (lf 2105595) (lf 2105595))) (node (node (lf 117108257235077) (lf 783720903363379224) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980123837) (lf 136352327729216) (lf 16980123837) (lf 16980123837)) (node (lf 1099008067021611204) (lf 882808887433527356) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178789) (lf 945859281344233508) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 783720903631814684) (lf 1826977) (lf 1826977)) (node (lf 15772377291) (lf 981902372954128470) (lf 15772377291) (lf 15772377291)) (node (lf 9298240007368016167084) (lf 1004418179583852624) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3293533) (lf 7231970451485188653106) (lf 3293533) (lf 3293533)))) (node (node (node (lf 2617319431) (lf 11544060000) (lf 2617319431) (lf 2617319431)) (node (lf 102816082649227) (lf 116559507521576) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 105013292859412) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 103358119837708) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892968591) (lf 9150368766067990708240) (lf 13892968591) (lf 13892968591)) (node (lf 1499305) (lf 819750796135940142) (lf 1499305) (lf 1499305)) (node (lf 778331) (lf 882796792805621798) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 8560136008302017871892) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429905047) (lf 7895990173451506008088) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 9298239982621621616704) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 1004413780731969604) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506487) (lf 1098989367538040868) (lf 3506487) (lf 3506487))) (node (node (lf 2214797329) (lf 9150422815860589019164) (lf 2214797329) (lf 2214797329)) (node (lf 61028197556295) (lf 127558314950719) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211049) (lf 1099000918718709842) (lf 7584211049) (lf 7584211049)) (node (lf 3309929) (lf 7674737350748855124028) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13745036271623) (lf 16644595832) (lf 13745036271623) (lf 13745036271623)) (node (lf 855780147877691534) (lf 1080956277062631464) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839052823) (lf 936830092729516052) (lf 5839052823) (lf 5839052823)) (node (lf 16846315739) (lf 936852081955274764) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 136349106503696) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 1116988373153349678) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 1099000915765919782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344281792) (lf 9002947938064399990804) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12550643867) (lf 119856968712216) (lf 12550643867) (lf 12550643867)) (node (lf 1459221259480481796) (lf 131955757547606) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 1098986069003329604) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 9002812839971183280166) (lf 3293509) (lf 3293509))) (node (node (lf 417827) (lf 927827291588378652) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 909832137216704520) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731804368) (lf 74769206706184) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3252619) (lf 7748569367438147846212) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89619862126608) (lf 8707908152260916215888) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 864785697729937448) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410819158163) (lf 122606686879756) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724918087124272316500) (lf 7674593206973476683784) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5033271307) (lf 774704907478597648) (lf 5033271307) (lf 5033271307)) (node (lf 11289920813158002606098) (lf 105564659777600) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1549304248956256280) (lf 108864469516324) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 139104664527037) (lf 765693303332306964) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10182981046450943836164) (lf 8043483061248158040088) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723570860061) (lf 963872581281824826) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 1004410480989077554) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 909820588183601188) (lf 3195157) (lf 3195157))) (node (node (lf 846764701413228692) (lf 1116976278525444120) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1035945575395639430) (lf 8855401042256591503444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057873069) (lf 1004418179181199434) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162451) (lf 9003056034351061729318) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630585349) (lf 1135014318951071772) (lf 4630585349) (lf 4630585349)) (node (lf 15637749927) (lf 100066832859176) (lf 15637749927) (lf 15637749927)) (node (lf 64327672045651) (lf 115455096930316) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443547861) (lf 8707908112678497615880) (lf 16443547861) (lf 16443547861))) (node (node (lf 3154255887) (lf 927836090902626320) (lf 3154255887) (lf 3154255887)) (node (lf 16443220117) (lf 1080980470345105492) (lf 16443220117) (lf 16443220117)) (node (lf 68725718605909) (lf 127558314950692) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 9002758786880050085908) (lf 2105535) (lf 2105535))) (node (node (lf 14295474325) (lf 11543969816) (lf 14295474325) (lf 14295474325)) (node (lf 12684992669) (lf 9298086860234290741312) (lf 12684992669) (lf 12684992669)) (node (lf 6912794663) (lf 936852082962071612) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 909834881834975268) (lf 3309861) (lf 3309861))) (node (node (lf 1826971) (lf 981879287236476956) (lf 1826971) (lf 1826971)) (node (lf 14027415749) (lf 1117010363385905238) (lf 14027415749) (lf 14027415749)) (node (lf 7449731119) (lf 1044949469739343952) (lf 7449731119) (lf 7449731119)) (node (lf 3408225) (lf 9002902918560800620594) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764917767) (lf 136352529481848) (lf 4764917767) (lf 4764917767)) (node (lf 8633913990596238000266) (lf 136350717116456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 117112149942421) (lf 1004393986301149204) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130793) (lf 127550328438796) (lf 16712130793) (lf 16712130793))) (node (node (lf 44531361882121) (lf 102264245534736) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953510041) (lf 864786792409727022) (lf 12953510041) (lf 12953510041)) (node (lf 1827031) (lf 1004413778718703654) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 7674728321559367811092) (lf 8658034801) (lf 8658034801))) (node (node (lf 84122774184073) (lf 7084387477402337886232) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151776) (lf 119860592590926) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196222757368004648) (lf 945863680263340100) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522875) (lf 1062963868517138468) (lf 3522875) (lf 3522875))) (node (node (lf 6509830161) (lf 864776896805077020) (lf 6509830161) (lf 6509830161)) (node (lf 114912858300615) (lf 105012487553032) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584161873) (lf 129749620613212) (lf 7584161873) (lf 7584161873)) (node (lf 3260781) (lf 7748569363040101335100) (lf 3260781) (lf 3260781)))) (node (node (node (lf 9740061028098951421958) (lf 116561319559252) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8781505959233624260750) (lf 837765199745728558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951382) (lf 81370236551188) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 1062952873400696844) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 8043735258429244735504) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 864791190456238134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 891817740988891178) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 1098959680724238356) (lf 3260675) (lf 3260675))) (node (node (lf 12550627467) (lf 138548666662936) (lf 12550627467) (lf 12550627467)) (node (lf 14295801989) (lf 131956025983066) (lf 14295801989) (lf 14295801989)) (node (lf 16040960235) (lf 1004413780866187334) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 8560136018197622521894) (lf 3227975) (lf 3227975))) (node (node (lf 1315073083908046852) (lf 8855392004271011168284) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12396716473473078771728) (lf 1004417075240370184) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7852679219) (lf 1098953083653816328) (lf 7852679219) (lf 7852679219)) (node (lf 3375485) (lf 9002956971651933814852) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 107213927677976) (lf 9003056058540317540434) (lf 1335429)) (node (lf 1384489) (lf 94569275064360) (lf 1384489) (lf 1384489)) (node (lf 133605092909203) (lf 103360468844556) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114419) (lf 7453250292487068925960) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624270987) (lf 774711504548462608) (lf 13624270987) (lf 13624270987)) (node (lf 16308986035) (lf 13825835086) (lf 16308986035) (lf 16308986035)) (node (lf 51133398212635) (lf 111057050353700) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606910140) (lf 936830091722522644) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 117108257235091) (lf 774711505085333528) (lf 117108257235091) (lf 117108257235091)) (node (lf 139101174472891) (lf 1135009369001033786) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 1004417078058942514) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 936846584397053988) (lf 3326229) (lf 3326229))) (node (node (lf 778273) (lf 774711505353768988) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 8855419056655101018196) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132507057823917) (lf 1044946171204460618) (lf 132507057823917) (lf 132507057823917)) (node (lf 3227993) (lf 7305793452179133595690) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2483200005) (lf 864783498371137576) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 837761896110571560) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 127556167467020) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 846758097832804364) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 1116987275252531216) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 119858310938714) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555767837) (lf 134153237332004) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056383) (lf 9002776801278559600660) (lf 2056383) (lf 2056383))) (node (node (lf 3691192343) (lf 981879286968041496) (lf 3691192343) (lf 3691192343)) (node (lf 9298023808194401632412) (lf 9298113881832055013440) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15638257831) (lf 1044938474623066172) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 1062957271447273508) (lf 3309863) (lf 3309863))) (node (node (lf 1564815) (lf 7084333436405832597532) (lf 1564815) (lf 1564815)) (node (lf 129756332376260) (lf 1117012562409160794) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175194287) (lf 1062972121565462608) (lf 16175194287) (lf 16175194287)) (node (lf 3539297) (lf 1098976173398655026) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208302727) (lf 105564055797824) (lf 11208302727) (lf 11208302727)) (node (lf 129754989961386) (lf 954855486422417448) (lf 129754989961386) (lf 129754989961386)) (node (lf 117112082825364) (lf 846758100181942292) (lf 117112082825364) (lf 117112082825364)) (node (lf 1153058410315284712) (lf 1044926379994693644) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 114909770817673) (lf 864770299735310352) (lf 114909770817673) (lf 114909770817673)) (node (lf 2040001) (lf 11677728814) (lf 2040001) (lf 2040001)) (node (lf 6510321697) (lf 1004418176765280294) (lf 6510321697) (lf 6510321697)) (node (lf 8657969217) (lf 9002893894868871446548) (lf 8657969217) (lf 8657969217))) (node (node (lf 10268876937) (lf 7600923333064909127704) (lf 10268876937) (lf 10268876937)) (node (lf 680003) (lf 117661971955796) (lf 680003) (lf 680003)) (node (lf 132506789388457) (lf 122608700588100) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440961) (lf 127550328897572) (lf 3440961) (lf 3440961))) (node (node (lf 12953329821) (lf 116558702215196) (lf 12953329821) (lf 12953329821)) (node (lf 8191291231262545068174) (lf 1004393985495842824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347177) (lf 1062977068226936936) (lf 141303419347177) (lf 141303419347177)) (node (lf 3457393) (lf 9002947960054632546364) (lf 3457393) (lf 3457393)))) (node (node (node (lf 92919001325703) (lf 117660831187030) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362461201) (lf 1080959579624177710) (lf 4362461201) (lf 4362461201)) (node (lf 8120885333) (lf 1062930883168428052) (lf 8120885333) (lf 8120885333)) (node (lf 68727329366077) (lf 1098986069003108364) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 9150548910053085855760) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393259) (lf 105565599039546) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892547) (lf 1004413778987139114) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 765703198936973348) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 954846690329395224) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 16643981408) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943819) (lf 122608834805830) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 9002893904764476096550) (lf 3162443) (lf 3162443))) (node (node (lf 1315106069256880132) (lf 9298122869240100470812) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16174948497) (lf 1044940126038065160) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 7674512142180183867400) (lf 16846332147) (lf 16846332147)) (node (lf 3359103) (lf 9003056050843736145988) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 90117) (lf 756694357259911184) (lf 8707908148962381332554) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1116978477548699676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102157552558725185994768402) (lf 1099000913752653832) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 882780298319003656) (lf 16846315731) (lf 16846315731))) (node (node (lf 684626317392527492) (lf 138551552344160) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7583637521) (lf 864793394579767354) (lf 7583637521) (lf 7583637521)) (node (lf 8120967253) (lf 105014769303588) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658288700) (lf 1098992666072973324) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 9150666003643397701648) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 9150449853951027707962) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 122606955757610) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 909818389160312868) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569869) (lf 8855401009271242670104) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504384708614) (lf 954876377143345230) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 1062958370959122502) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 8560226090190170095654) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597579) (lf 10939990040) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 7084333443002902364200) (lf 7046766631) (lf 7046766631)) (node (lf 8929206034056095482002) (lf 122608834625548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 8560136001704948105224) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887580933094851559428) (lf 7895963147455695224848) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466517) (lf 16107536496) (lf 1466517) (lf 1466517)) (node (lf 999919527894007962) (lf 122609640030244) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1007727) (lf 1098959680723779604) (lf 1007727) (lf 1007727))) (node (node (lf 10537345173) (lf 756688306724732952) (lf 10537345173) (lf 10537345173)) (node (lf 139100906021021) (lf 119859653066816) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443613413) (lf 1098983324385181746) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 891816085010481188) (lf 3408159) (lf 3408159))) (node (node (lf 1319063) (lf 8043537106642709839900) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 1135023662652194900) (lf 14698537163) (lf 14698537163)) (node (lf 139104127590573) (lf 1098989367538212938) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178845) (lf 8707773023381373927466) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221666949) (lf 105564660326464) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 8855301938875533361192) (lf 129204361732267) (lf 129204361732267)) (node (lf 5704818709) (lf 129757338238988) (lf 5704818709) (lf 5704818709)) (node (lf 16577781975) (lf 1062930883167813644) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 7822203192758487072784) (lf 13892706443) (lf 13892706443)) (node (lf 16577388711) (lf 138550008840288) (lf 16577388711) (lf 16577388711)) (node (lf 12839492374438441861148) (lf 1004400584578973734) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958079) (lf 7674692292762348781588) (lf 1958079) (lf 1958079))) (node (node (lf 14429659287) (lf 6862972505321892069400) (lf 14429659287) (lf 14429659287)) (node (lf 1581247) (lf 1080969471202164800) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 1004411581708681284) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 1098987168514752548) (lf 3162419) (lf 3162419))) (node (node (lf 2214830097) (lf 7822257242551085383708) (lf 2214830097) (lf 2214830097)) (node (lf 15839396036) (lf 1135043453861691488) (lf 15839396036) (lf 15839396036)) (node (lf 16040714415) (lf 1044957723190165586) (lf 16040714415) (lf 16040714415)) (node (lf 3178857) (lf 882808887232200764) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 1597536) (lf 13356032135) (lf 13356032135)) (node (lf 3154468903) (lf 9298122875837170237480) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 1004411578487455764) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 882808885621522444) (lf 16980599019) (lf 16980599019))) (node (node (lf 936836693155233928) (lf 119856431841296) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16711688361) (lf 963865984212058158) (lf 16711688361) (lf 16711688361)) (node (lf 876647) (lf 1062972118746890278) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 936830092528189460) (lf 17249018097) (lf 17249018097))) (node (node (lf 6107144219) (lf 113259898847256) (lf 6107144219) (lf 6107144219)) (node (lf 1613893) (lf 138552693194836) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425576) (lf 1062957271447494724) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195205) (lf 1099008059235991588) (lf 3195205) (lf 3195205))) (node (node (lf 303139) (lf 136349911810076) (lf 303139) (lf 303139)) (node (lf 62128917192783) (lf 1004410478170505224) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837160) (lf 1099008059235991647) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3277173) (lf 891820484533469252) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 90119) (lf 864780748316999696) (lf 1044949469739319376) (lf 90119)) (node (lf 127005875364007) (lf 783720904437121064) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605092925651) (lf 6375637004) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 1062924286098178056) (lf 2007157) (lf 2007157))) (node (node (lf 756688309946753156) (lf 83572547584016) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1369155863667081232) (lf 1135009372222488634) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 1549304248956272724) (lf 107764957872164) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 139105067180221) (lf 134148203970572) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 83418980732527781374738436) (lf 7084252369413516525592) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 1062972119015325738) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 1062940778772611108) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638229) (lf 9150566928849641881624) (lf 103914654638229) (lf 103914654638229)) (node (lf 1035945575865442498) (lf 1135020364117311566) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1639378441399517284) (lf 936859779543466058) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244369) (lf 1044926379995136038) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 1116999920173121560) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 783718700582027304) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852433491) (lf 114362027737100) (lf 7852433491) (lf 7852433491)) (node (lf 139104664461525) (lf 9002947931467330224136) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1206980094170578948) (lf 783720902826508304) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1548437) (lf 1080977171810222158) (lf 1548437) (lf 1548437)) (node (lf 53332555817045) (lf 14966030372) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 7748380189865518874644) (lf 2105591) (lf 2105591))) (node (node (lf 14295441557) (lf 819749700382408728) (lf 14295441557) (lf 14295441557)) (node (lf 106115557073053) (lf 138551351017536) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892455) (lf 1004410481660166204) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 103360267517988) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 864785696924631068) (lf 1269911) (lf 1269911)) (node (lf 14698504331) (lf 9150566962934502342742) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 114355585384528) (lf 1957999) (lf 1957999)) (node (lf 3342685) (lf 7674692309255023198258) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4764803079) (lf 13087637600) (lf 4764803079) (lf 4764803079)) (node (lf 129205167055019) (lf 117659019165736) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 81370236092436) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 108856349065228) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 7084369458605781860368) (lf 1187857) (lf 1187857)) (node (lf 1499289) (lf 837765194645454894) (lf 1499289) (lf 1499289)) (node (lf 778327) (lf 1004410480183771174) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 8707709960891962720276) (lf 8658067569) (lf 8658067569))) (node (node (lf 7896026202252887867526) (lf 783709904489005080) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581121) (lf 9298276011418640646208) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044900) (lf 936856487451033668) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522871) (lf 945870276460675108) (lf 3522871) (lf 3522871))) (node (node (lf 4362346521) (lf 105563585773596) (lf 4362346521) (lf 4362346521)) (node (lf 43435743043599) (lf 129755190755423) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722695761) (lf 127556167467100) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178861) (lf 7674755365147364638780) (lf 3178861) (lf 3178861)))) (node (node (node (lf 79790579942186610048679940) (lf 113260637192270) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176664260774) (lf 1116985074618466344) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 1004417076045676564) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 945859281344233484) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 138548129792016) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 1135002771931267118) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1004400584847409194) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 9002956945263654748180) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 10201333784) (lf 14698127515) (lf 14698127515)) (node (lf 11953940565910645915652) (lf 136353804124246) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 1099000917779185732) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 7231970444888118886438) (lf 3342661) (lf 3342661))) (node (node (lf 1368227) (lf 9150512887853136592924) (lf 1368227) (lf 1368227)) (node (lf 1513271053890756686) (lf 909801897895477256) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011597586640) (lf 846751500762972168) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3449251) (lf 9002947964452679057476) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 1080953530431176720) (lf 9003056057440805912656) (lf 1106053)) (node (lf 8486285992611741450374) (lf 11544100904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133604958691475) (lf 105014769303564) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936101522781798484) (lf 747672311108517896) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2885804043) (lf 85771570872336) (lf 2885804043) (lf 2885804043)) (node (lf 11289920815357025861650) (lf 1080969475228827712) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 108858027065380) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975724) (lf 846758097832935444) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182981046451145187332) (lf 702645111196188696) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723839311901) (lf 9150566947541339553850) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 1004411580500721714) (lf 7315693637) (lf 7315693637)) (node (lf 3227925) (lf 1098971775351734308) (lf 3227925) (lf 3227925))) (node (node (lf 103364831715482) (lf 1134990677303361560) (lf 103364831715482) (lf 103364831715482)) (node (lf 8486466157489704943750) (lf 9150548947436481200212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484331) (lf 111057050501194) (lf 16980484331) (lf 16980484331)) (node (lf 3227987) (lf 9002812842170206535722) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1409392645) (lf 94569275613224) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 819747497601056808) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995624981) (lf 122609640030220) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298276040563618513108) (lf 9003056017858387312648) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5301739535) (lf 954857688666898448) (lf 5301739535) (lf 5301739535)) (node (lf 134153036513428) (lf 1117009267364134996) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398294557) (lf 129755190755364) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 6936741465019331723284) (lf 2056439) (lf 2056439))) (node (node (lf 14295408773) (lf 927836091439497240) (lf 14295408773) (lf 14295408773)) (node (lf 16980091053) (lf 7896161332227578953792) (lf 16980091053) (lf 16980091053)) (node (lf 16040927463) (lf 1004418178241675324) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 945863679390810148) (lf 3326245) (lf 3326245))) (node (node (lf 1237135) (lf 94568469757980) (lf 1237135) (lf 1237135)) (node (lf 15906513099) (lf 1135024762163822678) (lf 15906513099) (lf 15906513099)) (node (lf 16175194347) (lf 1044957723055947856) (lf 16175194347) (lf 16175194347)) (node (lf 3473761) (lf 9002920932959310135346) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4765048839) (lf 11678277678) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 138549740404776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470319253) (lf 1004396185324437524) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249018101) (lf 129749620129804) (lf 17249018101) (lf 17249018101))) (node (node (lf 5435957261) (lf 837748701971038224) (lf 5435957261) (lf 5435957261)) (node (lf 16711606425) (lf 8855301942174068244526) (lf 16711606425) (lf 16711606425)) (node (lf 1827023) (lf 936853736994242598) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 7748515297854340235284) (lf 8658034785) (lf 8658034785))) (node (node (lf 10268893321) (lf 102264782405656) (lf 10268893321) (lf 10268893321)) (node (lf 565315) (lf 13825212494) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 1004418178778546244) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 1098992666072973348) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 8855301932278463594524) (lf 6510092321) (lf 6510092321)) (node (lf 114912858267791) (lf 74773166325768) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991999184976) (lf 129757338239068) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3309933) (lf 936852082760745020) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9740061028098951421956) (lf 1117009263874179107) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 4362461225) (lf 864786797510000686) (lf 4362461225) (lf 4362461225)) (node (lf 1108007568553853078) (lf 122605479362580) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 909834881834975244) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 9298113855443775946768) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 8855301946572114755638) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 1004411579963850794) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 8707908119275567382548) (lf 3285391) (lf 3285391))) (node (node (lf 14698111115) (lf 927825092565123096) (lf 14698111115) (lf 14698111115)) (node (lf 15369543813) (lf 136354072559706) (lf 15369543813) (lf 15369543813)) (node (lf 16846266603) (lf 1004417079401119814) (lf 16846266603) (lf 16846266603)) (node (lf 3260743) (lf 9002857875967457067046) (lf 3260743) (lf 3260743))) (node (node (lf 1315106069458231330) (lf 9298113862040845713436) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 16174948559) (lf 1004418174752014344) (lf 16174948559) (lf 16174948559)) (node (lf 8255332403) (lf 666607514057605128) (lf 8255332403) (lf 8255332403)) (node (lf 3391869) (lf 1044942872669552708) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 783709901133471768) (lf 1062977062656868444) (lf 1138823)) (node (lf 2751782949) (lf 1080958479844114472) (lf 2751782949) (lf 2751782949)) (node (lf 8929206034056162730178) (lf 107764957872140) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 7674647250169005228040) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11476885643) (lf 6420223621556246741008) (lf 11476885643) (lf 11476885643)) (node (lf 16308920467) (lf 14228488276) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357961242) (lf 122609103093796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703804) (lf 945837291111481364) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10537312403) (lf 6420223625954293252120) (lf 10537312403) (lf 10537312403)) (node (lf 12685107373) (lf 9298239979323086733370) (lf 12685107373) (lf 12685107373)) (node (lf 6778560549) (lf 1004418177570586674) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 97862709297188) (lf 3391773) (lf 3391773))) (node (node (lf 221199) (lf 7084306414808068325404) (lf 221199) (lf 221199)) (node (lf 12175256455500754599946) (lf 9150566961834990714964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 1044957722653294666) (lf 16980517101) (lf 16980517101)) (node (lf 3277145) (lf 7453367404769078444074) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 864783491928686632) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 105564391079976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241820741) (lf 127550328922124) (lf 6241820741) (lf 6241820741)) (node (lf 16712130803) (lf 882786895388639244) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956871) (lf 1135001673762045968) (lf 9731956871) (lf 9731956871)) (node (lf 11437512784544503578646) (lf 1080983768879988826) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725987057693) (lf 134148203995172) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 9002812830075578630164) (lf 2023663) (lf 2023663))) (node (node (lf 5838921751) (lf 94568201322520) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 963875879816708160) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 1044957721713770556) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 1098986069003108388) (lf 3162411) (lf 3162411))) (node (node (lf 1826959) (lf 783712103512260636) (lf 1826959) (lf 1826959)) (node (lf 13960298692) (lf 1135026961187078234) (lf 13960298692) (lf 13960298692)) (node (lf 16040943823) (lf 1098992666073096272) (lf 16040943823) (lf 16040943823)) (node (lf 3162467) (lf 9003056040948131495986) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (node (lf 15839109290) (lf 9150539916047970631720) (lf 15839109290) (lf 15839109290)) (node (lf 134154714497172) (lf 1004406080929234964) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056315) (lf 1062940778772611084) (lf 2056315) (lf 2056315))) (node (node (lf 87970662170760) (lf 8855301925681393827856) (lf 87970662170760) (lf 87970662170760)) (node (lf 1384601) (lf 131953073193006) (lf 1384601) (lf 1384601)) (node (lf 106390194929471084095471648) (lf 105014501277734) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657838145) (lf 7674737328758622568468) (lf 8657838145) (lf 8657838145))) (node (node (lf 10805780617) (lf 7896071238244798824472) (lf 10805780617) (lf 10805780617)) (node (lf 1614019) (lf 119860995244116) (lf 1614019) (lf 1614019)) (node (lf 136905372803241) (lf 1044942878508122180) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506497) (lf 129749620588580) (lf 3506497) (lf 3506497))) (node (node (lf 10805780625) (lf 117658213859356) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092566125297806) (lf 860280996443275272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057856721) (lf 1062977062656868447) (lf 132507057856721) (lf 132507057856721)) (node (lf 3482023) (lf 1044938474623041596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 84122371432581) (lf 119859854442586) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583834159) (lf 1116988376643207214) (lf 7583834159) (lf 7583834159)) (node (lf 5839167513) (lf 1062972117538930708) (lf 5839167513) (lf 5839167513)) (node (lf 68727329235005) (lf 108857825738764) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013756563) (lf 981863890047156240) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 7600923351756606799930) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 936853737262678058) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 801731996492808228) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 8855392002071987912728) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834057990151) (lf 16912449632) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 1044943978019749958) (lf 16040943787) (lf 16040943787)) (node (lf 3195211) (lf 7674737338654227218470) (lf 3195211) (lf 3195211))) (node (node (lf 1368103) (lf 981870487116922908) (lf 1368103) (lf 1368103)) (node (lf 131955422773392) (lf 1044909887320743944) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662547) (lf 8707529810309797806088) (lf 16443662547) (lf 16443662547)) (node (lf 3383707) (lf 9003074065242245660740) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 94568939913232) (lf 8560235120479169036368) (lf 155653)) (node (lf 100617059377319) (lf 1134992876326617116) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438002440724053245970) (lf 81370235961356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 936823494652755976) (lf 16846315699) (lf 16846315699))) (node (node (lf 756683911430455428) (lf 6198790635077291409424) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583834129) (lf 12483657786) (lf 7583834129) (lf 7583834129)) (node (lf 6510256153) (lf 122606955348004) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672121417788) (lf 1098993765584617484) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46730922074131) (lf 774704908015468568) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227824150620029082) (lf 12483035194) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 1044940128319766570) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 936839987327189028) (lf 3195149) (lf 3195149))) (node (node (lf 85835946946058649289785356) (lf 9150548914451132366872) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821735768159698950) (lf 9150548944137946316878) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 1062972120894373958) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490127) (lf 8707800042780114944038) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 95668786282536) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 111063492804620) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 8707773004689676255240) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9887580933094851559428) (lf 756683908678221840) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 2007219) (lf 16644407416) (lf 2007219) (lf 2007219)) (node (lf 1126021967331868826) (lf 6174531620) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1007711) (lf 6936723450620822208532) (lf 1007711) (lf 1007711))) (node (node (lf 117108525703317) (lf 8855193843688383250456) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953559213) (lf 12885688384) (lf 12953559213) (lf 12953559213)) (node (lf 15906676933) (lf 1099000916571226162) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 909830483788398628) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 756690505747988508) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 9298239993616737894484) (lf 15772278987) (lf 15772278987)) (node (lf 15906676909) (lf 1099000918181838922) (lf 15906676909) (lf 15906676909)) (node (lf 3244381) (lf 9002920928561263624234) (lf 3244381) (lf 3244381)))) (node (node (node (lf 107762072748165) (lf 1409187) (lf 107762072748165) (lf 107762072748165)) (node (lf 102815948431499) (lf 9298023796645367906344) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852433429) (lf 134148203995148) (lf 7852433429) (lf 7852433429)) (node (lf 16577781943) (lf 1098959680723648524) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 783705506442493968) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 1117024660526923888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 860290894061338662) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 7748479269057321205780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642899) (lf 95667712540696) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 1116998268757999680) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 909834889686761540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195187) (lf 1044946171204288548) (lf 3195187) (lf 3195187))) (node (node (lf 4362346525) (lf 837755299040804892) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 122608700391487) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 1062964968028889170) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211625) (lf 8560172059089269456956) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7305658333200028598407) (lf 16107462768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 981877084186689576) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151175) (lf 909808494965243924) (lf 5839151175) (lf 5839151175)) (node (lf 16980599003) (lf 891816085010481164) (lf 16980599003) (lf 16980599003))) (node (node (lf 114359947894920) (lf 9664462864) (lf 114359947894920) (lf 114359947894920)) (node (lf 16711688345) (lf 9150548926545760272430) (lf 16711688345) (lf 16711688345)) (node (lf 942183) (lf 1098983323579875366) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 8560226080294565445652) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361555) (lf 116558433779736) (lf 10537361555) (lf 10537361555)) (node (lf 1459221260487139394) (lf 119861129461846) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1117024664621465768) (lf 1062972120760156228) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3227973) (lf 7231889380094826070054) (lf 3227973) (lf 3227973))) (node (node (lf 319523) (lf 138548935098396) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 891817738707189768) (lf 53331750412305) (lf 53331750412305)) (node (lf 1085498367919587536) (lf 1099008066416705644) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3309941) (lf 9002902928456405270596) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 155655) (lf 10939924496) (lf 1062963868517236816) (lf 155655)) (node (lf 127005338427527) (lf 819749701456150568) (lf 127005338427527) (lf 127005338427527)) (node (lf 118211795902611) (lf 14965571596) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867093) (lf 6936723444023752441864) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1138699) (lf 684626314640162832) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 12886310976) (lf 1466419) (lf 1466419)) (node (lf 1549291054145634328) (lf 107758515421220) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304224719085) (lf 1062977062656868364) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981046451145187346) (lf 85772107743256) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35738222026781) (lf 927843784262795322) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 1099000916034355242) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 1098969576328445988) (lf 3326221) (lf 3326221))) (node (node (lf 846764701413228692) (lf 9298140881439586730008) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 963883583311200390) (lf 8043744303011894837332) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639378441600868452) (lf 1004417079669555274) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293521) (lf 1062940778773053478) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409359877) (lf 981891931620196380) (lf 1409359877) (lf 1409359877)) (node (lf 7046766601) (lf 8855220874082240544808) (lf 7046766601) (lf 7046766601)) (node (lf 5704933397) (lf 114355585286156) (lf 5704933397) (lf 5704933397)) (node (lf 16980549861) (lf 1044909887320719368) (lf 16980549861) (lf 16980549861))) (node (node (lf 1206980094371930116) (lf 864785696119324688) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 2007229) (lf 981901278542774356) (lf 2007229) (lf 2007229)) (node (lf 68725987057755) (lf 127556167467044) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 8560036929110215540756) (lf 2105583) (lf 2105583))) (node (node (lf 10537312389) (lf 837764098891923480) (lf 10537312389) (lf 10537312389)) (node (lf 139101174472877) (lf 927847082797678656) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047274567) (lf 1004411581171810364) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 1044938474622779428) (lf 3227941) (lf 3227941))) (node (node (lf 1269903) (lf 11544002588) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 9298140915524447191126) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 122609505894480) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 9002857882564526833714) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 131952939393136) (lf 2617368583) (lf 2617368583)) (node (lf 8633913991695816810658) (lf 11275075624) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135043605) (lf 122605478903828) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131113) (lf 114354578292748) (lf 8121131113) (lf 8121131113))) (node (node (lf 1140973581) (lf 100065222246416) (lf 1140973581) (lf 1140973581)) (node (lf 2039991) (lf 105564793733166) (lf 2039991) (lf 2039991)) (node (lf 778319) (lf 1004411579695415334) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 7305793440084505690132) (lf 8658067553) (lf 8658067553))) (node (node (lf 1253401) (lf 9150368770466037219352) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601568) (lf 116562057658446) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 108807751488355205487820840) (lf 936856481008582724) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359035) (lf 114355383959588) (lf 3359035) (lf 3359035))) (node (node (lf 6509830169) (lf 7600923335263932383260) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929465358) (lf 105012487356424) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194665) (lf 127550328922204) (lf 7584194665) (lf 7584194665)) (node (lf 3195245) (lf 909830484996472892) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9740061023700435124228) (lf 1080977171206242382) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1071961176664260750) (lf 1134999473396383784) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951430) (lf 945837291984273428) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 103360267517964) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 927820694518611984) (lf 5570453523) (lf 5570453523)) (node (lf 32439015923739) (lf 9150666020136072118318) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 882810541734133802) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 1044916484390486036) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 131951596797976) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 138552827412566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 909835989198389318) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 7674692302657953431590) (lf 3162439) (lf 3162439))) (node (node (lf 1400995) (lf 8043735265026314502172) (lf 1400995) (lf 1400995)) (node (lf 1513262256791076880) (lf 936853734980976648) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1990771) (lf 74772964802568) (lf 1990771) (lf 1990771)) (node (lf 3187075) (lf 945863680062013508) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 1134996725959720976) (lf 9003074071839315427408) (lf 1138821)) (node (lf 8486322021408760414342) (lf 927836092513239080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361377491) (lf 93464864047116) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250566740) (lf 8560036922513145774088) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5033517067) (lf 7822122127965194256400) (lf 5033517067) (lf 5033517067)) (node (lf 12550856883) (lf 1116998272247857216) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278219) (lf 122608834625572) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131196) (lf 882786895388770324) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86321931657363) (lf 9150287705672744402968) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953559227) (lf 1080966172667281466) (lf 12953559227) (lf 12953559227)) (node (lf 7315693605) (lf 1004413779524010034) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 846774590507466788) (lf 3277077) (lf 3277077))) (node (node (lf 103364630364308) (lf 9150666008041444212760) (lf 103364630364308) (lf 103364630364308)) (node (lf 1663051) (lf 9298122900026426048596) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 122609103241290) (lf 15906726061) (lf 15906726061)) (node (lf 3277139) (lf 7453331375972059414570) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483134469) (lf 783718705078321192) (lf 2483134469) (lf 2483134469)) (node (lf 15637749897) (lf 7084387486198430908456) (lf 15637749897) (lf 15637749897)) (node (lf 64327135158341) (lf 6376095756) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 9003074032256896827400) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723143) (lf 94567664451600) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 117659287683158) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 129749620613156) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 7453250299084138692628) (lf 2056431) (lf 2056431))) (node (node (lf 7822122132367603810436) (lf 954857689203769368) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16980091037) (lf 8043735284817523802176) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 103360469106748) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 107758314094628) (lf 3162407) (lf 3162407))) (node (node (lf 1564823) (lf 1135001674567352348) (lf 1564823) (lf 1564823)) (node (lf 15906463941) (lf 9150666042126304673878) (lf 15906463941) (lf 15906463941)) (node (lf 16175194343) (lf 1062963874087403600) (lf 16175194343) (lf 16175194343)) (node (lf 3490145) (lf 936846585202606130) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9597689991) (lf 107214866743354) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884139) (lf 927833888658145320) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704470204565) (lf 801722103908155412) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114409) (lf 134148203511820) (lf 16712114409) (lf 16712114409))) (node (node (lf 5435957257) (lf 105562780467216) (lf 5435957257) (lf 5435957257)) (node (lf 1581225) (lf 113261375242286) (lf 1581225) (lf 1581225)) (node (lf 6510321745) (lf 1004417077253636134) (lf 6510321745) (lf 6510321745)) (node (lf 8658034753) (lf 882786896999645204) (lf 8658034753) (lf 8658034753))) (node (node (lf 88520954912905) (lf 9297996766251510611992) (lf 88520954912905) (lf 88520954912905)) (node (lf 581699) (lf 131955220676686) (lf 581699) (lf 581699)) (node (lf 132506789404841) (lf 107764958068804) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375425) (lf 115454895603748) (lf 3375425) (lf 3375425))) (node (node (lf 10805813401) (lf 9150449837458353291292) (lf 10805813401) (lf 10805813401)) (node (lf 131405532717255) (lf 122604673597448) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107241) (lf 134148203995228) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342701) (lf 8560226102284798001212) (lf 3342701) (lf 3342701)))) (node (node (node (lf 84122371432583) (lf 1117009268907638868) (lf 84122371432583) (lf 84122371432583)) (node (lf 3154452497) (lf 11678351406) (lf 3154452497) (lf 3154452497)) (node (lf 9076798001593970114710) (lf 1044916484390510612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 945863679390810124) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 963849491537641488) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 12214599734) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 909832139498405930) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 9003056024455457079316) (lf 3293443) (lf 3293443))) (node (node (lf 14698373275) (lf 9150512885654113337368) (lf 14698373275) (lf 14698373275)) (node (lf 1026937276495052932) (lf 138553095848026) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 1004418178912763974) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 7748515307749944885286) (lf 3293511) (lf 3293511))) (node (node (lf 10773348921001831055364) (lf 8043744272225569259548) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027448465) (lf 74773166784520) (lf 14027448465) (lf 14027448465)) (node (lf 7718199347) (lf 6124985639985762959368) (lf 7718199347) (lf 7718199347)) (node (lf 3416479) (lf 1098986069003305028) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 783709902542848024) (lf 9003074085033454960744) (lf 1204359)) (node (lf 22542605918217) (lf 1116987276863143976) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043744303020015894674) (lf 107758515421196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549875) (lf 9002812823478508863496) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624369291) (lf 7084306408210998558736) (lf 13624369291) (lf 13624369291)) (node (lf 133603213598867) (lf 14362706006) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855819) (lf 114362027737124) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609204256956) (lf 81370034765844) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 117108525670547) (lf 92369177608216) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107357) (lf 9298276008120105762874) (lf 12685107357) (lf 12685107357)) (node (lf 15906709733) (lf 122607492628530) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 1044932977064558628) (lf 3490077) (lf 3490077))) (node (node (lf 778267) (lf 92369446043676) (lf 778267) (lf 778267)) (node (lf 12175328513094792527882) (lf 9298140914424935563348) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091565) (lf 1062960575552520266) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293529) (lf 7453376411968333201450) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4630814725) (lf 11275624488) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 7822284270745919422504) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852499029) (lf 127558314950668) (lf 7852499029) (lf 7852499029)) (node (lf 16712130791) (lf 936830091722391564) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745239183) (lf 6862972500923845558288) (lf 11745239183) (lf 11745239183)) (node (lf 11437512784544503480342) (lf 1135026964408533082) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 68725718556701) (lf 134155384815652) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 7231970434992514236436) (lf 2023647) (lf 2023647))) (node (node (lf 10268893331) (lf 1080958478770372632) (lf 10268893331) (lf 10268893331)) (node (lf 516155) (lf 8855401031261475225664) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 1062972120223285308) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 936857579513495588) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627507527822) (lf 8855220867485170778140) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129756332376260) (lf 9298276025712291807322) (lf 129756332376260) (lf 129756332376260)) (node (lf 16040943791) (lf 1099000918584492112) (lf 16040943791) (lf 16040943791)) (node (lf 3260771) (lf 9003074055346641010738) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208351879) (lf 14362632278) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961386) (lf 9298113868637915480104) (lf 129754989961386) (lf 129754989961386)) (node (lf 1098995421161226388) (lf 882810540257738772) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615707) (lf 1098969576328445964) (lf 8389615707) (lf 8389615707))) (node (node (lf 936836693155233928) (lf 113259361976336) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 2039977) (lf 136351119769646) (lf 2039977) (lf 2039977)) (node (lf 843877) (lf 122606687322150) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 8707754996888236507156) (lf 17249050873) (lf 17249050873))) (node (node (lf 720660063086346376) (lf 864774697781821464) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630403) (lf 14227865684) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 1044942872669577284) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522881) (lf 134148203970596) (lf 3522881) (lf 3522881))) (node (node (lf 12953329817) (lf 119857237147676) (lf 12953329817) (lf 12953329817)) (node (lf 8781650092566125265038) (lf 1004406080123928584) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347153) (lf 1062977070374420584) (lf 141303419347153) (lf 141303419347153)) (node (lf 3178869) (lf 1062952873400959036) (lf 3178869) (lf 3178869)))) (node (node (node (lf 92918464454789) (lf 1135026965952036954) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583686673) (lf 1135002775152721966) (lf 7583686673) (lf 7583686673)) (node (lf 8120967255) (lf 1099000914557960212) (lf 8120967255) (lf 8120967255)) (node (lf 68726792364093) (lf 114355383959564) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 1080943082923098128) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 7822284280641524072506) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 936842187357421610) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 846767993437601828) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 9150539907251877609496) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 136355548954736) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 1044943972181205062) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 8560199068592405823526) (lf 3244363) (lf 3244363))) (node (node (lf 30239724216359) (lf 9150566931048665137180) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 1044957718224109576) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 9002677715489687502856) (lf 16443662515) (lf 16443662515)) (node (lf 3506559) (lf 9002947965552190685254) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 286725) (lf 819744752043212816) (lf 8707809073069113884752) (lf 286725)) (node (lf 96218610196615) (lf 9298239962830412316700) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020455122562727954) (lf 122605478772748) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 74772964999176) (lf 16309182643) (lf 16309182643))) (node (node (lf 756688309476966532) (lf 774702708455309328) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369129474180055056) (lf 102266124894266) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 8120868889) (lf 105015306240036) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792886373586534460) (lf 127550328897548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46731190542357) (lf 6420169582758764707864) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 131953878499386) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1044957720505810986) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 91265639432228) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280084) (lf 9298122867041077215256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 1080977167783559246) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639371844329750628) (lf 1098987168514957382) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3178833) (lf 9002947947960004640806) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 954870333587488792) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 7822203205952626606120) (lf 2751766537) (lf 2751766537)) (node (lf 6241820755) (lf 111057050353676) (lf 6241820755) (lf 6241820755)) (node (lf 16712114405) (lf 8560226073697495678984) (lf 16712114405) (lf 16712114405))) (node (node (lf 1206973497100812292) (lf 8855193839290336739344) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16443220147) (lf 16912842876) (lf 16443220147) (lf 16443220147)) (node (lf 1126021967331803290) (lf 12818546724) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 115457138689183988937637950) (lf 7231871355800711905300) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268876933) (lf 9297915701458217795608) (lf 10268876933) (lf 10268876933)) (node (lf 12953559197) (lf 131954281152576) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 882810542942093372) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 936852081955274788) (lf 3522847) (lf 3522847))) (node (node (lf 1564833) (lf 9297915703657241051164) (lf 1564833) (lf 1564833)) (node (lf 13893197963) (lf 9298276022413756923988) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 945870277333106768) (lf 16980484269) (lf 16980484269)) (node (lf 3277149) (lf 936842187156095018) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1105927) (lf 1597612) (lf 1105927) (lf 1105927)) (node (lf 129205167038635) (lf 113260972589096) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045637) (lf 134155384815628) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 91262015537164) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 8855220860888101011472) (lf 13892706439) (lf 13892706439)) (node (lf 1581239) (lf 1135043457082949752) (lf 1581239) (lf 1581239)) (node (lf 794719) (lf 882810541465698342) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 846758099980615700) (lf 2105473) (lf 2105473))) (node (node (lf 14429642887) (lf 7600842268271616311320) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 1135012667535917120) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 909834883244310596) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 1062960569982205988) (lf 3424567) (lf 3424567))) (node (node (lf 6509830173) (lf 8855274910680699322396) (lf 6509830173) (lf 6509830173)) (node (lf 44535523139655) (lf 14966030399) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 1062972121699680338) (lf 1974385) (lf 1974385)) (node (lf 3260777) (lf 9002893916859104002108) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1122313) (lf 16644333688) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 9298140890235679752232) (lf 131403384971431) (lf 131403384971431)) (node (lf 7986667591) (lf 1004413777510744084) (lf 7986667591) (lf 7986667591)) (node (lf 16980598971) (lf 909830483788398604) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 131951059927056) (lf 1204243) (lf 1204243)) (node (lf 1116998272919339160) (lf 1080959575597514798) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 942187) (lf 1098969576328912934) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 8707800032884510294036) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537361547) (lf 117657945423896) (lf 10537361547) (lf 10537361547)) (node (lf 1459212463387459588) (lf 14362083414) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1117024664621449384) (lf 1098986074036666436) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3260741) (lf 7453250308979743342630) (lf 3260741) (lf 3260741))) (node (node (lf 352291) (lf 8043708243428550230044) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 1004411577682149384) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837136) (lf 666607512983797768) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3342709) (lf 909834883042984004) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 155659) (lf 927831143100301328) (lf 1098992666073071696) (lf 155659)) (node (lf 6715398561535624495238) (lf 837764099965665320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605361361107) (lf 105014500835340) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187077582389332) (lf 7231871349203642138632) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 2885787659) (lf 9150269686876188377104) (lf 2885787659) (lf 2885787659)) (node (lf 32439284424723) (lf 954868685662224448) (lf 32439284424723) (lf 32439284424723)) (node (lf 1549304248285167640) (lf 122608700391460) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 141304224653501) (lf 747678904554389524) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10182981044251920580612) (lf 7822122132363240767512) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311931) (lf 9298113878533520130106) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258149) (lf 882810542271004722) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 882798990016725028) (lf 3178773) (lf 3178773))) (node (node (lf 87971467575444) (lf 1080947480969609240) (lf 87971467575444) (lf 87971467575444)) (node (lf 1035941177349128326) (lf 963886874932985940) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177963) (lf 945866978798223434) (lf 16175177963) (lf 16175177963)) (node (lf 3342673) (lf 8707908129171172032550) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 107212853477404) (lf 2483101701) (lf 2483101701)) (node (lf 11342766217) (lf 9150368779262130241576) (lf 11342766217) (lf 11342766217)) (node (lf 51132995625029) (lf 122609505796108) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549845) (lf 1062924286098636808) (lf 16980549845) (lf 16980549845))) (node (node (lf 1171471) (lf 11543904272) (lf 1171471) (lf 1171471)) (node (lf 2007189) (lf 116559776055380) (lf 2007189) (lf 2007189)) (node (lf 53332555816989) (lf 127550328922148) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 8707610881700160389140) (lf 2105567) (lf 2105567))) (node (node (lf 117108525670533) (lf 864785696656195608) (lf 117108525670533) (lf 117108525670533)) (node (lf 139101174472861) (lf 8855365002464456196160) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274535) (lf 909830485197799484) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 1098981670956531748) (lf 3260709) (lf 3260709))) (node (node (lf 1564827) (lf 954857689472204828) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 1080981565830070358) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 1044949475577888848) (lf 7449927727) (lf 7449927727)) (node (lf 3375457) (lf 9002893911361545863218) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764852231) (lf 136350985904248) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 131952670539816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134704470319301) (lf 860278798225293332) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130805) (lf 6174310412) (lf 16712130805) (lf 16712130805))) (node (node (lf 1140957193) (lf 819734303461523472) (lf 1140957193) (lf 1140957193)) (node (lf 12953510057) (lf 7822284274044454305838) (lf 12953510057) (lf 12953510057)) (node (lf 1827035) (lf 909832139229970470) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 7453367392674450538516) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677893641) (lf 9297942723055982067736) (lf 1677893641) (lf 1677893641)) (node (lf 17248559293) (lf 117661569302606) (lf 17248559293) (lf 17248559293)) (node (lf 13282160193960349040680) (lf 1004417079266902084) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391803) (lf 1044949469739221028) (lf 3391803) (lf 3391803))) (node (node (lf 4362346513) (lf 7822284264148849655836) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644900102929432590) (lf 666607518017028104) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194641) (lf 127558314950748) (lf 7584194641) (lf 7584194641)) (node (lf 3244397) (lf 8560199080687033729084) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9740061028098481635332) (lf 963886881576763476) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176664227982) (lf 9150666016837537234984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999917328870719638) (lf 1004418175557320724) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 1044938474622779404) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 8855364976076177129488) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 105565330604086) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 1004410480452206634) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 1062930883168403476) (lf 3219847) (lf 3219847))) (node (node (lf 14698111123) (lf 136349643374616) (lf 14698111123) (lf 14698111123)) (node (lf 15369674949) (lf 14630518874) (lf 15369674949) (lf 15369674949)) (node (lf 7181262891) (lf 909835982755938374) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 846767995585265702) (lf 3211591) (lf 3211591))) (node (node (lf 1466531) (lf 954848889352650780) (lf 1466531) (lf 1466531)) (node (lf 1513271052884099088) (lf 936823495659749384) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7852679251) (lf 1062924286097981448) (lf 7852679251) (lf 7852679251)) (node (lf 3219847) (lf 8560235113882099269700) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 94568939978776) (lf 1098993765584699474) (lf 1204357)) (node (lf 8486322024707295297670) (lf 963864889532268584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953375891) (lf 97862910623756) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641320661) (lf 8707610875103090622472) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11476787339) (lf 702640713149677584) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 1135012670757371968) (lf 12550824083) (lf 12550824083)) (node (lf 67626206978123) (lf 111063492804644) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606975676) (lf 909808493555646484) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10268876947) (lf 9297861658262689251352) (lf 10268876947) (lf 10268876947)) (node (lf 106115557187757) (lf 1116994970223116346) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852564549) (lf 936846585403932722) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 891810587452260388) (lf 3293461) (lf 3293461))) (node (node (lf 103364831715476) (lf 9298239960631389061144) (lf 103364831715476) (lf 103364831715476)) (node (lf 58829979639883) (lf 981901273442500692) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 1044946177043005514) (lf 16175177957) (lf 16175177957)) (node (lf 3211609) (lf 7674692304856976687146) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630618117) (lf 864783491727163427) (lf 4630618117) (lf 4630618117)) (node (lf 127554691580040) (lf 102265856147496) (lf 127554691580040) (lf 127554691580040)) (node (lf 46734814781461) (lf 14966030348) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 81366276538380) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301985295) (lf 1080958478233501712) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 1117010366875762774) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057749) (lf 129757338239012) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056415) (lf 7674611227969055965204) (lf 2056415) (lf 2056415))) (node (node (lf 1237015) (lf 963864888458526744) (lf 1237015) (lf 1237015)) (node (lf 139100905906333) (lf 954868680561950784) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638257863) (lf 122608163717180) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 1044942872669356068) (lf 3211559) (lf 3211559))) (node (node (lf 1826967) (lf 6862972507520915324956) (lf 1826967) (lf 1826967)) (node (lf 15906513093) (lf 1080983764853325914) (lf 15906513093) (lf 15906513093)) (node (lf 16175194319) (lf 1062963868517261392) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 9002947954557074407474) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 12886237248) (lf 10134560903) (lf 10134560903)) (node (lf 12617883818) (lf 7896161319033439420456) (lf 12617883818) (lf 12617883818)) (node (lf 134154714497220) (lf 1004400583371014164) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249018089) (lf 936839987327189004) (lf 17249018089) (lf 17249018089))) (node (node (lf 114908697059465) (lf 7822284257551779889168) (lf 114908697059465) (lf 114908697059465)) (node (lf 1581209) (lf 116559910174766) (lf 1581209) (lf 1581209)) (node (lf 8657838173) (lf 945860936248999974) (lf 8657838173) (lf 8657838173)) (node (lf 8657969249) (lf 8560172037099036901396) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805780629) (lf 105563317338136) (lf 10805780629) (lf 10805780629)) (node (lf 614467) (lf 136353267253326) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 107758515617860) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408193) (lf 1098993765584617508) (lf 3408193) (lf 3408193))) (node (node (lf 10805813393) (lf 113260167282716) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092566125297862) (lf 860278797419986952) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107217) (lf 134155384815708) (lf 132507192107217) (lf 132507192107217)) (node (lf 3285391) (lf 8707800054874742849596) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92918464454791) (lf 117658683703382) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583686697) (lf 95669055127598) (lf 7583686697) (lf 7583686697)) (node (lf 6510272597) (lf 1044957719029415956) (lf 6510272597) (lf 6510272597)) (node (lf 68727329366109) (lf 107758314094604) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 8855401004873196158992) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 131953610063926) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 909820589593149482) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 9003074038853966594068) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 8043735262827291246616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 16107044960) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 108858027245638) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 8560172046994641551398) (lf 3342663) (lf 3342663))) (node (node (lf 10773348921001831055364) (lf 963856088607408156) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 132505178595473) (lf 122604674056200) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577896691) (lf 6936642379230459625480) (lf 16577896691) (lf 16577896691)) (node (lf 3539325) (lf 8707908145663846449220) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335431) (lf 864774695634100248) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 1135001675372658728) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929188018558074372242) (lf 122608700391436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 7674692286165279014920) (lf 16443662549) (lf 16443662549))) (node (node (lf 13624500363) (lf 92368640737296) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 14631141466) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 114355585286180) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 1044916484390027284) (lf 1056863) (lf 1056863))) (node (node (lf 14295408787) (lf 7822176175558769311768) (lf 14295408787) (lf 14295408787)) (node (lf 16980091067) (lf 116561118134336) (lf 16980091067) (lf 16980091067)) (node (lf 16443580645) (lf 1044957721042681906) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 1098976173398310948) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614215221262) (lf 7822176177757792567324) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519691862294538) (lf 1080980466318442580) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177901) (lf 1062960569982378058) (lf 16175177901) (lf 16175177901)) (node (lf 3440987) (lf 7674755355251759988778) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000343173) (lf 92369916264488) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 7896071247040891846696) (lf 102816082665643) (lf 102816082665643)) (node (lf 6241820693) (lf 129755190755340) (lf 6241820693) (lf 6241820693)) (node (lf 16712130775) (lf 945837291111350284) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892722831) (lf 7084333429808762830864) (lf 13892722831) (lf 13892722831)) (node (lf 12282388647) (lf 131952938975328) (lf 12282388647) (lf 12282388647)) (node (lf 12839492374438441861204) (lf 860280998456541222) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023615) (lf 7305757411287486660628) (lf 2023615) (lf 2023615))) (node (node (lf 10268893319) (lf 1116987275789402136) (lf 10268893319) (lf 10268893319)) (node (lf 516151) (lf 9150548936441364922432) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 891820491177246788) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 108857825738788) (lf 3326251) (lf 3326251))) (node (node (lf 1318945) (lf 9297942725255005323292) (lf 1318945) (lf 1318945)) (node (lf 15839396042) (lf 1117024657037197408) (lf 15839396042) (lf 15839396042)) (node (lf 16040911055) (lf 115455097012306) (lf 16040911055) (lf 16040911055)) (node (lf 3309923) (lf 7674728343549600366652) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (node (lf 15839232173) (lf 963862685677174824) (lf 15839232173) (lf 15839232173)) (node (lf 1098995421161226388) (lf 882786897200971796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615675) (lf 909820588183601164) (lf 8389615675) (lf 8389615675))) (node (node (lf 114358941237384) (lf 116557896908816) (lf 114358941237384) (lf 114358941237384)) (node (lf 2039961) (lf 927837187193028654) (lf 2039961) (lf 2039961)) (node (lf 876645) (lf 1044957720237375526) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 9002920916466635718676) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269787) (lf 9150449835259330035736) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 131955623329876) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063144) (lf 1044957722250641476) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3547567) (lf 1062977062656868388) (lf 3547567) (lf 3547567))) (node (node (lf 12953329809) (lf 10469769244) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092016033906830) (lf 882810539452432392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419314385) (lf 1099005860212703327) (lf 141303419314385) (lf 141303419314385)) (node (lf 3195253) (lf 1098981670956793916) (lf 3195253) (lf 3195253)))) (node (node (node (lf 92919001391241) (lf 131952334995552) (lf 92919001391241) (lf 92919001391241)) (node (lf 4362412049) (lf 100067101638710) (lf 4362412049) (lf 4362412049)) (node (lf 6510272537) (lf 105014500835364) (lf 6510272537) (lf 6510272537)) (node (lf 114852675792889672658419804) (lf 1044949469739221004) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161436819) (lf 1116971880478933008) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 864793389479493690) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 1004417077522071594) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 882796790993436708) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 9298113859841822457880) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027664488512300269574) (lf 138554572243056) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 1044957722384859206) (lf 16846250155) (lf 16846250155)) (node (lf 3260747) (lf 7748569350945473429542) (lf 3260747) (lf 3260747))) (node (node (lf 88858040197222780681601030) (lf 9298140883638609985564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50033618214931) (lf 1062924286098661384) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 747672307484622856) (lf 16577880275) (lf 16577880275)) (node (lf 3539327) (lf 1044946171204436042) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p27224 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c86393819e8def1c840cf40118dee004237ac6f500211bc637880108dd71bac00842f1867a0bc2179c33d05e5126e264849a879f13341e7439b86ae0e6a1cfc357073d0e661ab8398880f0d642034303868a0c0a1bac35b06e9022e267808aa1bf07ac86f50bd89a242f2872c1ed21c943661a290d8a127150c849423d8ade08f2886c1df216142663039098a0af0d4c82b510b8a2a4192835c05b20d541fe1aa907ea11b133c846458d86921632820c345208109ae1a4826a84e30d2413843df89a60f7a127c1ed049d09360f6824c8943133c25043af86be0eba1ecc4d307b10f5e26983d687bb134c1ee42c5868e0b12184c34506110c061a28300842b07ac10a421183d6084210bc1eb042d09460f6825088470d84211441d86c21072107c1eb041d0e461ae839088eb134423a447389a211ca238c4d108e10a7e0f7829e84a707b4129438f86ba0e3a1c5c35d07150e361ae838c88430d84210446d89a211b2237c4d108dd12a626784a8894b133c25244a3899e128a253c4cf094d0e4e1ae839288370d8420d50cd83da4332197c1d9065d41462689050858307ac16051098b7217a2883c0e300ba084a136c20f042a14f413647238e46067a873d0b306d51fae0a190e702b91d1e3f58746a20b16e42f15103847e0c02880c1db01c543fe308836b0ed21f927c4c0e921d53aae7558f88a1fb07641a850fb8e2e1f921c9c0630a860e4a330c1ef0cce198414f50f9818a0304013436b86a60daa769c42b088a11047694f75888a11047534eaba1f23aac2268f74a1f310e421a8ea6a1ef0d2405e858ca1eb07141868161030d3fbe22684391fdd43ce0b980b903793d5628e85628e3f1d7c38f43038cce0c0a79acf551e663a542198f3486eb01041ba50f18a72158a4c0c487090611e44c045b58b6a16cc28250ef9db210b47f850ed8d561acc34950eb86a600ec08790b306d543a60b3818ca1cf134481490df0c8611ca7c4ceb11f1210dc7bc50e586be16042824305868a0c1239fc7530e7d438e86e90dea1c332ac2138ca2a1bf016410a441b899e134420d50dd8a8214f436250db847e0c0a148c1e90521107e1b080f5083d436633383049eab3d5474d842f1d393d5622484371ea9421e36f9086a1af0d8420f50d58f921bfe3d686fea1a70d7429b838ea1a307ac29c82108647075c19190ce860f0d1418350cf82d2064a866c581013e0942865c1d701c109be1a4826ea19314342a850c79136227413d88a6a18b09ac861c5c10b7a14121b3c35306cd4306240847f16f142fe56e8b2904f223a285ec14308e142ee01b836ca17306840d5815c847b079c04a823c86db144c1b647698f5a1da285bd04d021d1c5e3d68716a16b0d4c0bf9057210242ce3b587198ea61c62814c543205142c605e80e0865f0cbc857c6e106a142b6367834ca157077c1a850a986a6144c1b450398a2240e2853c5150ada079c047906504761cec39450a58be21114074810f0522428e072870ea143424436e86c4a13f0d7426984d10725427632886570d891d0e04a823a81cb1fb43a140df81ca069406f48bf84ee0a0445f4ffba13a146428a8ffaa13b3ce42888f3aa137089c1108efea13303fc21142bb867e0aea84bc6fb0ec542560188368a1270afc814471b8fea1c6a848c6630cc21412109c1eb042540a60f59028a11f077c07243db89a603241ed508d8cd2103c252508b8eb61ed63db87b4a1130d1433790878b661b12842c4cf068a19c43625083817a065e0ef80da832b06540d08196a0d313a4834858aa1031134074811083ef143c0fb507f8a62014c1c144f9813613ec27c84f504a605b4013507da04241ee03690798e561bee3f786faa0ef16e42f350758f9e1cb2839c22b204141c633b858aa0df00ac06880a6a0db1bb43b0506b89e213ac1c750698f961fb43dd50678cee112c309506583c600d40fc47158ad6161a379c7670de61c54088506386d2162c830c7650f9f1fa43e7505f8b9a153a82ec2292041416e37987e30c251de63bc87ed0ec141662e6858683eb1de43f6872882ab00dc0f3851b03e905460aa81510379415e28b803b089a0db282ac5d90baa1b12829c51903f14146323814908e1413e088904d8e5e412e3eb8714a0931de43f68702a08f05fc056504587e617ae2db85e68b1b16e4137408b8cca1292044c08b00260222160c53904620b0403082148b13163426f85888bcb179435685eaa08715ac2c550418cde0c0a078c4e30a9d03be07880ef03790f6e2e183daa07f0d24136469d89a6170c1ef469b8d361aa434e50358012000c81a503d89a60f6a3bac7ad0ee91db63f687788ddb1bb43b6473b8fda1cea3b7c76f0ef540ee00380030ada08ea81cc6790b1540de0a181bc8f2b1bcc3ca47c58a5a0e02377c6ef0f891dbe377876ea06b15ac1ce47458efa1fa43c947378e6e1fbc3a250338b161de43f687ca84d30d24134473d8e6e1fbc39e47358fda1cd2818c35b06e940be2978550a05b075c0c7413f828a051c013413d827e04f4013435186860d42815c5e70a3a17a2814c0630429409e3a687fb0fe1409603b807d004d2616242848308ee2612811c1a5035a064a810c1e303e938de2e785d11fc137a635786a902ea12926f3cde91bce00ac0178e369bcf37a46f980351bcd37a60168033007237a280fc1d30699) (q (ReplayFast.packedGroup 6 0xd3e09c8635057903f64a9908323661b9437380bd0d5a09bc35586c7235e46b41a780fc85e712042438b8e81fb0b1c86f84f709d640a416b856500b208e40438017007e2a848a6825f053e160c15980fd0c1618cc4b582f3157a11b45bd89df149a2ddc5828409062215245b784b51fb50bce58b8bc31406197c188816105e6409c3404b0992d62af68608b6692a7443484191b30dca02f4356826f00b21abc0ef91af235a0d0c55e80f9069e0b5c163808721be005401f80fd09d613d427b8953226247024b7d1b512dd254e1f08251053e097c15985830c6647142048b0912d224344a989710cba071c6f44b09839a12245b98b0913c62e045898de9895e471a55ed10d07ea420c8d980bd235a0b5c6f449b5a39a2af425789b4a39b12b425d89b0a397472c23e8b73095a2e028e5c9db09762db26f4d1af0d5a09bc02c8087007e005c00a91bd0dca1b9c1a782c721be13ac27a84f71bd216a48a6829f0566116431951c9895a245a8e3c311214937a612f8251078237a41d751c5a3862dac2448966a38711f423f896ea3832a948dfc489126103f601f8327032903e607e80f9037946f60208086a377102423651b9826206328dbc48516c146d62418964a367077c05e9083235e0d4418a832505ae0b1c8d9826f00b2437c27a8251002a021a8d9c0bd04ce16f48d8c0150036021a8d7d03f04d2170416a82c721bd46b619490aea35712d41cf51a982d20c740c651a7868a05a40de51a591d22df41f38b56a3471b9c82251a18d5219ac337902b0a09467e092815ca27b44f48c78026a33b170c06483dc8317062c077519b8e9e1d5a8bbd17706d146662bb824e8acf23a41f28b568acb15942758566825304640948026a32f102423851878b86461a8cac26903660b128c9c57f04a1464601f8082a31f059408e818ea31b0524239518b828611ca3a5c28314391a9e3a586a6a14b1b348525189a1f209ba888c5ab2221461e064826ea3070e8c8c1518582de06f28c1c6a90d5a129c8c0c1ad20792c4e32f865d162545fe2868368a2fb1c7c341517b848240fa8bcc54300c60e428a6c3172299436e06490daa2ef15448bac6ef0ec545ce01f851f22d945c60d680e2a2df14fc1c8511f8cca447a8b6c455206145ae05c80e0a2d31c743ad514f8e360daa8a6d14f047e0d440d081a52299459e37390aaa2cb05940b39024a28f05848a3516382ca059c01351478622451a857c1df215d458638687d4a2bf190436246018c021b128aec1d922b71b9c1a851598aa2455e377872aa2ab016c0415153838645440c4c3110311454625d86cd09b5453e11f86a90d5a0c1c0d69130a29b44c48a5c6b5060d45260b091478cbe0bca8a2c5770499450e2939030a06f134481b51418dce17a2090c7d70ead04560908115004d4446057819b222144fe2c183c0a27b04bc0c7513b8dde1f322dec26904de16f412851398a36417601e836520421c6e399876a8c6f02dc1e745998b3214122d7c59f0bc9062632f8161067a12ec36681c7098e1ebc3d8874d0e361f5c17982f1030e0624342868320ba023c2b685f101d2161c3e5873b01ca1eec11d82910c6e16bc3de513780fe44d60ed80daa26702f4898c23f207d1c7e38f87f6a25f094c12d512d8472096a895c1a503660572894c0590425429685284daa24f14e410951258a6e0f5a891c16b094d448621c8fe8a23f0e8c253511da0ea162a88dc1d5024a063a88cc0bf01c1445e1d1911582ea19c42534107820e061a889c6bb08e544461798239207d443e05e903e8c5716843158692a20702f487150f3a116136a877d0870109438e2dc903ea1b7170c81f50c58a72437a85ac5210a6e158a856c7950ecd429634287d70f61425639f8726a10f015402b81bca103067c3df50718b6e0f72833c51721fd418e2dc826a8f731d443dc505d8d061444342505386a6418a136c1eb04d91fae0f587eaa08f0d24862501f83d6438a45fc1e921491ffe76990ee8ffb00cc82347fb8a22419a3fcc51120e11fd61a291028fe7133c87946638cc6421a3f7c34921b51fb614188be8fd30cec856436d86a60db23f1c35321291f6e01d90b48e8715bc3a147c586aa1f123dbc03920a507de0f181f68f5b00ec84047858a1e41720f8c1e303e108ee0f3823a87430d5c1d044db898e136a1bec35506f90e0e1aa8382857b0cfc15e420183ca0802101c1e5040507fe0f281fe873b0d5c1ce41f383c607ca0fcc1e303f10a4e0f482928ebf0cec80f434d86760d321b4c35306d10d961a98364880b0d64202437f86aa0dfa1c0c35507010e161aa838488030d64200440386b2100a1e6c4cd07991c863af87208ebb1d7c3ae47518ebe1d423a5c75f0e95067e3db819e8e3b1edc38e47538f6e1e12008c75300211cce3a987328e1b1d4c38647018ea61c0237ac7ad0de91ea63d687a88f3b1eb43ce478d8f5a1e32385c7ad0e151f663ed87d88faf1fd43f9474f8fea1d3a3dec7fb0f791bde3fd86f68f071fec3c1474d8ff61d323e0c7d70fc51e9e3eb87a68f371f5c3cd47a58fd21e923c5c7e90f151df63f4877c8e831fa43a047078fd21c1a3cbc7ef0f2d1e263f787888f771fb43dd46eb8fda1baa3c8c7ed0f211a9e3ff86a68f7f1ff435347bd8ff21a9a274c7bd09d11eee3dd84e88e4f1f0427447258f7e13a20cfc725033d) (ReplayFast.packedGroup 6 0x1bfc3b486ef042e34fc5f2852d244a0e0c2408550979b1c6c00380090a1e07e438d80070012143c398876906d22f5c9108bde8edf17442a7471b800e00bc01a8bd724422f32004cbd7244248fc5fc8c390012376438d84df0edd1c6e91f8c39001237640038bf9005e2fa42b48c871a0a15bc6cb83b51ab607e438d8216990f001c01783450692094c04682271907033c8ff90208edf48fc5eb8c7f1af6012c26e922d076e0ed46d78d97078e02443b7838097d348fc0048dd91872001c5fc802f03f248fc5eb8c7f1af61ca4398876d0ed2085c6ad83b7076a36bc6cb83c701220e7210bc007005e0da2004d23f1872001c5fc802f0a2a002410b8d9701222fa439487310e5a1db438587cf073e02ac2c584b51b952fa68858006842f48fc0038c390a2a2fe401792191a0a085c3e2c2272041085e04787310e1603ce06780a6801315b42b58d052432365a003d23f195a2fa4003856d0ad648ea003cbd719060d1c1a48059042e13dc3e28c09006631240798c87006e322c2758be900ce486c2848009000e47e43e587bb0be20dd422a8cb899071f145e8802b18112fa63e28cb317ae31fc648923f195a1b0c0dc86b1034e302401b8c9d19151f4e296854e8f8b431c91f86c30d620d241a18cad181232cc28487c5190615b412d85e30b9a29e4549858704f22fa43e947c5a47e32b42e687c5043248fc6568bd718fe324490c8c970ad61424296854f2276161a5f6c7030eda0e725f4c70b243d2f965ef804b1a7d23be0dc86c307ba2f945f68be90ba2034c1e388eea18f490491f8bd718fe1b0c0dc86b1034e32b46488c8b181232761db83b507ba327464b83c70bd203842e880d311dd1f16920923f17ae31fc1a283470692083c1088047003613d41298cad1922320c6458c09011e431c1db83b5193a325c1e3856f0f89431e5eb923f23b62f4465686c303721ac40d3923701b6178c86347c58f8a1dbe3b7839ca3ef1c2c8fb50c786920d0c11690c6a4832f5c9109240a48f09f41428acca48b28ec13c8a24a487192c173524186c648fc5eb8c7f245a32b46488bd1009608b43f1876b0e0248dc036523f97ae0d1c1a4823121a148be2b5922ea47b0d141a49234a477320c90c8c96a473023c0488ced2432351291bc0cf181148d612f8257246715dc1295231a4264082917c5c70b0d48b6916850f0a1a322a916cd5b0a3632b2915ca0b04f22842079c345068e03cc14f52298f821842913c44d1f114896025806ea44717ec07a845321ad488611791daa43f023c053521d8dde153a90dcc7f068e0d24295852d042e01645f25219868a0d2490bc581013e094a901c02f03ed48063ee87faa2b3455c2a7504d89122ea2662c50b1989410e1c184050f2a1dca670c50f22b207da66dc47f1771334e28c902091f3120424488f4911f23e4447847f11fd333e26680b7033d331e074904c998b17c490b4cbf8d861ac41f085e903720f7461c8c21184a0f1c2e888ee98ff0d1c1a48c0f8a86018c10b4bd798fe2f5c01a8c0e97af410c6699201198e32fc67083b5181e333c0488bd70e621c2c627c0d3014d2f5e5eb9203189d32fe6078cbf18fe145466d8bd7189e442c39687cf0b161fe433e8cc4a08748046638cdb18fe303c01a92190e521cc4396876d0e161f3c1db83b119c2333c28a8cbf208602448d580aaa43331fc6079201198e442c1db8ce0a403336c5eb8c4f2432111c900521998fe483601e851b2419339639981f8998b33141588ce4a42b146c01e9214a41f0244907520da29e07e2904c52d06f9481e02d839099af02542b7839e97af48345eb4cc1812202aa5ebccdb18fe078c5eb8ce50f6e31fc66080390e621c5c9034bd7998231fc01c8cd717ae1cc438b920902212f5e5eb8c7f044e473a66bcc7f0072335c663851b24321cc40fc521998fe146c01c876906d5335e35c81af0a4e0dd4314844f19ae129490c92098302482290cccc118fe00e4088870f0e26412c3c887a50e5e486466784950982100c23e8b72a43331fc1da8c0f2216338290bc64d088a184290ac1f924271cc43b48368a4230234055520f8e621c2c055520d887e336a905c5fb0c6548261568cc4a40f04440bf8c0e998303ac0748cd7198248161a2834723eb03fc303829e997f15b48fa8cbea40731fc0fc851924030abc67251ffa3e6029a8fec345069245128fdc3f901c147e62849058a3ef023c05551f5868a0d242b4856b04a6027c66751f38e0e1cb28b6c04322d947c62909030a09b043c82681f6a3df138c2a651ed807247ae087904d204147a629690c8a2db149c8b651e783f218448f2c7c10e5d478e22a91e1808640c28efc52706e947762908374a3b70d1c1a491d980b2083a838c3f720e11ef619e865f0f79475e0d281ad03192d565aa91d5a3aa2d4c1f388e4a3ab0fa41f188dc96ab239c5aa83e516ed474e0f681eb04d51816371855b0bc518063028600a3a3197c342517b804e43e48bd51cf807207c28e6d03f04de090c1048504a38f1aac35d85e2a36b075c0c95079a0f2408284bc049006201bc84b8366a36705d433884a482cf02e405d802682cb059c0b291af80f601d4013464582c2197c17842bd8c8a0b1209dc63902760af28a6ce31044e3d7a6f4c4bb14b92e0628d836a962f0a5c1824b13896a12cc5d140fd85aa03f24a9c3f5071d))) (q (q (ReplayFast.packedGroup 6 0x6dc0d484651afe416c8f1815ca0b7134426992208e131c2461e4d07a0b61d9a384cddd121e366c3848dcf1a0e357c8dc923b1b8612542179260a373341c6af80371b9e1344267842524ca370c1b0909908a6347c63b80e9237149960c8812b1b9e243c6cd8495032206c488d84cf18ee05fc4ee4d0783220cdc0db84d10352134c683844f08aa370c0ae8465244235fa683cdcf0a46243c6cd923b1b86341c92fd1e118ed341e0d481b1099e040c0bf818f092a10cc4f647099b9e37844878d9b01223774932925f18ee05fc05587092096341a92fd2651bc2497c6af8517088e0dac3b5873303f232c2932c033006e31dc92f8d5ea4c704ac9195261899e2d6a92fc90f1b3649646e18495099e2dbc26a83b71b65497626789fb08fa27f292cc4512465341e019817f0896044a487c4d324a2341c4878dc324b231dc9198451084a114c6af8dcf1bc2145c61e803706d61dac3b2870d0f9e1c6c6ee83b31b66487c26a80cb1542496e2cf8b54a4b330f426884cf06be243c6e190991a3e134c92c8ddd0aea0ed41d78d5f1b9e00843ed84230bf6378292ccc3d00664944683808f09a2133c1af890f1b86426468f80e90ada373c0bf80ab0e121c3482587d502161fe4212923b1bc12e8e26789f3173a12bc5d15251899e134c927c09f0b020eba921c42f1b9d46e60bf810b20961d9c1b3490f921e0cda4c9d2331b8525d6269897492ff1f04307497592e611f44ba490f88ca264a0c8c97f1b9e133c4878911035206c48dc82af032146e6156897e82430484340497fa37231dc6f08dcf099e243c4888131055648cc69d8dc30cf610c44bf51b99bc2373c267890f122205e40d481b10206112c0c882a1064e347c65880e90be200e428c81090e1e412c38b80e50e5e1f9414890210c220ad410c9242a1f71344267923e932735fc4c6c4d1099e134c1c5838d09ea006c1d7497d843a425a487cdcf0d6e1abc0d481b112fa263434b82af0322243a4c6c67505421a441558d1f1bc231dc65880e90be2112c28c80391313043c87d861292fb1adc35789798d320ab43494915835206c4267898b095e12ac48a897d066a46e24bbc4cf122206a40d884ad095625fc098818e922324444bb8989097626324bbc4af096a264a487c4cf0c5e187420d8dc3084e25dc4bc84af121d327664e876aa49b166c1fd4b9589a22d6219bd24f249a373c26881a90362133c5ca8ba9171e12cc25889f71766064c19b8ab4972b373c36086af24a22e542cd85e2a4a3134426784ad096e2e325cac4d1099e2e542558baca49b493c92684d10362133c92c92510b36446c6e7925b175a12bc4fc5251a4a2493a92dc4d1099e12b425d89f4a4b3493c36086af0bc613442cf8ab4a4af12343cbc7970ec5495626984d111c22d9c1f28b4ea4a70fe42f452518d821abc2f1524fa49a13445b482d709a20b6c92782811495493e2688b20a49b13444b34abd8c9613442448abca4970164043524981ea108a920c7c10f8d48ce26884cf248148a69149233187948ee2fd841aa46748ec919524181ea107291fc361213148ee1148c0ca46f0ad414852338a1a0da43b5873320423032916cc2307263042914c03d1819488602d838ca437373c6558d590a1a08a482e46878d9a1a1a8f7c9f3239312b44f6513b8ce205d418350c786260c444a84bdb8ad6144c5ed45f38be6197c14950b7863e4362488c9112392244a851c44f06e9417e07485f1021e428c14948f9845a417a447c8f9111d40ce02982029bb315842b185b7213936d627384069b5f1ccc8854d9d8452456239fc56f011e0e7c3c0873f0e1a1ccc11d80a704ea40826cbc17d209e07e2570c50915c236068ab90209af70cdc12f4d6d81a202b22c2d1ef0b09341612d825f0636094a67dc091014d33c6048856b073932fe15f8214997314b42a844e9a45213a264ec719021d324685b910a990f18b434a4c7f812215ac819839c97f3086c8104b81807a2e0239bc5190be24084270c29101ca1ca2100cbf90e52408427084dd05221cdc1004bf98e6a03945fc4a8b951633b261cc0ed187130fe01e81f8987317d420347bf999e1efa604cc09242a306a615c7310ed2309628d803d06d130863e087d097a308845e84a8b84c6001a049c313151501360f28093009a0042609c4ed09fa18ca5fcc20109ca0a425f4c73504052f962b6858697b70dac830858697af086c0034bcd8bda1842597c2db01051c6e2b687f8842f024424a839e801341d42c340078e36001c004850f17ae31fc10b8bcd20422cbc39687cf23f215b42b58cf1243235b25e6c0090452001a597c0090a5a085c38d80070a1e408439586ef20bd2b8629688ef8b96153a10bc8ef187e2f5c63f8d81042e1c6c00380090a1e48fc36181b90d62178c11490210e621cac38586ef15c236d41d883df1b3a024405380cb07f52b86296876e91df085c004923f17ae31fc36181b90d62069c1a48343076e0ed41ee80e10bd223bc6108c2b184a32fc2e883c7165e09e457048ef97ae4884361923f0d62085c1db85e90372069c07083b50e36001c004850f17ae31fc1a2834911de08ac06790210e621c2c90f80a7179a02349194bcd8e36001c004850f17ae31fc6098cf117b633ec025822b01a241f210bc71b000e00242878bd718fe2f34033822b20421ca4398872b0dda) (ReplayFast.packedGroup 6 0x8942a887c30f921bac37f83ff19b601ba3c2c4d116d51d46212873f0002001401b802b1ab22fdc92c905b1b8235e42f7846520851c9e393803519551c9e6eb92331b8217bc026873f0a16365404883570d5e134435e84cf0ea2374c2b58659085619345c98b9b10e60ffc23287270f0a00423a8c7511ab2223e021879f8a4a40c23a8d2331b82142c21a836b0ed61ccc3898caa8e7f1344269852f0a5a1c8666e83931af10d66026835924761c843cf873f1b82356421487508f0b223c6bc475186b20134390879f0f0a1cfc6ac80370a1a48ec6e0809106d61d843c88751187226ba3a8c751247637041ab8993172926be1548d1c93270ffc375888f08ca35e2447c04709a2134c1c6475183c632aa39fc78501220f043a88993084e48ec6a9850d006e1cfc4474993812248ec24a84b31aa61434487c037111f02ac386876b06d11d461e08785012248ec3a884951aa6143401b836b0ed61c340558179030612d4699869117451e862bb85a88ea3133c0d481b10ea2223c4f647518ea20f023c2d23b1b2236546a4850d006e10bc1b587610f2244fc3d08c390f091e866ca923b1b2210bc6d08b5d1b2a06a40d884ad095e1e844f9888f8562064a3d0c1a90362169c3488193135d1e7e29391e08ea3133c39f8b97155a12ec2d38b9c8e7f133c25c84bd1572169c5dd4721a47606a40d88c7318ce063c6378495099e1c8455689b109722ae2390c4950e4231ec284856b042e1db43e590588e431c840c18c5b189a143c39f4721899e27b44fd84b70b4e27fa1acc04d06b231cc3908c668e7f00d412a873f18a51c8604884250e421e44626850f006a1c4c398870b0ed202ac1b5818318c2316c22782a718de1c2462b47218e523134389c50f20c91c2624a8c388de71bbc2a54359809a109422a84530de61c2404781e70e2637046ca8d5906b215bc286803706d61d843b587910552347407685f5080a00443dd8465008e14ac84f8d788e270134212845508a61bcc384808f03ce1c4c6c88d490a1a00dc1b587610ed61e4439084e70ea21e161548d148ea3114c6c88359084a134426980ed080a00442328047071a35c2390c79106b2023c0f382a91a2a03b42fa840500221eec23280470a56427c6b847138ade1c4c6a98495042e1dfc3ca8c3905523442389c56f0a1a00dc1b587610ed61db439982170f0a328a384ccef19f23404681850d006e12541b587610f2230e41548cea8de711541e0845308aa109402686f3191e32ac6518c9b0a1a00dc1b584950ec21e4461c82a919111bce2298455084a013428780350e12095490d86f3099e354c6a48495153d1c26212845508a613440d481b1099e064c3848d531a9235646958495030627d4314925c8e1300d428786f386d6143c3b58733187d126e379836683232d9c1f18b68809b373c389849b0ed61c640c88d5f0e12109426884cf18ee116401d83612132347c074804d1a760604088404d855a0132389c2af0099126e0c88d5f0e12109424d836683231c24026844f1b86064422a8c77029e2ff482d8d7f08ca373c26881a9036230f40c7817f13b50bce17984d1172611fc5d042f389a212241794709809a1c246af852724be01343848d5f0a4e06440a7837517f91c26026923b1b86490c384438180a614c41c04709832217ce268841b96b211fc5ae404d83221abc35e8659218237840268d5f083630f42f986af0e121c4c6cd86b709a20ec41da8dcf1b66377434984d50cee2eca389cdcf0122416c6bf835500820d6c0c8814d09a2133c24a8dc32132496468f8c7703d203a4019817f02221c3c38986eb0e0e011c02980a519be032c11780808be717cc6cd804d1abe1abc35e865907622ff461e8191029a06ec26881a91b660374068888e8be72ff40268d5f0be6373a378c7950de117ce0c88709029e125463b92591b85106e6f0841b088a31da20dcde124b210ac6e1404d9bc20134212841a809b013424dc03d196101366f0804d0bde1c2428b836b0ece1f043b5870d0c26373c26784d3092a12d433b8d9b1bba15d41d79211187901363848de10a2e0dac3b387c10ec203943b581911792134426284cf1b860d8484c8d1f0be2013463b92330c22373c6f085f10322120424484d10c2612d409889f6809b17c438c851706a61eb407486130c2207040b185f305260a4425a849b062204e43cf87a10e8e1d44390834f009a4522384c1910d5e134435e84cf0cb21c2466d8baa8e131344267848120990cde2f886128323243c6cd87090ad60cdc6af8dcf0322370c24a842f193a264c6f085ef080e003c002839f0ef20db24c9c1911b86373c4878d9b092a0cdc6af842f0e12327461c8d1f13260aa463b4c9d8ad61e4c3ca877d0ece0e7c001836c93270cdc6af8dcf0322370c2178709007603ac4c941919b9e1c2419b8d5f09a2133c1b090991a3e064463b803b089203a44c9cc9d06d9064693181908837113421a899318ed0de638c810a866f0cdc6e191b91bc2243c6cd87090b061adc35784cf1b9e1a4c24a867716e90cde38491b91bc214441ad890f1b3615ac1ab8191066e06dc26881a9099e426492c8d1f18ee07a42f880e9083610946e7815d0ff6416c3ee87e51afe1db43dd871706f240d4087441b89a2133c20e841b002e13bc81851b9a372370c930c44f247546e62938191066e)) (q (ReplayFast.packedGroup 6 0x5fc4ec89db13be277423e84ad08d227943108658885b1dd43984397884a0e5c91d843f088a375a1cbc43f085a37021acc35909a2134c1cb435986b227dc017850f20e6119c4c9835913ee08ac28782f30e561bbc326855088cf151c4bf846706b227dc1158497005e143c0a791ea892f03ac0748499153e181c24b4467884a1114216846686b3416c64a854706b2032c4f687130e621c2c37987fd1af10d6682d873f1ae6134c1fd905b192a143c39f8d730d821abc2a385e3076e0ecc4f68d791a860d6401987130892453a39fd05b192a1744179850f045245640f9449989a2133c07380eb08462a7a24bc4d109a62ab2233c99324762a7a1e5d1e520410bce179852d0a5e0f2c4c9864d0d7a151c357865916ae119c393849709320b6c095815914b608ac4fb446785e614b429783cb1326193435e85470d5e1964295810308ce1266267898b13221cfc48a897688cf06dc0d4815d05b60b2c82d90df19990bce296852f0a560bcc0a7849913ee416c666822f00b232fa179c52f0a5a1af42a386af079619645ab82f31326193439384670e7d1266296852f0796264c3268b5709ba139430887dd01ca14ac0a789f720b6333468989b101d248da1e5cb570a5a14bc26e84e50a5613442678b85153e0d8484c84532476113c2fd84990796108c01d80e7003a0dac875909f0ec2053c6668be71a2603945c447118df61c425c9c039021d2e165ab852d0a5e1374272852b055e0a941568497093200e40758b85021e1c3c82580e50e5e408411589f720b633346898b89a46e26c25c2c039029e27dc82d8d2d1b2e27b25b4c2af08b12d5e296852f16d22d5c4c94b69887a1cfa5abc4250a5a14bc91d8a9f084e1cfa556cd130726330a54fc4d109a633641c98d7493ef13442698be707262f624fac22b240527b626884d3245926c611790de935f087c1158bd8892f1344269849692ff0abc3934975807a48c2229c45324651dbe9148c1e8ea308a402647278de6301a384c50f04521dba379c35924a21bcc38483b50ea21c9c6424751806e323a393c3b319420ed40268c8f22fe1dac38680d3243d1c263798c4d0e121bcc1ac9251009a1b043578c8519561c9c6479259194643843a88cbd08aa0ec42f08ca10b9613545cf47518a1219342f7871b18421d42393c727197a00dc2b6808f0a12133c21d905306d21d843b587910e1a0aa40558c89096a12ec61c8b9708a6328a3c2d17521911d4633b860e8e4f0d4c223871b20c242ea384ccb70de700d4026850f06b2133c26987130e621c2c3b486f30aea0ecc1da83af06d202346278d4e8de70d64928825b0d821abc2f1804d0e261cb43e787310ed21c2c01a850f0e12374c685921f01a636e41d886f308760daa384c4cf0b9a41642c48abf157615b42568d028de73594677856d20b11bc6399871287030f1c1c044e98de61d8a26cc52f0092089410144d78aee094224bc52f0a5a0e5e640839319290d660d481b106b20e5c639818f092d126626884d30a5e14b4628839318c5125e63e804d0d5e1af432c864d07ff0ffc234c9e3095e2de21ffc4cf16e50e5e1ac83ff072e11a424b92590d5e1af4267865908ce126424a84271735126635b86af099e372421e8b9b174212b426a8ba71b520edc3494467884a119a24bc3ff06b20e5c2349259009a19342678dc9092a2dbc26884cf08fa2d92234c04d1b4a125c3268468892f1abc35e865888d3369492c8d910862119e26884cf16e62de45b58b61238612bc09289e287971344269852f0a5a332c1c98d4287930d5c38480ed0de10e5e1ff8359009a1abc35e8659072e35246b5864d07960f24665846709a2133c5d58bb908fe05644c544678a5e0794326843d0a160d5c24a8d53246621cc4ba85ed09d10f266b5864d178a134426983931a86134426284cf09a60f221e5c04d1ad6193421e8bc50d7a1abc32c84d1098a133c2698be300561c9c66583931a860f265ab8b7916e62dac1e583c909b2135c24c849708d2119c84047279ad61934285852f044a01242a887c90f8e1bfc3e0806f05e61c9c22b43978d7a0d64357865907fe01341cb864d12fe1d421cbc04d072e14bc2968992872f013401b850d08760dac3b0876d1b4a1e143b587010dda0d4c35e86af0cb213442678751135e21cc27b89b106c2426469281e90f760e5c6748cbd157a27ac601822b244927ae01f8159045e492a1cbc4cf20fe0e0423e839716dd26c626884d3071636224d7c4d1099e115c6e48495172e11f45c6497f806e143426784e50a5e14b44c989af088e115c1b58b9b17421d9c256897e935f00dc919842521fd264e26884d319d20e4c6c44751806e14341a984d1099e1d446d2843b06d61d843b6878513260d8484c92331a4a07a43dd8b7312eb1344269839717122e14257847f13d604944ba4993899e115c6e48495173521ce26884cf24911e1626884cf09ce17b410b92491b911d4601b850d099e111c1b587670f821d4422b8b9b174212b430a4751888e1434393c4d1099e03d45e6842287ff0d6402684d1099e36546eb80910a161c9c212875107fe35643c28dc106c2426468e85f10c9a43fa3c2c3590e4e3654048804d1bae1d441ff83fd08ad0ffe0268dd70a161abc35e92591b821964326873f06ae134426784d30f0a11946bc839320b633745fb81e50092) (ReplayFast.packedGroup 6 0x5b421051cd805e27d4025907a97d32fa439451c3803a020a8dcc02f006a37ba8dbc1c3233f0b54827503b8ada161c3e587d50e761ccc81d9020a06714c4819504f972a2a8a0e1c1c3209e4182864d0c92175413e0ef904f07ea13b427580fd0b8945260e290fd86261fa2830d01f1545285e82c8a1a917700d4365921e8e9700d400186cba3e6408234cc6b50d5a1a620fac1f5073d070e0e18d0b05ae0b6449e91491589070e0e18d0b05060b5c16c90610e96122445a41dd864e43f20e1c1dd233e342c16b82d9058e0c541948a1b1dda170c2d58a171132285445d8a0f1232287450681c3099a02cc365833d2343058432f913ea33f07741938d0a83bb342c356835103ba0b648c6ca191232122450e509f889a483250bca1713313bb684f8a1b116e09d453c4d0b9dda286c68588b69aff0e3c0628268976b38240318d7e8e7311fc5da42038a62014c39c8202a30b05b4812517f80c20852827c4ed09d6443482780e0a2f70dbc29451778082020a8bac2d70111382603182129bff37fc1118e08a2b325b48a8cb7d09122dda8a7c2d50ac925be62d896e9743102422b4b5796ae2e825c7ced7171e3bd28a4c489157d44fe31a8139210143fe49d90e188fa24da864c48909022ad285dc93f158211fc55b509fa13e09dc14188aaa14724a413b89188e7b1cf4101509f913209f45055071a13e173c838509f9ebe17447a8509982a611ca839c7590e8e04ea5cacb95115d41c62e68f4e9b9f00546e7477594260a0c45747398e721dd483f50658d5a1aec32c5061910e0a0c48c474b8e9622e282cd05904f60a045055059942209dc53940ad815a414e0d980daa09f02fc2e2504d951a09ec53a504ba09609f413d88aca09729cc14288aaa0871c2c67d4a1785062242056c4ed09d61b0c6e180db170a02f42e240a99432246423f8a16800702b400180a8a06b016c8694aab87ca2aaa776ceed115a0a0444c501f951a0a045094eed85060a145084de1817a343245dca1f050622ea3ecc0bd04d11ece151818c8ba71ecc3ec85d29bbb09e453c4dcf8036020a6e1c1a1035a036a6dac1d7031936ce2e88aa29b43138c8fc4d9b80b60e3a6cbc5f101d20a4a6bfc5c3175535b61fa85c49abf17345514d3b8b9a293a699c2af032934ae0888d1f801e02aa686c1d701b50a4607482909a1709fc5494d0184463c12643c6b50d5a321a67cca75079309dc55141e983d20f22675c50d22ed337e8e9917a99b7430c8e64ccf8d6a4682570c03515c123be28488ee998f00dc1b44cb1806a365a64ec02b1ad923e628488f8992300e46634c3fa3b6407a4c2cc3f100926064c0898498ef00d48104c6f80724082633c03706d531861a08cce962712bc5894c5b891246da62bc52721451916188864498a7071c8a8474383ce1d0a3dbc1e30f6d1d7e36d875e98a302fc838446788ce337a627c1a1035a038261fc275106530f628687e29867023c2b6823a9853145c1b543a7874e030c1ec4c118c8e4632603c5330a6a1b12601c6eb17fb1ca40f84be38c6a0aea5eec16b09492f360ea919e97931aec35a86090b692f160d581a3031d2ec611a8088975714ec1c74ba796f62d8c24289709737075c05d81bc972b0a145464b8f888e11347764b8d81d2262a5c4c52f04052e1626980bf03792d5e3258b08955b1e943c94991898e132c5d84985930a26444c2847b17610cb619690ae953f16ec2824a5b8d6a40f24fbc6dd0cb127b60ed87f3235e133c8c249b187ea02fc39fc1df01c112661fc85e6892f06ec0d491fa86fb36949288d0c852317c41484359899e2dbc4ee84bb16e9043e24b92610932370424b852723c6151c1ac84650e4e03ac2a38727072e0bcc1ac84970932119c61b873f00b2010465589ed006632440878dd30e1e0ed41db86ed1b2a36b41e3837c8e7f06dc26881a902ba2fdc0a7896689330d6424b85470e7e109c23284d1035206c44d889db031e040c22a86f309322e3c24a84d518520ec461749b188ca13442678b65095e2d9a39fc49724c2119c0d481b10a8e30cc379817f0206063c4d88059008227b42a3849724c230cc379839702fe00cc089904b0e5e1cfa4d8c103036e06a40ae8bf3029e243224cc4d1099e11942138b8c892f151c4bf82a50932125c1cb850d21d6039c2f9899381d603a468d45f389a2133c2fd84228933119c4c98059092e0e5c1ac850d00760dac3b186ef09a2133c24c85fb0846005c0a68abd010e08648f44499892e0e5c1ac850d00760dac3b186ef0be61204232849923d117ce1cb84d116ce17cc26884890c522daa4c9c497072e143401d836b0ed61c6408184d1132626c44fb8459083527de26785fb09a2108c073814f022206041568bdc9363264c0a78bf69327040c0d481b702ba0e5c268896712ca25ac31491c2892f06dc26881a9099e125c081839713262f8c0ae814f12ce25944b4896b238618844b884ad1ab1264e24b84d1099e26c46a985fb0846323c0738017072e143c01c899308ce01644f6c14d045e021a4d8c49701d6323c01c850f06b211941cb84d116b218a45b58abd132708a48f5498b8072413c8104977a3de27ba48acc0d02fe32aa39fc713194512661148ca2892f151c4bf4469892a36d410b44678a8e119c3798c1088cf0e5c08186af09a206a40d886bd099e151c66e8c11031e)))) (q (q (q (ReplayFast.packedGroup 6 0x30445624b098a3e41ea580c52120f52b9629d838a95c7068c829499595c62652280c4eb0a01274e5a489d306222c02571c95f04f62532563c95704f625122bdc25b0af624ce1fa8932931f263c4ae827b12952b168e28b0895830c4c5b64ab7a4c648a2559c95d038227424c0c98112de2d5a4b1c1ed04b524ce2e2893312c52a5649f8b2895132b9413d8b3e925724ac592492992522b8a543c86910c611f442f492b92562dda540c6d50db22df253fcb5f04f62b5a53ecb21165211e458f4a7b84ba0c141294a6b88fa2c824b1c53d046d250656e827b16f924fe13d8adc926f147483d49338d861ad436086ad180e41ec280c4ed0b89104e35a86bb0a0218242098026925b2efc5a2827b15d124ae13d8ad892532ebc13d8b3a920b017c1c748ad85ae22aa428c0db017a285a427cd9b2131212e1fc9100909306848b8484798b62de2422c02102690dde0d183769033409c8e848178af609323c1c3e312c51dd60f681eb03de465231cc4851261008e01182dd0c711bde42388450a0918e63ba924305b2008a30dce11044e3c120b1c5330ac1057e00f838e8047008c0af82db02c505a64568a8c82c71dd4921415f85ae008a05bc4f709fa1712011c931154a18e4056802309122afc424884b016d04ee3178696816f16d430e813a804702dc31c8775015a16ac2448abf1522212442591bf158616cc2db86d5039616d455484cd02be008c543830f069a1d543de8635059229fa0afc4cd1522072c36a8ac314ee1ad42d589b306260d343ac875b0eaa1d1c1648a7f027218d45f18c610f7a0a340af8163150e2ae4184824f013e12a42078394804705a418e8022826f05c412740b7826e46b405b419b8c3604ee35a86ad24d502de05b893f12761b4c26380ad103218e449e88170b6a1dd449486ad026e077c1a885ab12820b1c495839505aa066c1508935123224b409d8936816f04dc05b86f7235a2b1a37bc0b7058e2a0456084c7015a214431c8ac5109e16d43ba8a7b0d5a04dc0ef83510b561b342428ab305aa066c1508935143a2a2409d8ab6816f04dc31c8775015a122455f82c7235a29fc2db8aa9099a212c42485b514ee1ab40ef83510b562b0c364839505aa066c1508935016e2a1c09d8ab48c6f037c0708c4f231e063c01f816686ef06cc070429987f2037a09bc775026e0ddc14c922b110d0dde8ae8a9485331dd409b848914f904de3ba813705aa47ca09bc775026e0b5453541c3881611c209bc6ad03ba070c244813683371ab418a802303420d42011c5b30d6a0c1418381ef0532093c01185b4826f131c31c8775015a1ad4356893d110e24a440b8819120a16dc0e880b10b6a24cc1f290e1081604dc3d78c5324da250209bc3410b561aec3c1863703360ddc37b813708e949b630d926b8b361a4a0e1c2d50eea47cc0e18a6aa09b0fd40704639a09a1dd416a8638a4d315c42d452678d6a1ab434b507b8a661572826c77520992e56017907b13e92a7e2df8a9e95270a6418247758eea16e455149398d861b040778134879b2a74552847915350e565528931090e2a6a0cdc6b50b56066c0af8163079a24e41ca8415095124d635a86bb0816187c3044775954224d45498b95017a1dd489b8930a4cb11c42368147071d2a4e3ba82dd1525498e1b0835d08d949760f783610c0e1412908c47f1539407e55083e3153124d616a8774838748440e189348eeb16e45518775203d48c6756821b1d3d1dd607e8774a45b07b40f587d8a45304fc2395211890e120c49d47758b721dd28fdc40b21791dd63ba8aa2a37f497450c515d917209e453d4a7da45222d2456d15d14e902b645680ad0b7248dc056921114fa284a8aec279115d29f62ac85970d0522b616b88ac94d747ec50c4a3388e646fc236471f812e093a341c3f90bc9197653e8a1f04e62a5a0c3c65d02c61a0c38f8186816f0d0452a8a6b099a1b248ae82c7062a269451980b7147122b6056922d24622a942ab88aca4bf093c04b80daa4bb29dc1398a909c2b08a410d8e14a4930c4c4d95243942648de54691a184e629d2680cd01234104ee0fe865f027548c64988489154148b690883f9015946867a7821b1f05441e8949106816f02dc0e091a09a0308a46804f09845a08841138f08a42322bc05685b9242229d413c8a8ca45724a413c892ea4532a4413c8a76a4230b5490848ad8b2e1792455d229245622b413988aaa4572264914d22b04fe09d4539521b82920b12908ca13115e02b42dc827514e94576193915ca4073bd41148ea2a3f722d413a8a76a3e7287445c827514f547be80982291ea547061f483e311611a1e3eb86868d4f016c1ec4639942609dc53a413b867e18e4353813a970b075c5c251bf828a10828dbc195135943ce14a90b69c4f389c11682291c09416625384a102de435a713cf4f044e389a825c6db21e61d7a6eed1c115412a4e2448aa494f3412c45b8ddd1525285e50b9059152609cc53c5079a0f201aa5c8c47f172145ee01e836aa11703bc0a5462b89122ca20e1c48509122aca0dfc63122f502b605691b703862a8403f8931046a1ab435d81bf154a121432c8625153506fe03f91be815b2a8c8db86b50d5a47bc1f080ad037e077c0ed81d7151a24c44d68aa10db2121454d862b154e0c4c629908b069947be06f91b6a3d714c41c251e982ea) (ReplayFast.packedGroup 6 0xe3a453c89d145a229c13c8a42a3a315d41d751c5980e15727f7d0b9031d288e1df879f0775227644e828504f6226a44eca2304fa2272572d17904de170c5724b91855a11825c7d1d3004e43e402c826e95632e447f78b8e84e307ac1384a8f8032007c04248b391662a3c1428ab097232e447fc415f89f6057a8dfc4f7120946b623084590c3e108a8cac8df16be0a1458f518f89d613d42d45185810a015402d83dc80bf0e4402f903ca2e3016c042492d834a06b46da892d025a059a8a9c5730b5144fe35a86a90bc5440631183330d3543fe35a86a90bcd43262ab8553212142ee087804c82271b8c2f4410d8226001408650958a6e1582601c1e3043a01246014b31844e382258bca37133a0c3451d4afb813e485c58b8026939b273457d8311166125261878a06903f207c4a44e9b84ce3a6a5a4c6d70d9a2d2283ecb7b164a0c4c4ef501f83b6048c0b2818c998f144c6634add8a362b724a1c5831285070e32081c29c13145463b4dd98c8247ea5b5c5431c112d662698dd888f32d6423c8b7908ee2daa5dac53d176940660958460937717544dd4ff78a922ddc5b884af13c13d5e85d90c921fd3d2600b801d010d11e65ac848308f12d8629985210ac12d665ae8b6108fa2d62799c019003e021a789c05b17553bae0a981bc9da714cc2e24b9f8482095a3ffc7ff1da6110c2148eea92f725ec5cf4adba19a0eea4b7c96f1e262b6c1398b269e2709dc1408acc927300fc49c4f0983e6479430a4e9b80b22b22252c1ab094939d625f87a50ec910e621c8e749723406421b8ef495132e445448ea2972310d42268e9a8f9b1e243e68588968702f406d4b1996862c64115821d1f15260e29e821092f72e444bd847713052e462428b909c4715bc84a87429c2b11ec52f45d38dae174c26d4e0da03e2a8a162c2a50589380623088469bff076c643cae302b92d6e0e981c713351e0e3c1896c9687384c703821f1c592c667ac82251e0d2bc67848e151bfd2bae7a487431e252ba628b8f6095bf0afc1594add8a2614347af4acb8a1e145428d8ff6959314f41094ab3843e33822d1c5a315d12a2621b8f56929708744a54a858bde184a535ca6b1c46380410f8e0c94d729ac79682251df929ae10e822b1ee128967998e9508723cea4e2ca6b165126ee29989798a3a158223cc47916cd25be5128a3b04f6293a4afcb6708f625aa4acca51149a11f4525495185ce0a8490d494f904645724a6ca51149a122448e494794a229242418a4c920f241c4a3494b80922efa303c607190d250e2898ffa926f250c5464821904224da4a3c6b50d5a25e24a1c9ad061a2a1249bcb5b1565208e4338a891045244e28788ba920f169c011484792de211c4b548ff88e62b12469c48916490c0e4998608826f0c0c09b90d8919f277c244890c90432d6c0e581c51225207e40f830f0626271240fcb19061a281240ec29f0565096611f831b04b1206e2e0881b0c3a440240dc3330d6a1ab434a8ae90c3a430a3dccc530f72451a36ac6d5061e0c4c4e446d594120c3458e413d835606cc050813c81630b6c01189370b3e008c7088937004602c42ce86d38666097a2bdc59f12c50cf60f6825681630b542bd86d3129615ec36988cf126e16dc05888ff0daa008c4a785ab0392206c57f89d1165a0cf40b0865f099a44fc164895e90370724058833b04f226ec5658adf0626058426687e90eb6067c09c82c915911b4e011893711fe15ec4a785b70b8e1b4c5ad894d11a6206c13c895912162544410881f07ca454a40dc907103620744a18947097606241f284da929b122447f48cf968e09e4575457b91fe24dc2db857b0b56253456e888d0592233a56ec8ff0af61224445494d8046253c49b48ff8af623fc5a18add1299253e18d89018b3e097a476c1310329041e25e8106903320648a348d3929e09e44b048cf8daa23644768901119e234c0e584cd0c6a0c3c3de8755131d1b5636a907c816302cc0588ade92bf2bc413c8ac891ff257c47f515d956e2b12880c5710b46141233fc7d70cfd2b7656e862a990f03fc2104b438af623a2574c333190d2b9e28d897495a3014c8f5493785aa24da54ac27912ad24de5a1857b15a123f62ea8936918b231457382851529231646288fc9297257413c894a95bb09e456e495f95d209e45a2494d92be09e44a6509995a22d0e923909895cf2d0c13c8ae695a3239c46a827b11812a5613e8ad0918b231413d88d8908f05344b78847090e2d7249fc93f1529438656c827911c9426656d8279164d24b6198811b031915ee49680230b3e15ec49682350d0541f63648b46a0a70fe41de492da0a615ec03f892d12d91e0e3c1896aa0a724b48a8504d891224aa496c57b00fe0b5449f857b05aa01fc4965027817e4132708c33104bd2b1e0b89184932b1b641a6493f92561224563492d932a24b449f862a9513122443049c183de03ec812498f8daa0d324a4c9d115fe0c445a3493381ea04d22bdc57b01be175c2b8893292530c3c4e0473992921ce4494898f08fa260a39cc949125a1ce44ca4949951224a44c7847d12b609ec4a44929891212044944a89925a265423f8a8898c33f5c2e68fd498b702fc1ec4be3817601925dfc02f20f92ebe20684708af715ec06f4b5b83a6071c0e6890a8af7008c14c857a96af12bc25c8b5a967f)) (q (ReplayFast.packedGroup 6 0xf8426484c709962ea43328425074641642fd8c9c82eb05d43388304833303d44c8800307c2132c263887710f213245d4860b0d4a066434f86270c46186416c8bb3153e2cec1ea85070fee1d743f445078d02160c1d183be87ab132c263887710f213245d4830b16222ad489d824723f642121dcc537240d03d642283d50372131400180f50bee06b421284c707c20e8c88f83d706ba0e1c1dc842500060f8431985230a3e1784001851f0a46149c2638b7916ee141c6b18ddb196a152457345078006147c29385cb0a0e35721dcc63f0d8a19b42b783b90a4621842824107897a45f4083456f8a4e40c400c850489531d141f643d587aa211220ac35f0a4615ba1eac3e1215203d61ea83a301e90f5600183e107aa17ec35d92630b7616fc20a850481eb000c293851f0952141c6a380f51ab9141e283929f1b3232642e592428a0f1db43b0877b0f121d8c6128cae8953000c28f85231b3e141c6ed43d58d76373423883d509511056263886087e305bc0134003899a131c0018b5287530ea42504003908a000c1f884c5098e0f8452d83611a12102420a886116ba2a7c8b4846b070e19a428283ad07b640f456c81b9017e1b14472866304fa2dda331c4c5098e198c3718b7b0c1a2de28b4ca9f07ae0f741d681b324ee1412856c6e30ab61b1454786689a7316dc11a816294b734e442244a9835606cc52d84a8a1530e8c81e4dcd88de11b40d986bb07b935f68b4834c9aef16dc86486c49a7331d41f08c9c9a13132c2638b66993b128425186b5230119a6334866d0a09324e28c84310cf62a1263ac84507461e3a5fdc0bf07b92f4e2648b6e9797145c85648458992131c5b740258032009409a47cd802a21123d1c5350c82141207ac5cb01e91e66021845120611e2e0bf877f0de31e9c26045078a0e32d22b7c5750a090e8601b83ed0ef20da204ac4cd099202542b783a087d71bc43c04373a53e4a2c3b240f5899a131c94f83eb0f121dea001c0f50006149429083e10bca17442638b768157007409a400381ea0fc42908caf187600d42928ddb099a132426584c706e61e2c0bc8dcd0cee130c3d187ab0dda1c3439980ab193a000c704800b17f6032c10c837f22e235f23c5c3e1187613342648dcd077e1e2c4eb83a313b91e2e0c1817f1a720aac63a40f581ea0fc43c58d5d0a3a358c6ab8677099a131c2e787cd07d51e2e07a83f11aae133426584c70c9a10f424587990f164a323c3c42d2411141e26684c9098e17441f587870f1a1db43e4839909c61c2207ac3f10a0e03d23b1c4cd098e4a3a283c507099a131c94d87628fc713242658b648ec730941b28447195113c626684cb169d0fb626684c9252d03d61f880f509e214741f685070fc62ffc5e9803d21510fb63b387a707da2ffc5fa84470ec90fb6220850707d913c62838bfb1b9a111c1f6c0d507d903d61f880f50a0e133426584f1008e016c3b183650ec21d9c37687a706fe1d946bb476389e2016c02380f5099a132c22387630ec21bb41bf92a319251d8e6128ca889e34aa428384f1007e020c0a6844106ca1d9c3cd84cb098e1232278c0f5099a131c2788c4b20ae1d8c3c492a08ecb132426392a489e303d42e7924281eb4aa42838765007a42b461287610ed61db439986ed255a14746e292af01ea1edc63c40f5979613cc27884cd0992131401f80f5004e02341cd8d9f013a027c04c8c411a1205440aa821901014abe26684cb008e016c1bf8d82a55b1d9461287610dda1dac39984cd09961edc63a92ad008e016c1bf8d7ca55b00fc61287670f36132c2638441091a053404092ab84322b9a856c43521591d963b28caea5531104065850707d942b61b590ad254f132426585ef08011d9628e8cb487db133426383ed0eca0d92556c4c9099617bc21892a7155a1002953c4c9098e19dc21884bea54700f426484c725460db43b387a71aee4a9633b84bea547111c6bb52a18b9e0faa94fc4cd099215ac1cc5209899a132c904529d808208d4042529b8ec61e2494652998e26311294bc09107354a560bf8403155a1302949c17f0981100e26484cb01d6100a948c39b25171db43d143f187e2368c9458787099a131c1f680d318894a3e2e583eaa51b17441f5528b899a13243b6839b01223112943c0f5004d1e3e26384cd16a50fc69438de3099a131c622878f0b9e034c1f8478f8f1e1ccc8858cbaa513012c1bf5287a50e0ed46b452879976146c26684c7184a490c3b1878907da0a0c4ba5243899a131c92152858ad60e7a5fcc51b17f14a0e015806ca503023c45d826309be08ea711c1e71c45412e0e9904a8b3316442cc527f87ee02f42c6927980c649e293ec3350d3549ee2ab85530a0949e62a1838ea4ef190c239527586c2103487c519385f2464a923c5b90b1a491c135527389ea13b42b151e78a32479a938c26b207e031410a526f8036030410a858ca4db180c2ff86c488eb1904362860308e949ae223844d1d39491e0608250a48730943b283eaa457434c29b890500c61632914c53904291d963c587648bef17e42fb86c4825b08c4878411b823604b487c50778dc641da588cbb3061e2c428fdc63d0c7614128f9c2df05b615928f5ccfb209233c288cc6dd0d25290e1fc83be80e70fdc88c40718c7e11ca000c073000201c2516c4eb09de49945198421003a) (ReplayFast.packedGroup 6 0x236a463c8c704fe2b4a521c6df0bd110562fd8414944316e4058454f9b42153a4dfc6ab0d7617a24dec4d7049a025c13749b9817a09ba4dbc0bf0b6e0fdc81e49a98286264631f84709197166c2f348bda0da3092458c6dd1aed226e36f9104828305048bf410da1ce0432446c64724351e163c28c3c90ef090c82347b3837a03640ad80888f13155c8fd477b842a434402e903e8ec7016401f91292496021405e81508ea30f441c7474f802a44ba3a4c22b23991d1628a821b04c6173c81d473d888e319a289c0370a26484c885473784c630ca390c4d122bd1bd627b84ef0ac51b062cf8e108d431ee41f080e08ce3180414f46458636095a2fec16f0822128a2fac03f250d15be5e880068abf069c0da815c85e31a8417844dd8cd62a4a262d2791821126634586c4880b260c86885e8872f0c948b34393a11606f21a3c3bb23a20f0a175c4fb09e61572138c50d15d108ee27a84ed0abd07fe0f6827083fb458c0c640a383fe322c60d823b019e2f7c17581fd06920d1490b8d45014635842b580071c120a3c39485cd0e6a1db46ad903319e234fc1e29034847708ec175c0070436322a0fec0a3000e1b0c358834706860bac13a827304ee07f4579849911950bae1a48345242e35140518d61183615ac11d827d19160a3e28a80091c1108ee60d8349068a485c6a280a31ac2322c70480350403410c39841ff814633b45458d611916429c60440a3868a069c0d78349068608ec18580a323fa33b45458a7314e20bac1868d0f0f6626a2051c23b0146306c6458035000e086c0f887310e1607fc0c18d5483ff322c01a8349068a2a2c90b8cc11a89028e645823b068a0d241c98ced242e15dc6a2825318360d5c04881ff006a001c10d830b068a069c1a4834318ba43a40be81f1137226dc18780a3137e0a142ce89bc83ff306c01a800704360a8c687828f03e20804394800d0e6a07fa147cc1b006a001c10d81f10e521cd4072828f072e0abc2f88d66851f001c10d803503e20a3c6018bdf02b2028c0658dce81471cb43a087310e160a1c18680a2872f306c00383450372069c1a48a21052600345c48d5b046a2f7c06d80cf11790e4e185823904ad08ee003823b17be08840248d2706f62a2c6768c8b005e1374604423b9a4e0e4c1bd8a8b19da001c60d8c8b047600d410d8d450e861cec5fe43939a4e356c60d837b151633b464587130e521cec3a18d4507260d2446080d30766352a1c9c1b9034e0ecc070437b84aa47f211dd219191600d491c80070372069c1a48a8b043608ec0298d3f206a0f446a580e1046a034c44d423b99da001c545821b04750d4e0e581cf11190d3e0708b5483cf079c04786ea80a3014465540ed89a2134c1f8405180a235641a9920c80a3134c0768bf700a21d4481a8d79043201041a7837b1b5a0edc1c98a43010a086c02c8cdc872701443a885210432158429c821b19b90dee61b8d95037606a41f083c7077e034c07084d316aa167c458434f986e00d492883b50762340c6e98dad0a2a442c04784d30e621cb438587cf014e2f9406591d480a330dc5738d5900a236541da8dd31c121cb43e792511a0615b428a83b10b0e173c6d6405181da2fdc5738d5920b635e426884d300a2145428c8dd31bae0edc9308dad1b8208f61e38465169d014661b809101da2fdc5738d5920b635e401a81e320421cc4396870b0f9e08f41cb839300a2375a11ec09120b635e42698c7324b2370423280a7019649546d683b707f648bc6e940518d8200d4810872f0f821cc438b87290f221cec048835503c62f1c26284d30ce21bd465891ed0222184c8f3805300a2013c69b81c102f61c8c0cf874f0e9212241a787371a3a191487d823d1b82340c20282f506f62c321c9c7290f221cc482d8d7906aa49846e08465072619c437a8405008e014c2fa90bb19ba347429c8233197d0e4e63991730de50d4e21284411bae48ec2148dc081db30dc01a81e309a2133c39080ed1bae14641c98d9524a2340c047822720421ca439887690ade35641a9836b0dd6109421a80e7083a37022b7d2511a060ec445d80d11b590e4e0768dd70a3230dc1138091006a320a076cc37006a078c11380cf01da35e41aa91cd009a147c1c98d9501222b9c6ac80a70e421c0c375867123c631ca1c9d2511a0622ec28d85151ab20ed46e940ed844e1c8401a84d109a60e4c66e80ed1b2a4944681826309b903b611380ed15ce3562076c09106ae134c268839319ba0d7406782270e4200d40f192611b82029c381870b0e761bac39892810ce203b45988d0318e61bcc68e8dd30aee115429b85fd0add1c8626884d30092012c39043cb8a320f2c542467181d603a433846c18be217bc338cd1d21f63702331c6c10d5e178c1db85e88c6318844fb44078bde101a26ec08f047718c426f84dd0e7a08ea318d0210c4e1ca4271873b0475189e5f490208c4b1b9c2f145f996d6032493c45e18c4a185c28245bb8692170436245078b6a17a21f8c537071505ce0b983f087ab34d4694844918b10eb63348415094d000e3c7884500060f848c141998c621412001c4c717a6342400184c707c20e8c64e840916b903d63348505075a129a001c1990c9603d400183e107aa141a2a4c5f90bf62f72283c4250996131c2648ba9074632742fd86330a4e0eea1eac0f50006))) (q (q (ReplayFast.packedGroup 6 0x6245428a710f6a10948cb8bdb15151ed65158a3504fe1d7c825875b08761ed44798c53112928d64e58b2b0f722be2515c8e5133709fc592418986160ab40c48a39148229b44d291471077466c8a441898312118441bc99d097612e452e418996b6136c825883b106e28d45228189133526a62cf910492a345e48c392209083210448dc2df0111210693f859f20ed191e16690c48a53416c1ae8015236221048b841998146066481a918704bb431416685648333028c1a4905b00b60d7412e8089010e3ccc05e80fd007e0104572874f24f2150c5da902921b6126416681990486191c12f86d3055a1ba429486c50a0a180c828464784aa2b7c48090508333016c051825d011202f43a79029059a424c24c927921b62ed42a18ae5010e00fc8d8905b06ba191c26b891b0292022407e80bd1e663d248d883490f6643cc0cc903d0dd22544238464780b6028c12e8089017a26a43a7425d81460974323918684bb028c12e805b24f21d3c05e82d71447293c51d8285113d246e1fa8c4e9083052442090508e9f461c5d5826e84bb246c12e874f0112016c4d4c087008222c41e149518d8a12741cb491b86ba028c12e81eb0bf2150c8bc90290292126423889010e9e016c0438041007e0b3470049018bf623de2918af291630fd493c48a386222062125c2cd205106661258349216e1ba436291930cd606641594317862e239c13f8b2690830d240ed807b037a03e404d8b8e8e9f0974323c2cb20510976051805b230e2eac13780bd07f60972235cf2d04463bf218bc2810506235212ecb551a01028e12e8089062e028c16b88c68147097404482d716d6097402d8085062e028c45589010b8e11ac2cf804111b62a14565825b0e9e485c2b484f514b6161c6cd809116f21f2a235c25d063622aa051c537240e40d458680a304ba2a3c044905b06ba11ac7aa85db0a3a17645d489a91162427466790ad0ae649b4339446b84ba40d4051805b010a11ac8d188aa88d714dc81a801504be096c5c48b5909da2eba051c31700b609740428041007e00a4547808906ba0d0c00380a311561fb44638223043632b46248537240e110c4618dd90b32096c659921917b6325a18bc25d01120c5c4564397a4da108218bc25d062e11ac1cb884088d7097418b805b010a229c020839704b61d3c90b84f5077a0fcc6cd43978b3e229a190c5e70bd214dc7aa431784ba45d214aca2b14d1097619089b108d60c8414a805b04ba021c0208029114623dc0658b6b071e13d41cb8317129a236c53886471a020ecc52d8091014e1c343b58a7306cd191e8ac827707c62b5218bc25f062e1d3a190c32108d613e62cf896e8643097447b846b11460c844b783f70bc90c8602d808704b646c412f8b8920b60e3c5d584f50a7e1d3c1a283210d8a1a0c374446b9426008c4518b6b08d613e43128cf889f31a0c48d446b9146097447b802308d648da24cc53f0c8e481a235c05b010e010401f834303be1264355853f06a2481c23582ad08ba0e5224cc1df20b6254424c84eb09f125460ef84f509f3409c6cd4499893213e42d444998dc212648574295852a2a8227cc3f922810a5614a8a4d15b209dc1cb8b76852b09748d888f716d62b141738647111a254414a9234882f0f8c523425d84ba0b5c4b7425d87f22c3445191410bca097451d859f246d09761a5825d12de228c586925284bb0d2c20b88f70dd22dac48d86b100f6076c51180d707ea016c910838f206e169c27c833304b9288e1a5841711ee1ba45b586a90d5601ec0ed805b06ba038405f80b902be48841c7802709ea0d2c0ed80e101720ddc627891b08e203fc19985a714f5105e0ed841700e6057a20bc8a30d061aac03d81db00b60d742ee80e1017e02e40b39221071e13d485e8417081a0ebc51148a391ee016c2b28537206a49cc7aa8b0d0ac60fdc81586e7017e03840ed8087114648dc8c648f785b223da5e3c4bb038e429247bc8f712dd2ebe18d874e975314fc31f9206971315fc17c825296f31db41e2839c91ef0fe447b48db96f2086c46d4b799cb22cf61148e4691ef23dc58dc2d912dd2c468cb834691ef0d743718b0d0bd2179c29b9035240e02fc4db857511ee076c0704b0d8b6e3c4a47bc6e31e660ddc070927b1322069c301872091471d3c420c31b04bd20d6420883504f620e23abc8a3147e0a1447b4687897643f418986870ead28ae452827d145515ce2b885730d89246e5868a16910b246c13e8884961b342c530c023137123de59e8a6104fe23da521c5b914852bee2d285950a09191611f864495e7430c2828577207d1056230841508b12aae198819493a70aac12b49c78ae215dc887494993a625244e38313163525261868948916f22dc5558abe95d3485c18d8afa95bb18fc5d74acb95962b7479c85091e6d2b4e39584e3243928be71b8c60915328bc13e88a8959f3b6421e8ed495271c248ab871295170ebc52d4a85950a088c1148f0a950b3d7c10d8f8e94e729c4221844114e62a141148e8f055e3c32542ca731d5a0abc7c84a738446086c74f82af1ec1235e76b84451ff1230e461827504e6235a461cacf04fe230a056c0ad24d126f62bb89bc94e329c477f82231e6d29c6114821b1eed296e52d822904363df252dcf4504463c0a43bc4fd10ed236e1118e50918f1fb4463827504e6) (ReplayFast.packedGroup 6 0x2b1a43cc18722c921d60c389c090e3061c54f4637830e18da436c18713d921a60c38bc890cf061c8d74165830e0592431c18719bd059e0c3816690bf061c66d4115830e0452094c187025121760c3913c90b7061c86145b5830e16d242cc187208d21560c390a08eb3061c848413f830e04fa3a3c1872049009e0c380268a0b061c28242bb8eb21d543a3874d0575214e62780a08b1319dc2c4484b84ce096c01147f989ce1fe2270c0e90be21382405c33d064a202a421c86710c211f442e442b887a10aa420c03d17f11fb63f6889c8f6700f43d9456f97ae15ba39ec5170e7909c628d827086a7074c1a946db8db62d22001c00318d120fe0018d4c9073000c5f74835800636c2417c0031b5520b60018d16902b000c67e48138006327a407c003185920260018db6900f000c6c548058006369a400c0031b75140e0c3826103fe43e2209c50308251dd61158b948def02fc81e46d785aa210a19ec33d0ded0d460018d3085df0bbc42b827303fd0bbe0ff826110690bb64c281fe857313cc27d856083ff214c0f581ed0fb207fa15bc14300e107fe42981ff056e20bc1fd42b790a60ae415b922d101e0bb41f2882f10250ade15c882d10a60bbc0f781eb03da48b48e9906304d2200c35d85ab0d6a204c05781ad0eea0c2416a86d7100a202c0e98809100e131c1a882b70666205440883311001204625d904a856f0cfc0f781eb03da3eac7cb82b71ed90d46185833c85df0bbc416885303d607b48e982690d5a0694408883906a20c94419481185de0b5442b42ef90a60a14417886485db07fc0f581ed20c621b215cc853105a20fc417887f245a204414282d510b10ade17682ef056e0ae4840482f83d607b4831482d90a607ac0f6906310a607fc916882d105e203c40983e510d920be27984fb043207ac2b08d00905b214c916887f05062042407c85303fe20b44078810905b214c0ff83e907ce21aa407c3e3101d07fe06485c303fd1bde28184f309fe13ec37b42f1846a158215dc2f1057520ae0c381db01be45ac8d748298a36252a413c5390466437a412c5d70bba17da3facb7b13be12d45b745518a5e143c10f85508f7f087c64847b18c7a15123b1c041010919be0c3866b0cde49ea215c44108563fb2213c43d0876109c7f8467f896612f425c8bba8c5739a47e9817f1d8516c646388a68a5344c40d687f489031acc34b435b899a0d6a1b0c5a70da50d7e48389b886bb02f4425435b8b621efa154c67f0f61061e1ad8361090221d40c382a9104a14a2154c187090221d43158826830f0d8424088750c560d6c4148881090e21c422b81870c5e220a0c3c36106b6120443a835d08de498c414862b1102121c438845708b20aa4081860b06be1acc25081ab0cea1b244208763105e0ac40e08305030d12064318a8710be11dc42a882b090221e2412cb6908ad1206240882d10f51206412848110d120ae415885e90ab215442d482b88fe2092413c485105514a6294882690f7209423d885a8b5b0f8c2d685d290e314a4438482b890620aa42ac35b06c218a442a487586ba0d8434e486f85d20a4a42ac12b08b920c637290aa801300bc28a800920411ece28d90208ec71d8c3d9883085870b0c10a484186b60d8409884588f671ecc441482d86b60d8431484568f6b188434d47b3895e21f20c3c87b10aa0c440c347638ec612d425d887a8ec720bc256882c8d3b050c237462b8c7e498a2fcc5b707ad14a6244847f0a5221d431f886e8a5311fc931886e8933032434e42f79d823b1c24a8ec4833322645088a191332287c0e78686831340a48c340a381460624509414983aa469a051c199161a028c1a4905b0a5240a424c818902921b1437185f9216a066458685290bf2028c1a4905b205212640c481490d8a177c17b83c2891f18ac4ab4149961a123c2bf81488bf30664294927905ee1ed2294c2f70312028c0cc8b0d230e43dc81a8625082b22bc13f8a8c85ef028c0cc8b0d091e06241a4905b00b60bdc2bb841517521b8c3628149230e43dc81a8085008229c4539920c82932c34247895123a60d2482d835d0291123e83185f9207d10560cc8b0d01460d2482d82f717521b8c3628573031225448e9835d082a05262fc8543205205242948251199e0bfc3d94415891e066458680a30692416c17b8ba90dc61b140c4805b230e1d3c87b89bd206a06b40d28089010a0be40a68029007e01040c688db14e61052247c199161a028c17b86e30a8e17a493f891a85ef0624051895108c6066458691d300b60d7417b84eb09ea13dc29b8543208e491c3a790f7035a0694044808502b20534014804111b629c4539818f0ec6088c114850d1d1e0dac3b3879b091e193478682a51f123bea3b1d20d082b3a7c20a915b1e5a05f44d5827f1121105617482f51e3a0ab482f8f6085ef066482d8b0d0146366c8c390290312436c2bb89510192474c294825102920d2402d884105ee06f43b187b302b640f40438041082a0e52420c0a31b36461c814849912a203240cc8b0d23a605241ae89eb08e2240456f41898332167c0cc818924f20fcc05181990bca210485a83c28f6b0fcc2f241898332028c4a8918721ee40d402d838f0e9e06940d99063047e26a436f86e70d8e0214020803f005214fc1218239018206b42e3859f0bca097c1f0830b031e)) (q (ReplayFast.packedGroup 6 0x36f46d2837d188d03760f283370a320f8c0d481bb076e03740d8818f08b643ec20383fd17e1101e0d883e30352063c1db842507fa30bc6358cd51a3205fc10e8b8c87fb133c2698b5509aa166c3fa437d82fe0db61e389d6866f07941a78337076e06ec0d480e117610cde11a83b707c606ec26881a9099e0b7c22d86f50846038400e929c83f30d3c0f281f901da0edc6c48c95199a35cc26a821b01da308c01a851920421cbc3e0833724b235d464982ab1a590cde61181a90362318c0c7817f13bd07e60fc8c95199a362428c8d4307c610948bd876b0e6600f410d8cd283f303b41a741e5869e1344269836d03ca0fc46c441e586da07940fc86af0d6e1a4c1a783e3084a146419b837d01da318c6c292590cee35d42f783fd0c1e1f743f0876d0f221f3c2c58d71092a4a1400784068b17494438d8cf286fb134426983f11a850cde1b6834f09a2134c19b867707e2361219bc1e50a320f8c212917b0ece1f041b1836d069e0cdc22b84d109a643ec1f88d12866f146419b436d83ca07e42c586f306fa0d541f18a410bda1c942988ce3199600f41b647258a32078c1f184250e4a45ec6b286130fba1eec2b5856d1a92494467747258a32341a1bec1f903ca162c1aa81e307c610946748de51ad614c44a1917b0ec229042f6837c8de707e439286f318f91c960fc867718f61bce0fc81e50b160d540f183e3084a29042f686f3128619dc6748d6b0a6245ec3b0837d8f7615ac2b6837c8de7379433d82ab1a79162e35786b70d2613442c58c7b24b2371c23286f308cd162e35786b70d2613442c58c7d24b2119c6e484650de71bcc2568b668de713442678b648b1719dc233c3e309a206c42678467175a2ecc25789e713f2446c4c3446787c606c42678b7b16ea11fc2578971223627921fec4d116f611f45b641e583f21abc35b8693069e13442678cbd190232dc626851108ce079433b83fd0b16326c37983570e4a1da40768c950ede323c92c8ca314b611945d6476f87c610941b2458b997a32dc33b84670a22162c4c68c948b170ff40f287e683f307e465e8c81196e14440f2867707fa1dbc2c58c9b131a32543f3c3550a6241a22c5ccbd0ede079465b86f30b151dbe2f785f10ede328a379c4d109a614ac298838b1929162e1ab83fd197a14443dd920087fb15ac2b68c9b24a232120fcc1f90a2a14646f241f987fa162c87d8d2501d200e41f1842503f21cc438b811102fe311a2c5c10308b60f8a1fec10307c6162c1fe845a8b1700e42c58cd919c643ec66185f10ff633943f3458b84360f8c01c842520421cbc39687c10f9e162c33b86f301d217c48f68abd0c21162e1f184250c26139c2f8858b0de713442678d21247e371a331c1f30e5e1cb43e087cf0c26139c81c44678bda17bc4398ca2869f013451c846707c629cc1a782230cc6323c60686f302061f6c22f876fa1f63222331c6631516307a331c04d07c610948bd876b0e661c4c3b7434f8cc6013451c81a90362088c52e86f302fe040c0c78a8b037606a42698a07076e0d3c6504a078d6e1abc3498cb70b9a19dc5034a5d8d6e1abc54783b70d2629746214a8f837606a4269834f185d2a2e02683e3084a1bcc01a817f0e261cc44c5870b1a3d29ce0268a3909a632f41148a731ad6198c62386f302fe1d2c06580d307f636f2539c3e3084a45ec3b587330e26311a071c1bb0352134c0718b5517e1297633b89ef8b9a2dfa494c92913c9279e23f8b6c87c70f8c539442f8caa15921f1c3e30c4610ba4d7c04d217612ce0fd89af044a2f521f1c6af0d6e10bc1f18692885f297421789ef174510be267867f085e12ac2588a04885f133c33f89ff096e27ea1f1ca5d099e2a2c1f1842f096619fc25c859b176d12ce26789dc885f12ac25884b3140a166c50043e39516133c1f184b309722dba1f1ca8b085e29744f383e313bd279e26784d313d212ac4f3442f885e2a3c919843d18fa36f42248a9e885f10c42178dbd153f0edc6b54a8f9b9236a422383b71aa52a2e52e89ef1746169c5458aae93df29742678a8f239227ba547c4cf097612d45cb4a8b899e2d5c52e89d8950f00e45594a5d836206a452e818e94e7134423c4a5d85562972534cd1b08ca344a52ec1a90362064a09dc6b70d5e04ea52dcc9b092a328a522c01b01092906230887308ad28e6285850f197928ae31090ec925324a44e5490ba18e2424187890a9197163c2cb850490af169c880483d8b2616844404081802a006c04d808102b63baa406c03b06cd1b5e06180c702510db628b84470cee341c1b642ed8dae07fc13a86d704320bb236bc83d03fe203413c86d703fe203413c833d064a215a405c6df1195200e204846e85db200c0ff82ed04e6202a508c51d0b5127b60eb889d031d270604f8581049d26ae06380269353016c3b14201819e00bc1008b30930b47940f9494b89f613cc2b1406580ca009a496c3f91091061e0c38ae891ef061c47b491b830e2bea480c1872311206e0c3881a8f13061c3c44877830e21da2fac1870be917860c385e0875b061c1d640f5830e03d2334c1870cd11e8e0c387a282e7061c0b941fd830e07f2283c1870a0d229e0c38b8e913b061c8b14891830e24b2441c187219122060c391fa8237061c08d487f830e49ea2ccc1870b3121f60c3901e827b061c09e487b830e) (ReplayFast.packedGroup 6 0xc242cf882b0bce313c01086a90e4a29ec18d912e8e4b0a8412f43098ec6010404381e70a6a40d48c582d70a7243dc1fc855323ba13ec09589ed0a6613d40ed871b01c206b405c871f0612059a32ecaa5153a11f4550430988b603fc20882b3075e0c2c19c83bf0612160c32d865c8d0b12ec25689dc8cbb256439291cb0cba1b3434287f70eba1d7c4e24725964a09cc56c472382e205b4013471b87f2202a388c1b901c1079e020808705be079a380c5210e02010420b83b107ea0f7c06380848e0316dc0b146f3a4ee01c40f340f3805603ca2f5c3f70bd51b1689d86068d6f045c09385028c27076c05e81bc882f2fec8c243a9949e227c5268bfb082d0d563d18ab6852310241d44249849205c48a5903e83cf14842b141b18a3a42520bdc227045238ca030c06100ba06f2027c517006e17c41aa80e9089a415c0d886b70ec21d9c0e0906702f603943e082910526184c09c865f0d921a1440c87d703ce013c39146bd8a1640ba17dc2fb03791ade22687ad216630a2357c52f15250c6633383190d2d1a4e2db83f3207a0f6c38f46718c3e23da31bc3f90b3e0f0a040c6bb0a7e1bdc1c7403180620202310c031104915ce0188572872f00c41cb4149806205221c9c0310725180601886708b7700c42dd4475806211d22fbc031238917ce018926c8b1700c42fb456d806243ba0a8c03102a1134e0188b9a89a300c460344cf806218020c5c031031503e601880f8896700c4843449b8062437224bc031187d11a6018909c88cf00c442a445380624152203c031211103be01880ee87ff00c436241bd806206f21fec1d70c6d0f8e0e2830d1afa43d21e3c95d08ee256a1c1c383078e296423f8a56878f121470a4383923e248423b8922800b003c00280a680a300c40f586890d1a164c86e8504806300c4028437d80b208cc8934379a2160d9e01a91fe869f13dc2778560866f089c5df42f3805e3382178c95f08ee12144b341f985be0b640f2cb2108fe255a0dbc0e9066d06c628b92268353163c2f3413b885a06ea071c52301c5043e910854481bb1db43c88468809b089c004403b85a604b2018c031007600c41f1867501b900ee33a81a90362063c0fc403180620f8c35b86af0d7a00ec15682ab08c20dbc23386930b3601344fb82dd01db14e42b0404d80760aac1f182ad08c21abc35b84670d260cd42cd836f00621344267812d009a2b1416d89591fee0ffa073cb7b13ce25c206ec13103f100ee1f1813b08cd00c60878c810062416c64a853101ba0f8c21280ed191e06dc026850d06ca1d8437681bb1946114c626803b01ce192c1118cea81cf416c64a83e3084a14341b287610dda06ec65185f301ce114c626907f218243aa0dbc03101da03742688655158a210c17840ed821e00c482d8c9501ba4984651846509a2133c5b28b6714b613541d88ca08063043c64080dd07c610940db84d10352133c5ea80490062323c22a9261189a057465180eb005a053c56286210caa24444d7817900df01bc388810a8063043c5ea8c8101ba0f8c21281b709a206a401883670ec21bb40f2804d0caa03b45628c9502ba06ec9118ca283cb0f8c21282f309661e1455e9096821f0794087804d01da037432a84d1158a210c1c1823502b20bc4939856512b249841a7837d0b8e1344267846516ca2d9c24a84d506f10e0e1f181b709a206a4267815d179a488c22a8d531a8611945b28b67095e276a0f2c0dd021e013432a851f07c610940db84d103520d8c28d8365007a1d843b586ed0e020f1c5628843029a0bc40ae845303ca012c912897d043233642b184650a560e0a178c3e309a2133c269823502b249cc2b291ad002e008400e8085075e414c4f682f0878f043c02680ed01ba195466683e3084a146c1b2876b0e320d8c2688ac5029a0f1c0ac897d17cd0f1e1f1842509a2133c8d68c6301ce2e4a1bec21b19b10de61be837918d50df61d8821b19a10de601c835503c6133c2698da91b1a33540759251076a0ebc0298cff1b72023400885150ada1f542c3434f84363332087c0dd069e0df4152926107c600e4081810f084a13442678993078e1efc68d83fd14d2344c5b28b6720fe12bc1bc877687fb06dc0d484cf20b626340ae8d15092a25a21e3c10f05e62af4543434f86fa040c06e810f07c610941e3845921f60ff455e834e87fb087c1f1842522710df606e85470e4e043c10f837d0c961344562895902b208da1bec54706fa043a1e3c2f3150d0df602682f3150e25fa1acc4ad1345043601d810c869f323c3df8d10866f00ec24d41e597b22fcc0ddc46520fd038e2bb869104aa16a206ec34f03ca0374071851d07c6290427b81ba85e3166c0fcc4cf0fea0d6425784ad13c906ee0dd81a9092e0bc406d40e3866e07e406e834f07c6109426983fb16aa0db40718dbd1a9e328466a821d0a2e417219bc1e5069e176c0fc80dd07c610941b6833717e236f46a78ca10a2e089c82e436d846a0564044433787c604c41fe41f981ba11841f141e985b622b206ec1e5076e0ed41f181f9084a037492c8337194236a46178cd51b1a00d4048805303d20a8c68c433789a20cdc1e38d9109aa11945b3433789a613545a940dd83ca0edc1da81f9035206c4269818f01ba31346508c9b122a0db206ec1b103ca06a40c783b7076a07e426980dd18fa))))) (q (q (q (ReplayFast.packedGroup 6 0x190c2a248dd828a23720b2c07b206e0b5c0b24993910203aa4c6c02f20f112ae25589fe82cb01d40b287238e460ce24c3c4eb09ee18ca4bfc613220d2236446801e92fb15fc126488da16a1c0223bca4b149211dc52644c5898a22324b4cac5167e49e4446496781360944127816d0b72229a4afd26f0499245e485891692b70bf4300494382ce3432491c95d11a62d12490d265036640f248fcff522423b4248ec1b3058209ba48ac0a31822209a488c251248e14e493748f78136094246ec40d08dd235611382211e0d0af687882bc918303bc3a348ad8a2e146c4a18f629113162c2f9845c90bb02e442e487585420aac08047218a6e49da203c4070e4121ce08f802690ab247452684851491210e4408658836b1afc0da88fe905715cc2d4445fa3ea117a27fc6df0bc500c68cc85770e3e00c20dcc4ff09e616a20d3c1a70372036a412c061041d02b68c780ad24e1206602e82148e23006c388480b945618c23fdc449089a3d72390c66b0a091c46009871088f71c843218504878f0f1c4b28b3308fe2cda1e3c3c7090a11ec59d41cd839a222221bc437089a3a1221ace3b1c8a10d471f47f78886111421f8ff48fdb19a40b984a68bc3178483247e78c9e194c1ff47dd937a09aa3ebc3b701bd1efe080850283cb079459247bb8d161a3c1ff4785920e49a23b7cc5702011d7e3a3816701411d5e0ea818c81bb39a47e98fcb1d8603747e847179cd2034c0678e1e823706b40d2811b03190b0e2a082c28d2b1b7434a4711803a229a379c58b099e0aca365c01f03ce461a35cc01f01461c020a5c14b03790a7614e85048d4f08a4573467b845e44a2332c0550d4d185630a8e530a12394230ac50f0a2a3a322d9d18b0cb913e60d38710893f155446540a9815222ba1f2c3bf013e096a1d7c66909410c2635586bb0bcd07c601987170e1634aa0d4c09b10e9052639881f0803f079c11a83090c2a01543dd801f03521cfc27c82350c2a0c2402a801f03ce1eec00d8521029216cc2b041a9803e08d404481a90b3e47ca0d4c2350112185400f830903ce01543dd852103510b1633e867b202906a60ad823505be0efc00d856324e6159429983af0bce1ac4259849f0edd007e11a830903ce01543dd801f115608d48ba40a987ca2a6200fc52103ce08d4184805700ea015430a80e103be0b140d391dd003e006c81a86f3003a06a405442c58caa158c1738535058906a6290810308b62b1432886570cca15840d48505081e180c1d78453077d199627b855309a2108c24e866522a60efa2dec6b9094d16ce27a8d0487cb0f9455044df82fe14543a541e780b214e411981e6815308d4054446789f6137c2334589a0ea16222b3c5150a323bda27dc0d308fb00d436582b688cf034c0488bed056f00d467d423d8f36122a0fac63f24c904462b581f48133027404c8150815302a404490350612015c379811100aa01643dd823d056e2384472827308fa0b942b342b787ca2b6413a8a4c847b2374523827515a902a630a830900aa01643dd82b7022240d402b86f300ea03840ef8ac523ba069c00f83fd142e18a421280230dc606a443f85ed0a4222042a9864b0bce03ac23385f3076a24dc19c875f01523c94794823d1e4502a601a80a90436479c7b941a98b6606a215bc3090c2a015402c87bb00361cfc0a4896e83f342341d741498b3e052468286e30b66179a0a4d2730aca167c68241118612016402b801f0036185481a8041022201d40a48ea91d32086c0fc80710f5907e629085630a6a45720a4d1dd0c2a40d418480570de601d400f83fd08a21154065805500b21eec56286510cae0b6415182b70292215c50b4149a06a0c2402b86f300b218540a48ac505b241f427d89db158207e215bd0350612015c3798ac5003e185429088690bce03ac2cd859f126e0522088c30900aa016402b8615206a4774044812b1d321eec0448ea923ba086c08886f312b10446754821b1db6109415b82e5113e1d5c23287850b7a044477147bb8b1a2d8413741118c96146445585b10fda167c0888ee68eaf1d5c51f858d04f228a23d6ca4b149a11fc48e478588aa113c77045bda01211447744149829240d418480570de616f4184807500b2185481a8ac509f62db45b389db0976412c16c8b2089f747743c2847f121a13ec48e4785a3ba29344ef84fb8f0a3cf42328f4b08a213ec74c478584363dec2328f7f08a23aa47c0817f1cad16f604488e111d6224c47284bb08fa23a4172904b11a90526184861523ba007c1fe8089024a015c02a814900b2006c55582d70b7a22aa139c8c111aa09cc44f476f8b3e096c1df92172366493a3afce651cce08f4735457d8afa0eba3aecf511e9a19f47934615876e0c2402c8055003614843ae808907f6177c2c6875f0c2a0b7c2b184d104b62e2412f4615876e006c29086b905be185412d475f8eba02241fd82d70612016402a870f8b1a22aa30ac56324e613441a28252822319dc2c48c210c2903ae1a2866f07fd0376075817f0066037438781108ebb0c2400f804100b200741fc8b6112022c6c2b2472f81220de2393c12513d913ee7a6817f1c990c263b180410612477431481e7010e04ac227856507f2021c27d81db02a60a94392c0e1189e04040b343098082021c8f981e70a7214cc27d84f50082021c3b183f921ee) (q (ReplayFast.packedGroup 6 0x1a8425cc4b9096e279243ec4dd10ee21f2454c4dd05b2240c45443a987c20ea2481c0a30dc2419443b91bd0e2225ba465c8770082021e50b8711010d22a626e82d9024221dc43e825f04b61b4c708831b047202244b780bd0fd222a435083c2914f2d7c4538a488d430f8406c892d0d422caa454c9f908c22d7c453c281163d217e296885e90fb0b6483046a193961a8457c47b18d661aa432c44dd8242137412f88a88a5314a490b465b8d76232a1dec023142e342c8ce83bd0cb6443a36ec1670e7d196e866852982ea493a26ec87709ba22a4192896e89bb022407e887c881f103c1d742a9a21e25ba090c0a31e661b7426e8877059a0b64453860b0ca6193c32a85230c46186431482ad054a0abc48d81210f62216c4b7412184ae08e4799891b014602242c188771d36476424b81950a52196c09083e110421fa45d382a9096e2172090c37700e20482453c4dd05b23d248d88877120600fc488851d02c6229c4b74911920602244f584dd10ee0b6448a896e920713741668f4923621b7443b8903054248f412b89110dba240c26e82a104ae0b641668f49011221dc4b7823f053e13dc86f8915a0ca26e2488c51d0cae058c4ad84689207137416c82cd01121b7443b888d05652406287874a8b770a8c23043c786262be2090c257047e16ec32d8821078e0e0c140897b129204844cb8485178118de31b87fba42a49ac3fd8ea291971ad430440ff83da03fc8fa8245004d0c3e4e189f3061e273a36ec4dd10ee008c04482d9142e26e488782cd21be463c36e8910919313bc2d4454594562a3226ec8770aca21f404480fd058e476405188a9064a42ac35586ad0a8a46c491a833d123613740d588fe915321dc43e808901fa0f2653a83c9142509d6454827504ee0a0c464427595da09d448148a9915229ba461c85b04dd228635986b50a89127624e83ba911b095413687d912dd09b68ed805923b202f4136488387ea1bda43ecac505ce028c608487780e6022242fc22919c113a628684e906d516662cc91c690b30c94173485380e6008c8a088aa831b068c0c640eb8dc603aa028c5a100a10bce11582f283fb0cf40fe480d867a21f23c2c233122915ee0398784893f15ec24f444988922032424d1d31201206e24d881a8eaf13b443b47018936217a336c49b10b10a4633682908dc31c0400f424981820922309c3490c250c6637083188d0f15ec4654145828a2b722bdc57b05d9126e91682ec86b707ec24d41078382041a1a0c34106b5071e0e386868e370d5c711468383aa3fba14ec16d053918de3fb8ace87f33dd47bc4151812e026c0a84279918628f44508279144d09ce139827504fe2b320c3c015148901ce03982cd030d045619e81150ead0c2679382291fa90a66013816710a501ce1fc80730b5e0c2414c42bd857a158a184c309111a18dc03945eb84b6094c1fbc25b05ea097a184c0730b3e220c341418785321c6c42480730bd6096c4b1823321ee01f403b8309003e0fe4039825b12c643fc6278186861301f403b85590aaa26dc62883f721ca027c1c883090e8e10644a543078be611c214ec33d053a0c1a07dc0fb037925fe4fc8a4d209628ea2f5c29900e617ac424825e830f061c829471599f6458438a45eb90921c6c4bf801f111a1b8c2f5497f80e6212412d871b104e43dc4bf4891933a294c1898a3a90770cc44488d0c8603050c8c586bf08e90a5e14b83008fd32dec4ef8b251076264a367c87b109d048636781210fd1264e4ef9147160925fe18d921720a50a76123829d0609117e22f82b292cf303c11b494b827e11c2496d04b12520c4c46ec30d1615220e11a8298909f026c129457b8af601ca424c59f00e51c6e1fc871a8d9b089c7ac42a98d9a0aa426d471b8b5e01ca2dac5b507fd157e06c80d7037911ee23d83fe880b220c23441418596083a039c14100e60b6c509416585ba37720a0cddd05ba284c039c219080a01cc0b2855f0a7205041fc81fb000e076c424897e8abf43dc20282d7246d0d7651c8a9082cb0594165840482cb1014039835d02ca08640fd8007080a076c039892d10490596578807380e6241c38d8073880a01cc0a982cb0432476c202807b00ea085410784f52206259c3094073880a264c42781590432076c03a80730abe434c0a9927312961bd403d8a3f0cba16cc46e8c110f46059c013851f037a0594514484f8046264c32e884f0432028c4d1484f880a076c4c9865d00e6213c1fc89be93270b7c202421380c2084a0fcc1f90a09235646a8e130436381a202c4051bb913162628f56880b0b346ee840505b22a32488d1b1092e199c26b440584320d2c17383f90432101487b91a0880b1b8c0f58405220616e483b89c7221240ac4c989108c732a6c31c8aa094af0c445414a4182e240da51fca9b1542120c5524093861a024a51cd249158528ae55383131359049e0938117004d108607c842094530acc0b8829e940f05b44334931926248445504723913a1c8a4ffc03f1e9204d224dc0070935157e35f855f206a16ca3fac4a70d0b1fd434289e5095e2dd24fcca53149a12ec4ce45bd82e6128a0d7c1af0b79279e7958e2104563f6a4cfcde9133d2776291863290bb12ec4ec472586ee1c92269c4d310b912ce531892708fe29b20a5c4b3029526be2c5863288eb11d493b85049347) (ReplayFast.packedGroup 6 0x25c2d382570462147416d855d0a6e426411f918713b22d5436a890b1449065e0c081831c79025e04b8325012e0b5c04b8915032e06b405e81df10620d0c16a82c7104a2bc44a64915812e0b5c04b82d9122924a64768846922b025c478c8f105aa253448a828322a12456141896c91e32394445848911d122562818268909f256c5e146f3845a08a47034317924211c2167c2cf12cd092e53f8b1e840b064c867884e8283482c219412f912a24b425a828513e104764a48214822b0c5c51140bb8ba2239a04bc12f04aa092c6e18ae301be047489a8613012e02ec08a85a707c20504478411d840a04bc0f6825504961bcc08e85a701be0f84478823f078e10945718dc30aee16941fa83b324f2279c3428803094e2b14354862910851bce3798205840a25ba379c24b1bc2037c1f08ae30b4e23c442382f1116201c2102c2db05ba081208ecdc3023a36d2102c5a70dd204bc12586f3040a08dc57181a70aee07b43df85a508ea2b12102c0bd046e08241028207048209540f689428de70b74133c2db108d092e84c82670de6092c16681891251092e48a824b13b11bce16e82678de6099c48ad1871251099e37985a70dd204bc0f6826704ca24544ec919d16aa274a4ecc3fb0766126248ac34915ca150c4ec89148de7169c374812f04820d2412a81ed046e081c10482671236162c2f989fb0c7a1bca4fdc4272329274e7138a22930703fc15949438ce218f402282b301fe1172478c237146d050616d81408f7f1efc5b540c787b20f5c0638ac891bb436c93c866d237e09a23dfc2c9181d1ac6205891a855309a40d681b30f7d04be12b8331025d07864788b35050a2e62097c12f04ae23744a182ad05ba0784578885483c3419435882dd059a0aa40f0494391ba04bc42341e19306078449481ad21b62092097c9d31722095a08ec11d025e250a46ec2db04ae274c89591350b4e0cc416588dd130727ec8148983125201741d983dc946f2bc44bd49fba1b624a651183fb16aa389a46ecaf113f625ea1e3c92911ba0f1c1748311125128ce796920d1f8901765b5820f130601741ef49fb913e293c1f48a4c9357030c4d544818d5612020e3cb5d163e071c5b1498b936e11c209fd13913163af2050c0a1027d27ce7f282031ef11b1615986c50ffd1c6e77f8f311e1e1c6c79b46d58daa240e4fd89f28dab240c24386d48d2f1d6434b4a2b9f7e44e47934a2982fa3a1a513c2710a32143c7fc48f396722e9414288f2944b3c9c9068fbe940b3cbc5738fc6883f17cc20f49e793ce10a679591391f85109e213842891bb2374595499f933e29624fdc43b087a3f1a0a1c14308e227e635589d4885707ec814800708e61aac23a442988563fd4214901693e73f7c2208fc293cb281425889fa93b317cc48d40ab802602aa4eac6b30d7611ea4e7cae71f5d02de05b86f2938f0b7c04349c39d4a3a4c75e821f15cd26de35986bb0d7e11ea4cbc2cb010d1b1636291f488733cac749817f1c9110de5268a3714a61ee44ce4435886a10dc21c8e789327006c26b497f897a26924bdc89112fd259606791ea8e2f1c5c06980d51bd524b64e78b35096a2ce244ac89511e212d447942fd85fa24b24b0c073115d256e25a8bb886b312ec1ac427384e6256a183c7210a0a1e8c183495ba48a227a48bc62910a921ce6088872883716e442442f185e2106a2c4c52123c104f628a85892041017e02f83f080cb028409e80649217207c48184890da9240e485891712c20c344aa46d58daa240a4a4c01d00c1179e01185e6925b15fc33949258286304493b82148ef7438c45541778a721dea030c01b02ee0182491c52101d90a7e07b829e847b1d9c326823c90e745fc239463d826621ca31dc63d0c75247e814917f00e12456828902908da11bc2a0917e9197148484a463b8c761a1a442c0bd0e3d123e2478922896f232c7e1888502fe398a255ce4702fa3a3a1a0c67f096e12aa0e0c1c10681240e4818b0306222d2a38dc52f0e35232627e88c8861f24541878b3906222bf20e3c1c713b107c60bf81f088673cd490a8fc31d7a10cc7e04915861e0c4c1868b0e92232a245124769843e3f6a2a8c7e50fbe1da437783651e423f142a88f6a9197232c73b81811c75240e36a89d49197060c0be8ed4836f392478a8e931e4206dc795418d83560632426c07314c2285a419c62908c11ac635f86b10cb107fe0ff883304ee213207dd0a3127903de07b80fa8e1f1c3c685432b86560652442ce9322723af23c8c5230ae61a242d441b782fe06da200c7910801178644289248af315e42df85e08837106c4b248a98046443c50b487d8dde154243bc50f1b011a8691092070b7e1bda329c51d01d911d6889847488d711ac114821b1ee1193e0d283de8c333f4c73e817d1dc506260c4919c89bb16fc5fd4431923e3fa42188fea877b13d4276856085ff0c9412f41218976272a043c4dd05b20b3409080870ca6193c30c8629055a0a9412f80231196008c43b8d0b142e443c1a483ff0afe02f405183bd01b246c47a48251210a0bfc519814a810f137416c812110ee1a8401f82ab04be008c04346a18146137416c812110ee22a421286a10dc2010483291b11e920dd4925884909da341450b46a1915221f426e82d9024221dc12f825b0da6384418d8239011225bc05e83c30fd2))) (q (q (ReplayFast.packedGroup 6 0x64a0f0c84f097612bc5de413f827e186209bc577026e45120e3c8b5157e0a1454841b78d5626da0dad03d07b216fc1c841a98a1e13ea027c14b009d065e4ef89db08fe24320a5c2dd0229037602c8762818f3f543268fd8809f013c08a405da052126402e404f85b6013c08a409787b62dac063404f8296169c02283b7076a013c29282c91556025c020812f01060dd402a86650b06037412a889521310376212821905da095c1598239213208fc13788c323ea170420783c701ba46940d481b5038e1b2425a819716e20a145914097808a013c55582c9029616542d383b7076a14942c1823711fa06dc12a8096838f224c4f083e713ad06de159909904ae08e42ae84f7069208fc13791f5035a128c33985f70d8e0f1c38b819683533cac7368fdf1f9a146427d4197836a224c46881b711c5052e027909905da082448d884708b6102c5624141828200cc01c8e4c82833a6401a8e3c827f065c3154101881a21d2027c04f022903be36b83dc816f0f645aa40b1840e218a027c2a3008a010c17685250f3e426408f84510a060f4c38082070cb62122022c045009e08d48f98086809f0114027808705ae0114027808702b2169c29d82cb016e0ab4058880d04ae03bc4b78257067a148c3058583137202f411f85c110b619c42fd83c70866071a077c08700ea01ec0ad815921be3a6c1078459130d02de022804f010e0b2c058888d008a013c058808700ea01ec16581590566095c07f845d0ffe229a058c115009f0b5402280ef00ee01f402782af055a02c40eb81fc8163013c15682a5055e011429d80ef045e0e342d3852304ae15dc19e8219016e313c1bb8101048a02c2080c7470202482c2fd84110a0a13741a340b78a4615dc19e821907ea02c43748345047e21ec05b830511421412077c0ef009e0ab469940ef808a013c15282ad055e14ec291822f0432169c84c8257047e02c61e3813f084a0502055c03f02b2020a027c0450a7603bc05880ab0b4a0a841558255061603bc2b882db05aa011429d822f071a169c24d85c10b86216c3ec82691b9e04bc0d6804f077607e4423404f84d206b43ec82610d6a08642c183b3094e1aec35a86090bda03dc0a58425126a1f8c02740ab85b6011429d89290155052e20e8463232a06a40da814b09622dcc30689f2829739dc0a58ff31fea3f8c01a860d10bd06d64758b2b050a2dfa0d4cae70296111c25b8f4282973cfc1018f06825f005c8e140f7944e09c479d850b1e6d013e027871b03e61ca439884311ce63f9c0f88ece809f2b9c1b287610e761cd4575804f01ee04bc8198ef90e863c0a097cf170fb6392a07bce970e863a42027ce4f1d3a3c6c79f8ca5009d02ae077857105aa0b24022853b045e169c05585a501ee02c41598257067a08642e0885b047e090492e829b0e8e117c132919481ef0b6c16a853b045e086401f80b105460cf442d8303084a06d2055c04504ae03bc2b886c30d760b6c164838d0b4e16941d980ab056604bc03e807701b2035c0d480ff01ee11b40a5412f84ae0b54164853b043202c4159833d0b8208fc92e845f0ffe0ebc18788f303c204bc21440ab867a0b6c29d80ab00ee036406b893907a602c2055c2a3007e0b6c16a822f010602ac2128219213206d619e86b510b61fbc2f683c7140a28cc285864d0aa21842077c0ef008a14ec16d8e0081df1654155833d0546011416d82c90a7608bc1c68419137201dc12b86cf01de2fec20940ef84ae165419e803f01b2035c10281b501de0e4c22b89a30d61106602282db007e020c388841881df04d43e6923d01dd10c639d87350e863e648198f6484cb24441328ae70861099621a89111d561abc558420fa3b6083c13280f910c514ee16e89c68a5326ac1ee44b784063c32209c52907750e3625b838d0a76011478985c30cf6021c16e841286071ad435d82a306050f4e1558b9f0c790e3602283d3071a01fc051438d808a021c11783d313720e32329c7cd1266252a1c6c045010e0b5416e838c87a70f4c25bc4b700890f4e022808705ba0114043822f07a6016c2d382c905aa373c0418017007e194c84c805b12a21d3c8c381b3120a14fc58889868ca742643a79187237e194a25bc2db014506de25a88a2827f0f1c0db8a3315ce143c4e18fa9096e03a409f4653855208fc12a881c883f1aac4ea916e87a701141fd83d3083e0b6c16b8114883f021c117826f08330b5484c441381463c4c8c380b0871b24fc8ac406b805e01aa175c23101d90aa686d82a8818b2b9406280c907190aa646e927909d635fa04bc51d025a025a125c7a32315025e47e826b21310116022809705b2453a08dc22104363812060c22715cd011604b80450182046c4dd89b912dd046e02281148183025c0228652817309bc35b912a808b046c15682dd008a046c12a809704621f6457181a70b4e1474374855d11fa0bac29b85350e422f8c47f81db226e057405c81290496107c213404585ba046c12a80970462147416d82ab05424264022826b04d219b415488950182031420984191301046e08d81a715c60b7436a483185b62b1236ac0970b4e147437485f70aba1acc29b82db11fd046e16e90990236025c12b8231230e08fc36a85a7043214742ae83c707f62d544c3842514551b5636a811b812e08c484c833d0a3a046c83d826e8dab) (ReplayFast.packedGroup 6 0xc616d901902b20b5c29d834705da0acc0188711010a005c30091150c0e09260a1847880630d1c01886c504f102ae29d8e010a760bb4055805700b611d432e424394fa07fe13f88de834709240d1859b03fe0f740d1862f0c46342c16b8846834707fc1ee81a30c520b7c31c41a383fe0ca4310852307ba0a94156860b0b0618cc0d183f30d0e23b4121819905962bc481485410605068e29182ad05da0b5c163915b0346163c18a432983fe148c1ee926922a61f9c68582d71bb90c9e1c38472862b2534562842b15e10c164a28a9511150b0e19f833b15dd09b64f08893050a272a0ffc26d07ba07fc16f83b708c228fa136c3dd076e09b40ff85dd05da163c2cb84611086211a137c6b3058609bc3ee81ad060909b60ff826d05fb0b646ee426d876e118431b88b283ff0f7413682fd025607fa17ec5dd1bba18ec32c426d84920f7413682d71a1509b612483dd1bba0b64685424987ba059616d81648487131417341efa0522b8c03841c183de0b1c0e0811b15be097c4264209919e278a0f7c11b00ea0b9c0e0825f03be01d41a281ee83830a840e083f500ea25a20e0c3f5023601d442c82e703be0c9c07e831506520d1457881c083df2bc48c641c180ea01cc48c8a1d141e283450f89991416286c50a86d10c6a197c0b081390381046e16e811a83b701b486a8cb8832306445a741d195c6370c0eb84d31a19046e06f811b00e6102c0b3411b82ce046c155825e82370b7408d8ae303a201d470041d180e601d4290855d0a6a14dc47f41bd867a27dc3d8883d0d29046e08d80de82e71a3c34581d082370b740b3811b00e6102a08dc2d50235009e12480268237046c12f817282370b740b3811b046e08241038953037906fe2e68288837b046c16e825b046e090c57181eb00ea211c47f8ac5037e06da08dc11b02e70b740b3c0751bb9046e1858e110da608dc3df82dd15c60f8403a8073108e1ce4247880312561a14825407f899e0bf41ff407b94ae2a5a03ac49b02a6056403d807500fe076c0fe82cb05ae46a4198826c813b046c30d407f82e601fc0ed809d2162059a0b9c09d01bd05c628a911d1c1102760b8807f013a01cc1a4834312dd05c60d3809d813a076c0b8817323ba14848f08c8682e702740b881ef01ae054c1ba83f509de13cc83584210d3a05cc16f83cc82e707bc0b8809d07ea0dd483584f302a6035c27784210d3a076c0de807b00ea05cc27583b705b60b2c369821508ee1a1421841ef83de02740ffc2df147d07be0b8913522560aac1db825e82e30b6c23d81ef02a6157c16b8153059601cc0ff817083df0b5c0ed847b05b607ba23dc4b701ae054c039804512c6076c0de82db013a0b7c12d809b10ce03e423d8478896f01cc02281db01b6097c155912a89631f5c0224421813a076c4368420895b01cc45444a3915a3fea24ec28116bd058e28081628633420c18c9144841f04dc3d0416785ae01cc4b7409d813a01cc0b38045093a097a0b3c2d70596126c03f815300e6059c24e833d093601fc0a9817182e2083a24ec49b02b202745c8449b83b601cc16d82d7168625ba23fc6b30d521e4223dc0a30d39117e9108d9b0c8642f204ec45f013a313c88d445f88be01ec04e807500fe0edc039872712c607fa22fc09d024a37fa0d7c50b035d0f9e37983e688bb10447af85111ec11046287850b0a123d8a04ec12b01390d4e7438f5920361cbc7ff43458686370c841882483df01cc42841af8c9a183a04ec1db013a321a0b3c613142d027603d815306a6076c22d82cb013a0cf40d7840d02ce219c1599205148247d20d7c35308b60acc90281ee813b0b2c16b835308b601fc0ed81af081a1fac04e83331099027603f807305de219c03d816700fe076c03a809d206e1afc051918a813b1c8c04e809b05320edc12d41af85960b5c0a981af06660c7c136c07f041f213403f91d921be09b430984f511ed06be03991f305ae0b7c03f820f068a0ce44ac845f0d0a06bc1da921904b5083e03982d700fe0bbc0a9835308b60b7c165807323e6083c2088684841f116c03f807b00ea076c4ac865d041e10c62188f5904363e2a218c22904463c1a107d0df0a7a083c13641ef83de48fc208c1db08221fcc43343538c520d4a122c9b5048905c60b88a0686a70ab419e807305ae0a94317844f08aa149c374843102a60d4c03d833d03b61174392445f800e329c10f8dca88bb0edc21ac25f0cb90d4e85e83530d3910c622a8dfe86a7262c3218d9b00b60fd41d28080839b0d4c0e641c986a610c40e488d8886712d425d8a6488630d4c0e6895c8847426c701821b1c1d0086010840d12950d96286836483a3164c23d41cd83a20732135d0e3103209aa20ec159010d106624e842282f705ec72a411d823a1f72209c83712fe29b2207c6e30c2e141a205c3b700890f9e3668e2c8143028403843dd876e0f4e2cf8044853b008414e825282a3054409443ad9bee3b241158e9287273dbc3b48f2a853719e414d43918936230a1c6c49b0ead0d1e164899686830bb40398864861f01f43af43038b663772018d1fd00610a6e288866284e3148c1d6426592ee0d044f2424595862ae425a89b283c3461c53c41b383c2280c50484ad13f906ae45b91c1116a0f9c55440a1835606cc0504205a4ce49a20fcc26f0fba06b486c41f3913a)) (q (ReplayFast.packedGroup 6 0xedc7d140d581aa09247d0852f1cbe3e7c1248a931f4103561248fa100e60edc7d1825b1abd01ae78f806b006a3982035c1491ed201ac7dd852f1e3e087c0f38fb710ee1c22035c06b020a032c03981511f5e148406a8fb10a6e046c2b041519e3e05247b4806b1052387206ac1491ed201ac70e80491e3e087401781e71f6e05447d780d500da1be437d86ed0e560e047d983b51f7a382473040d580d638740f380d51f6d054603582c6820b079c7db8fb909aa01ac70e80d511c901ae03581e71f6e05247b48f1f1a46092401f82ed03123ebc29091dd003e34e41218fbd0e8a3e4c077805b02a2020a077c2ed007e03bc097852880d73aec0ef842500d638748ee84431f5d01ae0a48f691e3e08744e78fb91d7607c47d9835702923da40248f1f043a077c01c81e71f6e078c73080d1012205fc05287030e0a1bac37d810500d507c60a48f691e3e08740f38fb7076a39847de8fb901a2137a0efc1491ed23c7c10d81df22723eba0efc1df1d7607c4124805b253907c60a48f691e3e086c0f38fb71c3a03540f88fb31cc20adc3858731239d07c60a48f691e3e086c73083b51f7a38240f8873083bf3c7c75d803903ce3edc0a48f691f62014c10d91391f5e084c28a8fbd0486387406a806d0df21bb41c081de848705247b48f1f0436079c7db801f076a0f1473084671f65084e78f81e71f6e3ec40a48f69043644e47d780530426387411a86e083e339840f88fb8842703545df41e79e3e05247b481e71f5e086c89c843b1f71079e0a48f691e3e086c1db83b11cc23ef47d98fb90357382428a856b01220d6439481710eda46aa0c4c1491ed23c7c10d8ae682933c7c0a48fbb045206ac2e685d11f7a06247db41ab9e3e05247dd82290a1e079c1098fbd076e090c0d5421384260a1c7d9856b1e3e05247dd8229051e3982143c1ab0762090e7db80d31cc1084e78f81491f7608a428781e792ea3eba0d5cf1f02923eec114850f035638740f38fbd0b9a090c7d787b30e561bbc3e98fb10426028a121c1ab1c3a0164020822f0109084e0d5822f1c39079e78f81491f7608a428781e71f5e0edc7db8e61076a13ec7d941e782923eec3538f1e8357019c0f3814902363c7c7dd87491f6227d439586ef0e5a1f3c3a0822903563ef46d088f8835722bc0d58261059e167c84c41ab85120a1c2e381aa83cf3c7c0a48fbb0e923ec44fa872d0e82019c1148b6b176a09841548287037e0d2c7de889f1e3e05247dd8229142637848998255162e3eb20a4cf1f1cc200d40f38e1d044e052473081e71c3a033c78f82270dfe084c1218fb084271e3438583c91f5e39840f38e1d019e3c7c1139279078a084c7db84671f660ed47de85cf07dd084e1e48faf1cc2079c70e80cf1e3e0ec410943c983ce0b1a0d1c0630345090e025928283cf090c0f383c91f5d090e1198827010e0b440f38faf0c8e09244f58ebb0f0a110c230824287932b9c78f42c79c3a030478f4213856e3eca0efc3b51f6506ae1a5804e821b110c08641a793521b820c4c3b7139d02b60ef8eed1a16062416380ac8313077c6858eed034e463c01185771422062404380a30e22467450982d1042a06ac68041898aee28440ef81a71426389c6858eed03560b1c0c441df862a069e8c7801d04de069c6e183c90426077c841906083bf285c0ef83e88427008c256910f03be084a1e4c02313720f2218ac07506290fa62bb925e8623197c1888bc6879b0cf441d4397a1e60b9a1bdc5a71af50d7619a819486b300d49078c7685f707bc00e42119dda028c24c41ef84220d6417d82cd05ba01d442681ef12610bee1fa821106b21494291811b00ea0b9c42385bb12d10846275851d06b20b1c16a80fd04222bc417d43598a76059a1a2c07510f2021a19fc3c70fd2412c51a4339a30e48aa194c073008a097a18ac08701bd0bee509807305f6102c17f42fb80ea021c847427985aa284a137c075010d092603a81e9846a021a0f0c2550f4106d60e181b48363104c4cf41ad835a26945368a5f081210ca0d6c1ad097612bc531840914cd06b64d089a708120d62042c08700ea02120d1c5370ea1066611a841c82eb195c2ef8564818b09540ba819904aa0dec0ba81ed02e61eec062857703da466438f801b083e0f7a062c0c5093106662e1831f102d05d62bb86930f41017655188af07d22a82018c3d302c9007600e83dd06920d0c0b4401d803a176c1fd83dd076600c40d8856509320b6453c40318a3a0bac16a81e0803b00741ee81a3068e06b416d8031230e0ecc02e40318346061c1ee8168803b0f740d18031055e0a94156860b07f649342c785d70a76061c1a3858302d21c446ee82db04de06540cc801d20520c0a00ed247086211ac0ba89b506b9005e00b801d0109061e16b82d5011100c60d183b7006202ac926834704920b5c16d81870d161a3c24b91871155061e0d183b70062493412480ab05b6061c0a9815902b60acc0f490db01920bec26b41e9876e493412480ab03d1092605581ad811208bc16a918702d102ae2ce804480630f7405582d705b6342c1f980308157068c1ee8031011208bc8c382d507e629e2018c3dd03460edc1fd83b30b1e165c2ee85d70a7602ac16b82db02b6056480c81870062092418e818f09ae06b43bd424985da0ce488a88ab0e22021400b83970491) (ReplayFast.packedGroup 6 0x15dc082804506ea008429d837500ea07b437480ad13162b12056c4511305008603e824903da1b7485589b1221a1aac35486ad0042043c14e408180ea021c117835e80d7046c05640498a4607842bb87a1035201d4043807701c607b402283b523be0edc8b68c5709f20ddc1fe80490d420204238404980ea316c024810b00d50786291857703da078430e850483c3169c29184f70d1a1a241ad819101c60a9410741a982e2038c29187a123fa1874152890700a207e409b4191817a0e420b8c3dd01bd057e33387dd12f9044643886f6820315c42e240ff822201d4043822f02e201f41f08377021603fc1ba879f09d613b46cd84730d7626e41f28d0481ff042c03a808700fa0d1c0b8815f00ee01cc1f0836f02020d840c88c570812114407f924f056607841df419180ea021c03b8377032104061bb8c4f04ae096c1da81010531057e1f0837700ea057c0388822832311c4237853f071d05c61f083d3078504460398e0c821701d40398783032214ec86040c380ea0b5404340bb805e00e46fc406b827e065a033c5bf07ae14dc2a186f707b601ac03380bb14f2061c11b40bb87b616fc37b83d70a6e01ac8a0816880d716fc1eb85370dee0f6c03585af0a8614dc0518af10b620b6413a82950b620b5c24485e080d716fc1eb85370b5e16fc81e80c307ae0e2429b85430dee0f6c27a823705b6020c68280410089019e4298eec809b00cc1b4876b0e32243c007810a800b01340028ea2809b3a8c1138229050d00161608ea3000a0ec476f8ef1076e3bdc722806b0ace019a002c04d042637f429080051dd23a8c03580bb0ac22d8429b8111113e0344722411181960ea205dc04d042637f47748e451de2034426a811b11c901ae02682131bfa14840028219043a03b4758404d9c8a01346fe8ea300823bd403580750176086410f924b1d6102ee05d8ee902223b7c77a81a91d4501ae05d8ee902223b7c77a8ea30a1e01ac27d4111876a3bdc77a8ea304523bd405d8ee90b963a8c2878e09019f2b4c14740bb85523a8c1db8ef701763824394876d1dea143c0f340bb809a37f410c826f00d5019e0488e0900ce0442035c04d1bfa3a8c77a8219043e037475840678ad60d6425a8170809b391477a80cf009a3bdc1db8067000a3ba406f80ba809b173428480cf0056019c00287151dbe0ec406f88e6800b07c46fe8e45019e00ac15b8ef70b8e3a8c113856716621ca4398872d01ca1c2c3a0828904c2013445d8005014e139c2b48eb9011a094c12782e907ee0a4c03542b7856e3912160cae71db10ade2cf81f11bfa033c4b042a987623b7a0f8c2a904263bd4751850f056e391476c87130e521db416083b703e23bda160c2131dea3a8c2878ee90bca13ec1da8ede856f0aa45738ea28553084c90142879bfa084c77a40f181e20a3a125c2d123b1090e38880848427084c751423584e6106c08a4213834e485476c41a7849208d40d341f187623b7c0f3c56b01220d640b8839f096a3bc20efc7c70f8206ba054c1950152077609f89ac8313490430741779656294c13f88ea82af14bc179415189da13f44768632823b370c8da411989563bf2032c21f15c10186155845a8077018401d855b1061018601d81e70bb617642ea851d00e60bb42cf849f0b1e17cc2c586410092077c1da8188809327e4236403b8b3e01840398049011204ac03085db00e60124044801703ce163c032803b0bb2175428e82ed11121a1c29b830108321162030c0490a76176c03980490112005c0f3858f0b3600ec2ec85d50a3a0bb437a8321135e0c0486b8a9b06da1ffa024c1e70b1e01940a8804900e60bb443f86b3060501260f3858f00ca175437a866b009201843ee40498dea01cc02440658bb2147403982ed08a613443c4856280c30b34914899302ed00ee03981a703ce17642ea851d05da166c2c7815100763044125847513f20b0423685f310fe211c4a682e7237623540ee8684807701cc0d3859f02a2166c2ea82ed00ca00ec16f82f08077079c2ea85d900e60bb42c781a70b3e166c0a8806510fe17cc2a9851d08d219a43378655076a116c01d87ad05a60b940928157023a22aa01dc5d500e60bb42a9851d08d219a433781a703e224c401d812502ae046403041f180e6176c2fc80a9013901961da851d21e22564562847911aa0dc40958479158a44ac85c86830d0a44542fe89bd00c900ee01d922883cf0d241a180730b3e05a20efc53700be248418341518a6e14742b1859f0ca2176c2ec85d503ce077c0a883b50be60c5c02f41e78a6e1a1a0efc5d50bb214dc28e85630b3e19540a885f30313109c22b8a9a82a315bc509404985b222aa01ecf11007a012470c403d807a3d9c082c07500c708bc0434049807a3d9c0248f9d00c6150c1c790db0f7d01260248f9b007a3d9c03980cb009604140a4c231124504163ba8fa08093012408280de8093012470c8105a55609ba024c0491f3a146c06580d580960cda024c03d11623d9a01ec03d009203547cd82ab1d6a427c1568fa4807b01241248fa101aa3e6c29788410e561bbc3848f9f1cbe036406b87310e1601d4043803d0a1e087c0658cf5067a3e543a580a702fa02344608eb48093037c70c821d005e0124065806d0df61cac0a481051f35052601780490196087403686fb0e562102082ce5f1c12)))) (q (q (q (ReplayFast.packedGroup 6 0x37c410e8e5c816304e40b084cd0166067a054c7af0e9a02a2055c0b1109102a6896914680cb01040de404d809a02a4538404d81560864578841d0ff60864578841d00ca48c4055836301ee08645788087029a236c026843081572bc410c808705ae2bc410c808700ea02a420e81a9022a0204831858d047e02ac19891d681570ab4235825f01560f1a054c21915e2021c16b8af1008208640438075002e08d2032c223167a01941118229016e046405440b78432107457840a98152019410c8af1010e097c06740a980ca088c114821915e2021c0a6846b083a3a3c25580a9008202da054c229044601942358af10432107425580870152033e4d691d705ae05ca054c22304522bc410c841d1d1e019423584ab0146021c03a814d010a015405480b794e2143408640a9876e167c1da80b71e090196032822304520864578841d1d1e00cc05482ad1e1902a6114822315e2086420e8e8f01463c04296808700ea111432680a914e213a42e38283008a22ba054c21915e2021c32682290446107474784450a16028c780852d029a0edc78285d10a961f243ce849109aa10c2032c2230452086457880a3150a3c0420e85cd0a1214b474782ad1e1a19342a587c70f8233141508efa809b05fc026400980123b2474981c91d7a01447658e3900ca37dc00f86b9078a097c10c82330d96382475287290e761db439b8cf101a5019674980511d962cc4398870b00a23b2c0328ec31d2641bc005851501a22efc1138e9280cb3a4c1138ec703923af40288ecb01523a4a004ce9303923af40288ecb0a8e01941d68ec700123b0c71c80a983560ec476040099d2601946fb89f50a8e01941d680511d9637dc74985cb0e561bbc47784e30011019671c80511d96084476185cb1d26145401a80650432033c810406584223b0c74981c91d7a02a40288ecb1352037475f80651d49084674981c91d7a02a40288ecb076238e47608ec70356086410f80dd1d4907260288ecb1c72144c74940c1867a1414129866b053902a601080a91d7a3a4c0e48ec9049203046fb41c99d2602a43538ebc81a73acc4e08ec0815301cc55180a91d86014476585cd1d9209246fb8e3907623b041008e92815301cc0288ecb0b9e2a8a028c051042208940288e3901a63b241318df70a4a0cf41f080df01520f141da8ec100ce024407987030eda0e741cd856905ee14142ff860308a625e410c81c881530f8492d80a884c738e41db83b50d72007c7618ec104320f140e4c4671d25034e0288e391d8e0edc76180d30ba213540e48b7684230edc761405180a2167c0288ec71542166c55384bb236d0146763805104223b0c5aa82630746065402e85a70d09098e1dd821180a23af476383b307f638e40ca8ec1078a024402289ad04220e6c2578aa084233b0404887810e1a1ccc0798df7042208643d98e9280a3089475e8ec7019601247598273076638e40ca8ec1006e487c381870d0e761db43b5874319ae1cf4131849305ee001475285fb00a21a12139cec301be09240228db31d91081e1038894848f08fc1238ed284ab1954584424f80e6026a126c3d304bd08961a48343010104d603789ac825f04bc09a42139b8640b2107c9ab07b107ce0db894a80df07cc7658e4303063bba016c02d029e01ba105c17f1c5d07fe1bd832f1a1507e611286bc838301cc2b281c0834311140a7802d034107ce0f9818102fa3a220f9ce7102fe3f72034c7190e1a04240088069014907c6204868483df07bc0c0817f1cdd07be5148fda83cf1a1419f4191869e064404041e1963e07fc52441db80661c52089c03b0225073616a80808097012c0ed41c980e6167c45741bd80b6021205dc0bb1d3200b470241a9882a284a04bc09716a900368f6800d1319068607485f1131105ce426870e81db0d2c0764171808245520b6c643064d057e0b68296826f07340e4408984920222024c0730091001e03982ed03f6001c36f85b4804b0094329410f83d610aa02fc53700bd041648c807511310206040807301da01d44ab8105209a2ca2085c31b15f10086039802104bd03b6040807300ea03b4082904d128100860108256820b020403982dd12dd03b64a2827b12d9020613982dd010102b618988108103020487090bf015a09ca06dc3110f72160c89640ad89120b6c1824081810209cc16d848e813717a400e85e281030b74139406b867a07540f940498042026c3d0806b0492012403a8081037a021c1178205137226f44e081370646220c07f82a303ba0edc700408181020c7c8a2409b80d614ec03a809b0a4a01241558e00813700840f7809b0aee221439f409b804207bc2bb8885219600842d0806b009209bc2a2852503de168410c8adb120610a451580ff222e1a12035c06b015a036c04d91b5004215dc03a87a1009202b407681bd0236120406d831901360e5c12682e70af6027c441894d158a0414535820b24f221ca06dc04900421e8405680ed037a046c2bb888500ea466426b80fd072e068406d4105809200843d080ad01da06f408d807501360c641cb893681db00848fe804902361e842bd810508d203b40af41058092038e08d8564815b15dc01091fd00ea07b403587a10af61eec0b98881158901ae01080490b4201aa010c171081601d404382c906ee01d4043807700fa16942d382550092) (ReplayFast.packedGroup 6 0x224291916d03d2171c2ed818b0b220d046ae85050a1e14ac6ce871283d3068c044916d0089068e2638aa0811f0224047916d1a81023e044808f107e07a441a81a3241107a6044845523ba20e410f81a38ee61dc43d3877d02aa202441780f305620d42079c4c9098e060c33e84c2811f068c04782010eee1ccc0f480f31ac5080626684cb0532087c1bf8cc917c2011c119803f010907a60d181e903322f820f4c1a316623232047c1a31aba48243b8877d07da351c0f4808f0766358a047cd5d0a12323401a808f13d633220f4c1a31aba48243b8877d07da351c37687c30a5a2f841d988f91ac5068e8b68088812b02546028181855e022204ac1a3183a02542128c350112132426384490ece1e9c2608181055a30620d1c095084a02242278c3108061e4c3be81a3184e203c94f83b71881068e1d8880e812b30d421f829e8113080414b81a3012a31040f48089076230d41b98c268403068c044843d186907a640781a3812a02240d18809105e204c21e81e8834708ac1008089053a068a14fc4c716b90a7601b851106d61d9c3d387650ed61ccc8858ca8840308ac0d18089053a0a7c1d882b70206080215bc089034608ac14e829f0762364c3b287a90fca1e9c3e88677056e319422885891b321fe40d742019932364c632876504021eda15bc29d0456068c04482b71b1e4a9c3c987a50eca364a15bc3b1053f02240d1829f053a351c115884507460aa626684c709e210245c1429f9aa22ab46ab41e983d21d9214ec22b0112068c2668cf10efe1e9c3b28ca9099a33c46d78780853313342658ad0845708ac14bc095052b31d41e0429387462dba115c29303461334654910b0e521db4678822a852710f404441e98402442a0d1c0950112133426481a31ac607a42128cb51ba2112c63c83b10b12367c6ed809107d60e6a11ec091099a132494882c083d302540d18d630762367c11e85211bb632d438981e90e5108f604880950346358c04484cd09920e6c3bf87950f4e4a9c6e2879918f20b046e841e98eda0fb20d1c0950112145c01b844103460a4c6ed8d9f03d2360c11e8bcb1b8907a604a80890346376c22084cb098e30a43b087670dda1e6c10f848d17fe05340f4423d899a132429b83d107162d442048b4c84570ec46c941a3888208aa0aac3b507da201a079c7710efa0ecc1f68d46812b025414c80f30112055417d823d0a2e11041498c35052a30ec2ed81a31702302a14ac4cb098e1934245879706c908f60aa82fb0992131c60e8d57087a0fb43c0877f0e661e9c25f8675191a146411e87131ab908f62ed85a9077a086463b4155901e20fc28b84410525025604a8299052e03cc0448c271a8e31946c980370e7a111c3b086ed02aa35bc10f823d17d606646cc4155852a3264223873d0ed61ccc33a8037100e0bec1158d990bb614dc2b087a10432055467b409585320a5c07980890992131c04a829d1a8e1134154422b8996131c115429d811203cc14b8299012a0a7c285829d058e0a7c2858095053a0ada160c4c9098e4a4a04ac4cd0992131c60e8c27089a415c61a87610ece03943b687a7012a0e6c1cc84c1182a02342b4818104a2306417482f51b2e305a14fc29f059e0b0460e8c27187614742ed9057186a068e3b087670eda1e9c04a81a3182a19d43d042c1859e132426382c11a8e0aa682b8d9305521d9a167c44d058f112c6ab42c1856e145c14942b78992131c1f6878b1aad0aa60bf86f0853f203c403883f0a2e0a76226829285330a5c04483b70a4a203c403882f0992131c1f6877f0f2a1e9c14c800308964a4a14cd1e108a210949538804852f03cc04483b3101e0a5c1da883e852f0a5c41a882f0e7a1dac399871310250a5e2ba82970076284214bc675105e0a5626484c70e7a111c73a40f381120f4c1db880f076a201c14a883901220fb482480f2852b149426484c706ea10941f6882f0efe1e543d392a7098220140bf845100050a4e1f6877918cd0a2e0db91ba847b30a48369208845708f461442018e661eaa0d1c4c9098e12fa044ccbb0112378c40083b71ad20ecc6228da30a360e82044ccbb011208046b481a31b0e22f410f41a3988a08046b480890a2a200457383a1043a08ac6d18ce70346377a10fc4cd09964a22100cc45011220041d882011b45022660080890492377c2e6826f0432032c62280350a2a40843968741051606fc13080ec8113300410f8ddf052635a462284cb098e375457382190112053421d9257198d0a4e622880107621ae46d18dd5043206aa10fcc4510020a4c6b483b11baa368c0d58219043e0374673429398564a62047c52d099a132c10f8053204210b41c2403d811e024401e428f86620f32143c547009909d6143827500e61272143c28714910a26316861d0e010a1e16e828380ea211a071c0730492038a13acb1f01fa2b5a139c5350605082e6fd820b1bdd099603392070bf10896112829e84c708945c24099844a02620e8c22503a101fe112807e828708940a14253844a0c1a11ac2251055088e112847e8423089420241c9844a22220dec2250fcd062e112862082e708942b94119844a17ca086c2250ad903e6112818a81ef089407c40d3a32e1024252409384ca2c4c33f8b9d09762e5a03dc9ad012601ea068cd810a99033e1128468816f1acc20340b39caa)) (q (ReplayFast.packedGroup 6 0x3ae2b180e90ab902961aa8ab70ca208ea02fc3d7207a017c0a289aa80a7148458091250ab900fe0a4812d10d243fc0674029a3de3a0c01a901303ee1cac37790150b9a1454078401b8b120bb4290801f00360e9469c803f077203ba00bc5b9007603a4130808702b21ae438882d7014a03ac00b886300520b2c15692290672128c08281351d2a3b3475380530a62086c313413580e61fdc08cc46103c1041603987fb2032078200bc0e900e6005a075c0a5016f00ec12f40a581d2021c16b81348137026c05280e90b7201cc17680b6814b026c2dc80cf0076096c2bf825f0556026c03982ed0b72195405286e310fe046422d40a585be026c2ab86e30b7201cc176891d019e154c07482cd04d615fc129865101d60414108866924de00ec708816b042a004c81880a5078105ae04383830126235204dc5b901350346114850f01a1026e03986e30135051e238846d028e434a0b1c0e902ab04d40a6c2d705f904d60d4807320c102de16686e30aae154c067826b016e15fc0824125812a37cc10d8df48213403433c900e820f04c48f040bd87ea042412480730236058c6f080fd020e0424124812500e6046c2b28163017a09a411c8261120e0f84011824700420c2c1558437084604d43fd82750fd201d482581e51742079a09ac43b106609d2092c1250492042408d412580e614cc4bc884b00e60ef42998d6c821301cc12a410780e60954124807302362d82082c95f04a103ee4768131055a116a07ac05507bd03a62ad82db01d200ec15580e081d303a407a80fb00760f0a07dc0fb01d215642aa807305da156c51085df0392141411882db1bba0e340e640fb81d203d607a845b05b6156c5628a21081a37741b880ab039903d62ad82db00760ab407040f3a30e0202074c55b04cd038612f8ddc807f00fc1aa81f300b617d200dc0150036026404140c984be065409a40c589421a1205fc71102d10296822857c812b089c1108e8e811f11e40928ac4806300c4157835c8007000c3de408b8006067a018c335032a49f404780310115023e098888e811749f4047808b007607fa047d27d0b4e022c00e832f1a16290c455408b866a075c19e902303260d14686408981be038405f80fe80d30a440db404780d2011c0458089011e221c16f84831171023e0398075127a03ec14080fd125d022e0348047090a22d40398abf050209dc54880fd14ed022645a8075127501a616d842500a30b741ca4047820a121450c403d8046450401d85e6806f00dc5bd89df097a2d7201bc4b910ba2d8a019c53703ea0fc2008c02f043a4082001c4c9098e2dbc00183630022133401983f3098e2aa42cf82948023014403a8047030200cc0018363099a131c1fa89e9170e2aa44b9808f00220f041d5803717160cb4596803d05520ccc1ea403d899a131c435808b02de0a046e1874714a900de26684c7008e27a4047818100060d8c044860b0d4a067434f8107055211645c14011899a131c023803307ea27a4047807512e62aa40658181012a000c01b80890c161a940ce869f076601242d3803d1716029c083870305521db41f6801080a3011c019800306c6022426584c700d20fec1d183c10a4602944d68ab50446023c25080510bf6102434889dd0b5218fc3728172814b000c1b1803307f60e8c1e08069008e131c1928051011e277a028c18100060d8c04a8d2f00a20f5411e8d34811f060404a817d030631c2034c4c7038e00cc03483a307f501a6023803300060d8c044860b0d4a1a7c26383c1222a160c29185a707f6207c03480a51782023c58a40a5a22a0bb404484cb098e02941428281118a23d4452849901920e1c38085fb075d0296044860b0d4a1a7c2638aff168e023e34087f10e9a451c11c808e80d3131c44b8a01050a2742023c18100660224263878f07ea0fcc023852307660654062806902d6063c0ec808fa1b62312034c18100661e3c1f983f50992131c5db88fb050a2d041958ab8808f1e3c00183630992131c14983c08067000c90a8812802313242638d9318ca4a546c740038996131c5b3808f0022317c04a8003008e355a001c0110006022426684c9098e00cc5b78b5310c215240b583d1070e09c41e04033802235040478bc5012a022426684c9098e2dbc5a988610a9205ac131818f11ca0764592827f0066148c28f8d631aba32343c38e08806705b407a40118006023c04484cd0992132c263852700220ec45b78b5316ce21842a4816b01ea21c40c783870c9d004604a84cd076e0ec4034802b002200cc0bf8dd112ca364a008c3b1076e13346388c7918ca0fb43bf87a701e600240198011053e12f4625851518fd00460448425089e31b400880a480d30ec404484c900d22f3c6388c6523be315c1f68033084a31b43bf81830f2a002461c80a5854e3152034c3b1011201a48ef804717e901a60448425089e00cc0bf8dbf1b2612a42014011899230e43c9877d07620fb46324003811e025441f8003002220bc023c17f0067131c4ef401182f2025400180330112065455582a7063a204c41681e301d2062c0aa83b50f02201c38c870d06ae02440848011014a01a40a68047019645dc41c418b812a20241df910b219a1cc48fb8814811f0224047916d107d023e04a8089011e45b40c584cd098e0f041e88b52831702248b68c8d0346) (ReplayFast.packedGroup 6 0x5aa034c231003a17944f5916d0236007412f809880c314840964007a1da18c429080068067025c01982e301e500fe03082ab00c200f4034816f067a0a8c0228521003a1e6401f406980c200f40b782190d720272030c069043200f403b8e27013a148429c806080ef0864034803d010e1b2c03a80dd009901a610c803d02aa01a403b80870d7201d42d7804d0496231a03bc2270432389c04e8df9008a434471582b5057e1edc2708e1a80d3086474c80691e9e1ae404e8e05017601148688f53056a0afc0a788bf1e3101a610c81550a8e0a1c2d78e2700c647641688075118d01862b0809b01d5013e022811a8047008c00e804f0c6d01263fd8e95088a3cea011c4250046055201cc049007209ba024c03b03da012413780d901ae03dc3a3824101860202024c07504de01a402482dd108e01840704069855a019e010803a80a338ac14d8e28808b011432a851f01d614dc139404f855a097a022c2ad003a097a01ec01d0785001e0f585390eb203ac17590310422066c0034031a0e6452200ec01d0b3e0594028401d806200f4827801d05b6014200ec051003a0b74423401d809e01148b68051003a00c417682dd15560ab430f83b500d22d54033891a80d304fc1044045807a00c4022404f806200f4027904e803b0074018c0bf00ea01441db803102da046a018c07500a203040288523017e0edc1ee8031003e012410c81b9231e23242d482dd05920ab4152904118261ba403d8425046a10a432480690d0900c605f804900a2075c01883dd07660fd40dc918f00ee046c5a18523044604042d481bd055a054203bc07700fa0d1406b80f513da03e418740c99d3238f477289131d6d030616e862f108d02fe02480510072037a05bc01f01010116022904e80a3014405b803d022902de039807502aa021c25840978a4204a201ec2d9003e007404b859f0079025e16b814d07a60ed41ee801f05aa021c2b28097129902668cf8154811f02dc0b1408584fa080a041c33d0d2d01e627784fd09ee45fc087406b845a08a47054065824607540c6815c80bb092409a403d8dce00f2009c013040d016e01787c480b306b40d8405780ea046c17340558b3a13fa029c5190a2a405201cc22f003e1f640404015802a010c155824c802b04cc00c8015002600e4093839480a3167c0aa4047802e0df201dc16700730b740aa403582ca0552011c2db00a1007e0a6801b864a0082004c047004611540ca80090036007c01a816b04be08644d680c903de10e428a8c6f0e5a1cac3e786ef0b9a14542a74023806a008c0ac80f0804701040118047084a00d400d801f00a600e403a808700ee03640fe825f0196002434d845b076200ec12284091261014e00d80fe8047006c00f8035008e1094020833d00a600e41fd845b004605ac12f86050c4a08bc0b4843524ea163201cc009145e3c9c7ec8fd5018e00e406884e523cd014e1f085e516a900ee7ee8fdb1cda3f3428485cd03b5006e02a801b00a60ec402d8041010a086401a81a700750156020801b00a60ec402d83f5010601ac1e28035008e015402b833d04be26b40bf800922da114434d85bd0489015e023803500360ec41f9805300b60fd40208083078a021402a836f1ce201ac19e85cd04be0b8455f89ad14f212bc24c91871576150c3f640559fba39b47e6856b19e21db43e591f880a700d4011403b9fc239bc7e78fdb03563cb2011c25f0045006e023836f008200ec1d18035008e0cf400d86b900ca021420b805700b21a6443885790386014c342808f0329014e1c98958803700ec023833d00a6015402e801b00e616dc0b880ee80bb00d412f405580f2026200dc053003600d45178aa280a700d412f80550192173c0d385e5154500ee02080350cca021412f802311062cba01ac03500760ed41db8525008e010433283db0b2a0cf4033802104ae246c0418dd9240e0e9c060820e806b00ec2cf8089003e0ed41db8047084a3f547348fcb1e4e0c24287803506b2014c09f84e722da031c8f38fd880a739a47e98c7706b21ca409f876d08a2085c7e8403b876a0edc2928047067a00ec029805d22da081405f405380760edc044805322da0152029c33d008e00ec02983b5076e149421280891faa3f4c7348fcb1fb23c9c02e845102b21c4c4988fd10e52118c2f78495080102fe3328883207a1b5c8c8408981fe2d52029c3b5076e14940208053003d017619e805500ba0c541bb808901fe01dc0d281b5022100ee01d83b70a4a011c19e811318ae103c1db803b137e163c03983b50a4a0cf405f810d0286099422f4113876e00ec4df8073022602fc0b9810d937e0c0a05fc04102e2373c4a74055832a0772023c055019601043cf825f008e2a6a02ac0410f3e0154041825f0046061c05f40558a7604bc020903109de477c0a9815b02e60b6c042810d00aa0acc1a3822523d211bc23c417385b60192097c0410f3e05cc0bc8159025d05e603a89ff04be01420b9c12300821e7c708853b072903d619e88792369016e02d80f482df086420e8e2680371484021824923ba1ae400f801b05da03a4029cd3900a504a629b80ea81330264094416d8a7601146ee4113807641940894097809a025c713405f91d22df41428b2880a7017c029416b84be055209ac0730236232a082c3671c1103c6155853b01c1))) (q (q (ReplayFast.packedGroup 6 0x272a005c03b064a042a000c00d07c20004056800500320b744ce40018032001400082dd134d00061858019001a001400083e100ea412c25782dd096606c40058a668033007c05b80fd000a0064006401f8502007c2e6803b016e03f4006800507c22cac4e5801d0622096457c401f850202dc07e8b2b050200ec05b83e1000a003407e807510420fd4090801f0b06096403986db09b6009457c80a90075009600289ca803f174c2d686a30b56429489989cc80330f840398b7f13c202b4593400d8076006c5928011149a0a0400640118076000401c811b055a0ca2006c07316ed002e3148ba0800b001401c800b055a0062005c0390239001e156811a800b00e41474001807201cc003800b000202f4290804502360ef40ba801115c6094a000c001000a0edc15682dd02d50016003828280030014021800d076e1ec488c80390236001c00f8aab00020ec41db803900e6032c6e184a701260f9c69d8352803f00e400cc11b02a9003601c811b076e0702002c007076e00e48a1811b000a0704155802102a900160068007206213ac01c914302360ec41fa80750f620b34008863f145a247c8918025000a2c6442a4005887e10f40024011800e01d4178400d800e00e48a1811b003e01cc453400b803213cc81840078072001c0f5800b046e007c03982ee801701cc02782b8800f000401c80cb000e00346f6800b008a01747458e7b1c9e144406a400b800e00e40068ded0022002c00f83b707c201d4405802d029e39048b68451005500b64b8890d12ae02b44b5400d801618a40168011000e002c00083b7007201d408d845b005e202c0f8800c805f00e400580070ca201740288039023601cc0a4800100ea1eb4059867701ce215c498402d8022001c005800107620edc1fa803900ea01cc8b68451023600b40a48651028e1eb4059867701ce0aac3da402d90161ec4062401180720742006c0e70f5a19dc0bd4007807207440058629007201d4039811b000e00b40a48033005e00e408d8073077a0d3c005865700ba194400880cf06de0dc400083b107ea032c0a280a5028e0a2c0508c11011a114400683790cc2381c7ae8e9d1e3614440d040338072046c03983bd069e002c32b805d0ca20044067836f06e20ec41fa86750066051c14580a108a20032019c039023601cc0a48075005f23543d6402d800e00e408d800b076e202c00f83e1005e25ea015c00b0072046c01c807515c60f9c4c887ac802302f4832400d8ce601fc17c82b2800f002c1b7837107620edc01c80731b86003417580070f621fd2006c03915c6046c00583b700ea0034405804d0f5a118c31f805908e1003601c8ae302360edc03a865100ba11cc0cb87ad02fe055412f82ab0249002e005801f007201d4562905100ae0ab40108ddc80170edc01c8451089e046c0e04001876e00e403980010c96002c10c85650021002e00580010c960edc03a805322da211c22782ad01f600ca005c0010c9601d44a6400187620edc1fa80730196002c006801f005a293c035806f00023d7c7298f4708ba00ac048804b014e3d0438192790e6a3c2c26c827b14750006035800b005a007c00683b70072032c8dc80690822012c0aa805b00421cc418586ff000228ec0e5806c800301ac1db800d00d21044016805b0e621bfc065800080db01cc52785c907ea0f840658a3b132a1d6c3a98a4700da02d41e7406980de00b400683b1076e032c80e8e8d00d2400a037c00b00e6007c2908923032101ae016800d07620edc01c80cb1c6a37bc7058e2500d3146423e402d876e00e4008800b076e00e40398923005a394c6f7821d1cb500b6005807312460edc01c802d1c16086c70b402d801601a40398923076e00b47ad821d1f1901a62908039020e084a016c00b02aa002c03988cb12460034071803900ea2b8c01080710556065c0bf8094801b002c039842f00720edc0088075122e2942005c053008a0edc8b682190072032c0058e531c8618547448def029e10fc006400ba2da00e41db80450432032c0058e311c16082c480400ba2da00e41db8de7008a08641d883f50196002c7798ea10a1e012c76e871324f21cac43e8eae801701a4005800f012240040bf843f005901a6065814f00021bf438380a680a700e408d405195c611ca019c06f041100be01c83e6802301ac8a64009855600f401f806922da007403e8097084a1144004801100f600bc7c38f851f063dfc32685110bde06bc3ef87e10dde1f3c2e68584805f45b400e809700d201f42128451001201ec008869b0bca00bc80989ef202900be03d80331e9e00bc0298984806714bc208864d1e123d2c83885ef03be1532017d0132016324c8024011a2da01a403e8097084a1144004801d0d360664074811b006600bc04c808500a2014c00840999f0e3e1414d8f04805f0b143ae900f05364032008c085005e004439480990dda40240dd8ffc81330a6c1e59006810b3cf47a5846511d602145bf4009803a002470f8fd91fae3db47e98fd10a2219dc2f780991e4e00cc02d813b1f9102667ec8e1f018e3f540c481f8812f01f416e826700fb01f44a3812b129901f600e916d0086025c8f887b500fa3f647eb8fd30cee294a04bc64b003a01a48b687b10d2a01f40048e1f1e4e3f540ab8f6c80fb294c03dc2c5021101a60348077803a) (ReplayFast.packedGroup 5 0x2c0bb400d8006002c006800f11d6224c01888e0801f09fc0e78a511122292c839898e801340a4004400d8006002c518827f119900264928079231608342cc40038006003408a82db0012003c469805e801f052c006c2d905ae23c2001c34b00060a1408a82db05ba454400440038696413c07680030c8a2342001c00d11d6197c1a5801304da0584186800f0012239c36c8011022a03b419d82c905ba2654466805f0eb61d5409c86350e9a022c8888002801b0d2c009826d02c20c3400780090022239c827811501da0cec19982c905ba2654466800d0eb604e415d808b051a02bc14482b280270d2c827801d1c2100460e988e4801b2a041a5805f002a040c827811501da0cec1768011002600340e7828515ee0064136830d02c20f8c4c7875b0e3a0614066808b06c204e45bf8009097a04ac8ca40138696017c46680131126006609181310031004e17680ed0696045482780150022234402f863515020714186898f0eaa004c0558117023e006600484872329004e2d586ad0b82000c47583331036168c0414011847e0c6c0af8013004d003e1a582db0229003657c8285160d002e16a80810b7203a416482c3003a0b6c16e824f0bca471c89f889b026e1b1c1f0803504b21b041f9802d078e00344e58b2500162caa006c34d0eb600348258489006e06cc0698ac4801b23945a98af5160a02c44ef400b81b62be2004c95712da0a144454007800e0864024800904521fec46b40098ff60fe4023800904ba3dd2004c25d1ef1001e10d8048800b000406f801d0492000401f8009019600147408f5120223b9c480817f201900161248001007e002406583bf000a001c73e8f4d122638240828fa70e521cb4007808d0b0203943a087cf037e47e413084e70bd6485c4378fb4800f0004004803f0492001c83880011c9a032c74c87fd0e1a1f5438286ef04920014284854e800f0004004803f007a092400283bf028201d406581f70e5a1d0400380c903da160404f8087189e0ddc2e681bf0e8e04f413080290bd61dba003c001001200fc01e8249000a05040fb872b0dde1cb43e787310e161424020807501961ff42e68587027a138c2b48e8312c60f942a68c570a4e192c0f98ac4800b00040658e7f1e9e402c26f8ee48003001400082ad00410006000800706660012003c001003a1a6a002c01102a90006033800500ea00ec003800d07c20c6c000800b003e036c1044007800200640068075000e009449340078072001a00fc075003e2c742448954804b1224528401f803e02b44e4401f80ea1224056890880030004005c03b064a2cac005800500760c9400683e101b6)) (q (ReplayFast.packedGroup 3 0x2c0aa82ff0012011400380030016020404d808f055616e448e82e705420af429080128013002400880070006002c0aa8081013616e402a85af001e0f8424780ad04110026001800b02aa0cc4001800b00ed001e00180810b72002c0aa800d011e015400180810b72001c04d800d0016055403280b903f60b2c1768008801b000c005815506620204001809b000e16e4005815505da0b2c19980b9055a0aac0fd801500c200260048011001a271200ac0030016004e0118118800f007400180810b72002c0aa841d010e028c12180170082097c04d91c723162564156800702310046001800b11ca266c526400f8006) (ReplayFast.packedGroup 1 0x60004002821906290016001800100ea001c040803b000a018c06f4005a30e001400080730112037a003c003003609e2001c01d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27224 : (runProg 6 (evenMask 217) (s27224,get4 s27224 0) p27224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6217 := (m.poolC false [17, 45] [30] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h44 h70 h82 h88 h90 h92 h100 h102 h110 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3978,(R Z7813 u110 110),(R u1 Z3 1)⟩,⟨Z939,(R Z5187 u112 112),Z939,Z939⟩,⟨Z2104,Z6027,Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R Z6753 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z188,(R Z4716 u112 112),Z188,Z188⟩,⟨(R u24 Z1200 24),(R Z5350 u22 22),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u44 Z2252 44),(R Z6172 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3199,(R Z7020 u70 70),Z3199,Z3199⟩⟩,⟨⟨Z455,(R Z4900 u112 112),Z455,Z455⟩,⟨Z1494,Z5660,Z1494,Z1494⟩,⟨(R u113 Z2537 113),Z6328,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z7179 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z690,(R Z5043 u112 112),Z690,Z690⟩,⟨(R Z1788 u36 36),(R (R Z5788 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),Z6594,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3670,(R Z7379 u110 110),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4079,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z976 24),Z5210,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2134,(R Z6066 u70 70),Z2134,Z2134⟩,⟨Z3003,(R Z6835 u110 110),Z3003,Z3003⟩⟩,⟨⟨(R Z244 u70 70),Z4777,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R (R (R Z5378 u22 22) u36 36) u100 100) u112 112),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R Z2342 u110 110),(R Z6208 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3237 63),(R Z7051 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z496,Z4931,Z496,Z496⟩,⟨Z1535,(R (R Z5711 u36 36) u100 100),Z1535,Z1535⟩,⟨(R u113 Z2570 113),Z6444,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,(R Z7238 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z742 79),Z5067,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,(R Z5848 u112 112),Z1897,Z1897⟩,⟨(R u102 Z2796 102),Z6624,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3741,Z7465,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4242,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1052,(R Z5264 u112 112),Z1052,Z1052⟩,⟨(R u44 Z2150 44),(R Z6095 u70 70),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3056 127),(R (R Z6897 u70 70) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4803 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1375 92),(R (R Z5413 u22 22) u112 112),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2370 u38 38),Z6242,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3260 127),Z7120,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4951 u22 22),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5743 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6535,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3547,(R Z7263 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5128 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z5870 u112 112),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u127 Z2850 127),(R Z6660 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3774,Z7691,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4574 u36 36) u100 100) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,Z5300,Z1129,Z1129⟩,⟨(R (R Z2188 u108 108) u110 110),Z6132,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u127 Z3151 127),(R Z6970 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4862 u36 36) u100 100),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u92 Z1437 92),Z5485,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u49 Z2511 49),Z6286,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),Z7152,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5011,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5772 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2696 u100 100),Z6562,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3632,(R Z7291 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R Z810 u112 112),(R (R Z5154 u36 36) u100 100),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2030,Z5991,Z2030,Z2030⟩,⟨Z2906,Z6708,Z2906,Z2906⟩,⟨Z3845,Z7730,Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4002,Z7822,(R u1 Z7 1)⟩,⟨Z950,Z5192,Z950,Z950⟩,⟨Z2110,(R (R Z6034 u70 70) u82 82),Z2110,Z2110⟩,⟨Z2961,(R Z6761 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z192 u100 100),Z4740,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5361 u22 22),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u44 Z2261 44),(R Z6184 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3208,(R (R Z7032 u70 70) u110 110),Z3208,Z3208⟩⟩,⟨⟨(R Z480 u26 26),Z4909,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1499,(R (R Z5670 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2542 49),Z6343,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3376,(R Z7185 u82 82),Z3376,Z3376⟩⟩,⟨⟨Z695,(R Z5047 u112 112),Z695,Z695⟩,⟨Z1810,(R Z5833 u112 112),Z1810,Z1810⟩,⟨(R (R Z2777 u22 22) u38 38),Z6600,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3690,Z7387,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,(R Z4108 u112 112),Z35,Z35⟩,⟨(R u24 Z983 24),Z5216,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u44 Z2138 44),(R Z6072 u70 70),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u90 Z3007 90),Z6867,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4782,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1324 90),(R (R Z5393 u22 22) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2347,(R (R Z6219 u82 82) u110 110),Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z7061,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z500,(R Z4937 u22 22),Z500,Z500⟩,⟨(R u90 Z1539 90),(R (R Z5715 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2593 u82 82),Z6495,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3488,(R Z7242 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z746 79),(R Z5073 u22 22),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1905 102),(R Z5853 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2801,Z6632,Z2801,Z2801⟩,⟨Z3747,Z7578,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4298 u22 22) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1063,(R (R Z5270 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2154,(R Z6102 u82 82),Z2154,Z2154⟩,⟨Z3068,(R (R Z6906 u70 70) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z346 79),Z4811,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5439 u112 112),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6255,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7125,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4960,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5751,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,Z6540,Z2665,Z2665⟩,⟨Z3578,(R Z7271 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z763 15),Z5136,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1989,Z5942,Z1989,Z1989⟩,⟨(R u24 Z2866 24),Z6672,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3799,Z7698,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4584 u36 36) u100 100),Z146,Z146⟩,⟨(R Z1176 u88 88),(R Z5307 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2198 44),Z6143,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3162 127),(R Z6985 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4866 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R Z5504 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6292,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u112 112),Z7157,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5016 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5776 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2700,Z6567,Z2700,Z2700⟩,⟨Z3639,Z7331,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5168 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,Z5998,Z2050,Z2050⟩,⟨(R Z2910 u88 88),(R (R Z6714 u70 70) u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3854,Z7748,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4034 u112 112),Z7830,(R u1 Z18 1)⟩,⟨Z965,(R Z5197 u22 22),Z965,Z965⟩,⟨Z2116,(R Z6040 u70 70),Z2116,Z2116⟩,⟨(R Z2989 u26 26),Z6772,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4752 u22 22),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1259 u26 26),(R (R Z5369 u22 22) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z6198 u82 82),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3221,(R Z7038 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R Z484 u26 26),Z4916,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1510,(R Z5694 u112 112),Z1510,Z1510⟩,⟨(R u49 Z2546 49),Z6412,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3413,(R Z7194 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R Z720 u110 110),(R Z5052 u112 112),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1815 u100 100),Z5840,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2783,Z6608,Z2783,Z2783⟩,⟨Z3697,Z7396,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4188,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1005 92),(R (R Z5237 u36 36) u100 100),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2142,(R Z6079 u70 70),Z2142,Z2142⟩,⟨(R u90 Z3011 90),Z6881,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4791 u22 22),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1333 90),(R Z5400 u22 22),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2354,(R Z6224 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3252 127),Z7067,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R (R Z4942 u22 22) u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1543 90),Z5731,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2610 49),Z6507,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,(R Z7249 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z750 79),(R Z5083 u22 22),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1951 102),(R Z5858 u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2826 63),Z6643,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3759,Z7604,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4308 u22 22),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1074,(R (R Z5275 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2171,Z6108,Z2171,Z2171⟩,⟨(R u92 Z3106 92),(R (R Z6914 u70 70) u82 82),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z366,(R (R Z4839 u36 36) u100 100),Z366,Z366⟩,⟨(R u92 Z1426 92),(R Z5460 u112 112),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6264,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z7130,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z593,Z4991,Z593,Z593⟩,⟨(R Z1656 u88 88),(R (R Z5763 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2671 u36 36),Z6547,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3596,(R Z7276 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z767 15),(R Z5144 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2004,(R Z5962 u82 82),Z2004,Z2004⟩,⟨(R u24 Z2878 24),(R Z6695 u110 110),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3814,Z7712,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4660 u112 112),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1181,(R Z5315 u22 22),Z1181,Z1181⟩,⟨(R Z2238 u108 108),(R Z6155 u110 110),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6990 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4884,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,(R Z5604 u112 112),Z1470,Z1470⟩,⟨(R u113 Z2528 113),Z6314,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,(R Z7169 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5020 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1756 102),(R (R Z5780 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2727 113),Z6572,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3645,Z7350,Z3645,Z3645⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5175,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2054 u38 38),Z6004,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6730 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3873,Z7758,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4060 u22 22),Z7841,(R u65 Z22 65)⟩,⟨Z970,(R (R Z5204 u22 22) u112 112),Z970,Z970⟩,⟨Z2125,(R Z6059 u70 70),Z2125,Z2125⟩,⟨(R u90 Z2995 90),Z6785,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4768 u22 22),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1268 90),(R (R (R Z5374 u22 22) u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2304,(R Z6203 u82 82),Z2304,Z2304⟩,⟨(R Z3227 u110 110),(R Z7046 u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z489,(R Z4921 u22 22),Z489,Z489⟩,⟨Z1530,(R Z5704 u112 112),Z1530,Z1530⟩,⟨(R u49 Z2550 49),Z6424,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,(R Z7220 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z730 15),(R Z5057 u22 22),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),Z5844,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2792,Z6619,Z2792,Z2792⟩,⟨Z3727,Z7444,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4210,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5254 u112 112),Z1023,Z1023⟩,⟨Z2146,(R Z6090 u70 70),Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z6890 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4797 u22 22),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,(R (R Z5408 u22 22) u112 112),Z1356,Z1356⟩,⟨Z2361,(R Z6230 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3256 127),Z7081,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4947 u22 22),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1550,Z5737,Z1550,Z1550⟩,⟨(R u113 Z2624 113),Z6523,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,(R Z7255 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z754 79),Z5091,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5864 u112 112),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u127 Z2841 127),Z6648,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3764,(R Z7629 u110 110),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4538 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5294 u112 112),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R Z2184 u108 108) u110 110),Z6127,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨(R Z3118 u108 108),(R Z6929 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z397,(R Z4855 u112 112),Z397,Z397⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u44 Z2467 44),Z6272,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3273 63),Z7136,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u92 Z605 92),Z5004,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5768 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2686,(R Z6556 u110 110),Z2686,Z2686⟩,⟨Z3616,(R (R Z7287 u82 82) u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5150 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2025,Z5968,Z2025,Z2025⟩,⟨Z2896,Z6702,Z2896,Z2896⟩,⟨Z3829,Z7717,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z175,(R Z4680 u112 112),Z175,Z175⟩,⟨(R u24 Z1190 24),(R Z5324 u22 22),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u44 Z2245 44),Z6163,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3195,(R Z7000 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),Z4892,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1482,(R (R Z5653 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u113 Z2532 113),Z6320,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R Z7173 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z671,(R Z5038 u112 112),Z671,Z671⟩,⟨Z1782,(R (R (R Z5784 u36 36) u100 100) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2738 113),(R Z6588 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,Z7361,Z3661,Z3661⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5182,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z2072 102),Z6018,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2943 113),Z6741,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3880,Z7767,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3982,Z7815,(R u1 Z4 1)⟩,⟨Z940,(R Z5188 u112 112),Z940,Z940⟩,⟨Z2105,Z6028,Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R Z6754 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4720 u112 112),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 Z1201 24),(R Z5352 u22 22),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u44 Z2254 44),(R Z6174 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3200,(R Z7021 u70 70),Z3200,Z3200⟩⟩,⟨⟨Z459,Z4901,Z459,Z459⟩,⟨Z1495,Z5661,Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R Z6336 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,(R Z7180 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z691,Z5044,Z691,Z691⟩,⟨(R Z1789 u36 36),(R Z5819 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2753,Z6595,Z2753,Z2753⟩,⟨Z3680,Z7380,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4082 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z977 24),Z5211,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2135,(R Z6068 u70 70),Z2135,Z2135⟩,⟨(R u90 Z3004 90),Z6836,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z268 u22 22),Z4778,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R (R Z5379 u22 22) u36 36) u100 100),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R Z2343 u110 110),(R Z6212 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3238 63),(R Z7052 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4933 u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1536,(R (R Z5712 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u113 Z2572 113),Z6446,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3462,(R Z7239 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z743 79),Z5068,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),(R Z5849 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2797,Z6627,Z2797,Z2797⟩,⟨Z3742,Z7466,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4270 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,Z5265,Z1053,Z1053⟩,⟨(R u44 Z2151 44),(R Z6096 u70 70),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3061 127),(R Z6899 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4806,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 Z1376 92),(R (R Z5414 u22 22) u112 112),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2372 u38 38),Z6244,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3261 127),Z7121,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4954,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5747 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z6536,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,(R Z7264 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z760 15),Z5131,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R Z5871 u112 112),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R u127 Z2852 127),Z6664,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3793,(R Z7693 u110 110),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1130 24),Z5302,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z6982 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4863 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u92 Z1438 92),(R Z5495 u112 112),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u49 Z2514 49),Z6288,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R Z7154 u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5013 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1712,(R (R Z5773 u36 36) u100 100),Z1712,Z1712⟩,⟨(R Z2697 u100 100),Z6563,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3633,(R Z7292 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5155 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2038,Z5992,Z2038,Z2038⟩,⟨(R Z2907 u88 88),Z6711,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3847,(R Z7737 u110 110),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4006,(R Z7827 u110 110),(R u1 Z8 1)⟩,⟨Z961,(R Z5193 u22 22),Z961,Z961⟩,⟨Z2112,(R (R Z6035 u70 70) u82 82),Z2112,Z2112⟩,⟨Z2965,(R Z6762 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z193 u100 100),(R (R Z4741 u36 36) u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z5362 u22 22),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6194 u82 82),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3212,(R (R Z7033 u70 70) u110 110),Z3212,Z3212⟩⟩,⟨⟨Z481,Z4910,Z481,Z481⟩,⟨Z1500,(R (R Z5671 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z6344,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R Z7186 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z709,Z5049,Z709,Z709⟩,⟨(R Z1812 u100 100),(R Z5834 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6603,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3691,(R Z7392 u110 110),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R Z5218 u112 112),Z986,Z986⟩,⟨(R u44 Z2139 44),(R Z6074 u70 70),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3008,Z6868,Z3008,Z3008⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4784 u22 22),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5394 u22 22),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2349,(R (R Z6220 u82 82) u110 110),Z2349,Z2349⟩,⟨(R u127 Z3249 127),Z7062,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4939 u22 22),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1540,(R (R Z5716 u36 36) u100 100),Z1540,Z1540⟩,⟨Z2594,Z6496,Z2594,Z2594⟩,⟨Z3489,(R (R Z7244 u82 82) u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z747 79),(R Z5077 u22 22),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1906 102),Z5855,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2806,(R Z6639 u110 110),Z2806,Z2806⟩,⟨Z3749,Z7581,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4300 u22 22) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1064,(R (R Z5271 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2155,(R Z6103 u82 82),Z2155,Z2155⟩,⟨Z3071,(R (R Z6908 u70 70) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z353,Z4827,Z353,Z353⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z5450 u112 112),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6256,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),Z7126,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z562,(R Z4962 u112 112),Z562,Z562⟩,⟨Z1606,Z5752,Z1606,Z1606⟩,⟨(R Z2668 u36 36),Z6542,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3579,(R Z7272 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5138 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1990,Z5947,Z1990,Z1990⟩,⟨Z2871,(R Z6690 u110 110),Z2871,Z2871⟩,⟨Z3810,Z7705,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z162,(R Z4634 u112 112),Z162,Z162⟩,⟨(R Z1177 u88 88),(R Z5308 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2229,Z6144,Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R Z6986 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4867 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,(R Z5505 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z6300,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z7162,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5017 u36 36) u100 100) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1736 u36 36),(R (R Z5777 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2706 49),Z6568,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,Z7343,Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5170,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5999,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2911 u88 88),(R Z6720 u70 70),(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3861,Z7753,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4038,Z7831,(R u65 Z19 65)⟩,⟨Z966,(R (R (R Z5198 u22 22) u36 36) u100 100),Z966,Z966⟩,⟨Z2119,(R Z6042 u70 70),Z2119,Z2119⟩,⟨(R Z2990 u26 26),(R Z6775 u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4758 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1260 u26 26),(R Z5370 u22 22),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,(R Z6199 u82 82),Z2295,Z2295⟩,⟨(R Z3224 u110 110),(R Z7042 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4917 u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1516,Z5700,Z1516,Z1516⟩,⟨(R u49 Z2547 49),Z6416,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3415,(R Z7201 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z5053 u112 112),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1817,Z5841,Z1817,Z1817⟩,⟨(R u102 Z2787 102),(R Z6615 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3701,Z7422,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4190 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1006,(R Z5243 u112 112),Z1006,Z1006⟩,⟨Z2143,(R Z6080 u70 70),Z2143,Z2143⟩,⟨Z3012,Z6882,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z309 15),(R Z4792 u22 22),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5401 u22 22),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2355,(R Z6226 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3253 127),Z7071,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4944 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1544 90),Z5732,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2621 113),Z6512,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,(R Z7251 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5084 u22 22) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1953 102),(R Z5859 u112 112),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2834 127),Z6644,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3761,Z7611,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4330 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1075,(R (R Z5276 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2172,Z6112,Z2172,Z2172⟩,⟨(R u92 Z3110 92),(R (R Z6915 u70 70) u82 82),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4845 u112 112),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u92 Z1430 92),Z5461,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6266,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z7131,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4992 u36 36) u100 100),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5764 u36 36) u100 100) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,Z6548,Z2678,Z2678⟩,⟨Z3613,(R Z7277 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z768 15),Z5145,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2010,(R Z5963 u82 82),Z2010,Z2010⟩,⟨Z2880,(R Z6696 u110 110),Z2880,Z2880⟩,⟨Z3816,(R Z7714 u110 110),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4665,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1187 24),(R Z5316 u22 22),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2240 u108 108),(R Z6156 u110 110),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,(R Z6993 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),Z4888,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,Z5605,Z1471,Z1471⟩,⟨(R u113 Z2529 113),Z6316,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,Z7170,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z659 79),(R Z5032 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1757 102),(R (R Z5781 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2731 113),Z6576,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3647,Z7352,Z3647,Z3647⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5177,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z2059 102),Z6008,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2930 49),(R Z6731 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3874,(R Z7763 u110 110),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4061,(R Z7849 u110 110),(R u65 Z24 65)⟩,⟨(R u24 Z971 24),(R Z5205 u22 22),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2130,(R Z6062 u70 70),Z2130,Z2130⟩,⟨Z2997,Z6811,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z237 65),Z4769,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1271 90),(R (R (R Z5375 u22 22) u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2318,(R Z6204 u82 82),Z2318,Z2318⟩,⟨(R Z3228 u110 110),(R Z7047 u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u90 Z491 90),Z4922,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1531 90),Z5706,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2551 49),Z6428,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,(R (R Z7223 u82 82) u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z732 15),Z5062,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1893 u38 38),Z5845,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2793 102),Z6620,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3729,Z7445,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4211,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1046 u22 22),(R (R Z5258 u36 36) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2147 44),(R Z6091 u70 70),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3045 127),(R Z6891 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4798 u22 22),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1364 u28 28),(R Z5409 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2364,(R Z6231 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3257 127),Z7106,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4948 u22 22) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5739 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z6524,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R Z7256 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z755 79),(R Z5098 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R Z5865 u112 112),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u127 Z2846 127),Z6651,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3765,Z7631,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4564 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z5296,(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6128,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3124,(R Z6930 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4856,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z5470 u36 36) u100 100),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2478,(R Z6278 u110 110),Z2478,Z2478⟩,⟨(R u63 Z3274 63),Z7138,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u92 Z608 92),Z5006,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5769 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2691,Z6558,Z2691,Z2691⟩,⟨Z3618,(R (R Z7288 u82 82) u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z5151 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2027,Z5970,Z2027,Z2027⟩,⟨Z2897,Z6703,Z2897,Z2897⟩,⟨Z3830,(R Z7727 u110 110),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z178,(R Z4696 u112 112),Z178,Z178⟩,⟨(R u24 Z1191 24),(R Z5325 u22 22),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u44 Z2246 44),Z6164,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3196,(R (R Z7005 u70 70) u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z449 65),(R Z4894 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,Z5655,Z1490,Z1490⟩,⟨(R u113 Z2533 113),Z6322,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R Z7175 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z676,Z5039,Z676,Z676⟩,⟨Z1783,(R (R (R Z5785 u36 36) u100 100) u112 112),Z1783,Z1783⟩,⟨(R u113 Z2739 113),Z6590,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3663,Z7363,Z3663,Z3663⟩⟩,⟨⟨Z917,(R Z5183 u112 112),Z917,Z917⟩,⟨(R (R Z2081 u100 100) u112 112),Z6019,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2946 113),Z6746,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3881,Z7768,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3986 u22 22),Z7820,(R u1 Z5 1)⟩,⟨Z948,(R Z5189 u112 112),Z948,Z948⟩,⟨Z2107,(R Z6031 u70 70),Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z6757 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4734,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1202 24),(R (R (R Z5353 u22 22) u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2255 44),(R Z6176 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3201,(R Z7026 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z463,(R Z4905 u22 22),Z463,Z463⟩,⟨Z1496,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z6338,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3373,(R Z7181 u82 82),Z3373,Z3373⟩⟩,⟨⟨Z692,Z5045,Z692,Z692⟩,⟨Z1791,Z5826,Z1791,Z1791⟩,⟨(R Z2775 u22 22),Z6596,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3686,Z7381,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4084 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R (R Z5212 u36 36) u100 100),Z980,Z980⟩,⟨Z2136,(R Z6070 u70 70),Z2136,Z2136⟩,⟨Z3005,Z6861,Z3005,Z3005⟩⟩,⟨⟨(R Z269 u38 38),(R Z4780 u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R (R Z5380 u22 22) u36 36) u100 100),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R Z2344 u110 110),(R (R Z6217 u82 82) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3239 63),Z7057,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z498,Z4934,Z498,Z498⟩,⟨(R u90 Z1537 90),(R (R (R Z5713 u36 36) u100 100) u112 112),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2573 113),Z6448,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,(R Z7240 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),(R Z5069 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),Z5851,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2798 102),Z6628,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3745,Z7467,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R (R Z4274 u22 22) u36 36) u100 100),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1057,Z5267,Z1057,Z1057⟩,⟨(R u44 Z2152 44),(R Z6099 u70 70),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3062 127),(R Z6900 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4809 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,(R Z5415 u22 22),Z1393,Z1393⟩,⟨Z2401,Z6250,Z2401,Z2401⟩,⟨(R u127 Z3263 127),Z7122,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4956 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5748 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z6538,Z2645,Z2645⟩,⟨Z3555,(R Z7269 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z761 15),(R Z5134 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,Z5914,Z1977,Z1977⟩,⟨Z2855,Z6667,Z2855,Z2855⟩,⟨Z3794,Z7694,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4578 u36 36) u100 100),Z139,Z139⟩,⟨Z1167,(R Z5303 u112 112),Z1167,Z1167⟩,⟨(R u44 Z2191 44),Z6139,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3153 127),(R Z6983 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R (R Z4864 u36 36) u100 100) u112 112),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u92 Z1439 92),Z5497,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u49 Z2515 49),Z6290,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),Z7155,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5014 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5774 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2698 u100 100),Z6564,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3635,Z7297,Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5156 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,Z5994,Z2039,Z2039⟩,⟨(R Z2908 u88 88),Z6712,(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3848,Z7740,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4010 u36 36) u100 100),(R Z7828 u110 110),(R u1 Z9 1)⟩,⟨Z962,(R Z5195 u22 22),Z962,Z962⟩,⟨Z2113,(R (R Z6036 u70 70) u82 82),Z2113,Z2113⟩,⟨Z2977,Z6768,Z2977,Z2977⟩⟩,⟨⟨Z194,(R Z4747 u112 112),Z194,Z194⟩,⟨Z1235,(R (R (R Z5363 u22 22) u36 36) u100 100),Z1235,Z1235⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6195 u82 82),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3214,(R Z7034 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4911 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1503,(R Z5683 u112 112),Z1503,Z1503⟩,⟨(R u49 Z2544 49),Z6348,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R Z7187 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R Z718 u70 70),Z5050,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1813 u100 100),Z5838,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6604,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3694,(R Z7393 u110 110),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4172,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z989 24),Z5219,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u44 Z2140 44),(R Z6075 u70 70),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u90 Z3009 90),(R Z6878 u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4788 u22 22),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5398 u22 22),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2351,(R Z6222 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3250 127),Z7065,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4940 u22 22),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1541,(R Z5728 u112 112),Z1541,Z1541⟩,⟨(R u49 Z2597 49),Z6500,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,(R Z7245 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5078 u22 22) u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,Z5856,Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R Z6640 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3756,Z7587,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4302 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1071,(R (R (R Z5273 u36 36) u100 100) u112 112),Z1071,Z1071⟩,⟨Z2156,(R Z6104 u82 82),Z2156,Z2156⟩,⟨(R u44 Z3085 44),(R (R Z6910 u70 70) u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4828 u36 36) u100 100),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5454 u36 36) u100 100),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6260,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),Z7128,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z565,Z4964,Z565,Z565⟩,⟨(R Z1629 u28 28),(R (R Z5761 u36 36) u100 100),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2669,Z6543,Z2669,Z2669⟩,⟨Z3589,(R (R Z7274 u82 82) u110 110),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z765 15),Z5140,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2001,(R Z5954 u70 70),Z2001,Z2001⟩,⟨(R u24 Z2872 24),(R Z6691 u110 110),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3811,(R Z7708 u110 110),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4638,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1179 u88 88),(R Z5309 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2236 u108 108),Z6147,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z6988 u70 70) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4879 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1464,Z5506,Z1464,Z1464⟩,⟨(R u113 Z2526 113),Z6310,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R Z7167 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5018 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1737 u38 38),(R (R Z5778 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),Z6570,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,Z7346,Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5173,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6002,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2912,(R (R Z6727 u70 70) u110 110),Z2912,Z2912⟩,⟨Z3866,(R Z7755 u110 110),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4046,Z7832,(R u65 Z20 65)⟩,⟨Z967,(R Z5200 u22 22),Z967,Z967⟩,⟨Z2121,(R Z6043 u70 70),Z2121,Z2121⟩,⟨(R Z2991 u26 26),Z6776,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),Z4761,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1262 90),(R Z5371 u22 22),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2300,(R Z6200 u82 82),Z2300,Z2300⟩,⟨Z3225,(R Z7043 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z486,Z4919,Z486,Z486⟩,⟨(R u90 Z1527 90),(R Z5702 u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2548 49),Z6420,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,(R Z7216 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5054,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1871,Z5842,Z1871,Z1871⟩,⟨(R u102 Z2789 102),(R Z6616 u110 110),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3703,Z7436,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4194,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1016 92),Z5247,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2144,(R (R Z6087 u70 70) u110 110),Z2144,Z2144⟩,⟨(R u63 Z3025 63),Z6883,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4795 u22 22) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1341,(R (R Z5404 u22 22) u112 112),Z1341,Z1341⟩,⟨Z2358,(R Z6227 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3254 127),Z7074,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z507,(R Z4945 u22 22),Z507,Z507⟩,⟨(R u90 Z1545 90),Z5733,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2622 113),(R Z6519 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,(R (R Z7253 u82 82) u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z752 79),(R Z5087 u22 22),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1956 102),Z5860,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2837 127),Z6646,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3762,(R Z7614 u110 110),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4500 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,(R Z5288 u112 112),Z1111,Z1111⟩,⟨Z2182,Z6119,Z2182,Z2182⟩,⟨(R u92 Z3112 92),(R (R Z6916 u70 70) u82 82),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4849 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z5465 u36 36) u100 100),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u44 Z2465 44),Z6268,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3271 63),(R Z7133 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z602,Z5001,Z602,Z602⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5765 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2680,(R Z6554 u110 110),Z2680,Z2680⟩,⟨Z3614,(R (R Z7279 u82 82) u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z785 79),Z5146,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2015,(R Z5964 u82 82),Z2015,Z2015⟩,⟨Z2886,(R Z6699 u110 110),Z2886,Z2886⟩,⟨Z3817,Z7715,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z172,Z4668,Z172,Z172⟩,⟨(R u24 Z1188 24),(R (R (R Z5317 u22 22) u36 36) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2241,Z6159,Z2241,Z2241⟩,⟨Z3177,(R Z6995 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R Z4890 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,(R (R (R Z5613 u36 36) u100 100) u112 112),Z1478,Z1478⟩,⟨(R u113 Z2530 113),Z6318,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,Z7171,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z660 79),Z5034,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1762 u100 100),(R (R Z5782 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2732 113),Z6580,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3649,Z7356,Z3649,Z3649⟩⟩,⟨⟨(R Z887 u22 22),Z5178,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z2060 102),(R Z6015 u110 110),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2932 49),Z6732,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3875,(R Z7765 u110 110),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,Z7852,(R u65 Z25 65)⟩,⟨Z973,(R Z5206 u22 22),Z973,Z973⟩,⟨Z2131,(R Z6063 u70 70),Z2131,Z2131⟩,⟨(R u90 Z2998 90),Z6817,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z238 65),Z4773,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1280,(R (R (R Z5376 u22 22) u36 36) u100 100),Z1280,Z1280⟩,⟨Z2338,(R Z6206 u82 82),Z2338,Z2338⟩,⟨(R Z3229 u110 110),(R (R Z7049 u82 82) u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z492,(R (R Z4927 u36 36) u100 100),Z492,Z492⟩,⟨(R u90 Z1532 90),Z5707,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2568 113),(R Z6436 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3456,(R Z7224 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5063 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1894 u38 38),Z5846,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2794,Z6622,Z2794,Z2794⟩,⟨Z3730,Z7453,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4214 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1048 u22 22),Z5261,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2148 44),(R Z6092 u70 70),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3049 127),(R Z6894 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4801,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1366 u28 28),(R Z5411 u22 22),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2367,(R Z6232 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3258 127),Z7118,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4949 u22 22),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5740,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6528,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,(R Z7258 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z757 79),Z5099,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z5868,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u127 Z2847 127),Z6652,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3771,Z7632,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4566 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1126 u70 70) u88 88),Z5297,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R Z2186 u108 108),Z6130,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3127 63),(R Z6931 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z4860 u36 36) u100 100),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z5471 u36 36) u100 100),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2509 49),(R Z6280 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z7143,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z5008 u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5770 u36 36) u100 100) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u100 100),Z6559,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3619,(R (R Z7289 u82 82) u110 110),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z5152 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2028,Z5988,Z2028,Z2028⟩,⟨Z2899,Z6704,Z2899,Z2899⟩,⟨Z3842,(R Z7728 u110 110),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z179,Z4708,Z179,Z179⟩,⟨(R u24 Z1192 24),(R Z5326 u22 22),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u44 Z2248 44),Z6168,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3197,(R (R Z7018 u70 70) u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z450 65),(R Z4898 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,Z5656,Z1491,Z1491⟩,⟨(R u113 Z2534 113),Z6323,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R Z7177 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z688,Z5040,Z688,Z688⟩,⟨(R Z1786 u36 36),(R (R Z5786 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),Z6591,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,Z7374,Z3665,Z3665⟩⟩,⟨⟨Z922,Z5185,Z922,Z922⟩,⟨Z2083,Z6020,Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z6747,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3885,Z7781,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3998,Z7821,(R u1 Z6 1)⟩,⟨Z949,Z5191,Z949,Z949⟩,⟨Z2108,(R Z6032 u70 70),Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R (R Z6760 u82 82) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4735 u22 22),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z5359 u22 22) u112 112),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u44 Z2258 44),(R Z6182 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3203,(R (R Z7031 u70 70) u110 110),Z3203,Z3203⟩⟩,⟨⟨Z472,Z4906,Z472,Z472⟩,⟨Z1497,(R (R Z5669 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2541,Z6340,Z2541,Z2541⟩,⟨Z3375,(R (R Z7184 u82 82) u110 110),Z3375,Z3375⟩⟩,⟨⟨Z694,Z5046,Z694,Z694⟩,⟨Z1808,(R Z5832 u112 112),Z1808,Z1808⟩,⟨(R (R Z2776 u22 22) u38 38),Z6599,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3689,Z7382,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4096,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z982 24),Z5215,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u44 Z2137 44),(R Z6071 u70 70),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u90 Z3006 90),Z6866,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4781,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1321 90),(R (R (R Z5381 u22 22) u36 36) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2345 u110 110),(R (R Z6218 u82 82) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3247 63),Z7058,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4936,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1538 90),(R (R Z5714 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2575 113),Z6494,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3467,(R Z7241 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z745 79),Z5072,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1901 102),Z5852,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2799 102),Z6631,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3746,(R Z7470 u110 110),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4276 u22 22) u36 36) u100 100),Z88,Z88⟩,⟨Z1058,(R (R Z5269 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2153,(R Z6100 u70 70),Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4810,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5417 u22 22),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6254,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R Z7124 u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z556 79),Z4958,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5749 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z6539,Z2647,Z2647⟩,⟨Z3575,(R Z7270 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z762 15),Z5135,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1978,(R Z5938 u110 110),Z1978,Z1978⟩,⟨Z2859,Z6668,Z2859,Z2859⟩,⟨Z3797,Z7696,Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4582 u36 36) u100 100),Z141,Z141⟩,⟨Z1168,Z5306,Z1168,Z1168⟩,⟨(R u44 Z2197 44),Z6140,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3154 127),(R Z6984 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,(R (R Z4865 u36 36) u100 100),Z406,Z406⟩,⟨(R u92 Z1445 92),(R Z5503 u112 112),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u49 Z2518 49),Z6291,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),Z7156,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5015 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5775 u36 36) u100 100) u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2699 u100 100),Z6566,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3637,Z7299,Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5167,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,Z5996,Z2040,Z2040⟩,⟨(R Z2909 u88 88),(R Z6713 u70 70),(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3849,(R Z7744 u110 110),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4018,(R Z7829 u110 110),(R u1 Z12 1)⟩,⟨Z964,(R Z5196 u22 22),Z964,Z964⟩,⟨Z2115,(R Z6038 u70 70),Z2115,Z2115⟩,⟨Z2986,Z6769,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z200 1),Z4749,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1247,(R Z5366 u22 22),Z1247,Z1247⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6196 u82 82),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3218,(R Z7037 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R Z483 u26 26),Z4914,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1504,Z5692,Z1504,Z1504⟩,⟨(R u49 Z2545 49),Z6410,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,(R Z7192 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z5051 u112 112),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1814 u100 100),(R Z5839 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2782 102),Z6607,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3696,Z7395,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4176 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1004 92),Z5220,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2141,(R Z6076 u70 70),Z2141,Z2141⟩,⟨(R u90 Z3010 90),(R Z6879 u110 110),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z300,(R (R (R Z4789 u22 22) u36 36) u100 100),Z300,Z300⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z5399 u22 22) u112 112),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2352,(R Z6223 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3251 127),Z7066,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z503,(R Z4941 u22 22),Z503,Z503⟩,⟨Z1542,Z5729,Z1542,Z1542⟩,⟨(R u49 Z2598 49),Z6503,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R Z7247 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z749 79),(R Z5081 u22 22),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,(R Z5857 u112 112),Z1923,Z1923⟩,⟨(R u63 Z2824 63),Z6642,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3758,Z7596,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4306 u22 22),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1072,(R (R Z5274 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2170,Z6106,Z2170,Z2170⟩,⟨(R u92 Z3101 92),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4834 u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u92 Z1425 92),Z5457,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6262,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z7129,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4965,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u92 Z1645 92),(R (R Z5762 u36 36) u100 100),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R Z2670 u36 36),Z6544,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3591,(R Z7275 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z766 15),Z5141,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2002,Z5959,Z2002,Z2002⟩,⟨(R u24 Z2875 24),(R Z6692 u110 110),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3813,Z7709,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4652,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1180 u88 88),Z5310,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2237 u108 108),Z6148,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6989 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,(R (R Z5598 u36 36) u100 100),Z1465,Z1465⟩,⟨(R u113 Z2527 113),Z6312,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R Z7168 u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5019 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1755 102),(R (R (R Z5779 u36 36) u100 100) u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2719 49),Z6571,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R Z7349 u110 110),Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5174 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6003,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R Z6729 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3868,Z7756,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4058 u22 22),(R Z7839 u110 110),(R u65 Z21 65)⟩,⟨Z969,(R Z5202 u22 22),Z969,Z969⟩,⟨Z2122,(R Z6051 u70 70),Z2122,Z2122⟩,⟨Z2994,Z6777,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z232 65),(R Z4764 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1267 90),(R Z5372 u22 22),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2303,(R Z6202 u82 82),Z2303,Z2303⟩,⟨(R Z3226 u110 110),(R Z7045 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u90 Z488 90),Z4920,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1528,(R Z5703 u112 112),Z1528,Z1528⟩,⟨(R u49 Z2549 49),Z6423,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z7218 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z5055,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1885,(R Z5843 u112 112),Z1885,Z1885⟩,⟨(R u102 Z2791 102),Z6618,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3726,Z7437,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4209,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5248 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2145,(R (R Z6088 u70 70) u110 110),Z2145,Z2145⟩,⟨(R u63 Z3036 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4796 u22 22),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,(R Z5406 u22 22),Z1355,Z1355⟩,⟨Z2360,(R Z6228 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3255 127),Z7075,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z512,(R Z4946 u22 22),Z512,Z512⟩,⟨Z1546,(R Z5734 u112 112),Z1546,Z1546⟩,⟨(R u113 Z2623 113),(R Z6520 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3500,(R Z7254 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z753 79),Z5090,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1962 102),(R Z5863 u112 112),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2840 127),Z6647,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,Z7617,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4514 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5292,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6120,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u92 Z3115 92),(R Z6925 u70 70),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z386,Z4852,Z386,Z386⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z5466 u36 36) u100 100),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u44 Z2466 44),Z6270,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3272 63),Z7134,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z5002 u36 36) u100 100),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5766 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,(R Z6555 u110 110),Z2684,Z2684⟩,⟨Z3615,(R Z7282 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5149 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2024,Z5966,Z2024,Z2024⟩,⟨Z2888,(R Z6700 u110 110),Z2888,Z2888⟩,⟨Z3823,Z7716,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z173,(R Z4678 u112 112),Z173,Z173⟩,⟨(R u24 Z1189 24),(R (R Z5323 u22 22) u112 112),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u44 Z2243 44),Z6160,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3194,(R (R Z6997 u70 70) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),Z4891,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1481,(R (R Z5614 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u113 Z2531 113),Z6319,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,Z7172,Z3327,Z3327⟩⟩,⟨⟨Z669,Z5037,Z669,Z669⟩,⟨Z1765,(R (R (R Z5783 u36 36) u100 100) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2733 113),(R Z6587 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3651,Z7359,Z3651,Z3651⟩⟩,⟨⟨(R Z888 u26 26),(R Z5179 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2066,(R Z6016 u110 110),Z2066,Z2066⟩,⟨(R u113 Z2940 113),Z6737,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3879,Z7766,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4077,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,(R Z5207 u22 22),Z974,Z974⟩,⟨Z2133,(R Z6064 u70 70),Z2133,Z2133⟩,⟨(R u90 Z3001 90),Z6832,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4774 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,(R (R (R Z5377 u22 22) u36 36) u100 100),Z1287,Z1287⟩,⟨Z2339,(R Z6207 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3235 63),(R Z7050 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4930,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1533 90),(R (R Z5710 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2569 113),Z6440,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R Z7226 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z741 15),Z5066,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1896 u38 38),(R Z5847 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2795 102),Z6623,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3737,Z7461,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4238 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1051,Z5262,Z1051,Z1051⟩,⟨(R u44 Z2149 44),(R Z6094 u70 70),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3050 127),(R Z6895 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4802,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 Z1369 92),(R (R Z5412 u22 22) u112 112),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2369 u38 38),Z6234,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3259 127),Z7119,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4950 u22 22),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5741,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z6534,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,(R (R Z7261 u82 82) u110 110),Z3525,Z3525⟩⟩,⟨⟨Z758,Z5101,Z758,Z758⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R Z5869 u112 112),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R u127 Z2849 127),(R Z6659 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3773,Z7690,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4568 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z5299 u112 112),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨(R Z2187 u110 110),Z6131,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3128 63),(R Z6938 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4861 u36 36) u100 100),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z5484 u112 112),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u49 Z2510 49),Z6284,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),Z7151,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z618,Z5010,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5771 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2695,Z6560,Z2695,Z2695⟩,⟨Z3620,(R Z7290 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2029,Z5990,Z2029,Z2029⟩,⟨Z2902,Z6707,Z2902,Z2902⟩,⟨Z3843,(R Z7729 u110 110),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z184,(R Z4710 u112 112),Z184,Z184⟩,⟨(R u24 Z1199 24),(R (R Z5348 u22 22) u112 112),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u44 Z2249 44),(R Z6170 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3198,(R Z7019 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z452 65),(R Z4899 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,(R Z5659 u112 112),Z1493,Z1493⟩,⟨(R u113 Z2536 113),Z6324,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R Z7178 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z689,Z5041,Z689,Z689⟩,⟨(R Z1787 u36 36),(R (R Z5787 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),Z6592,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3666,Z7377,Z3666,Z3666⟩⟩,⟨⟨Z938,Z5186,Z938,Z938⟩,⟨Z2096,Z6023,Z2096,Z2096⟩,⟨(R u113 Z2952 113),(R Z6748 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3886,(R Z7812 u110 110),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27224 ok27224)
