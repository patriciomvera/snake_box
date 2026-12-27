import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s10602 : Store4 := (node (node (node (node (node (lf 90117) (lf 120960239304844) (lf 94566053969964) (lf 90117)) (node (lf 11745222795) (lf 1925349) (lf 1098992667415150600) (lf 11745222795)) (node (lf 1368227) (lf 3162407) (lf 1098986073163857970) (lf 1368227)) (node (lf 3825508373) (lf 95663149137936) (lf 3825508373) (lf 3825508373))) (node (node (lf 2483134469) (lf 62128917192721) (lf 95665834033198) (lf 2483134469)) (node (lf 5704491029) (lf 16443547813) (lf 134149814288396) (lf 5704491029)) (node (lf 1400875) (lf 3342661) (lf 134154914824248) (lf 1400875)) (node (lf 1532077) (lf 119853210615824) (lf 1532077) (lf 1532077))) (node (node (lf 9597689991) (lf 53332287348809) (lf 119853210615880) (lf 9597689991)) (node (lf 14496743572) (lf 7584211023) (lf 1098997066267033620) (lf 14496743572)) (node (lf 59926403964941) (lf 3449251) (lf 134153707028550) (lf 59926403964941)) (node (lf 11953940565910645915652) (lf 783712103512260636) (lf 11953940565910645915652) (lf 11953940565910645915652))) (node (node (lf 5033271307) (lf 68725718605909) (lf 7305649318299359805448) (lf 5033271307)) (node (lf 10537312397) (lf 208915598884956) (lf 1098986072224333860) (lf 10537312397)) (node (lf 96218677297294) (lf 783712100156669968) (lf 96218677297294) (lf 96218677297294)) (node (lf 48933703852041) (lf 783720901484331052) (lf 48933703852041) (lf 48933703852041)))) (node (node (node (lf 1204357) (lf 114912858267791) (lf 837765193840148526) (lf 1204357)) (node (lf 13892968591) (lf 1925351) (lf 1098959682334261260) (lf 13892968591)) (node (lf 10773348923200854310916) (lf 3244337) (lf 1098993769745367090) (lf 10773348923200854310916)) (node (lf 100617260679318) (lf 95665833492496) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 9463472261) (lf 1089988771729391762) (lf 100062001168438) (lf 9463472261)) (node (lf 5838921751) (lf 1892519) (lf 1098999264753451020) (lf 5838921751)) (node (lf 96218878664843) (lf 3293521) (lf 7969885260326791331908) (lf 96218878664843)) (node (lf 516155) (lf 8053981200) (lf 516155) (lf 516155))) (node (node (lf 13355835527) (lf 66526963769429) (lf 8322285640) (lf 13355835527)) (node (lf 14698127515) (lf 16443654372) (lf 765702103854563364) (lf 14698127515)) (node (lf 59926403915789) (lf 3391869) (lf 59926403915789) (lf 59926403915789)) (node (lf 963883583311200390) (lf 819740898920677404) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 11476770955) (lf 68725987057693) (lf 1098976174740488200) (lf 11476770955)) (node (lf 221207) (lf 3293449) (lf 1098989370759266340) (lf 221207)) (node (lf 7583670289) (lf 85770228695056) (lf 7583670289) (lf 7583670289)) (node (lf 14698537163) (lf 94564443029548) (lf 14698537163) (lf 14698537163)))) (node (node (node (lf 1204363) (lf 62127843434569) (lf 837765196524503086) (lf 1204363)) (node (lf 5435957257) (lf 1990891) (lf 7305649320498383061004) (lf 5435957257)) (node (lf 10847144912192639614982) (lf 3424567) (lf 891820483057057848) (lf 10847144912192639614982)) (node (lf 1531963) (lf 102262098051088) (lf 1531963) (lf 1531963))) (node (node (lf 11074117765) (lf 46734814781461) (lf 102261024423994) (lf 11074117765)) (node (lf 1761431) (lf 7315742795) (lf 1098971777499217940) (lf 1761431)) (node (lf 8633859947400709554314) (lf 3440993) (lf 1098993770953326660) (lf 8633859947400709554314)) (node (lf 614467) (lf 774704902646890524) (lf 614467) (lf 614467))) (node (node (lf 1188959098322862084) (lf 121510733439131) (lf 113257214640206) (lf 1188959098322862084)) (node (lf 14698111115) (lf 8121147447) (lf 909817289648832548) (lf 14698111115)) (node (lf 11611185293) (lf 783715955829489692) (lf 11611185293) (lf 11611185293)) (node (lf 48933166964805) (lf 85769423749148) (lf 48933166964805) (lf 48933166964805))) (node (node (lf 7453250302387237781643) (lf 778319) (lf 7305793433487435923464) (lf 7453250302387237781643)) (node (lf 10335993998) (lf 3293453) (lf 1098999266364063780) (lf 10335993998)) (node (lf 102816619585683) (lf 94562832187408) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832771275) (lf 94564443127852) (lf 14832771275) (lf 14832771275)))) (node (node (node (lf 872488965) (lf 62127843434513) (lf 95663954755630) (lf 872488965)) (node (lf 14161191059) (lf 6778560549) (lf 765688909715030028) (lf 14161191059)) (node (lf 1368229) (lf 3350935) (lf 134153706717240) (lf 1368229)) (node (lf 12550824107) (lf 8053653520) (lf 12550824107) (lf 12550824107))) (node (node (lf 7231862348606289805445) (lf 118761685926038) (lf 113256140750920) (lf 7231862348606289805445)) (node (lf 14563860629) (lf 13429734148749317144620) (lf 1098987170662236180) (lf 14563860629)) (node (lf 3020251173) (lf 3244397) (lf 7969930297422576746566) (lf 3020251173)) (node (lf 1728707) (lf 774704905868115996) (lf 1728707) (lf 1728707))) (node (node (lf 1188989885118226436) (lf 120410617757850) (lf 6051198663690790535176) (lf 1188989885118226436)) (node (lf 10478164982626875817996) (lf 1693419988264353848) (lf 134151424901156) (lf 10478164982626875817996)) (node (lf 96218744414351) (lf 95668451049518) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933166964745) (lf 783720897994670124) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 9887652997285959254020) (lf 12986944728738332016672) (lf 7674737322161552801800) (lf 9887652997285959254020)) (node (lf 303139) (lf 3195173) (lf 93465736577066) (lf 303139)) (node (lf 1089973376418857106) (lf 94566321848336) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14027366541) (lf 963864886311043116) (lf 14027366541) (lf 14027366541))))) (node (node (node (node (lf 90119) (lf 1695823) (lf 94566322405420) (lf 90119)) (node (lf 13892706443) (lf 1990885) (lf 1098997065461727240) (lf 13892706443)) (node (lf 1400995) (lf 3309863) (lf 1098987172675502130) (lf 1400995)) (node (lf 31339772796967) (lf 95663954444304) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 4630618117) (lf 12396716473473078771728) (lf 95665834098734) (lf 4630618117)) (node (lf 10537312403) (lf 15369543845) (lf 1098986070613721100) (lf 10537312403)) (node (lf 90068884478223274941366282) (lf 3293511) (lf 134155183292472) (lf 90068884478223274941366282)) (node (lf 1532061) (lf 119855089664016) (lf 1532061) (lf 1532061))) (node (node (lf 10134560903) (lf 66526963769431) (lf 119855089664072) (lf 10134560903)) (node (lf 14496743560) (lf 7584194641) (lf 1098999265290321940) (lf 14496743560)) (node (lf 3020201997) (lf 3506553) (lf 1098997070293565520) (lf 3020201997)) (node (lf 125357547602052) (lf 783712104586002460) (lf 125357547602052) (lf 125357547602052))) (node (node (lf 5033517067) (lf 68725718605853) (lf 7674584199774221926408) (lf 5033517067)) (node (lf 14832345237) (lf 1007735) (lf 7674737337554715590692) (lf 14832345237)) (node (lf 3154485265) (lf 85766739034128) (lf 3154485265) (lf 3154485265)) (node (lf 12175328519692063694914) (lf 819749695013699628) (lf 12175328519692063694914) (lf 12175328519692063694914)))) (node (node (node (lf 1335429) (lf 114363102445710) (lf 837765194645454894) (lf 1335429)) (node (lf 927837190347636870) (lf 1990887) (lf 6272631652368769122316) (lf 927837190347636870)) (node (lf 11611185285) (lf 3309873) (lf 1098997068280299570) (lf 11611185285)) (node (lf 12282380438) (lf 100060390408208) (lf 12282380438) (lf 12282380438))) (node (node (lf 10000343173) (lf 48933972369477) (lf 100063074910262) (lf 10000343173)) (node (lf 1237139) (lf 15503777959) (lf 134149814714380) (lf 1237139)) (node (lf 102816082649227) (lf 3318163) (lf 1098987173883461700) (lf 102816082649227)) (node (lf 516151) (lf 8322416656) (lf 516151) (lf 516151))) (node (node (lf 11208417415) (lf 66526963769417) (lf 8053981256) (lf 11208417415)) (node (lf 12550627475) (lf 2007282) (lf 1098976176619536420) (lf 12550627475)) (node (lf 11611234469) (lf 3416479) (lf 11611234469) (lf 11611234469)) (node (lf 1035941177349128326) (lf 837755297430192156) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 11476787339) (lf 68725718556701) (lf 882780298319167496) (lf 11476787339)) (node (lf 1269911) (lf 3326217) (lf 936838889694953508) (lf 1269911)) (node (lf 167128854790160) (lf 783720896249823248) (lf 167128854790160) (lf 167128854790160)) (node (lf 13893197963) (lf 94565516771372) (lf 13893197963) (lf 13893197963)))) (node (node (node (lf 1335443) (lf 44535523123217) (lf 95663149350958) (lf 1335443)) (node (lf 10134659219) (lf 1990819) (lf 7674584201973245181964) (lf 10134659219)) (node (lf 12282355879) (lf 3359035) (lf 972885277557686328) (lf 12282355879)) (node (lf 11584834533905444192282) (lf 113254932742160) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 11074183301) (lf 51133264076869) (lf 102262098165818) (lf 11074183301)) (node (lf 12282159251) (lf 7315742763) (lf 1098976175545794580) (lf 12282159251)) (node (lf 8633913990596238000266) (lf 3490145) (lf 1098997069488259140) (lf 8633913990596238000266)) (node (lf 1614019) (lf 774704903452196892) (lf 1614019) (lf 1614019))) (node (node (lf 9740205138888510980100) (lf 121510733373595) (lf 6051162634893771505672) (lf 9740205138888510980100)) (node (lf 14698373275) (lf 7986667575) (lf 936838887815708708) (lf 14698373275)) (node (lf 95119165653132) (lf 783720904101576748) (lf 95119165653132) (lf 95119165653132)) (node (lf 40136939708425) (lf 85769960620060) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 1155085) (lf 12986944728738600517712) (lf 7674728314962298044424) (lf 1155085)) (node (lf 2214830097) (lf 3391773) (lf 134151425327140) (lf 2214830097)) (node (lf 837769598262853778) (lf 94564442800144) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14027415693) (lf 94565516869676) (lf 14027415693) (lf 14027415693)))) (node (node (node (lf 1409359877) (lf 62128917192777) (lf 95665833803822) (lf 1409359877)) (node (lf 12013756563) (lf 2007269) (lf 1098976175008923660) (lf 12013756563)) (node (lf 1368201) (lf 3547567) (lf 134153975185464) (lf 1368201)) (node (lf 12550824091) (lf 8322088976) (lf 12550824091) (lf 12550824091))) (node (node (lf 2617319431) (lf 118761685827734) (lf 113257214492744) (lf 2617319431)) (node (lf 14563860617) (lf 13429788193594314407980) (lf 1098989369685524500) (lf 14563860617)) (node (lf 3020251149) (lf 3252619) (lf 1098992671575900230) (lf 3020251149)) (node (lf 1613893) (lf 774704906136551452) (lf 1613893) (lf 1613893))) (node (node (lf 1122439) (lf 1810525) (lf 1098959682065825800) (lf 1122439)) (node (lf 10537361557) (lf 206716306915384) (lf 7305793448880598712356) (lf 10537361557)) (node (lf 11745444006) (lf 95668451344430) (lf 11745444006) (lf 11745444006)) (node (lf 48933703852101) (lf 783720898799976492) (lf 48933703852101) (lf 48933703852101))) (node (node (lf 9887652997286160605188) (lf 876645) (lf 7969885227341442498568) (lf 9887652997286160605188)) (node (lf 319523) (lf 3227941) (lf 134151827554346) (lf 319523)) (node (lf 3825623077) (lf 819750793317302288) (lf 3825623077) (lf 3825623077)) (node (lf 14832771213) (lf 94565516967980) (lf 14832771213) (lf 14832771213))))) (node (node (node (node (lf 1106053) (lf 100949364644900102929432590) (lf 819750797209681966) (lf 1106053)) (node (lf 11745222791) (lf 1876163) (lf 1098999264485015560) (lf 11745222791)) (node (lf 1466531) (lf 3162411) (lf 1098989371698790450) (lf 1466531)) (node (lf 93696104730989123407855654) (lf 95665028186128) (lf 93696104730989123407855654) (lf 93696104730989123407855654))) (node (node (lf 2483200005) (lf 1712334) (lf 837769591081353270) (lf 2483200005)) (node (lf 10537312389) (lf 6912794663) (lf 1098987170125365260) (lf 10537312389)) (node (lf 90068884532266470469812234) (lf 3162443) (lf 16375447608) (lf 90068884532266470469812234)) (node (lf 1417373) (lf 7516979216) (lf 1417373) (lf 1417373))) (node (node (lf 13355786375) (lf 66526426882121) (lf 7516979272) (lf 13355786375)) (node (lf 14496727176) (lf 16443662515) (lf 134150351585300) (lf 14496727176)) (node (lf 7315234853) (lf 3187075) (lf 1098999269451071570) (lf 7315234853)) (node (lf 98531217821732469624815622) (lf 783712105122873372) (lf 98531217821732469624815622) (lf 98531217821732469624815622))) (node (node (lf 9597722763) (lf 68725987057749) (lf 7969732104954111623176) (lf 9597722763)) (node (lf 270363) (lf 3211529) (lf 7969885242734605287460) (lf 270363)) (node (lf 7583686701) (lf 981870486713761808) (lf 7583686701) (lf 7583686701)) (node (lf 12175328513094792527882) (lf 837764093523214380) (lf 12175328513094792527882) (lf 12175328513094792527882)))) (node (node (node (lf 1138823) (lf 113813011087502) (lf 837765195719196718) (lf 1138823)) (node (lf 1140957193) (lf 1892547) (lf 738667308461096972) (lf 1140957193)) (node (lf 1026915284114751620) (lf 3359031) (lf 1098999267303587890) (lf 1026915284114751620)) (node (lf 12282282134) (lf 100063074762768) (lf 12282282134) (lf 12282282134))) (node (node (lf 13221568645) (lf 51132995625029) (lf 100063880216630) (lf 13221568645)) (node (lf 1237127) (lf 1884388) (lf 1098968478964285460) (lf 1237127)) (node (lf 6862972516324592599178) (lf 3375457) (lf 7969930296323065118788) (lf 6862972516324592599178)) (node (lf 565315) (lf 6420241642551826022428) (lf 565315) (lf 565315))) (node (node (lf 13356032135) (lf 1777878) (lf 8322416712) (lf 13356032135)) (node (lf 14698111123) (lf 16443654372) (lf 882795691481956388) (lf 14698111123)) (node (lf 95119232770189) (lf 3539325) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 981870486714122268) (lf 1035945575395639430) (lf 1035945575395639430))) (node (node (lf 11476885643) (lf 14832844956) (lf 891787497708126216) (lf 11476885643)) (node (lf 1269903) (lf 3178765) (lf 1098992669294198820) (lf 1269903)) (node (lf 1369155862459154448) (lf 819749693805658128) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 8634058124478159274122) (lf 94566053642284) (lf 8634058124478159274122) (lf 8634058124478159274122)))) (node (node (node (lf 7158066364012550996100) (lf 62128917192783) (lf 95663954657326) (lf 7158066364012550996100)) (node (lf 10403094675) (lf 7315693637) (lf 738667311950757900) (lf 10403094675)) (node (lf 11745419399) (lf 3391803) (lf 107759387836472) (lf 11745419399)) (node (lf 11585104751532957909018) (lf 6443040784) (lf 11585104751532957909018) (lf 11585104751532957909018))) (node (node (lf 13221666949) (lf 51132995510293) (lf 102262635036730) (lf 13221666949)) (node (lf 14429905047) (lf 7181262891) (lf 134150351159316) (lf 14429905047)) (node (lf 8633913991695749628042) (lf 3514795) (lf 1098999268511547460) (lf 8633913991695749628042)) (node (lf 1630403) (lf 774704904257503260) (lf 1630403) (lf 1630403))) (node (node (lf 9740205138888510980100) (lf 120960977617098) (lf 7231754255613330292744) (lf 9740205138888510980100)) (node (lf 8043618171440365453450) (lf 206716307161176) (lf 972867685371543588) (lf 8043618171440365453450)) (node (lf 1433647) (lf 819750800632234030) (lf 1433647) (lf 1433647)) (node (lf 48933703852103) (lf 85770229055516) (lf 48933703852103) (lf 48933703852103))) (node (node (lf 9887652990688889487364) (lf 12986944728738600517664) (lf 7969876220142187741192) (lf 9887652990688889487364)) (node (lf 6509830173) (lf 3522845) (lf 1098976176753754150) (lf 6509830173)) (node (lf 1089973376620322978) (lf 94565516541968) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832722061) (lf 94566322176044) (lf 14832722061) (lf 14832722061)))) (node (node (node (lf 2483101701) (lf 53331750363153) (lf 95665833902126) (lf 2483101701)) (node (lf 14161436819) (lf 1876165) (lf 882782497342423052) (lf 14161436819)) (node (lf 1351817) (lf 3195205) (lf 134154377887800) (lf 1351817)) (node (lf 12550758555) (lf 113256140750864) (lf 12550758555) (lf 12550758555))) (node (node (lf 4764803079) (lf 118211594469526) (lf 113258019799112) (lf 4764803079)) (node (lf 14563844233) (lf 13429788191944845590572) (lf 1098992668220456980) (lf 14563844233)) (node (lf 7315234859) (lf 3375481) (lf 1098997069622476870) (lf 7315234859)) (node (lf 11953940565910847266882) (lf 783712101901647900) (lf 11953940565910847266882) (lf 11953940565910847266882))) (node (node (lf 1122437) (lf 68725987057755) (lf 738665109437841416) (lf 1122437)) (node (lf 10537361549) (lf 8389615675) (lf 7674728330355460833316) (lf 10537361549)) (node (lf 11745443982) (lf 95668451377198) (lf 11745443982) (lf 11745443982)) (node (lf 44535120437257) (lf 783720899605282860) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 774704907278172292) (lf 876647) (lf 1098987169856929800) (lf 774704907278172292)) (node (lf 352291) (lf 3309861) (lf 1098989371161919530) (lf 352291)) (node (lf 3825623061) (lf 837765192095219728) (lf 3825623061) (lf 3825623061)) (node (lf 114362766885004) (lf 94566053838892) (lf 114362766885004) (lf 114362766885004))))) (node (node (node (node (lf 1138821) (lf 114912858300615) (lf 837765193034842158) (lf 1138821)) (node (lf 13892706439) (lf 1876131) (lf 134149546278920) (lf 13892706439)) (node (lf 1351717) (lf 3211569) (lf 1098992670233722930) (lf 1351717)) (node (lf 93696104730989123407855638) (lf 95665565057040) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 4630814725) (lf 981902380672499858) (lf 100061195862070) (lf 4630814725)) (node (lf 85771907383428) (lf 1892551) (lf 936825695555420172) (lf 85771907383428)) (node (lf 102816082665643) (lf 3359055) (lf 7674737355146901635140) (lf 102816082665643)) (node (lf 12483657884) (lf 8322285584) (lf 12483657884) (lf 12483657884))) (node (node (lf 11208351879) (lf 53332287332425) (lf 8053850184) (lf 11208351879)) (node (lf 3959660571) (lf 16309182643) (lf 765702100364902436) (lf 3959660571)) (node (lf 7315234829) (lf 3219847) (lf 7315234829) (lf 7315234829)) (node (lf 1035945575865442498) (lf 783712105391308828) (lf 1035945575865442498) (lf 1035945575865442498))) (node (node (lf 10403029131) (lf 53332555767837) (lf 1098968478158979080) (lf 10403029131)) (node (lf 270359) (lf 3227913) (lf 1098987171735978020) (lf 270359)) (node (lf 7583686673) (lf 85768349646864) (lf 7583686673) (lf 7583686673)) (node (lf 12175328519691862294538) (lf 963864884029227052) (lf 12175328519691862294538) (lf 12175328519691862294538)))) (node (node (node (lf 1204359) (lf 53331750412361) (lf 837765196256067630) (lf 1204359)) (node (lf 5435957261) (lf 1892515) (lf 7231862344203410636812) (lf 5435957261)) (node (lf 10847144907794593103878) (lf 3408183) (lf 134152364851250) (lf 10847144907794593103878)) (node (lf 8120639543) (lf 102259413696528) (lf 8120639543) (lf 8120639543))) (node (node (lf 10000375941) (lf 51132995624981) (lf 102260219117626) (lf 10000375941)) (node (lf 1499287) (lf 8255283307) (lf 1098969578475929620) (lf 1499287)) (node (lf 8633913991695816810658) (lf 3408225) (lf 1098992671441682500) (lf 8633913991695816810658)) (node (lf 581699) (lf 6715389547731715719196) (lf 581699) (lf 581699))) (node (node (lf 1122313) (lf 1794139) (lf 8322482248) (lf 1122313)) (node (lf 12550627467) (lf 2007268) (lf 891802890870915108) (lf 12550627467)) (node (lf 11611234445) (lf 3383707) (lf 11611234445) (lf 11611234445)) (node (lf 44535120453701) (lf 85768350007324) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 13624500363) (lf 794719) (lf 134149545852936) (lf 13624500363)) (node (lf 1237135) (lf 3244301) (lf 1098997067340775460) (lf 1237135)) (node (lf 3959873587) (lf 837764092583575568) (lf 3959873587) (lf 3959873587)) (node (lf 14027415749) (lf 94566322077740) (lf 14027415749) (lf 14027415749)))) (node (node (node (lf 1089541) (lf 53331750412305) (lf 95665833705518) (lf 1089541)) (node (lf 12013707411) (lf 7315693605) (lf 1098968478427414540) (lf 12013707411)) (node (lf 8486322024707295297670) (lf 3522875) (lf 134153572483128) (lf 8486322024707295297670)) (node (lf 11585104751532957843482) (lf 7516782608) (lf 11585104751532957843482) (lf 11585104751532957843482))) (node (node (lf 13221798021) (lf 119311441748167) (lf 102262903472186) (lf 13221798021)) (node (lf 10134659209) (lf 15772246187) (lf 1098986071150592020) (lf 10134659209)) (node (lf 1417261) (lf 3539297) (lf 134153572810820) (lf 1417261)) (node (lf 1663171) (lf 774704905331245084) (lf 1663171) (lf 1663171))) (node (node (lf 1188989884648439812) (lf 120960977551514) (lf 1098955284019249160) (lf 1188989884648439812)) (node (lf 10478164982626875818004) (lf 206716307161144) (lf 90167201693732) (lf 10478164982626875818004)) (node (lf 3154468903) (lf 837765199141748782) (lf 3154468903) (lf 3154468903)) (node (lf 44535120453641) (lf 6715398563727063498796) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 9887652997286160605194) (lf 12986944728738600452128) (lf 1098986070345285640) (lf 9887652997286160605194)) (node (lf 6509830161) (lf 3178789) (lf 1098976177022189610) (lf 6509830161)) (node (lf 1089971177395601554) (lf 94566053412880) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832771269) (lf 963864884700430380) (lf 14832771269) (lf 14832771269)))) (node (node (node (lf 4630585349) (lf 62127843385361) (lf 95665565597742) (lf 4630585349)) (node (lf 1220629) (lf 1876133) (lf 76973062160396) (lf 1220629)) (node (lf 11141415048) (lf 3293509) (lf 134154512121912) (lf 11141415048)) (node (lf 102816283967642) (lf 113257214492688) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 4765048839) (lf 1777753) (lf 8322187336) (lf 4765048839)) (node (lf 10067542152) (lf 13429788193594314358828) (lf 1098993767732101140) (lf 10067542152)) (node (lf 59926403964965) (lf 3424633) (lf 1098999268645765190) (lf 59926403964965)) (node (lf 11953940559313576148996) (lf 783712102706954268) (lf 11953940559313576148996) (lf 11953940559313576148996))) (node (node (lf 2885787659) (lf 53332555816989) (lf 7231862342004387381256) (lf 2885787659)) (node (lf 14832345243) (lf 68727732019293) (lf 7969876235535350530084) (lf 14832345243)) (node (lf 11745411214) (lf 774704900767711248) (lf 11745411214) (lf 11745411214)) (node (lf 48933166948361) (lf 783720901215895596) (lf 48933166948361) (lf 48933166948361))) (node (node (lf 5301739535) (lf 1892581) (lf 7969930263337716285448) (lf 5301739535)) (node (lf 1351843) (lf 3326245) (lf 134152364425266) (lf 1351843)) (node (lf 3422855189) (lf 95662343831568) (lf 3422855189) (lf 3422855189)) (node (lf 120959836651660) (lf 94566322274348) (lf 120959836651660) (lf 120959836651660))))))
set_option maxRecDepth 524288 in
private def p10602 : Prog := (q (q (ReplayFast.packedGroup 6 0xcbc19f830905b20b8c170449380d604c206bc2e104f2035a245c12f0277126409d438782ca05a41c3437b82ca05a41bd437386e605a40b383dc86e70e0c0b28372835f06bc0cd4451896204e42564059803a0162028c03b00a10e5e0488396884302d40c6441f84360dca19ec0270b01066e15285908137026c0cd43258042163c00041e7864a079a012c02501f10bd606380a105e90b5e19e82d6827b04f426343a9883e058c1d441478942051c292413b88a204ea1d5c42102c60eaa03ec06700f911d62ce81a30575118e2758147092504ee264813b092911460a3813d0915034e231847509b9032606980c9034d066e0cd817886471334228845c80fb037403e41af86060c8c0d7446588ca137c22f81d108c1137e0ec81df09b511ee23381d309cd119623284df03a6139223ac1d309c51156026856e88a3074c26743a5807a014a03dc593038501de178858c800301ec0008076808b01142b7439f8aee070a1cec0450395014600e80508103061404041bd853206f2160c0210b050a3614a855482830a642cb405f8282017a0d6c02708a903f60d6856c80bf017c15980fc850b024c053418785a2061a10cc29f023d0856034806502b908161028214842706042334211851a0a14156420f841e07740eb8528841f11ec0e78474840b08141078213043e1142107c205073a08441d24205843a086c107839e80a3157c028407f80fe086416082048b3b01a4099434b81c201a40a7834a8b37025c053459981c20d2a2cbc027037d165604b817880b3157c02c41b9813206e22c9c57705b1164601f810e860f0c1c0ca458f85e20bf407c458d80c201d20d5c061056206aa092c2b30282049222ac021003a11520e0c027053207022c5c299004e03e221dc299004e10ea2c4c02f01c215222a6c2a70a99161e15982b8887710ec07c45858076014221dc43b05f9160e0a480f88b0303e417e831f037d0b2614882c88aff017c03a4111863e04422bec2b700de04d22afc55f01f10aae155804d022d01e603080788a9b08dc15ac0450369018e03182b503cd10ee18f81c080f30bf41788078854700dc151854c887301d40018050872700d40f6432b846e085e15381b4805b0a740164215842e085421c82190729085611082150725085e1cb843b042e11120dec027037a0cac07c4185820604040ad412985a205bc0c781848103005404081288af703dc10e81c28af3051c0a2848c893f127c0a184d685a7098c0f34071810601c2054c0a905a515a61108446847702c411d4567844e010e02182e08acb02040af45638112057a1a7c16707bd0b4e1698186869b09e406c434b805e01f2137c26904dd04a6094815c8693044c0af80ef03190d1e155804d03690cee044815c808300ac0208014832f031c0cb43378066152a0cbc2dd032d0cae17f8320865303bc05f4327815e062a13cc27906990c6e098819e857b157415e407183d601c212bc1e901a6095a18cc12100e6054a18bc0ef0185010e184832e8083010402180f0862b09a4113431386260cda163c09d058e05e20f2c005001e029a0d8c2490acd014e0d6805280ab007402a4123835a15a2088c1ad0ac503f607e812281f703ec088410f81f6043a0d5c1b103c906160d58184837f06b40df41bd835a06f20e0c1ad03810c4e18d831685ff0c6417f42eb86320baa186c32b06510bc619582f086130d2c1a4430786960c52177c34f064d0b3e1a7831284ef0d3c186427586760c22139c33b05dd09c61a3830684df03d41378277065e0d2c1a482dd05c106a60db82070401064e0d48192832b06a40ca41978352065a102c2710409079e0d881e683c706c40f1422784de09d20d9c26f04e500b60d9802c806303fc01841c581ee15920d7c1af038907b614e854c825b040c0964131820604c2097c103025d06de0db81ec839b041416741178202045a099c103026505ce082817282ef04140bb41b98372089a0dac1b5039905d6082817482f304140bc4135820604d20e5c1b50395071e0da81c6839306d40e4434185360b22188c341062102060428081002908a60dc82288aeb031c06b42f58492099c2ba80f5066e035c13cc31b05e9070e1378278805b00b40e14189815e06222b3c26f0ace0b542bbc331067f0d0419f457584de03d413382748a8b130c29a82310a8908a6163809d045115ce07580be85d30cac1744571815e06322b7c1b5054e072a092c0fd00be04922b6c0230ad115ae07f8151006115a614a81c0863f0cac18f42a181d6030a086c2a1059100c6018810c8acf092413a456584de088413b431d835a0a540df42e589c20a5c29b41878356061a029c01f037e014c172831c8ac7007c0df42f386960bca19ac0b101850cce19a83328ac302bc06141c5854a00fc0e2405581f201542afc2f905cb0d1c172455d86720bea2adc2b105710ce619d83388ab302d40c5434580ce1562192c325068a0bda2acc065016e03c22abc0b504710afe192834505d90aee034807c84f70afc13d82ba8aab0ac415e4093812a024c078432386560c8a2a9c34506490c161a283048aa302c4078454f8546152a180c345060115360d981c28a9703fc08645498132029a056c0ad01560052167c09702ed0b2e1678283059512660a2814302721262084c4f3028e125a07cc0f90211151e023804b01e1) (q (ReplayFast.packedGroup 6 0xa6428b422d83a209120e5c2a70395070611681c086a7008407c434f87d60dc411083e8869b0fbc1f180e907c90af614b82bd05810286050834c85cb14dc24381d30a81034e06983f907fa094c0bd81dd0a01099e1a7826704ca0eea10cc21905c90d3e1ff826b07690936210824c869b11dc23e81d107ed0a46089856282770ddc009834f0801034e09d80d284b70d3412d8290820b04141aa434d83761512148c1bb05210cfe00983e106f2059c201433780260eb40b383b6822b136419e851681030454040431b89320e72043c08705550216254808501120722045c1e5050a022c0534315868e155c1554313811a125a114c2370451021e19d845502b5020e041808685ab0cf428042bf811a0afa168c39f05a904ee168813b08bd0b460e781dd08c107f610082d103f90c1e0e7847c845708ac290425388d205ec23341b784a606dc23542d183d209b215dc513067a1352150c00f0541058604481608543003406a85468503098c1d0425383be074423640df81be03c206ec0dd01e108562a2821506990916009833c83c307840d0857c830b14bc19e84ec82f307540bc410d82360432084c185021105ae009816a82db004c0b6423b81ea0c52117c0130b1503fe07f851c827304e40fe4215845e0a4429841d58332054a0dbc1d90a21062629f81d30909058e0b183d282cb0594224416387960f5407483c8828f113c1e9826f0869051611f8335048104f611f823a8277075c26d40cf83aa033c1ea825f088504e60db82530401024e056801501260302096c1dd067d03fe1a984bc8143077c0ec852a80cb02f408f40298ab20932009c0ff01420194096811b0052056c1448012825b04dc03282150b32091207fc13700ca0a7c08e8119066e01f6194815e80cb019409b811d00fa04ec0f0828905760c1c249819d041a154415a407d81fe04dc032811b023a00a409681390ae2063c168406580ca04dc03e811f027604340a280b9062613940ce813c828b15cc24f813c821b1584150813c80fb04dc1b2806501fe0a7c08c83370ae215cc168807d0346058a03ec29f01fe04dc2a581a7031e001c0a3810d05020c6a032c13701ce0514154835700fa0624032859906510d7609e811e857704dc144848a84330a6423184f2828b08642b5811e827b0aa42634139827a13e409c84d6827b051409e412d857601a40d1812c82d315641a3416588620d74214416381d205941c88163081905960b4816506f90b461bd82d086cb0eac0b4816507110b461c681630809022e008808a852308d41a6407b85a2063c03d4133852204ca1aec0e9088d04ae25284a303a6115a005c155001604ac0ce835b815a03c2183c225040a0c1a050c2cb01410c0e05c80f08223066c088830286b302ec0784357800a00bc24f811686ab025c00a423b847609021a9c18109d9097614b84c4848700842c641e78562079a120c24107da0f9c12183e8819f09a412e83cc8197033c065801486a3020c112434d898612fc11684b6859b0b7406840c7818e0b741a642c58aba156a149c14906790a1e0ef81bc83070b141a0403f830600fa108c36906ca09741b3420f853e15aa0f0c06f056e04c2043c0870029050e0a2833c80ef050c046801d00ee0b02028c29700a106260788547015e02b410a8116821308442b2410384221322066c21101990406108848081030844040404184220102056c21101590056108801481ff0e1c1d440a18212050c0a284aa8027053c23a400b830a0414080800b03120d52005c00b06ae0d6c074835c801706841a9810303460d44149801301fe0a1c0058359059a029c050845083ab11241e782630881064e10781d50326076c0e8847883ab064c23881d508e5064e0ec81e103be149a0b7c16f032508ae28b822b0a3d0a960a981a1026900fe152803e81af031c16e80d689cb066419340d78142035a271c4e10593145c0c084b685030a0416444df844209ba02bc03b00ad137610384548397081c0e540d9818e036202fc15700bd132601584c8862704b416bc06b062509de11884b480ef01dc17e40e9831e05bc16882dd01d20b5a072c18f02de0392074c277059e03a2068c26901ea159a066c0d101990d361a682e0856b0a9c15a40cd819a0052105c2ad054e082a264c099002900de01b854e898f151c08b42bf8b1a0afc0d5448381ee08840e1428b85160a0c15643f78a660fdc24143fd87fa1462144c28905020ab2254c34702bd129e14f8336893f02bc05f449985160d0224ac29b051d124608f828f85520ab20c3c2a70559039e14782870559039607380e5030d006e00d858485830a5c16042318a2e08c428f423d849a02c411e4481815a030a15ec149057911fe24781d30921118e14a82e4860f118c0a284a70286118a122c245017d0656237808d0941061e183818681d3061c0748194861f121404684a881f709241328566807f00fc07d4307860e0c3a1fec46f03a6145a1fcc52f0a76074c240433d85320cf21fbc1d30a790e9614a83a4841f083c23f852d03a614e219fc29500a50436162810c80cf019c03280f0815305bc054431380da03c20c9c0f5018e070c189819285b315e424f4245848a031213cc27905c1035e13580d6848b02c4126422781ea09a416c8226848309141fe824107f10916125824507ed06ce0d982d98662) (ReplayFast.packedGroup 6 0x2e42778199016904ee009813a803f02d428e4019803e06b422f8019091d05ee048852282c706840b1417185ba09e42ba405380a608ea0b4c22503d60832024c2370372094419580490605055e14f8186813b15a42254091816a13c202cc2cb0a41008624a80590122008428e40918232136404e80130876145a02cc09d0236046400481ed00260164048845d087611aa048c1dd0a2d01660098157012213640ab835500b1055e22e81bd08d5027624a811900460a3c14e8231013a02ea0a6c22b087500de01b834681730aa400d804b0162085c0a6811901d6046c057835d01de02ec05c815d0a420d2c1c9803c829b02bc055817705060a3a01ec2d9036e00f209fc341024704fc1fc40278412048a010c02105461362010c1f70a4607e425081ef0a36008429240238596005200fc023003e009c2294143828600fc237414388ba084c22c413f827e07741834141815e030203bc077087504fe297852b03ae11da034c21100d20e8c12f83a6826f023423f4011802205c409a403986060d6401c4045808a0d3c10e821f07f5048e11c81c8822305a4043410f80260d4a084c013057d015e00980f8807f060400a403d80ae00fc084808d007a133426783a509ad00f619e85150a220a5c01e410988d60cf422e40d988f61382033c06702a5034620984190702087400983db0342069420d840904de0efa05dc4d9002a02060bf800080ef08d400a407380260f641b8816707d5019e16b813480a70cbc179832d059e014c06c406185ae024a02fc0810211015e00982ba80a70c640cb4051827e161a022c34f083e0dd2010c297004100fe246833d093900ee17181b0806305cc13383f504d20fc200ac0310076017c25b84c5052a06fc19082eb002a116c01f84ad006200ec08c8044807f004c018805f067a12da018c0310982017c25b81df007d011602b84ae8077017c25b801f007d00c601884bd098a0b0c02f84b7008a00541cb845a806301442568031023212ba018c03100a212b402f84b7002a116c14f81d300e500c602884ad00be12dc262801508b60a7c01d8061052a014c0468489029a00c2030c4b100c212bc0ab84c5002a116c02f84b700a212b414f8295095e019c039c1870971019e0e9811080c3014408c84ac80a3014402f8245096d014603084bb00be12dc00a845b003e13140e984b9054e014424481fb0986004c158829501f210ec17b82fb0aa60ce4146821504c208dc0f18203038d0146262801500a1018600a845b098a017c25b806103a612e41538207038e07cc0f882370912096c031c1490875018602f84b7098a050419082ff03e60b04244405f80be01840f784bb03ee130c26281f9091209740104061802a0ca425e829d04160812028c07708b5008603082c103ce0ac40a4802104c60af201ec03d03b2014202fc2a3095901560aa8314808b077401fc45b002b043c01684b7002a12f401f80450972073c122403f898a080c01684b7045e0bec19c82fd061a0c7c0098299004e005425e81430586015409181cf00c609ec15c84c1097212ec157854d04b607d4244808f064a03441114015802a00b425b4015802a130401f84b9056a02c4060403f823a08b42564015898a02ec02d805d023a12b408d84af045e0bf418f82f7060212d4073805f091207ec03384c3002a070425f832b013a12e401f800080bf0474256811b095e08bc17b828901760c14039805f09620b5c1128563054a04c2087c11d095902d60bd800080d309a4140405583b60c72020c0e700820402028c01300a900de05a808680370a6c1564001806e13d4028824700d2006c26582450002141c0ed833680d3006c26584b3030213fa028c4690002141c048801b0996004c028850e80c70a5c00982c5045d0006287801b099600dc27a80690a0208bc17d833905fa0c7c17882f706020c14009843b004e018c0f981f10936143402f81c1046608d427b85090a1612cc000827b057a09f409b80750006043c0aa81e0826f00dc27a808d02ce11a40cd854d0a050006009826b0002023405e846880c7006c26580690a0208bc17d833905ee154c009843b0a0a0a3409b81fb0a1a08d413582610966018c07084f7029e05ca09bc01b099600dc27a822f05f60ce400982990a0a156c17e82f105ee154c180849b026e01dc0d5816708d2080c0cd80450a0501a600d84cb002607e40f781f70936143c282850d05820a5c158806100420bdc15e855305a500de034849b023600dc23441378936006c09b84ca80d3083c0da80690a0600f4287801b0996004c14b80550122141c0fc82d4836b090c2818069809a0aa40da84550ab20aac043808900d2053c1398599096509ce027809f0ae61542121c1d303ae14040fc8506841f046c2344037806e143a09bc2430a0900de046801b0996004c00e82c105fa0ba417884388037006c09b81510296143c24d84f7023a11a400c808d0afe0bb4182805f0565006e00d820f0935006e01b85010046047414f84a7023211a42a584b309ea001c009808d00360b9c13980750afe018427b8505056e01f40984337817a142a159c11909e9091e016850080f30acc15884fc8043008403c835282e70ecc1da8173066e091c1d8433786ae0ebc1a4833706bd0d5e1dc835f01ee01ea0b9c3b5076208741af413382e605d4008813286ab))) (q (q (ReplayFast.packedGroup 6 0x76151802d014e047a00cc3fd0229002e01d8019000e00f405e8549034200741a5800b0516124403281fb03e608942ca827f04aa0cec19380ba803b0064001806480370a2409a4019800e00f42a481570479005e12582d0802b043c270401180d602b2007c0b50a49003603085248007002408c811b0552006c05382890516000c089803b006a00440a9400382320a2c001817503aa00ea001c1190552006c08d8009014e0a240008031000e000c08b82ab001e012c0238015007200ec1818153033a0172001c0090552006c08c811b014e086400c828b02260554006809901720234292800302da0b0c00b801d0a2e00040ef803907fa137422a820900a600a200ec177039a008200bc0a501fd000e04c808d0012004c185827105e20be403a858d003a000c26684d1064604b426e84d2801b046408d82a900360a2c0098113001a00bc0d281a102a605d40ac8001000e0a12006c08d002e07340a14005800a003402d8078805300ec0f28153017a001c036806b011204140148048801701bc1c98007007601cc100815301c6047c00581fd00cd01ce01d814f000e002403783930596014408f811101a5002e003800b02b201b2037c15705960e4c091800880cf00f40454061807e13ca02fc05f0596145a02fc02d0131017602f806680a7037402e404584a611ba020c35102d100ee009803b00e60104086813b06e615c4004824b00fa0162020c04500e603ac07780ab016205740af811b018a001c020808500de02a2022c0730026030406180070236016c0308009008a089416580a30ade014a039c07300f6056c0ae811b01da03bc1948091000e069c2cd819e80f70cfc009803b02760b2c11f8095015e062c034807a812b0dcc009807d05b614941138343058605cc19981b30346120c0e182df06da03941b7407d80260252039c23f002600ec03981a309ca05cc03e813b06e60cfc1138095805e063c0b383d680fb025403981990596000408e811900f9025603984e5033a02f4253830300ca05641ae407380e600f40d3407380e6047408c832902be0272039c07b059601ca03dc49f023615c2039c133000101b6003803d060601b404a807b013e0352038c573017e01c40394039807213ba064c0b5019200e2056c06d06b102a61028225014606ec050c1930011027e07380ca8127039c049407f81ce040a03dc0e7019901e6073810080e7039c056405d81be07fa029c54303a214ea005c00f00bd002603f8013001201cc02283e906e20fb40448291067603dc1a683e3001601ec02e8144801301fc0d281a1019e0024148833b02c604840a5809f00a61134227842d086e088406c816e80a7027c07a8053086610d4212822101b201ea029c26904de014c06c8078813f0e2c1cc838f01d20e6a004c009014202a413780f504d201e40b880e9013e0b34063823f011e05041c540cf888a0e540b281670522105203fc205019e06940d0807f00120284054826f088a0e540b3841481530d8c1e8816707790286219838f02ce101a03fc205034a068405081550692058c0b280f501b2070c198832d06220bbc06d839b089a10b421e843700fe063c09480a9035d036e07a807b0856109426f838a81b30924213842f01d210fa067c205044a004c03983e906e20fb41a480f707c6063c03d851d028a0c6c09e40c98a2e077c23740bb8542045a008c01102f1029e14e828e81470e4c05140a5839a007a051c2cb0a5d02860a3844680a703d4029406181ce02240308160813b0a240974099859611ba04bc2d702a5024601e80be810700fc06c406f80d601bc106402783ca0a140538099004d01e604e839880d3001c0284057802600ea028c097007a029a01dc3fb07e61004028837501ee100c01d80fa80a30994201401f803e13b201ec0e301c2036c05281ed0146039c10081ff044a020c0f5835a807302d42904033852e014200ec01d00ad005611f80a080030054000817d017500c625080b5092d00be1bb818f06d90026226839b02ce105a003c02b0066002408f8113006200bc0038289054900d62ac834707fa02d406c4017816a0322004c02b0066001408f82a9022e00c401a802f0012001c0528153024e056403c8225002e07fc0e581e901aa01a401c803c80d300ac0198079044a00bc08f82a9006a005c0ff81e9000a072c052828b039a006c048806902f502460158033023e0aa401780a50516073400d8035012202d41298137019d005e0158033023e01e400282a9022e07c41128203005e0a2c0e68035003608640aa8013002e042407c82fb04ea05ac05a8194821f02d428b4109892e13a4279810908cd0326189825280f3029403c80c9040901e6017802b0066047c1548035000a045c018815302b2006c14480a500f2032601a802f03f901e6009800708aa04e401c8193030900f601e80588093047c15481168063004c0158035005e001c05281a7059600c41458289008a04fc112804903fe0c3c29a8257035206241b84049814a00ac0198013005e00d40d382cb02fe0a2c022813f044a080c14482190322001c13681f1049e032412c803900920224039813102560364172810f00f20bdc1828553024a078c27e413f8596004c019802b006a00bc0028185027e07f42b7417f8596004c05281a7005600cc08f810d066a0c5c061824102ba) (ReplayFast.packedGroup 4 0xb2c04180048033055400d4005800a0c8a00bc349002d004e0028464801f056400b400d89ce001600e82cb002600340028107016a02040008045002a00840058287045616240068005020e00c400780c905260052006c01d00d20b2c0068013067a0b22006c2c9001a004c00c81fb007e01dc291401985920014083814303ba03fa006c00d000a0312006c107007e003428b84a1029200140838063003208a413b4005803a041c0118025016e00ec01482cb0016001403f8013020e02d40a68014804b008c08382cb0001008e011802b00a1008e0c18013009e041c10c803f001a008c02f803b00ee009429182fd05f60c7c19c802d029e07ec27d80ff058600ca016c1d509420b1c11880fc80530d1404b4017802e00a40d08017005e00ea00bc02d002d00be01781a5083a0e0c1e080f301ae0342017c40f005a102a00bc017084500b600b802d034a0f1c0d0841105ea0342016c01700260f8200bc017005a004c1b5402d802e0e140d2836103420df4016826e802f005c0d2803a802f03dc01783c5078608841de824b0af6005c171804304ca0342017c26901ee00bc02b81a1081a09bc04780c6805f09a407b8221038a137c197830904d20b841718013005e0f7c0d0840e805f005c004402d84360dfa014c01307b9008602c800b0045)) (q (ReplayFast.packedGroup 3 0x4c05b805b0052041401c801503a20032001c157000a0004005800f00060d2c2b08086801f01340058007016e00a4082807f0126044402a800e800b055c16580090002002c003811f016e0074145818d007a073400a8039004e076c00f40018596000408e801d02ae002409180010296042c0a8811d00e20892000c2cb0002007407f8009002e050c0ee84e280030b2c00b80110516047c000814f013600240028455006e08240784017851600040d081750282046c145824d02e900460088003023d00461658011051600040ea817902ea02cc060401185160b2c000815303aa004400c801702e9001600e80130016) (ReplayFast.packedGroup 1 0x76000c000800b000a047400e80a1023a002c003804100f1001600180010016001c00e82cb0012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10602 : (runProg 5 (evenMask 217) (s10602,get4 s10602 0) p10602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h58 h72 h76 h84 h88 h90 h96 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u20 := (R u84 Z970 84)
  have u92 := (R u96 (R u84 (R u76 Z1437 76) 84) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R u96 (R (R (R (R Z1653 u80 80) u88 88) u92 92) u95 95) 96)
  have u128 := (R u96 (R (R (R (R Z1657 u80 80) u88 88) u92 92) u95 95) 96)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s10602 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u102 Z1976 102) u118 118),(R (R Z5415 u120 120) u124 124),(R u1 Z4 1)⟩,⟨(R u79 Z340 79),(R u113 Z2526 113),(R Z6868 u58 58),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z853 65) 113),Z3498,(R Z7596 u58 58),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u26 Z1302 26),(R (R Z4806 u72 72) u106 106),(R u26 Z1302 26),(R u26 Z1302 26)⟩⟩,⟨⟨(R u1 Z41 1),Z2050,(R (R Z5507 u120 120) u126 126),(R u1 Z41 1)⟩,⟨(R u26 Z478 26),(R u113 Z2576 113),(R (R Z6981 u58 58) u92 92),(R u26 Z478 26)⟩,⟨Z1023,Z3641,(R (R Z7681 u58 58) u92 92),Z1023⟩,⟨(R u96 (R u94 Z1528 94) 96),(R (R Z4894 u72 72) u112 112),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩⟩,⟨⟨(R u65 Z115 65),Z2247,(R (R Z5779 u100 100) u112 112),(R u65 Z115 65)⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R u63 Z2814 63),(R Z7166 u58 58),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1086,Z3861,(R (R Z7796 u58 58) u118 118),Z1086⟩,⟨(R Z1737 u38 38),(R Z5098 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z2354,Z6755,(R u1 Z201 1)⟩,⟨(R u94 Z714 94),(R (R (R Z3200 u30 30) u58 58) u64 64),(R Z7256 u58 58),(R u94 Z714 94)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z4753 u72 72),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1836,(R Z5326 u126 126),Z1836,Z1836⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z2010,(R Z5447 u106 106),(R u65 Z21 65)⟩,⟨(R u79 Z346 79),(R u113 Z2530 113),(R Z6900 u58 58),(R u79 Z346 79)⟩,⟨(R Z887 u20 20),Z3547,(R Z7622 u58 58),(R Z887 u20 20)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z4812 u72 72) u126 126),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨(R u65 Z62 65),(R Z2133 u106 106),(R (R Z5613 u100 100) u112 112),(R u65 Z62 65)⟩,⟨(R u15 Z531 15),(R u116 (R u113 Z2624 113) 116),(R Z7033 u58 58),(R u15 Z531 15)⟩,⟨Z1052,Z3694,Z7736,Z1052⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z4901 u72 72) u120 120) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩⟩,⟨⟨(R u65 Z127 65),Z2254,(R (R (R Z5785 u100 100) u112 112) u126 126),(R u65 Z127 65)⟩,⟨(R u79 Z648 79),(R (R (R Z3013 u90 90) u124 124) u126 126),(R Z7200 u118 118),(R u79 Z648 79)⟩,⟨Z1095,Z3874,Z1095,Z1095⟩,⟨(R Z1813 u100 100),(R Z5117 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z2364,(R Z6817 u58 58),(R u65 Z226 65)⟩,⟨(R u15 Z731 15),Z3357,(R Z7271 u58 58),(R u15 Z731 15)⟩,⟨(R u24 Z1198 24),(R (R Z4767 u72 72) u126 126),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u102 Z1899 102),(R (R Z5378 u100 100) u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2036,(R Z5453 u126 126),(R u65 Z28 65)⟩,⟨(R u24 Z372 24),(R u113 Z2534 113),Z6908,(R u24 Z372 24)⟩,⟨(R Z941 u20 20),Z3575,(R Z7643 u92 92),(R Z941 u20 20)⟩,⟨Z1447,(R (R Z4846 u72 72) u120 120),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z67 65),Z2145,(R (R Z5668 u100 100) u112 112),(R u65 Z67 65)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u49 Z2706 49),(R Z7081 u58 58),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1072,Z3760,(R Z7758 u58 58),Z1072⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5078 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z2328,(R (R Z5832 u112 112) u120 120),(R (R Z162 u12 12) u20 20)⟩,⟨(R u79 Z659 79),(R u63 Z3025 63),(R Z7230 u92 92),(R u79 Z659 79)⟩,⟨(R u94 Z1119 94),Z4130,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1820,(R (R Z5154 u100 100) u120 120),Z1820,Z1820⟩⟩,⟨⟨Z244,(R u63 (R u15 Z2421 15) 63),Z6839,Z244⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),Z3378,(R Z7289 u58 58),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨Z1273,(R (R Z4789 u72 72) u100 100),Z1273,Z1273⟩,⟨(R u102 Z1952 102),(R (R Z5399 u106 106) u112 112),(R u102 Z1952 102),(R u102 Z1952 102)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2040,(R (R Z5490 u106 106) u112 112),(R u1 Z36 1)⟩,⟨(R u65 Z441 65),(R u49 Z2551 49),(R Z6944 u118 118),(R u65 Z441 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z3613,(R (R Z7659 u58 58) u92 92),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u94 Z1478 94),(R (R (R Z4866 u72 72) u100 100) u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩⟩,⟨⟨Z87,(R (R Z2238 u111 111) u123 123),(R (R Z5764 u100 100) u112 112),Z87⟩,⟨(R u76 Z595 76),(R Z2776 u38 38),(R Z7144 u58 58),(R u76 Z595 76)⟩,⟨(R u24 Z1077 24),Z3813,Z7777,(R u24 Z1077 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5086 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z2347 u111 111) u125 125),Z6731,(R (R Z167 u12 12) u20 20)⟩,⟨(R Z695 u30 30),(R (R Z3094 u58 58) u64 64),(R (R Z7237 u58 58) u92 92),(R Z695 u30 30)⟩,⟨Z1167,(R Z4342 u106 106),Z1167,Z1167⟩,⟨Z1827,(R Z5317 u100 100),Z1827,Z1827⟩⟩,⟨⟨(R Z272 u38 38),(R Z2479 u64 64),Z6849,(R Z272 u38 38)⟩,⟨(R u49 (R u1 Z821 1) 49),Z3489,(R (R Z7432 u92 92) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1286 u90 90),(R (R Z4798 u72 72) u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z1963 102),(R Z5406 u124 124),(R u102 Z1963 102),(R u102 Z1963 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1977,(R (R Z5416 u120 120) u126 126),(R u1 Z8 1)⟩,⟨(R u79 Z341 79),(R u113 Z2527 113),(R Z6877 u58 58),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z856 65) 113),Z3505,(R Z7604 u58 58),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1343,(R (R Z4809 u72 72) u112 112),Z1343,Z1343⟩⟩,⟨⟨(R u1 Z42 1),(R Z2054 u38 38),(R (R Z5508 u124 124) u126 126),(R u1 Z42 1)⟩,⟨(R u76 Z486 76),(R u113 Z2577 113),(R Z7000 u58 58),(R u76 Z486 76)⟩,⟨Z1046,Z3649,(R (R Z7684 u58 58) u92 92),Z1046⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R Z4897 u72 72) u126 126),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩⟩,⟨⟨(R u65 Z116 65),Z2248,(R (R Z5782 u100 100) u126 126),(R u65 Z116 65)⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R u24 Z2875 24),(R Z7169 u58 58),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R u24 Z1088 24),Z3863,(R Z7826 u58 58),(R u24 Z1088 24)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5099 u120 120),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩⟩,⟨⟨(R u1 Z213 1),Z2358,Z6757,(R u1 Z213 1)⟩,⟨(R u94 Z716 94),(R u63 Z3237 63),Z7258,(R u94 Z716 94)⟩,⟨(R u24 Z1185 24),(R (R Z4758 u72 72) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z1892 u38 38),(R Z5342 u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z2028 u111 111) u119 119),(R Z5450 u112 112),(R u65 Z22 65)⟩,⟨(R Z349 u72 72),(R u113 Z2531 113),Z6902,(R Z349 u72 72)⟩,⟨(R u84 Z902 84),Z3550,(R Z7626 u58 58),(R u84 Z902 84)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z4828 u72 72) u100 100),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z63 65),Z2138,(R (R Z5614 u100 100) u120 120),(R u65 Z63 65)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u113 Z2636 113),(R (R Z7036 u58 58) u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1063,Z3756,(R Z7740 u58 58),Z1063⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z4902 u72 72) u120 120) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩⟩,⟨⟨(R u65 Z128 65),Z2259,(R (R (R Z5786 u100 100) u120 120) u124 124),(R u65 Z128 65)⟩,⟨(R u79 Z656 79),(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126),(R Z7226 u58 58),(R u79 Z656 79)⟩,⟨(R u94 Z1107 94),Z3875,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z1814 u100 100),(R Z5128 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z2367,(R Z6819 u92 92),(R u65 Z232 65)⟩,⟨(R u79 Z747 79),Z3359,(R Z7276 u118 118),(R u79 Z747 79)⟩,⟨(R (R u24 (R Z1203 u20 20) 24) u32 32),(R Z4784 u72 72),(R (R u24 (R Z1203 u20 20) 24) u32 32),(R (R u24 (R Z1203 u20 20) 24) u32 32)⟩,⟨(R u102 Z1901 102),(R (R Z5379 u100 100) u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2037,(R (R Z5466 u100 100) u106 106),(R u65 Z31 65)⟩,⟨(R u65 Z434 65),(R u113 Z2538 113),Z6910,(R u65 Z434 65)⟩,⟨(R u84 Z948 84),Z3589,(R Z7647 u92 92),(R u84 Z948 84)⟩,⟨(R Z1468 u30 30),(R (R Z4860 u72 72) u100 100),(R Z1468 u30 30),(R Z1468 u30 30)⟩⟩,⟨⟨(R u65 Z69 65),Z2147,(R (R Z5669 u100 100) u120 120),(R u65 Z69 65)⟩,⟨(R u79 Z550 79),(R u49 Z2707 49),(R Z7106 u58 58),(R u79 Z550 79)⟩,⟨Z1074,Z3762,(R Z7762 u58 58),Z1074⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5081 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R Z163 u12 12),Z2330,Z6714,(R Z163 u12 12)⟩,⟨(R u79 Z660 79),(R u63 Z3037 63),(R Z7231 u92 92),(R u79 Z660 79)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4254,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z1822,(R (R Z5155 u100 100) u124 124),Z1822,Z1822⟩⟩,⟨⟨Z247,(R Z2475 u64 64),Z6841,Z247⟩,⟨(R u15 Z760 15),Z3452,(R (R Z7292 u58 58) u118 118),(R u15 Z760 15)⟩,⟨(R Z1282 u90 90),(R (R Z4795 u72 72) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u102 Z1954 102),(R (R Z5400 u106 106) u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2047,(R (R Z5493 u106 106) u126 126),(R u1 Z37 1)⟩,⟨(R u65 Z449 65),(R u116 (R u113 Z2569 113) 116),(R Z6970 u58 58),(R u65 Z449 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z3620,(R (R Z7666 u58 58) u92 92),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u94 Z1479 94),(R (R (R Z4867 u72 72) u100 100) u126 126),(R u94 Z1479 94),(R u94 Z1479 94)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z2240 u111 111) u123 123),(R (R Z5765 u100 100) u120 120),(R u1 Z91 1)⟩,⟨(R u76 Z600 76),(R Z2777 u38 38),(R Z7151 u58 58),(R u76 Z600 76)⟩,⟨(R u24 Z1079 24),Z3854,(R Z7781 u58 58),(R u24 Z1079 24)⟩,⟨Z1712,(R Z5087 u126 126),Z1712,Z1712⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z2348,(R Z6747 u58 58),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u94 Z703 94),(R (R (R Z3097 u52 52) u58 58) u64 64),Z7248,(R u94 Z703 94)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z4362 u124 124),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z1829,(R Z5320 u106 106),Z1829,Z1829⟩⟩,⟨⟨(R Z273 u38 38),(R u49 Z2510 49),Z6851,(R Z273 u38 38)⟩,⟨(R u49 (R u1 Z827 1) 49),Z3491,(R (R Z7433 u58 58) u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u26 Z1290 26),(R Z4800 u72 72),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u102 Z1965 102),(R (R Z5412 u112 112) u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2002,(R Z5440 u120 120),(R u65 Z19 65)⟩,⟨(R u79 Z343 79),(R u113 Z2528 113),(R Z6880 u58 58),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z857 65) 113),Z3517,(R Z7611 u58 58),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1363,(R (R Z4810 u72 72) u120 120),Z1363,Z1363⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120),(R Z5588 u100 100),(R u1 Z43 1)⟩,⟨(R u76 Z496 76),(R u49 Z2610 49),(R Z7008 u58 58),(R u76 Z496 76)⟩,⟨Z1048,Z3661,(R (R (R Z7687 u58 58) u92 92) u118 118),Z1048⟩,⟨(R u96 (R u94 Z1540 94) 96),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩⟩,⟨⟨(R u65 Z118 65),Z2250,(R (R (R Z5783 u100 100) u112 112) u120 120),(R u65 Z118 65)⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u113 Z2947 113),(R (R Z7172 u58 58) u118 118),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨(R u24 Z1089 24),Z3866,(R Z7839 u58 58),(R u24 Z1089 24)⟩,⟨Z1789,(R Z5100 u124 124),Z1789,Z1789⟩⟩,⟨⟨(R u65 Z221 65),Z2360,Z6759,(R u65 Z221 65)⟩,⟨(R u15 Z726 15),Z3352,Z7260,(R u15 Z726 15)⟩,⟨(R u24 Z1186 24),(R Z4763 u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z1894 u38 38),(R Z5353 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z2029 u111 111) u119 119),(R Z5451 u120 120),(R u65 Z24 65)⟩,⟨(R u24 Z365 24),(R u113 Z2532 113),(R Z6905 u92 92),(R u24 Z365 24)⟩,⟨(R Z915 u90 90),Z3572,(R Z7629 u58 58),(R Z915 u90 90)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z4835 u72 72) u120 120),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z65 65),Z2141,(R (R Z5616 u100 100) u126 126),(R u65 Z65 65)⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),(R Z7052 u58 58),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1070,Z3758,Z7749,Z1070⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5073,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),(R (R (R Z5787 u100 100) u120 120) u126 126),(R u65 Z130 65)⟩,⟨(R u79 Z657 79),(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z7228 u92 92),(R u79 Z657 79)⟩,⟨Z1108,Z3879,Z1108,Z1108⟩,⟨(R Z1815 u100 100),(R Z5152 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z2397 u106 106) u112 112) u126 126),(R Z6820 u92 92),(R u65 Z237 65)⟩,⟨(R u79 Z748 79),Z3372,(R Z7277 u58 58),(R u79 Z748 79)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R Z4786 u72 72),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z1923,(R (R Z5380 u100 100) u124 124),Z1923,Z1923⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2038,(R (R Z5469 u100 100) u112 112),(R u65 Z34 65)⟩,⟨(R u65 Z437 65),(R u49 Z2547 49),(R Z6915 u118 118),(R u65 Z437 65)⟩,⟨(R u84 Z949 84),Z3591,(R (R Z7650 u92 92) u118 118),(R u84 Z949 84)⟩,⟨(R Z1470 u30 30),(R (R (R Z4864 u72 72) u100 100) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩⟩,⟨⟨(R u65 Z70 65),Z2154,(R (R Z5670 u100 100) u124 124),(R u65 Z70 65)⟩,⟨(R u79 Z557 79),(R u49 Z2719 49),(R (R Z7117 u58 58) u92 92),(R u79 Z557 79)⟩,⟨Z1075,Z3763,(R Z7765 u58 58),Z1075⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5084 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z2342 u111 111) u125 125),Z6721,(R Z164 u20 20)⟩,⟨Z669,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7233 u92 92),Z669⟩,⟨Z1129,Z4318,Z1129,Z1129⟩,⟨Z1823,(R (R Z5156 u100 100) u126 126),Z1823,Z1823⟩⟩,⟨⟨(R Z270 u38 38),(R Z2477 u64 64),Z6843,(R Z270 u38 38)⟩,⟨(R u15 Z762 15),Z3458,(R Z7331 u58 58),(R u15 Z762 15)⟩,⟨(R Z1283 u90 90),(R (R Z4796 u72 72) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z1959 102),(R (R Z5402 u106 106) u126 126),(R u102 Z1959 102),(R u102 Z1959 102)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2048,(R (R Z5505 u112 112) u126 126),(R u1 Z38 1)⟩,⟨(R u65 Z452 65),(R u116 (R u113 Z2570 113) 116),(R Z6972 u92 92),(R u65 Z452 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z3633,(R (R Z7672 u58 58) u92 92),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u94 Z1481 94),(R (R Z4879 u72 72) u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z2241 u111 111) u123 123),(R (R Z5767 u100 100) u126 126),(R u1 Z92 1)⟩,⟨(R u76 Z606 76),(R Z2778 u38 38),(R Z7157 u58 58),(R u76 Z606 76)⟩,⟨(R u24 Z1080 24),Z3858,(R Z7790 u58 58),(R u24 Z1080 24)⟩,⟨(R Z1733 u38 38),(R Z5092 u100 100),(R Z1733 u38 38),(R Z1733 u38 38)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z2351,(R Z6752 u92 92),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u94 Z705 94),(R u63 Z3128 63),Z7250,(R u94 Z705 94)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z4366 u126 126),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z1831,(R Z5323 u112 112),Z1831,Z1831⟩⟩,⟨⟨(R Z294 u72 72),(R u49 Z2514 49),(R Z6855 u58 58),(R Z294 u72 72)⟩,⟨(R u49 (R u1 Z830 1) 49),Z3495,(R Z7467 u58 58),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u26 Z1291 26),(R Z4801 u72 72),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5413 u112 112) u124 124),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2004,(R Z5444 u100 100),(R u65 Z20 65)⟩,⟨(R u79 Z344 79),(R u113 Z2529 113),(R (R Z6883 u58 58) u118 118),(R u79 Z344 79)⟩,⟨Z864,Z3546,(R Z7617 u58 58),Z864⟩,⟨Z1364,(R (R Z4811 u72 72) u124 124),Z1364,Z1364⟩⟩,⟨⟨(R u1 Z45 1),(R Z2131 u106 106),(R (R Z5610 u100 100) u106 106),(R u1 Z45 1)⟩,⟨(R (R Z510 u90 90) u106 106),(R u116 (R u113 Z2623 113) 116),(R Z7020 u118 118),(R (R Z510 u90 90) u106 106)⟩,⟨Z1051,Z3680,Z7734,Z1051⟩,⟨(R (R u94 (R Z1551 u90 90) 94) u126 126),(R (R (R Z4900 u72 72) u112 112) u126 126),(R (R u94 (R Z1551 u90 90) 94) u126 126),(R (R u94 (R Z1551 u90 90) 94) u126 126)⟩⟩,⟨⟨(R u65 Z126 65),Z2253,(R (R (R Z5784 u100 100) u112 112) u124 124),(R u65 Z126 65)⟩,⟨(R u15 Z621 15),(R u113 Z2958 113),(R Z7190 u92 92),(R u15 Z621 15)⟩,⟨(R u24 Z1092 24),Z3868,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z1812 u100 100),(R Z5101 u126 126),(R Z1812 u100 100),(R Z1812 u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z2361,(R Z6763 u58 58),(R u65 Z225 65)⟩,⟨(R u15 Z727 15),Z3353,(R Z7264 u58 58),(R u15 Z727 15)⟩,⟨(R u24 Z1192 24),(R (R Z4764 u72 72) u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z1896 u38 38),(R Z5376 u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2035,(R Z5452 u124 124),(R u65 Z25 65)⟩,⟨(R u24 Z369 24),(R u113 Z2533 113),Z6907,(R u24 Z369 24)⟩,⟨(R Z940 u20 20),Z3574,(R (R Z7632 u58 58) u118 118),(R Z940 u20 20)⟩,⟨(R u26 Z1398 26),(R (R Z4839 u72 72) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩⟩,⟨⟨(R u65 Z66 65),Z2143,(R (R Z5665 u100 100) u106 106),(R u65 Z66 65)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u49 Z2705 49),(R Z7067 u58 58),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1071,Z3759,(R Z7753 u58 58),Z1071⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5075,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨Z141,Z2295,(R (R (R Z5788 u100 100) u124 124) u126 126),Z141⟩,⟨(R u79 Z658 79),(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126),(R Z7229 u92 92),(R u79 Z658 79)⟩,⟨(R u94 Z1110 94),Z3881,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1819,(R (R Z5153 u100 100) u112 112),Z1819,Z1819⟩⟩,⟨⟨(R u65 Z239 65),(R u63 (R u15 Z2411 15) 63),(R (R Z6828 u58 58) u92 92),(R u65 Z239 65)⟩,⟨(R u79 Z751 79),Z3375,(R Z7286 u58 58),(R u79 Z751 79)⟩,⟨(R u26 Z1236 26),(R Z4787 u72 72),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u102 Z1951 102),(R (R Z5381 u100 100) u126 126),(R u102 Z1951 102),(R u102 Z1951 102)⟩⟩⟩,⟨⟨⟨Z35,Z2039,(R (R Z5472 u100 100) u126 126),Z35⟩,⟨(R u65 Z440 65),(R u49 Z2548 49),(R Z6916 u58 58),(R u65 Z440 65)⟩,⟨Z969,Z3596,(R (R Z7651 u58 58) u92 92),Z969⟩,⟨(R Z1471 u30 30),(R (R (R Z4865 u72 72) u100 100) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩⟩,⟨⟨(R u65 Z71 65),Z2217,(R (R Z5671 u100 100) u126 126),(R u65 Z71 65)⟩,⟨(R u76 Z593 76),(R u113 Z2745 113),(R Z7136 u58 58),(R u76 Z593 76)⟩,⟨Z1076,Z3764,(R (R Z7768 u58 58) u118 118),Z1076⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5085 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z2345 u111 111) u125 125),(R Z6730 u58 58),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z694 u30 30),(R (R (R Z3093 u52 52) u58 58) u64 64),(R (R Z7236 u92 92) u118 118),(R Z694 u30 30)⟩,⟨(R u24 Z1130 24),Z4322,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z1825,Z5314,Z1825,Z1825⟩⟩,⟨⟨(R Z271 u38 38),(R Z2478 u64 64),(R Z6847 u58 58),(R Z271 u38 38)⟩,⟨(R u15 Z767 15),Z3488,(R Z7422 u58 58),(R u15 Z767 15)⟩,⟨(R Z1285 u90 90),(R (R Z4797 u72 72) u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u102 Z1961 102),(R Z5404 u112 112),(R u102 Z1961 102),(R u102 Z1961 102)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2049,(R (R Z5506 u120 120) u124 124),(R u1 Z39 1)⟩,⟨Z459,(R u116 (R u113 Z2571 113) 116),(R (R Z6980 u92 92) u118 118),Z459⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z3639,(R (R Z7677 u58 58) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z4880 u72 72) u120 120),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z104 1),Z2242,(R (R (R Z5773 u100 100) u106 106) u126 126),(R u1 Z104 1)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z2779 u38 38),(R Z7162 u58 58),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1083,Z3860,(R Z7793 u58 58),Z1083⟩,⟨(R Z1735 u38 38),(R Z5095 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z2352,Z6754,(R u1 Z200 1)⟩,⟨(R u94 Z707 94),Z3185,Z7252,(R u94 Z707 94)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z4752 u72 72),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z1833,(R Z5325 u124 124),Z1833,Z1833⟩⟩,⟨⟨(R u15 Z309 15),(R u113 Z2525 113),Z6864,(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z847 65) 113),Z3496,(R (R Z7577 u58 58) u92 92),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u26 Z1296 26),(R (R Z4803 u72 72) u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5414 u112 112) u126 126),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10602 ok10602)
