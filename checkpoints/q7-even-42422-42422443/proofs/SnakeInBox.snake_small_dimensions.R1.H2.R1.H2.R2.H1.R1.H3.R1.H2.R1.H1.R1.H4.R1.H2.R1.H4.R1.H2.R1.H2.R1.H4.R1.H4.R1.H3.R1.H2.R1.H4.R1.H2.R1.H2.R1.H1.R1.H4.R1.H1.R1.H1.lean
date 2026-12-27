import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s37720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105595) (lf 14967046252) (lf 57349)) (node (lf 103914386186389) (lf 1008913529116033048) (lf 828760192534904882) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 7896017195049270280216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 1008919572671742016) (lf 942187) (lf 942187))) (node (node (lf 83572078723204) (lf 3490077) (lf 8560117987306438590472) (lf 83572078723204)) (node (lf 3557138473) (lf 113262784528428) (lf 1044953873423073340) (lf 3557138473)) (node (lf 11806492703664705568800) (lf 8043591149838238384156) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 118756383383560) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940489) (lf 3211591) (lf 7305739392490930634764) (lf 9731940489)) (node (lf 61026049810471) (lf 117660831105088) (lf 61026049810471) (lf 61026049810471)) (node (lf 16175079569) (lf 113254932676648) (lf 16175079569) (lf 16175079569)) (node (lf 68727597867123) (lf 909832139229970470) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429905047) (lf 3178869) (lf 972886381095862292) (lf 14429905047)) (node (lf 134702591025301) (lf 1008885487811002384) (lf 134702591025301) (lf 134702591025301)) (node (lf 50033349713947) (lf 1135030259721961516) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956185305) (lf 1004413780195098684) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1204363) (lf 2105473) (lf 6789032397843495747592) (lf 1204363)) (node (lf 8117414157133615939732) (lf 89620667170844) (lf 1044953872751984690) (lf 8117414157133615939732)) (node (lf 9224227824150619963546) (lf 1008889885857677336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1135043453861691456) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3424553) (lf 1098953083654275080) (lf 13624500363)) (node (lf 127005875364007) (lf 95668450885678) (lf 127557845188676) (lf 127005875364007)) (node (lf 127008023044231) (lf 1116978477548437532) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314358828) (lf 122604942295052) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14161191059) (lf 3539279) (lf 9002902897670079692812) (lf 14161191059)) (node (lf 1966254) (lf 1117005970372755534) (lf 1966254) (lf 1966254)) (node (lf 16443449555) (lf 1080983764853276712) (lf 16443449555) (lf 16443449555)) (node (lf 16980582645) (lf 1098969576328912934) (lf 16980582645) (lf 16980582645))) (node (node (lf 119309428007063) (lf 3416479) (lf 6936777503711955402790) (lf 119309428007063)) (node (lf 101717107957911) (lf 963849490866372624) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 9297996781644673400884) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 115455096930372) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10000343173) (lf 17248952545) (lf 666607518889443336) (lf 10000343173)) (node (lf 1319055) (lf 98966985670696) (lf 990893079265837112) (lf 1319055)) (node (lf 35738221912093) (lf 9298140881439586730008) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274567) (lf 9150593984532266614870) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3195187) (lf 9003056017858387312648) (lf 1171471)) (node (lf 7046766601) (lf 963877534721294388) (lf 1098993765584830546) (lf 7046766601)) (node (lf 12175328519691862294538) (lf 98959536521256) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 1004400583371014164) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836929063844724740) (lf 3244381) (lf 6789203541226405904404) (lf 10182836929063844724740)) (node (lf 102816619585683) (lf 1135030264486920288) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426781003847) (lf 1008905279020367916) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 122607492431922) (lf 16712130803) (lf 16712130803))) (node (node (lf 7969822190145161560200) (lf 878300893047848976) (lf 1044926379994939430) (lf 7969822190145161560200)) (node (lf 66524279136309) (lf 702645107706527768) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843421) (lf 9150666023434607001652) (lf 1843421) (lf 1843421)) (node (lf 68727329366109) (lf 118760544133190) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13355901063) (lf 3375377) (lf 972870987127537672) (lf 13355901063)) (node (lf 2214797329) (lf 123158389325864) (lf 1098997068683182136) (lf 2214797329)) (node (lf 138551150198940) (lf 1116978477548240924) (lf 138551150198940) (lf 138551150198940)) (node (lf 8121032805) (lf 860278797419986952) (lf 8121032805) (lf 8121032805))) (node (node (lf 13892706439) (lf 3522875) (lf 9002758782482003574796) (lf 13892706439)) (node (lf 1053937981793255562) (lf 1135007172595253302) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12322920488879339945998) (lf 1080962874132037672) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 81371108990996) (lf 7852679251) (lf 7852679251))) (node (node (lf 12147990677) (lf 3178857) (lf 9002839851673342902292) (lf 12147990677)) (node (lf 3825639445) (lf 6641530507245635469328) (lf 3825639445) (lf 3825639445)) (node (lf 9076798001593970114710) (lf 123151745286188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 1004411580903374904) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698373275) (lf 89620398538776) (lf 828755797172748330) (lf 14698373275)) (node (lf 66524279021593) (lf 1008889885857480728) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 8855446061760190873654) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975676) (lf 1044957722653294666) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 155655) (lf 2105535) (lf 120953527591004) (lf 155655)) (node (lf 121508719730843) (lf 1134990677303123992) (lf 846774591044419634) (lf 121508719730843)) (node (lf 103916399648923) (lf 9150395792063801491480) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 1008923970718318656) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3490079) (lf 7305757404690416893960) (lf 1006739467)) (node (lf 1315106069726691332) (lf 119859854393388) (lf 990895279363031100) (lf 1315106069726691332)) (node (lf 614467) (lf 9297969746852769595420) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 1044909887320743944) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187981) (lf 3424585) (lf 828739304498331660) (lf 1187981)) (node (lf 11142328850567594852366) (lf 123151745310784) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618214931) (lf 131948912050216) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582389300) (lf 118760074952742) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 31337759285257) (lf 3252619) (lf 9002956945263654748180) (lf 31337759285257)) (node (lf 9002857885867424759956) (lf 6715425569931664982032) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 138003542139091) (lf 6715425586424339398702) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360920) (lf 990895278490615868) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 7158066364012550996100) (lf 8658067521) (lf 972854494452875272) (lf 7158066364012550996100)) (node (lf 270363) (lf 963877533110681628) (lf 1098976173398786098) (lf 270363)) (node (lf 35738222026797) (lf 7896134288639582126104) (lf 35738222026797) (lf 35738222026797)) (node (lf 860261) (lf 9150548944137946316878) (lf 860261) (lf 860261))) (node (node (lf 24740152582149) (lf 3244331) (lf 8117459179931387346952) (lf 24740152582149)) (node (lf 1035927981531652258) (lf 1008913530592428078) (lf 1099005860212703300) (lf 1035927981531652258)) (node (lf 1035945575395639430) (lf 8043744272225569259548) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960527) (lf 118756651819020) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161240211) (lf 3277139) (lf 1044912086612508684) (lf 14161240211)) (node (lf 1966224) (lf 1008923977362178134) (lf 1966224) (lf 1966224)) (node (lf 16443400341) (lf 1117015860944044072) (lf 16443400341) (lf 16443400341)) (node (lf 16712114357) (lf 1004406082405629994) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715094446217) (lf 3383707) (lf 828753595465138214) (lf 101715094446217)) (node (lf 100617327796375) (lf 1134986279256588304) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567305453124927516) (lf 1116991671687970868) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315739) (lf 120952655151172) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1006706695) (lf 3195139) (lf 6936723444023752441864) (lf 1006706695)) (node (lf 1269903) (lf 102265520603176) (lf 7453376419664914595896) (lf 1269903)) (node (lf 68723570810925) (lf 9150666008041444212760) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577798375) (lf 9150593986731289870426) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301739535) (lf 3424565) (lf 666609715228344332) (lf 5301739535)) (node (lf 32438747504683) (lf 1135014320561684532) (lf 1044956067077619804) (lf 32438747504683)) (node (lf 14698504331) (lf 113254932512808) (lf 14698504331) (lf 14698504331)) (node (lf 70926084186217) (lf 81370236354580) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 99516071190675) (lf 3318163) (lf 972875385979420692) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 1135043458626453624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248573974) (lf 100059853537324) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880279) (lf 122610043469874) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 79169334018064) (lf 1044953871946678310) (lf 6107144219)) (node (lf 31339772715033) (lf 7895909108658213191704) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101304989) (lf 8264979114614571089974) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419772) (lf 1044943978019749958) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13745036271623) (lf 3522833) (lf 6936777487219280986120) (lf 13745036271623)) (node (lf 6509830161) (lf 138549404860456) (lf 1098979471933669432) (lf 6509830161)) (node (lf 532543) (lf 837755296490553372) (lf 532543) (lf 532543)) (node (lf 8121032745) (lf 1004396184519131144) (lf 8121032745) (lf 8121032745))) (node (node (lf 18143082815497) (lf 3408193) (lf 7305676342096147333132) (lf 18143082815497)) (node (lf 3020251149) (lf 927843788759089210) (lf 3020251149) (lf 3020251149)) (node (lf 16040714439) (lf 927841584031383592) (lf 16040714439) (lf 16040714439)) (node (lf 8255332403) (lf 860280998456541222) (lf 8255332403) (lf 8255332403))) (node (node (lf 3691192343) (lf 3244397) (lf 972880883537641492) (lf 3691192343)) (node (lf 7852236853) (lf 8264843985735028801552) (lf 7852236853) (lf 7852236853)) (node (lf 136904298930391) (lf 963883575726948396) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554793) (lf 1004418177973239864) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 18143888187405) (lf 878297595049787416) (lf 8560136020396645777450) (lf 18143888187405)) (node (lf 136901614297241) (lf 810731499300421656) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401457348640) (lf 1008908577555349562) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1153060609204125884) (lf 122610043732050) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 1138821) (lf 2056383) (lf 127558314983528) (lf 1138821)) (node (lf 103914654638221) (lf 89620667007004) (lf 9002857882564526833714) (lf 103914654638221)) (node (lf 138001394393243) (lf 8043600154838469885976) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990887) (lf 1080983764853276736) (lf 1990887) (lf 1990887))) (node (node (lf 5033517067) (lf 3227941) (lf 8117414143935113560072) (lf 5033517067)) (node (lf 30239724216359) (lf 136350381572140) (lf 1098981670956924988) (lf 30239724216359)) (node (lf 1728707) (lf 8264979100320919928860) (lf 1728707) (lf 1728707)) (node (lf 1126030764498567338) (lf 1098953083654496264) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1204243) (lf 3244363) (lf 9002857861673805905932) (lf 1204243)) (node (lf 16040452267) (lf 136350381572160) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668770955282) (lf 1008919572671741992) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250566708) (lf 1044940128051331110) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10330428896601853558792) (lf 3449251) (lf 9003001981259928535060) (lf 10330428896601853558792)) (node (lf 1499191) (lf 9297969740255699828752) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 6863008549512073887796) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302006923448) (lf 103361341546556) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 4630585349) (lf 8657969249) (lf 6272559592575707807752) (lf 4630585349)) (node (lf 221207) (lf 1008913529384468508) (lf 8117414170323392626744) (lf 221207)) (node (lf 33539064504349) (lf 9298086838244058185752) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564549) (lf 9150566958536455831630) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887652990688889487364) (lf 3457325) (lf 8560199052099731406856) (lf 9887652990688889487364)) (node (lf 3825541159) (lf 1135014320159031342) (lf 1044953874094161990) (lf 3825541159)) (node (lf 7047012361) (lf 9298122869240100470812) (lf 7047012361) (lf 7047012361)) (node (lf 16175194347) (lf 1044957718492545036) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944596496403) (lf 3473751) (lf 8560036929110215540756) (lf 15944596496403)) (node (lf 63225878470707) (lf 1008926174237950042) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443482261) (lf 1135043453861691432) (lf 16443482261) (lf 16443482261)) (node (lf 16443547829) (lf 122610043404330) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307817394313) (lf 3539327) (lf 8560118003799113007142) (lf 119307817394313)) (node (lf 9076653869361651925158) (lf 8265105194513416765456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 9150512901047276126260) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 127558314950724) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 8117315064743311228936) (lf 4765048839)) (node (lf 1564823) (lf 13086752808) (lf 891813888537444408) (lf 1564823)) (node (lf 95509714830349899516968988) (lf 819740897712603164) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040911015) (lf 9298240000213807661152) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301985295) (lf 3506487) (lf 9002677717688710758412) (lf 5301985295)) (node (lf 10994736874783114616842) (lf 927848737836482614) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1663117) (lf 131948911886376) (lf 1663117) (lf 1663117)) (node (lf 1657395039200723048) (lf 909808494965243924) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 86321931657349) (lf 3473761) (lf 6936804515414115024916) (lf 86321931657349)) (node (lf 3825639475) (lf 6641512492847125954576) (lf 3825639475) (lf 3825639475)) (node (lf 135804250415303) (lf 102258876825644) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 122607492759602) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 981891930814890000) (lf 9003056034351061729318) (lf 10537361555)) (node (lf 35737953542169) (lf 9150287705672744402968) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353181) (lf 1080963973643763766) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792886373586534460) (lf 122608834936902) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 22541666230281) (lf 3326229) (lf 9002812823478508863496) (lf 22541666230281)) (node (lf 15100813469) (lf 107214463729708) (lf 1044938474622844988) (lf 15100813469)) (node (lf 1564859) (lf 981870486713892892) (lf 1564859) (lf 1564859)) (node (lf 1117024664621465828) (lf 105012487815176) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1224996691971784716) (lf 3522881) (lf 9002776796880513089548) (lf 1224996691971784716)) (node (lf 59926403964941) (lf 1008913531397734458) (lf 59926403964941) (lf 59926403964941)) (node (lf 1974479) (lf 1116992771199516712) (lf 1974479) (lf 1974479)) (node (lf 16443662547) (lf 860288695038050342) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893331) (lf 3285391) (lf 9002857866071852417044) (lf 10268893331)) (node (lf 103916265447603) (lf 819734300642836496) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101272217) (lf 1135020364117164076) (lf 15101272217) (lf 15101272217)) (node (lf 136905775456441) (lf 1004423675531460664) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51131384569877) (lf 878304192119652376) (lf 93465736675370) (lf 51131384569877)) (node (lf 1116994424628740248) (lf 981868287690637336) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101305049) (lf 7896134307331279798330) (lf 15101305049) (lf 15101305049)) (node (lf 1056863) (lf 1044957723190165586) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1138823) (lf 1958111) (lf 134155384815724) (lf 1138823)) (node (lf 121508719730837) (lf 819744752848519196) (lf 1098976173398458418) (lf 121508719730837)) (node (lf 138001260044443) (lf 9297978751853001097240) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 1117015860944044096) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3162407) (lf 118756383162376) (lf 13624254603)) (node (lf 10847144912193109426215) (lf 810743601377476654) (lf 990900775847247940) (lf 10847144912193109426215)) (node (lf 6912860231) (lf 963856087936139292) (lf 6912860231) (lf 6912860231)) (node (lf 13429788193594314408036) (lf 1004393985764278284) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5570453523) (lf 3359055) (lf 76973062258700) (lf 5570453523)) (node (lf 131403384971431) (lf 963883583041880142) (lf 131403384971431) (lf 131403384971431)) (node (lf 14698569875) (lf 1008923970718318632) (lf 14698569875) (lf 14698569875)) (node (lf 16980549875) (lf 105014501408806) (lf 16980549875) (lf 16980549875))) (node (node (lf 101715094462613) (lf 3187075) (lf 6789167522324991524902) (lf 101715094462613)) (node (lf 93696104730989123407855654) (lf 837748699823554576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 9150404814656219037748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 108858027065412) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 172037) (lf 17249050865) (lf 666607516205088776) (lf 172037)) (node (lf 778255) (lf 1135014318951071772) (lf 891813885987291192) (lf 778255)) (node (lf 68723570860061) (lf 9150548914451132366872) (lf 68723570860061) (lf 68723570860061)) (node (lf 16376463589) (lf 8265123247394833252438) (lf 16376463589) (lf 16376463589))) (node (node (lf 10537246859) (lf 3457327) (lf 1098997065461956616) (lf 10537246859)) (node (lf 57728185999399) (lf 878304193998700596) (lf 1044943972449714246) (lf 57728185999399)) (node (lf 1663051) (lf 9150593952646429409308) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 860278798225293332) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004465157) (lf 3440987) (lf 6936741465019331723284) (lf 29139004465157)) (node (lf 11289920815357227327506) (lf 1135026965952036954) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 134154915823764) (lf 819754091852234796) (lf 134154915823764) (lf 134154915823764)) (node (lf 8121147495) (lf 1099000916034355242) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969714099905612644488) (lf 89619861667856) (lf 8560136018197622521894) (lf 7969714099905612644488)) (node (lf 1515577) (lf 8855446040869469945872) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 8265123228703135580212) (lf 14832853149) (lf 14832853149)) (node (lf 70926889558125) (lf 134155384815684) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 6789167505832317108232) (lf 13355786375)) (node (lf 2214830105) (lf 119857706909736) (lf 8560235107285029503032) (lf 2214830105)) (node (lf 139100905971869) (lf 963856087935942684) (lf 139100905971869) (lf 139100905971869)) (node (lf 9076870068535266164902) (lf 630578720997998600) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892722831) (lf 3391803) (lf 7748380185467472363532) (lf 13892722831)) (node (lf 129205167055019) (lf 1008906383028650038) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 98960341893160) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 990873288258060308) (lf 17248952553) (lf 17248952553))) (node (node (lf 10268876933) (lf 3162467) (lf 972878684514353172) (lf 10268876933)) (node (lf 3557187605) (lf 9150269686876188377104) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061571270) (lf 1135009369000722476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 101159633674296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 1116999919636250640) (lf 828755794488393770) (lf 12550627475)) (node (lf 66524279119897) (lf 819738698689347608) (lf 66524279119897) (lf 66524279119897)) (node (lf 778327) (lf 8265069186607118663734) (lf 778327) (lf 778327)) (node (lf 141304224719037) (lf 1004418179181199434) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 84122371432583) (lf 3490073) (lf 7453313342881852227592) (lf 84122371432583)) (node (lf 1008894837687255184) (lf 10939269164) (lf 8560181066288524214332) (lf 1008894837687255184)) (node (lf 11806208975238779568160) (lf 1134992876326191132) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136355549880550) (lf 1004411577682149384) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 9731956877) (lf 3260741) (lf 8560090967907697573900) (lf 9731956877)) (node (lf 59927477723149) (lf 1135014320964337722) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174932113) (lf 1008908577555300392) (lf 16174932113) (lf 16174932113)) (node (lf 16846315731) (lf 105014501081126) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159251) (lf 3457393) (lf 1044916484390289428) (lf 12282159251)) (node (lf 134702859460787) (lf 1134986279256391696) (lf 134702859460787) (lf 134702859460787)) (node (lf 1794139) (lf 1080983764853276716) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 1098979471933562936) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663781805736280076) (lf 963859940656201752) (lf 118758665191466) (lf 85837127663781805736280076)) (node (lf 1531963) (lf 1134990677302935576) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 9298167921729048674362) (lf 876645) (lf 876645)) (node (lf 974959) (lf 120960775348316) (lf 974959) (lf 974959)))))) (node (node (node (node (node (lf 90117) (lf 2105591) (lf 134154915053663) (lf 90117)) (node (lf 121506572230805) (lf 1080971123154092056) (lf 972878686527619122) (lf 121506572230805)) (node (lf 94905178124558541550600218) (lf 8043591147639215128600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13060808272824844976194) (lf 1080977167783411776) (lf 13060808272824844976194) (lf 13060808272824844976194))) (node (node (lf 83572548509830) (lf 3522845) (lf 828737105475076104) (lf 83572548509830)) (node (lf 3020234757) (lf 117658683621420) (lf 118759873151036) (lf 3020234757)) (node (lf 1597507) (lf 8264952078723155656732) (lf 1597507) (lf 1597507)) (node (lf 7449960523) (lf 122610043125768) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731940489) (lf 3227975) (lf 972878683977482252) (lf 9731940489)) (node (lf 61026049777679) (lf 119857706909760) (lf 61026049777679) (lf 61026049777679)) (node (lf 131956429406352) (lf 117653516058664) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727329415221) (lf 945860936248999974) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7896026202252887867526) (lf 3277173) (lf 8560181044298291658772) (lf 7896026202252887867526)) (node (lf 134702859460757) (lf 1080943082922672144) (lf 134702859460757) (lf 134702859460757)) (node (lf 104576584825608357357961242) (lf 1117024657037197356) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 1004418178241675324) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1335435) (lf 8658067577) (lf 6936606350433440595976) (lf 1335435)) (node (lf 8117414157133615939724) (lf 107212853215260) (lf 1098997068280528946) (lf 8117414157133615939724)) (node (lf 9224227823600260169882) (lf 1080947480969347096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 8043744299713359953998) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3457321) (lf 7453376393276635529224) (lf 7453250302387237781643)) (node (lf 127005338427527) (lf 107214061174830) (lf 14496399428) (lf 127005338427527)) (node (lf 1035945575865442498) (lf 1134992876326354972) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1957999) (lf 1004411577950584844) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3162451) (lf 1044953870201847820) (lf 12013723795)) (node (lf 16107552912) (lf 1135020368882270286) (lf 16107552912) (lf 16107552912)) (node (lf 14564352149) (lf 1117012562409111592) (lf 14564352149) (lf 14564352149)) (node (lf 139104933028021) (lf 1099000915765919782) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88520954912905) (lf 3506557) (lf 801732000385220646) (lf 88520954912905)) (node (lf 135802102669491) (lf 981863889644290064) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 927840484519837748) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 122609640030276) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000375941) (lf 1157563659344281824) (lf 9002677715489687502856) (lf 10000375941)) (node (lf 1564833) (lf 107214463729704) (lf 1044936275599589432) (lf 1564833)) (node (lf 68723839311917) (lf 8855446045267516456984) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274535) (lf 9298167937122211463254) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140973579) (lf 3277107) (lf 6272559594774731063308) (lf 1140973579)) (node (lf 57728185999369) (lf 981891933230809140) (lf 127557845221480) (lf 57728185999369)) (node (lf 14698537163) (lf 100059182366760) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 828743701672427540) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182836931262867980292) (lf 3277149) (lf 6936777493816350752788) (lf 10182836931262867980292)) (node (lf 133603213631667) (lf 1117024662070427760) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834326425623) (lf 1080962874132037676) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 1004411580500721714) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 878301992559493136) (lf 972886382303821862) (lf 1269787)) (node (lf 35737953558569) (lf 6641530511643681980440) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980386013) (lf 9298239976024551850036) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 122610043633734) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13356032135) (lf 3440913) (lf 8560054936911655288840) (lf 13356032135)) (node (lf 4362346521) (lf 131954482479144) (lf 8560280143281303289912) (lf 4362346521)) (node (lf 1135011022429913244) (lf 1134992876326158364) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8121098345) (lf 747672311309844488) (lf 8121098345) (lf 8121098345))) (node (node (lf 13892968591) (lf 3277117) (lf 6789167508031340363788) (lf 13892968591)) (node (lf 1053944578863022218) (lf 1135014320695902262) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322920488879339913230) (lf 1116991671687872552) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 122605479493652) (lf 7852679219) (lf 7852679219))) (node (node (lf 6641530511650192507012) (lf 3211625) (lf 846758098370002964) (lf 6641530511650192507012)) (node (lf 7852204085) (lf 6862891436130552741904) (lf 7852204085) (lf 7852204085)) (node (lf 15101272279) (lf 131948912050220) (lf 15101272279) (lf 15101272279)) (node (lf 13872496543863466164280) (lf 909828286174543928) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8043618171440365453450) (lf 107212584583192) (lf 846770192997908522) (lf 8043618171440365453450)) (node (lf 94298575369917379513745432) (lf 1080947480969150488) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827023) (lf 9150593966940080570422) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345000124) (lf 122609103372362) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 155659) (lf 2056439) (lf 122610311331932) (lf 155659)) (node (lf 88521223348365) (lf 1135014318682636312) (lf 972880885550907442) (lf 88521223348365)) (node (lf 138001394393267) (lf 9297969744653746339864) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876163) (lf 1080981565829988416) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 3522847) (lf 7453331357280361742344) (lf 2885787659)) (node (lf 1315106070263562244) (lf 123156241842220) (lf 9003002003250161090620) (lf 1315106070263562244)) (node (lf 680003) (lf 819740898383806492) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 1044957718224109576) (lf 16846250187) (lf 16846250187))) (node (node (lf 10805715081) (lf 3490121) (lf 972880883000770572) (lf 10805715081)) (node (lf 11142328850567594819598) (lf 123158389325888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 136347495432232) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681396) (lf 118758396649510) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 84626873552489231146975240) (lf 3375481) (lf 1044953870738718740) (lf 84626873552489231146975240)) (node (lf 1098979476296319124) (lf 810727102059282448) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733439131) (lf 837765192497971246) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 1004423675799896124) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1089541) (lf 8658034801) (lf 8559919828922833928200) (lf 1089541)) (node (lf 270359) (lf 981874339434151964) (lf 846777889579302968) (lf 270359)) (node (lf 35738222026781) (lf 8043708241229526974488) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 9298122896727891165262) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957921293) (lf 3309867) (lf 8560181037701221892104) (lf 24740957921293)) (node (lf 1035923583015338118) (lf 1080971124630487086) (lf 134148204101700) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 8265105201110486532124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960495) (lf 122610043158540) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161436819) (lf 3342675) (lf 1098955282677858316) (lf 14161436819)) (node (lf 1466419) (lf 1080981571400237142) (lf 1466419) (lf 1466419)) (node (lf 16443482329) (lf 1135030259721961512) (lf 16443482329) (lf 16443482329)) (node (lf 16980549861) (lf 93464864260138) (lf 16980549861) (lf 16980549861))) (node (node (lf 119307280490633) (lf 3408255) (lf 7453313359374526644262) (lf 119307280490633)) (node (lf 135801968418983) (lf 7896134284241535614992) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846287716380) (lf 1135006070465888308) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846315707) (lf 122610311200836) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 747672309497905160) (lf 2617319431)) (node (lf 1564827) (lf 107214866432040) (lf 972886383511781432) (lf 1564827)) (node (lf 68723570810909) (lf 9298275989428408090648) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257863) (lf 9298167939321234718810) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301723147) (lf 3359031) (lf 972858892767887372) (lf 5301723147)) (node (lf 25841543503883) (lf 878304194132918326) (lf 1099005860212736104) (lf 25841543503883)) (node (lf 15772246155) (lf 117653515894824) (lf 15772246155) (lf 15772246155)) (node (lf 13577380161132323242088) (lf 122605479165972) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10268876947) (lf 3375457) (lf 8560090972305744085012) (lf 10268876947)) (node (lf 8929061900174174208146) (lf 5756068777307456864272) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441748167) (lf 1008906378532012076) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 990889780932476978) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644171) (lf 107212047908880) (lf 118758396756006) (lf 3959644171)) (node (lf 66524279136297) (lf 8043483061248158040088) (lf 66524279136297) (lf 66524279136297)) (node (lf 2072797) (lf 927841584031465526) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672658288700) (lf 1044943972181205062) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 22541129293831) (lf 3178773) (lf 7305712368694143107080) (lf 22541129293831)) (node (lf 6510092321) (lf 138551552344104) (lf 891816085010546748) (lf 6510092321)) (node (lf 516155) (lf 85766202294300) (lf 516155) (lf 516155)) (node (lf 108807751488355205487820840) (lf 1004400582565707784) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10035172900632860393480) (lf 3440961) (lf 972870987395973132) (lf 10035172900632860393480)) (node (lf 7315234859) (lf 981886984287633466) (lf 7315234859) (lf 7315234859)) (node (lf 13893165199) (lf 963870381587218472) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 1004396186532397094) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838675991) (lf 3260781) (lf 8117414150532183326740) (lf 5838675991)) (node (lf 64325524299797) (lf 9297861653864642740240) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709622509721) (lf 1008919572671741996) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775554777) (lf 118760075100216) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51129505521685) (lf 878300893584719896) (lf 846770195682263082) (lf 51129505521685)) (node (lf 136901614280857) (lf 819738698689380376) (lf 136901614280857) (lf 136901614280857)) (node (lf 12987084341976450695200) (lf 1080966172667019322) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056891) (lf 990907373118521426) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1204357) (lf 2023663) (lf 1099005860212703327) (lf 1204357)) (node (lf 121506840682637) (lf 107212853051420) (lf 945853783786160178) (lf 121506840682637)) (node (lf 102816351084699) (lf 8264961083723387158552) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 1117012562409111616) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3260709) (lf 8560136001704948105224) (lf 9597722763)) (node (lf 30239321546759) (lf 136352529055788) (lf 909835981346619460) (lf 30239321546759)) (node (lf 1459221259480481796) (lf 9150422815860589019164) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68726792478765) (lf 1099000913752653832) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1812111379) (lf 3260747) (lf 891789696731480076) (lf 1812111379)) (node (lf 11745419407) (lf 136352529055808) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 1117005965339246632) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028083) (lf 1044926379995160614) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428900450345598984) (lf 3473785) (lf 1044916484659019796) (lf 10330428900450345598984)) (node (lf 31339772796967) (lf 819734301314039824) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 819754092523339828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854496202495295672) (lf 122608163848252) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1409392645) (lf 8657969217) (lf 6567707497755597504520) (lf 1409392645)) (node (lf 221199) (lf 1080953531236483100) (lf 8560136028093227171896) (lf 221199)) (node (lf 68723570860085) (lf 8043744270026546003992) (lf 68723570860085) (lf 68723570860085)) (node (lf 958565) (lf 8855446074954330406990) (lf 958565) (lf 958565))) (node (node (lf 9887652997286160605194) (lf 3359023) (lf 8560235080896750436360) (lf 9887652997286160605194)) (node (lf 2751782921) (lf 819754099167117364) (lf 118760544239686) (lf 2751782921)) (node (lf 7046995977) (lf 8265123215508996046876) (lf 7046995977) (lf 7046995977)) (node (lf 16175194343) (lf 76973062479884) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004465171) (lf 3490135) (lf 9002758786880050085908) (lf 29139004465171)) (node (lf 11289668611578937106450) (lf 1008926176385433690) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 134155184308434) (lf 837765192095219756) (lf 134155184308434) (lf 134155184308434)) (node (lf 9298276040563618513076) (lf 990885382885965866) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 119309428072601) (lf 878285499884830736) (lf 828753598149492774) (lf 119309428072601)) (node (lf 9076653869361651925142) (lf 8855401004873196158992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 9298086853637220974644) (lf 123709890977949) (lf 123709890977949)) (node (lf 9298289549712696230074) (lf 7248535620) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 9597689991) (lf 3293443) (lf 8560036922513145774088) (lf 9597689991)) (node (lf 1826967) (lf 113260637044776) (lf 9002902921859335503928) (lf 1826967)) (node (lf 103916399665309) (lf 837755296490520604) (lf 103916399665309) (lf 103916399665309)) (node (lf 16577781959) (lf 9298276029010826690656) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956875) (lf 3522871) (lf 6272640659568023879692) (lf 9731956875)) (node (lf 10994736881380184383498) (lf 963877534855512118) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14832722061) (lf 136347495268392) (lf 14832722061) (lf 14832722061)) (node (lf 1657395039200706664) (lf 1004418175557320724) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 99516339658901) (lf 3490145) (lf 828743699860488212) (lf 99516339658901)) (node (lf 31339638579221) (lf 684626312492679184) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 927843783054671916) (lf 119311441649815) (lf 119311441649815)) (node (lf 9150697582724241866934) (lf 1098983324385181746) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 1008895936393117712) (lf 1098969576329019430) (lf 10537361547)) (node (lf 66524816023605) (lf 9297861658262689251352) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826911) (lf 1116992771199598646) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 1098987168514957382) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1677860873) (lf 3375385) (lf 6936804508817045258248) (lf 1677860873)) (node (lf 10805780625) (lf 100066497314860) (lf 103361341325372) (lf 10805780625)) (node (lf 1564855) (lf 1008892084880769052) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 74773166587912) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1224996691971784712) (lf 3547567) (lf 801717704049704972) (lf 1224996691971784712)) (node (lf 4094009357) (lf 1080966176089964602) (lf 4094009357) (lf 4094009357)) (node (lf 1695889) (lf 1135007169977434152) (lf 1695889) (lf 1695889)) (node (lf 16443662515) (lf 1004403883113906214) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893319) (lf 3375473) (lf 891794094777991188) (lf 10268893319)) (node (lf 101716973740181) (lf 79169132494864) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711884953) (lf 1008923970718318636) (lf 16711884953) (lf 16711884953)) (node (lf 136905775325369) (lf 1044957721445335096) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51131384569869) (lf 89620398735384) (lf 972886382572257322) (lf 51131384569869)) (node (lf 1116994424628740248) (lf 1008889885857513496) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101272225) (lf 8265069188806141919290) (lf 15101272225) (lf 15101272225)) (node (lf 1007735) (lf 115455969452114) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1204359) (lf 1958079) (lf 5460866824533992112136) (lf 1204359)) (node (lf 121508719730829) (lf 878301993364799516) (lf 972886383109128242) (lf 121508719730829)) (node (lf 7010609527555859234970) (lf 927825091357048856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 1135030259721961536) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3211559) (lf 990866690986770440) (lf 11476787339)) (node (lf 10847144907794660253702) (lf 878300895061114926) (lf 108858899480644) (lf 10847144907794660253702)) (node (lf 56630687948871) (lf 981870486714056732) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429734148749317144620) (lf 1004400582834143244) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10134659219) (lf 3440975) (lf 972886380558991372) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 1008919577168183374) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 1080981565829988392) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576181) (lf 91266713640998) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119307280507029) (lf 3219847) (lf 6936741474914936373286) (lf 119307280507029)) (node (lf 93696104730989123407855638) (lf 8264979093723850162192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 9297978767246163886132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332411) (lf 122608834625604) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 4630683653) (lf 17249050849) (lf 7305577260705321746440) (lf 4630683653)) (node (lf 86441664369572614215221262) (lf 10939105320) (lf 909828284765208632) (lf 86441664369572614215221262)) (node (lf 35738221977645) (lf 9298122867041077215256) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 9150566962934502342742) (lf 1892455) (lf 1892455))) (node (node (lf 10537279629) (lf 3506479) (lf 8560280116893024223240) (lf 10537279629)) (node (lf 57727112241161) (lf 98966985769012) (lf 9003056051943247773766) (lf 57727112241161)) (node (lf 12175328519692063694914) (lf 9298167905236374257692) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943791) (lf 747678908379611156) (lf 16040943791) (lf 16040943791))) (node (node (lf 83417800140907063963435012) (lf 3490139) (lf 8560054943508725055508) (lf 83417800140907063963435012)) (node (lf 102816619602099) (lf 1080987066810892384) (lf 102816619602099) (lf 102816619602099)) (node (lf 134155184259220) (lf 837768490630152236) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147479) (lf 1004403883919212594) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161576596) (lf 107212047712272) (lf 846767996659007526) (lf 7969822190145161576596)) (node (lf 35737953558581) (lf 9150593946049359642640) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353243) (lf 8855446060660679245876) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558109) (lf 1004413780866187334) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 6936741458422261956616) (lf 11208351879)) (node (lf 2214830097) (lf 119859854393384) (lf 990910677626093624) (lf 2214830097)) (node (lf 103916332548252) (lf 981870486713860124) (lf 103916332548252) (lf 103916332548252)) (node (lf 1908841) (lf 1004379691844468744) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 3440955) (lf 972868788372684812) (lf 11745222795)) (node (lf 129204361715851) (lf 1008913531129298998) (lf 129204361715851) (lf 129204361715851)) (node (lf 61028197556295) (lf 927840484519739432) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974505) (lf 1004423673115541524) (lf 1974505) (lf 1974505))) (node (node (lf 12147957909) (lf 3260771) (lf 8117396136133673811988) (lf 12147957909)) (node (lf 7852171315) (lf 9297843639466133225488) (lf 7852171315) (lf 7852171315)) (node (lf 8191327264458147414166) (lf 113254932676652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621024313) (lf 101161445654584) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14698111123) (lf 1134996725959720976) (lf 7305739408983605051434) (lf 14698111123)) (node (lf 35737953443865) (lf 83567179005976) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 9150512902146787754038) (lf 778319) (lf 778319)) (node (lf 141304224522429) (lf 118760812568650) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 684626317392527492) (lf 3375389) (lf 7748461248061741924360) (lf 684626317392527492)) (node (lf 1368227) (lf 4496818220) (lf 891816087560699964) (lf 1368227)) (node (lf 11806492703664705601592) (lf 6862999529118679597084) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136355549880548) (lf 1004413776705437704) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 9731956873) (lf 3293509) (lf 9002812825677532119052) (lf 9731956873)) (node (lf 11068532865973856059404) (lf 113260637044800) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1974497) (lf 1080966172666970152) (lf 1974497) (lf 1974497)) (node (lf 16846315699) (lf 91265841004582) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642899) (lf 3482023) (lf 81371108769812) (lf 14429642899)) (node (lf 134702322573461) (lf 810727101253910544) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398278219) (lf 1135026961187029036) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238745) (lf 1099000916973879352) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85837127663780156267462668) (lf 963877532842246168) (lf 8560280135584721895466) (lf 85837127663780156267462668)) (node (lf 33539064487979) (lf 6715425574329711493144) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 9298276008120105762874) (lf 942181) (lf 942181)) (node (lf 974943) (lf 127557845188703) (lf 974943) (lf 974943)))))) (node (node (node (node (node (lf 155653) (lf 2105583) (lf 134155385634932) (lf 155653)) (node (lf 103914386186381) (lf 1116982327987077144) (lf 828760195219259442) (lf 103914386186381)) (node (lf 94905178124557991190806554) (lf 8264952076524132401176) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892581) (lf 1117005965339246656) (lf 1892581) (lf 1892581))) (node (node (lf 83572548509828) (lf 3359007) (lf 9002839845076273135624) (lf 83572548509828)) (node (lf 6778363945) (lf 117660831105068) (lf 1098997068951617596) (lf 6778363945)) (node (lf 565315) (lf 8855247889082935050268) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 1004423672310235144) (lf 7181262891) (lf 7181262891))) (node (node (lf 10805715085) (lf 3342663) (lf 8117396131735627300876) (lf 10805715085)) (node (lf 11142112669538808283150) (lf 119859854393408) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728595) (lf 119852807749672) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 945847187588923430) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1253401) (lf 3309941) (lf 9002902902068126203924) (lf 1253401)) (node (lf 846777897163571348) (lf 1116971880478507024) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 104576584825608357357895706) (lf 1135039055815114796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956054201) (lf 118759873044540) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1597579) (lf 8658067569) (lf 630578719186059272) (lf 1597579)) (node (lf 8117414155484147122316) (lf 927831143905607708) (lf 1044932977333436466) (lf 8117414155484147122316)) (node (lf 1548349) (lf 1116976278525181976) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 8265105228598277226574) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3506473) (lf 7748524298456525225992) (lf 1155085)) (node (lf 127005875298439) (lf 927848737299611694) (lf 1044956066809086020) (lf 127005875298439)) (node (lf 963883583311200390) (lf 7896134290838605381660) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211023) (lf 909804096918732812) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3195219) (lf 118756651925516) (lf 14161207443)) (node (lf 16107552912) (lf 981902372551442499) (lf 16107552912) (lf 16107552912)) (node (lf 16443482323) (lf 1135026961187029032) (lf 16443482323) (lf 16443482323)) (node (lf 16712114405) (lf 1004400584847409194) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715631349909) (lf 3539325) (lf 9002812839971183280166) (lf 101715631349909)) (node (lf 101717107859607) (lf 1008885487811166224) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 1008905279020466228) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 14496292932) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 81373256810629) (lf 3162371) (lf 6272640657369000624136) (lf 81373256810629)) (node (lf 1826977) (lf 100066497314856) (lf 101162318069816) (lf 1826977)) (node (lf 68723839311901) (lf 9150593950447406153752) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 9298239994716249522262) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140973575) (lf 3309875) (lf 6789068428839538032652) (lf 1140973575)) (node (lf 10920940896786378440712) (lf 1008913530995081268) (lf 1099005866923688040) (lf 10920940896786378440712)) (node (lf 15772278987) (lf 102258474057768) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 1004403881905946644) (lf 1974385) (lf 1974385))) (node (node (lf 10182836931263069331460) (lf 3293533) (lf 801722102096216084) (lf 10182836931263069331460)) (node (lf 6863008549520194945170) (lf 1135039058432458864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12617996332616565440534) (lf 1116991671687872556) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130775) (lf 1004413779524010034) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378259) (lf 837759150552727568) (lf 8560181054193896308774) (lf 1946378259)) (node (lf 35737953558553) (lf 702645109048705048) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304989) (lf 9298276004821570879540) (lf 15101304989) (lf 15101304989)) (node (lf 68727329235005) (lf 990900776048754758) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7305658333200028598407) (lf 3457297) (lf 765686710691774472) (lf 7305658333200028598407)) (node (lf 6509830169) (lf 136350381572136) (lf 1044936275868319800) (lf 6509830169)) (node (lf 138551150149788) (lf 810733698323677212) (lf 138551150149788) (lf 138551150149788)) (node (lf 66528037642281) (lf 1004393985495842824) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842263877932630150) (lf 3350935) (lf 6936741460621285212172) (lf 7600842263877932630150)) (node (lf 8633913991695749628042) (lf 102265520652346) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 1135006070465789992) (lf 13893198023) (lf 13893198023)) (node (lf 7986896979) (lf 1098983322371915796) (lf 7986896979) (lf 7986896979))) (node (node (lf 1237015) (lf 3309929) (lf 7305757411287486660628) (lf 1237015)) (node (lf 64325255864341) (lf 702640711002193936) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711885015) (lf 136347495432236) (lf 16711885015) (lf 16711885015)) (node (lf 13872528070710259417144) (lf 1004413779926663224) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1286173) (lf 89620398571544) (lf 7305757423382114566186) (lf 1286173)) (node (lf 101717107974297) (lf 1116976278524985368) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 9298167919530025418806) (lf 1843297) (lf 1843297)) (node (lf 1153060609606779068) (lf 1098989367538212938) (lf 1153060609606779068) (lf 1153060609606779068))))) (node (node (node (node (lf 9518817189505810874372) (lf 2056431) (lf 1099000919389798492) (lf 9518817189505810874372)) (node (lf 103914654638229) (lf 89620666974236) (lf 8117414167024857743410) (lf 103914654638229)) (node (lf 103916399583387) (lf 819738699360550936) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 1117010363385823296) (lf 1876131) (lf 1876131))) (node (node (lf 5033271307) (lf 3178789) (lf 7748479262460251439112) (lf 5033271307)) (node (lf 1315106070263595012) (lf 123158389325868) (lf 1044938474891575356) (lf 1315106070263595012)) (node (lf 1630403) (lf 8264961085922410414108) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 74774039224328) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187977) (lf 3162443) (lf 8560136003903971360780) (lf 1187977)) (node (lf 11745452199) (lf 131952334995520) (lf 11745452199) (lf 11745452199)) (node (lf 12470404365078690807826) (lf 138546787123240) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724918087124272316468) (lf 122610043371558) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10330320810210796666888) (lf 3408249) (lf 118757188796436) (lf 10330320810210796666888)) (node (lf 1098981675319574676) (lf 8264952072126085890064) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003407855819) (lf 1008901980485582894) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812229816) (lf 1044938474622804028) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1409359877) (lf 8658034785) (lf 630578721870413832) (lf 1409359877)) (node (lf 270351) (lf 981891931620196380) (lf 7305757431078695960632) (lf 270351)) (node (lf 68723839311931) (lf 8265069170114444247064) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 8265123242996786741326) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957888517) (lf 3326251) (lf 891787500258377736) (lf 24740957888517)) (node (lf 1035927981061849222) (lf 1116999921649516590) (lf 8560199086184591867974) (lf 1035927981061849222)) (node (lf 7047012421) (lf 8855401011470265925660) (lf 7047012421) (lf 7047012421)) (node (lf 7449927727) (lf 990868890211549196) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 6789149498030877360148) (lf 7748434236364146507923)) (node (lf 32439284441139) (lf 1117010368419266646) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832836757) (lf 1117024657037197352) (lf 14832836757) (lf 14832836757)) (node (lf 139104664461493) (lf 122606955561002) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007061) (lf 3441023) (lf 972878685722312742) (lf 119309428007061)) (node (lf 135801968418967) (lf 8043708236831480463376) (lf 135801968418967) (lf 135801968418967)) (node (lf 1567320846489067548) (lf 8043708256622689763380) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16846250203) (lf 127556167467076) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4764803079) (lf 3227907) (lf 7305658325498614562824) (lf 4764803079)) (node (lf 1826971) (lf 10939269160) (lf 8117459206319666413624) (lf 1826971)) (node (lf 68723570745373) (lf 85764860084252) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257831) (lf 9298276025712291807322) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154239495) (lf 3408183) (lf 8559955859918876213260) (lf 3154239495)) (node (lf 32438613270539) (lf 100066497396790) (lf 32438613270539) (lf 32438613270539)) (node (lf 8634058124478159274122) (lf 119852807585832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171752) (lf 891794096455729172) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537312403) (lf 3408225) (lf 801722104780570644) (lf 10537312403)) (node (lf 8929061901273685835922) (lf 684626310882066448) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415315) (lf 1080963973643681836) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 1004423675128807474) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107127819) (lf 927848735286345744) (lf 8560280133385698639910) (lf 6107127819)) (node (lf 66524279136281) (lf 8264843990133075312664) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810589) (lf 981884780365217846) (lf 1810589) (lf 1810589)) (node (lf 114852675792889672121417788) (lf 1044957722384859206) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1140924423) (lf 3277077) (lf 972875385174114312) (lf 1140924423)) (node (lf 10805813401) (lf 95668450738220) (lf 118759872823356) (lf 10805813401)) (node (lf 516151) (lf 927827290380140572) (lf 516151) (lf 516151)) (node (lf 136905372803303) (lf 828737104602660872) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10035172900632860393480) (lf 3473729) (lf 8560054939110678544396) (lf 10035172900632860393480)) (node (lf 33538124898317) (lf 981891933633462330) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 1008906378532012072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 860285396503117862) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691175955) (lf 3309933) (lf 8560136008302017871892) (lf 3691175955)) (node (lf 7852171285) (lf 79167790317584) (lf 7852171285) (lf 7852171285)) (node (lf 136903762043033) (lf 1080977167783411756) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775554745) (lf 118759604609080) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 33537050976269) (lf 819744752580083736) (lf 891806189405896746) (lf 33537050976269)) (node (lf 101717040857240) (lf 83567179038744) (lf 101717040857240) (lf 101717040857240)) (node (lf 12987084341976450695200) (lf 1116994970222854202) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 1004423677276291154) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1335429) (lf 2023647) (lf 1099005867393450088) (lf 1335429)) (node (lf 103914386137229) (lf 878297595318222876) (lf 118759201734706) (lf 103914386137229)) (node (lf 138001260109995) (lf 8855256894083166552088) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 1135026961187029056) (lf 1892515) (lf 1892515))) (node (node (lf 10403029131) (lf 3309861) (lf 846751503984590856) (lf 10403029131)) (node (lf 56628540153895) (lf 138549404860460) (lf 945864778902454340) (lf 56628540153895)) (node (lf 1630279) (lf 9297996768450533867548) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 666609717040283660) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3422724115) (lf 3293515) (lf 118756651597836) (lf 3422724115)) (node (lf 16040452263) (lf 138549404860480) (lf 16040452263) (lf 16040452263)) (node (lf 16309215443) (lf 1135020364117164072) (lf 16309215443) (lf 16309215443)) (node (lf 16712114419) (lf 1044957720237375526) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330428900450345582600) (lf 3506553) (lf 9003056024455457079316) (lf 10330428900450345582600)) (node (lf 31339772796951) (lf 8264961079325340647440) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191345281055680184474) (lf 8264961099116549947444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 1099000917242314812) (lf 2056315) (lf 2056315)))) (node (node (node (lf 106501) (lf 8657838145) (lf 6789068426640514777096) (lf 106501)) (node (lf 188431) (lf 1116999920441557020) (lf 846777892263657528) (lf 188431)) (node (lf 33539064438813) (lf 8265105198911463276568) (lf 33539064438813) (lf 33539064438813)) (node (lf 827461) (lf 9150593980134220103758) (lf 827461) (lf 827461))) (node (node (lf 9887652997285959254020) (lf 3408175) (lf 1044953869933412360) (lf 9887652997285959254020)) (node (lf 7046766631) (lf 878301994975412276) (lf 1098997069622706246) (lf 7046766631)) (node (lf 180326886850568) (lf 9150566931048665137180) (lf 180326886850568) (lf 180326886850568)) (node (lf 16175194319) (lf 1098955282677751820) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944596496389) (lf 3359067) (lf 6567806583544469602324) (lf 15944596496389)) (node (lf 11289920813158069854226) (lf 1080983770423492698) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 120960776290452) (lf 95661806960684) (lf 120960776290452) (lf 120960776290452)) (node (lf 2023543) (lf 1044957720505810986) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007049) (lf 734172510832263184) (lf 9002839861568947552294) (lf 119309428007049)) (node (lf 9076653869361651826838) (lf 8265123208911926280208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810651) (lf 8043744285419708792884) (lf 1810651) (lf 1810651)) (node (lf 2072701) (lf 14966161476) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 747672312182259720) (lf 10134560903)) (node (lf 1826959) (lf 113262784528424) (lf 972888582535069752) (lf 1826959)) (node (lf 139100906021045) (lf 85766202261532) (lf 139100906021045) (lf 139100906021045)) (node (lf 16577781927) (lf 105014501302310) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 3277113) (lf 6789149493632830849036) (lf 9731956871)) (node (lf 10994736881380318601226) (lf 981884785264377910) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1810573) (lf 138546786959400) (lf 1810573) (lf 1810573)) (node (lf 16175194345) (lf 118757188689940) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537345173) (lf 3514795) (lf 7305739396888977145876) (lf 10537345173)) (node (lf 64325255864371) (lf 7895891089861657165840) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415255) (lf 1008908577555300396) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 1099000916571226162) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 1008913528579162128) (lf 9002812842170206535722) (lf 12550643867)) (node (lf 31339638497305) (lf 83565836828696) (lf 31339638497305) (lf 31339638497305)) (node (lf 794719) (lf 1135007169977516086) (lf 794719) (lf 794719)) (node (lf 139105067245757) (lf 1099000917913403462) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2751602697) (lf 3424537) (lf 828737102790721544) (lf 2751602697)) (node (lf 15100813465) (lf 107214597963820) (lf 1098981670956597308) (lf 15100813465)) (node (lf 1564847) (lf 1080949679992438812) (lf 1564847) (lf 1564847)) (node (lf 131957033582820) (lf 122604673859592) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1224996691971768328) (lf 3178821) (lf 7748434228663000907788) (lf 1224996691971768328)) (node (lf 7315365933) (lf 1116994973108994106) (lf 7315365933) (lf 7315365933)) (node (lf 16175079631) (lf 102258876825640) (lf 16175079631) (lf 16175079631)) (node (lf 16577880275) (lf 860290894061338662) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282175639) (lf 3408241) (lf 945837291111743508) (lf 12282175639)) (node (lf 134702591025331) (lf 1008885487810969616) (lf 134702591025331) (lf 134702591025331)) (node (lf 136904298930329) (lf 1080981565829988396) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956283625) (lf 101162318291000) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127537679366701088780) (lf 107212584779800) (lf 8560181056392919564330) (lf 85837127537679366701088780)) (node (lf 136351858475160) (lf 1080947480969183256) (lf 136351858475160) (lf 136351858475160)) (node (lf 9445746397716005191840) (lf 9298086856935755857978) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1007727) (lf 122609640243282) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1335431) (lf 1827007) (lf 6124949611188743929864) (lf 1335431)) (node (lf 6936696433977169445004) (lf 837759151358033948) (lf 9002902918560800620594) (lf 6936696433977169445004)) (node (lf 9224227824150620029098) (lf 963853888912883736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 1117024657037197376) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3309863) (lf 1044909887320522760) (lf 11476885643)) (node (lf 10847144912192706764806) (lf 878301994572759086) (lf 1098987168514752580) (lf 10847144912192706764806)) (node (lf 47834057990151) (lf 1008892084880932892) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314407980) (lf 1004403881369075724) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10403094675) (lf 3457359) (lf 8560181039900245147660) (lf 10403094675)) (node (lf 16174669969) (lf 1008919579315667022) (lf 16174669969) (lf 16174669969)) (node (lf 8929206034056095482002) (lf 1135024762163740712) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662517) (lf 122606687453222) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094462601) (lf 3375485) (lf 8560054953404329705510) (lf 101715094462601)) (node (lf 93696104730989123407757334) (lf 9297996761853464100880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 837768491032854580) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 111057050353732) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 565253) (lf 17249018097) (lf 972858892499451912) (lf 565253)) (node (lf 1319067) (lf 13086588968) (lf 945857082321043512) (lf 1319067)) (node (lf 35738221977629) (lf 8265123213309972791320) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449944167) (lf 9298140915524447191126) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537246853) (lf 3522863) (lf 990866692060708872) (lf 10537246853)) (node (lf 3825541129) (lf 107214463828020) (lf 1098987168515063878) (lf 3825541129)) (node (lf 12175256455500754599946) (lf 9298239962830412316700) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 1004393986301149204) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182728842672787832836) (lf 3539291) (lf 765693307761541140) (lf 10182728842672787832836)) (node (lf 100617462112403) (lf 1080987068958376032) (lf 100617462112403) (lf 100617462112403)) (node (lf 134155184308372) (lf 98960341893164) (lf 134155184308372) (lf 134155184308372)) (node (lf 8121147447) (lf 1004406082942500914) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969822186296669536392) (lf 89619861700624) (lf 891803990382641190) (lf 7969822186296669536392)) (node (lf 31339772813353) (lf 9298167898639304491024) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853149) (lf 9150593965840568942644) (lf 14832853149) (lf 14832853149)) (node (lf 70926889492573) (lf 945864779774967878) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13355835527) (lf 3293453) (lf 765686708007419912) (lf 13355835527)) (node (lf 4362346525) (lf 123156241842216) (lf 1044953873154637880) (lf 4362346525)) (node (lf 138551150198964) (lf 1008892084880736284) (lf 138551150198964) (lf 138551150198964)) (node (lf 8121032807) (lf 666607518017028104) (lf 8121032807) (lf 8121032807))) (node (node (lf 13892706443) (lf 3473723) (lf 8560036924712169029644) (lf 13892706443)) (node (lf 837765199679471754) (lf 1080971125167358006) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 43435743043599) (lf 963869282075574312) (lf 43435743043599) (lf 43435743043599)) (node (lf 2105585) (lf 1044916484390510612) (lf 2105585) (lf 2105585))) (node (node (lf 99516339626117) (lf 3309923) (lf 8560117993903508357140) (lf 99516339626117)) (node (lf 64324987412501) (lf 702640709391581200) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571222) (lf 117653516058668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259515496) (lf 122607895085112) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12550627467) (lf 1135014318145765392) (lf 972878685990748202) (lf 12550627467)) (node (lf 66524816023593) (lf 927825091356852248) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 8265105215404137693238) (lf 1843423) (lf 1843423)) (node (lf 139104664395965) (lf 122610043666506) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 684626317392527492) (lf 3391773) (lf 972878683709046792) (lf 684626317392527492)) (node (lf 1400995) (lf 13086752812) (lf 8560199080687033729084) (lf 1400995)) (node (lf 96718788228421268288241696) (lf 810733699129049116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 945830694914506760) (lf 1925227) (lf 1925227))) (node (node (lf 1187983) (lf 3342661) (lf 6936804511016068513804) (lf 1187983)) (node (lf 1433647) (lf 113262784528448) (lf 1433647) (lf 1433647)) (node (lf 1843345) (lf 1116994970222805032) (lf 1843345) (lf 1843345)) (node (lf 16309182643) (lf 122606687125542) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 3506545) (lf 1098959680724041748) (lf 12282159239)) (node (lf 103916265447573) (lf 819734300642869264) (lf 103916265447573) (lf 103916265447573)) (node (lf 67626206978123) (lf 1080987063388209196) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641238713) (lf 103360468910140) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736230924) (lf 981891931351760920) (lf 1044928579286925354) (lf 85837127663781805736230924)) (node (lf 32439015923739) (lf 810731500105793560) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 963883575726948416) (lf 876647) (lf 876647)) (node (lf 909407) (lf 127558315868264) (lf 909407) (lf 909407)))))) (node (node (node (node (node (lf 90119) (lf 2105567) (lf 1044957723861254236) (lf 90119)) (node (lf 121506572230797) (lf 1116999920173121560) (lf 9002839868166017318962) (lf 121506572230797)) (node (lf 103916399648939) (lf 8855247886883911794712) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 1135020364117164096) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3440927) (lf 846751501300236296) (lf 1138699)) (node (lf 1315106070263595048) (lf 119857706909740) (lf 8560280145480326545468) (lf 1315106070263595048)) (node (lf 581699) (lf 9150395794262824747036) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 1044940126038065160) (lf 16040943819) (lf 16040943819))) (node (node (lf 10805715085) (lf 3375433) (lf 8560117989505461846028) (lf 10805715085)) (node (lf 11142328850567594852390) (lf 123156241842240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63228026216531) (lf 123151745286184) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681444) (lf 1004418176765280294) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 18143619751945) (lf 3342709) (lf 9002920916466635718676) (lf 18143619751945)) (node (lf 1098981675520925874) (lf 783705504295010320) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 104576584825607806998102042) (lf 1135043453861691436) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136904835801273) (lf 122610043551804) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597587) (lf 8658067553) (lf 7305541231908302716936) (lf 1597587)) (node (lf 8117414157133615890572) (lf 927848736091652124) (lf 9003056040948131495986) (lf 8117414157133615890572)) (node (lf 35738222026805) (lf 1134990677303099416) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258181) (lf 8855401038958056620110) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740152582155) (lf 3162411) (lf 972886380290555912) (lf 24740152582155)) (node (lf 819750800901554310) (lf 1008901984982138926) (lf 127550597431364) (lf 819750800901554310)) (node (lf 1035941177349128326) (lf 8265069172313467502620) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584210991) (lf 945832893937762316) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 3227987) (lf 1098997065730392076) (lf 12013756563)) (node (lf 16107552912) (lf 981902379597906006) (lf 16107552912) (lf 16107552912)) (node (lf 14832787605) (lf 1080987063388209192) (lf 14832787605) (lf 14832787605)) (node (lf 136905641205941) (lf 1004403883382341674) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 119307817394325) (lf 3359103) (lf 6936804525309719674918) (lf 119307817394325)) (node (lf 135802102669479) (lf 1116971880478670864) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567320846489067610) (lf 1080962874132135988) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980598971) (lf 14967046212) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1105927) (lf 3187075) (lf 6789149491433807593480) (lf 1105927)) (node (lf 1269911) (lf 107214597963816) (lf 1098979471933341752) (lf 1269911)) (node (lf 33538661785629) (lf 9298167903037351002136) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040927463) (lf 8855446081551400173658) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154255887) (lf 3326259) (lf 6936642381429482881036) (lf 3154255887)) (node (lf 1400875) (lf 1080971125033140276) (lf 134154915053676) (lf 1400875)) (node (lf 15772377291) (lf 4295327784) (lf 15772377291) (lf 15772377291)) (node (lf 62129856946281) (lf 1004406080929234964) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321931657363) (lf 3342685) (lf 7305712375291212873748) (lf 86321931657363)) (node (lf 8929061901273753084066) (lf 1135039060579942512) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104422856248672278) (lf 1135006070465789996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 1004418177570586674) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 89619861864464) (lf 945847188461338662) (lf 3959660571)) (node (lf 66524816023607) (lf 7600761203478323494936) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980386013) (lf 837769590544482358) (lf 16980386013) (lf 16980386013)) (node (lf 68726792364093) (lf 1004423676470984774) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1122313) (lf 3490065) (lf 6789203534629336137736) (lf 1122313)) (node (lf 4362346513) (lf 136352529055784) (lf 9003056044246666379320) (lf 4362346513)) (node (lf 1564735) (lf 819740897712635932) (lf 1564735) (lf 1564735)) (node (lf 7584161833) (lf 765686709819359240) (lf 7584161833) (lf 7584161833))) (node (node (lf 1187857) (lf 3375425) (lf 765688907030675468) (lf 1187857)) (node (lf 4094009387) (lf 107214866481210) (lf 4094009387) (lf 4094009387)) (node (lf 16040714443) (lf 100059853537320) (lf 16040714443) (lf 16040714443)) (node (lf 7986896947) (lf 1099000914557960212) (lf 7986896947) (lf 7986896947))) (node (node (lf 1677910035) (lf 3178861) (lf 7453331363877431509012) (lf 1677910035)) (node (lf 4094074901) (lf 8043483056850111528976) (lf 4094074901) (lf 4094074901)) (node (lf 14564384921) (lf 138546787123244) (lf 14564384921) (lf 14564384921)) (node (lf 13872528070710125199416) (lf 945857083193573432) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51129237069845) (lf 107212584615960) (lf 972880885014036522) (lf 51129237069845)) (node (lf 136901614297269) (lf 1134990677302902808) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585337444088922204) (lf 927843783054721082) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1139548161054572732) (lf 1099000918181838922) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1106053) (lf 2056415) (lf 127550597431391) (lf 1106053)) (node (lf 121506840682645) (lf 107212853018652) (lf 8560136024794692288562) (lf 121506840682645)) (node (lf 138001394393259) (lf 7600878297068635340824) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 1008926169741606976) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 3195173) (lf 972880882732335112) (lf 2885804043)) (node (lf 1368103) (lf 131952334995500) (lf 9003056046445689634876) (lf 1368103)) (node (lf 1663171) (lf 837755296893321244) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 122604674187272) (lf 15772246187) (lf 15772246187))) (node (node (lf 1319057) (lf 3195211) (lf 846753703007846412) (lf 1319057)) (node (lf 11745452175) (lf 131954482479168) (lf 11745452175) (lf 11745452175)) (node (lf 12470512451469747699730) (lf 981897974504865832) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936101522781798452) (lf 990896932522786854) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10330428900450345598996) (lf 3424633) (lf 1098997066267262996) (lf 10330428900450345598996)) (node (lf 1098981675520925844) (lf 9150395787665754980368) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 120410684874907) (lf 1116988373153087534) (lf 120410684874907) (lf 120410684874907)) (node (lf 9187586568371679461560) (lf 1044957721713770556) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 73733) (lf 8658034753) (lf 6124985639985762959368) (lf 73733)) (node (lf 778273) (lf 1008895937198424092) (lf 972880885953560632) (lf 778273)) (node (lf 33539064504365) (lf 9150512885654113337368) (lf 33539064504365) (lf 33539064504365)) (node (lf 893029) (lf 8855419053356566134862) (lf 893029) (lf 893029))) (node (node (lf 9887580933094851559428) (lf 3375405) (lf 9002902895471056437256) (lf 9887580933094851559428)) (node (lf 8486322024707295297670) (lf 1135002774548742190) (lf 8560235114981610897478) (lf 8486322024707295297670)) (node (lf 4765294601) (lf 9150548916650155622428) (lf 4765294601) (lf 4765294601)) (node (lf 7449731119) (lf 1004423672578670604) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 3424599) (lf 6936723450620822208532) (lf 1220629)) (node (lf 32439284424723) (lf 1135024766928781398) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443449493) (lf 1135039055815114792) (lf 16443449493) (lf 16443449493)) (node (lf 16980549813) (lf 1004411579963850794) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715631349897) (lf 3506559) (lf 8117396146029278461990) (lf 101715631349897)) (node (lf 7010591510958326464662) (lf 8265069165716397735952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 8265069185507607035956) (lf 15101305051) (lf 15101305051)) (node (lf 16846250171) (lf 127550328922180) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 972868788104249352) (lf 2617368583)) (node (lf 1237135) (lf 4496818216) (lf 8560181064089500958776) (lf 1237135)) (node (lf 95509714830349899919622172) (lf 810733698323644444) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16040911047) (lf 9150666047623862812768) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301723143) (lf 3424567) (lf 666609717912698892) (lf 5301723143)) (node (lf 58827831877675) (lf 107214598045750) (lf 58827831877675) (lf 58827831877675)) (node (lf 1810635) (lf 123151745122344) (lf 1810635) (lf 1810635)) (node (lf 1657395039200723052) (lf 1004411578487455764) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12147925139) (lf 3440993) (lf 9002812830075578630164) (lf 12147925139)) (node (lf 1482805) (lf 684626311150501904) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1116992771199516716) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 1044957721042681906) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 963877532305375248) (lf 1044926380263669798) (lf 6107389979)) (node (lf 35737953542185) (lf 8855139800492854706200) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353181) (lf 1008906378532094006) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 108858899685446) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1677795335) (lf 3293461) (lf 8560090965708674318344) (lf 1677795335)) (node (lf 10805813393) (lf 98966985670700) (lf 990895278289092668) (lf 10805813393)) (node (lf 516143) (lf 963856087935975452) (lf 516143) (lf 516143)) (node (lf 136905372803301) (lf 1004403881100640264) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1224988445433233416) (lf 3506497) (lf 765688909715030028) (lf 1224988445433233416)) (node (lf 59927477723179) (lf 1008908582051905594) (lf 59927477723179) (lf 59927477723179)) (node (lf 1843407) (lf 1080963973643681832) (lf 1843407) (lf 1843407)) (node (lf 16846332147) (lf 1004400584578973734) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 3342701) (lf 846758101054357524) (lf 5838921751)) (node (lf 93091568025198314593337364) (lf 810727101253877776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950553) (lf 1117005965339246636) (lf 16711950553) (lf 16711950553)) (node (lf 136905775456473) (lf 122610043519032) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129237020685) (lf 878301993096364056) (lf 1044928579018194986) (lf 51129237020685)) (node (lf 136351858475188) (lf 927825091356885016) (lf 136351858475188) (lf 136351858475188)) (node (lf 1585337444088922144) (lf 1135009369000771642) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056879) (lf 1044950569250971730) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1597573) (lf 2023615) (lf 134148204101727) (lf 1597573)) (node (lf 121506572181645) (lf 878300893853155356) (lf 97863783186482) (lf 121506572181645)) (node (lf 138001260109979) (lf 9150404799263056248856) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 1080987063388209216) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3326245) (lf 9002857859474782650376) (lf 11476770955)) (node (lf 10846928735012546469894) (lf 138551552344108) (lf 118760543928388) (lf 10846928735012546469894)) (node (lf 5839118407) (lf 927827290380304412) (lf 5839118407) (lf 5839118407)) (node (lf 68726792429613) (lf 860278797688422412) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5570207763) (lf 3342667) (lf 1044912086343778316) (lf 5570207763)) (node (lf 16040452239) (lf 138551552344128) (lf 16040452239) (lf 16040452239)) (node (lf 14430134419) (lf 981902372551442472) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320629) (lf 91266713378854) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84122774184073) (lf 3539321) (lf 1098959680724369428) (lf 84122774184073)) (node (lf 65424767508531) (lf 9150404794865009737744) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675162) (lf 8855256909476329340980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 108864469516356) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630618117) (lf 17249050873) (lf 6936642379230459625480) (lf 4630618117)) (node (lf 778263) (lf 1134996726765027356) (lf 9002857885863061717048) (lf 778263)) (node (lf 68723570860077) (lf 8855401009271242670104) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443580645) (lf 9298167932724164952142) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652997286160605188) (lf 3440943) (lf 118756383490056) (lf 9887652997286160605188)) (node (lf 31338833174537) (lf 837768497676632116) (lf 8560280150977884684358) (lf 31338833174537)) (node (lf 180326886834184) (lf 8855446047466539712540) (lf 180326886834184) (lf 180326886834184)) (node (lf 16175194287) (lf 1099000914021089292) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004497941) (lf 3391835) (lf 6789167512429386874900) (lf 29139004497941)) (node (lf 11289920815357093109778) (lf 1117012567442522202) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1098999269854691476) (lf 1135002771930857516) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121147507) (lf 122606955888682) (lf 8121147507) (lf 8121147507))) (node (node (lf 6789122479188201341064) (lf 878287698908119056) (lf 846767993974652966) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 9298140877041540218896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 8265105214304626065460) (lf 16980353243) (lf 16980353243)) (node (lf 68727732019261) (lf 134148203995204) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 9002758780282980319240) (lf 11208302727)) (node (lf 8191210140627507527822) (lf 117660831105064) (lf 8560199078488010473528) (lf 8191210140627507527822)) (node (lf 139100906021021) (lf 927827290380107804) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 127558314950719) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745239183) (lf 3359035) (lf 747674508521160716) (lf 11745239183)) (node (lf 102816082649227) (lf 981891933365026870) (lf 102816082649227) (lf 102816082649227)) (node (lf 14765605004) (lf 819754091852234792) (lf 14765605004) (lf 14765605004)) (node (lf 1974511) (lf 122610043224084) (lf 1974511) (lf 1974511))) (node (node (lf 99516071190661) (lf 3539297) (lf 7453313349478921994260) (lf 99516071190661)) (node (lf 4094074931) (lf 8264825971336519286800) (lf 4094074931) (lf 4094074931)) (node (lf 135804116164807) (lf 1116994970222805036) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621122617) (lf 1004406083345154104) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14698127515) (lf 1080971122617221136) (lf 6936804527508742930474) (lf 14698127515)) (node (lf 66524279119913) (lf 810731499300388888) (lf 66524279119913) (lf 66524279119913)) (node (lf 778331) (lf 8043708257722201391158) (lf 778331) (lf 778331)) (node (lf 139105067049149) (lf 945866978798223434) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2751668233) (lf 3473689) (lf 7305739390291907379208) (lf 2751668233)) (node (lf 15100813457) (lf 102265520603180) (lf 972886383780216892) (lf 15100813457)) (node (lf 70922862567481) (lf 1116978477548273692) (lf 70922862567481) (lf 70922862567481)) (node (lf 136355080093924) (lf 891817738707189768) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9731956877) (lf 3227973) (lf 972875385442549772) (lf 9731956877)) (node (lf 7315234829) (lf 1135009371618508858) (lf 7315234829) (lf 7315234829)) (node (lf 15101190289) (lf 981886979388424232) (lf 15101190289) (lf 15101190289)) (node (lf 16577880243) (lf 1004406082137194534) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429659287) (lf 3441009) (lf 118757188468756) (lf 14429659287)) (node (lf 103915996995733) (lf 1116971880478474256) (lf 103915996995733) (lf 103915996995733)) (node (lf 1117015867454570648) (lf 1008926169741606956) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 141303956283609) (lf 122607895412792) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663781805736280084) (lf 927848735823216664) (lf 891806191956049962) (lf 85837127663781805736280084)) (node (lf 136351858458776) (lf 1116976278525018136) (lf 136351858458776) (lf 136351858458776)) (node (lf 843877) (lf 9150593969139103825978) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 1099000918718709842) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1597575) (lf 9445859000902036996286) (lf 6272523563778688778248) (lf 1597575)) (node (lf 8117288054694580748428) (lf 878304192388087836) (lf 9002920932959310135346) (lf 8117288054694580748428)) (node (lf 9224227824150620029082) (lf 981868287690801176) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 1135039055815114816) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624369291) (lf 3375401) (lf 74774039003144) (lf 13624369291)) (node (lf 100617059360903) (lf 837765199141748782) (lf 1044946171204288580) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 1080949679992602652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590572) (lf 76972189843468) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12013707411) (lf 3490127) (lf 891789699281633292) (lf 12013707411)) (node (lf 1425552) (lf 1080977173353726030) (lf 1425552) (lf 1425552)) (node (lf 14832836819) (lf 1008926169741606952) (lf 14832836819) (lf 14832836819)) (node (lf 139104933028069) (lf 1098983323579875366) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 119307280507017) (lf 3391869) (lf 765703203366191142) (lf 119307280507017)) (node (lf 101717107957927) (lf 927820693310537744) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 9150422829054728552500) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 122609103093828) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 9463472261) (lf 17249018081) (lf 8559955857719852957704) (lf 9463472261)) (node (lf 1319063) (lf 107214061027368) (lf 118759604387896) (lf 1319063)) (node (lf 68723839311925) (lf 9150566928849641881624) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986815079) (lf 8855446079352376918102) (lf 7986815079) (lf 7986815079))) (node (node (lf 702640716170477700) (lf 3162419) (lf 1044909887589253128) (lf 702640716170477700)) (node (lf 7046897705) (lf 927848737702264884) (lf 1044953874362597450) (lf 7046897705)) (node (lf 12175328513094792527882) (lf 9298275991627431346204) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 1004396185324437524) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836931263069331474) (lf 3178845) (lf 9002776801278559600660) (lf 10182836931263069331474)) (node (lf 133602945179827) (lf 1117015865977405536) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 927840484519739436) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 97862910771250) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822190145161576584) (lf 878297594512916496) (lf 118758396428326) (lf 7969822190145161576584)) (node (lf 31339772813337) (lf 702645107438092312) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766813) (lf 9298167918430513791028) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492541) (lf 1004418178912763974) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11208417415) (lf 3326221) (lf 7305676339897124077576) (lf 11208417415)) (node (lf 6509830173) (lf 123151745310760) (lf 118759604715576) (lf 6509830173)) (node (lf 1135011022429913244) (lf 1080949679992406044) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047274537) (lf 1004384089891045384) (lf 7047274537) (lf 7047274537))) (node (node (lf 11745222791) (lf 3506491) (lf 747674511205515276) (lf 11745222791)) (node (lf 1053944579064422562) (lf 1116999922186387510) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339946054) (lf 1008905279020367912) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1990771) (lf 1044957719029415956) (lf 1990771) (lf 1990771))) (node (node (lf 10537312389) (lf 3342691) (lf 828743702544842772) (lf 10537312389)) (node (lf 4094107701) (lf 702640709660016656) (lf 4094107701) (lf 4094107701)) (node (lf 9076798002144061472918) (lf 119852807749676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943288) (lf 891813887665029176) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111115) (lf 878287699444989976) (lf 8560118005998136262698) (lf 14698111115)) (node (lf 66524816023577) (lf 963853888912687128) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 8265123229802647207990) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975708) (lf 990902975072010314) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 79174032212100) (lf 3473693) (lf 8117396129536604045320) (lf 79174032212100)) (node (lf 1466531) (lf 113260637044780) (lf 8560235109484052758588) (lf 1466531)) (node (lf 11806492703664705601568) (lf 7896017197248293535772) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 1004418174752014344) (lf 7315742795) (lf 7315742795))) (node (node (lf 88520417976457) (lf 3162439) (lf 828739301813977100) (lf 88520417976457)) (node (lf 25841409253391) (lf 117658683621440) (lf 25841409253391) (lf 25841409253391)) (node (lf 1974417) (lf 1135009369000722472) (lf 1974417) (lf 1974417)) (node (lf 2007157) (lf 1004411579695415334) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 3539313) (lf 7748524305053594992660) (lf 14429642887)) (node (lf 134702859493557) (lf 79169132527632) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133398212635) (lf 1117015860944044076) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905641107641) (lf 122608163520572) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 86322065875085) (lf 1008895936929988632) (lf 6936804531906789441586) (lf 86322065875085)) (node (lf 67623924949035) (lf 7600869289869380583448) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 981897974504865856) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 14496399455) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))))
set_option maxRecDepth 524288 in
private def p37720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24416944938c5a124a9a7c62d0d0212140458037269d23ee4a488faa75b08f412381bea757045c01c836d26624ca40a0486f929221ba9d4c6d90daa207a9d3c3e10e194e9647e887191ca21c2975c65725d54e8e408880d10160a841db824f06350a8e408880d05460c6a4bac99f134225d223fc82708d209ac221847ea74320a423e539f8baa20c42f6539d8c5600bc9c0539b8c561f0c34f53998c5e1a04045937105a24e5e981888ca72b4e1441b881ea72712342f185e109551e0e3b88783103d4e4604882d0917f266445f41c18c6618bc95541bd837a08fc0e0538f825614721cdc46d07354d2e234934aa71b123402e80e3095522ce4d488b2a71717542f681f5271325349c3c9a110f94c1e368930712314e163d187a10c3d0aae13d82aaa5d709ec97546738c6e1df43395383846603c29b5c1c90b094d8e35386d0a6bf23bc4a9c95512a54d3623683c3269709ac24053458086046c01453438f3e073c200531388e21ebc92ac6b1103d25a62ee85c50be9229e2ef84710f62207a42ac7210fc5089e37e812b06910896112823d044d213e1ae81150285211e314828a8c43040c03f44998c121834310849924ba18dc92f923f24c200f49a2910310aa4e049179313051a4dac1a7835b2696480c47a88f70696211c42783f9080e229c4b491dd0d020b4c34f80910f824954269925aa627188424c925d24be18dc930923f007a21549c0922f269a4d14881860d0c16181c7b58f6f05d64d0c989936323ba46b4170840d05660c3c83e803f26a64d7c080825725e201ea9c0c36905ea0a329a6c49924ba48fc01e863724c2497c310860d0c0e0a2414582eb26864d32989c60d0c0e0bac9a1931323b94dfe259923e8f271e9c40f478f8f26200c3c7537d90721f7a9bdd35711214de649689a910e54dde1608288a6eb1f0434f44998932196c31c53738f821c3a9b1c60d0c0e0bac9b15371806a0bdc146536f8cfe1a6a9b6c1e502854dae146933106b6456408f9202a6d3121424953678d020bc434d536584da06ea9b1c2e323b94d8605f81ff0416095a9afc05500a6003c9a9935d881a095a9adc69f26b323dc9abc98912d14d563628322a6a7084407f80bea69b0bd41ad935323b94d1e256923e921b09b422d4499893248fc01e848524be1884306860b0c0e181425684b3269a492c83e915900b2129c26c84e524aa215448691dd268e0a2414582f506b24d4e171922f080e480a9a3c60d0c0a0ad49a3490d8cfe024417584bf05122434333884712ce1a6a24cc499247d4d3691f863724ba183430586051ed63dbc25684b3249641f402c84a7008213ac014811b0346042c03e4855912a215447d934ba47e00f49a6485190a2260c387534585ee00d493086210c1a1824242863926964d14998828d240645641a78369023e0d2c91783f9080e47740458681269f0b4c453884711ea124a9a5c4850c42225442a88fb09254d16310863724c20bdc1ad828c8e071d440c083b28933126492a80a10132477488182e9093249549a588fb10aa225447b884f10b60264881934f0c42021c9a280b089334d3c24286210c0a021c0128019269a23d447b88fb108e213c42a890d12b225a444a935324ba18dc92f9261268619fc34f828d097e1c0c26c8603094e1264925535380320044259907d26a3043403f534f9ed63dbc01b803b0062440c8ac907d2677025499d534d890a1884249534b890a188404c9103006e124a9a4c90d133223d29a3d1ad061a0aaa9a2c099220600dc14480e70032004403a807f20f94d0e17582f723ba025c881534183de02d299fc90d1332223299ec63505114cee00c80110126040c03e93398346065c12b53378c6200ec24953358df61ec41a55333822e050a998c63306da0a32997c75103021572996c25f047617ac44289a912954cae0a19329912621b64b8886ca64f24344cc8858a64b1da43ba881ea64705ac39d819326431d9498fc87912aa265298ec7a50b2d021604b80be810702140078082a63719c4350c76f0f02207a34ec64d074a017c15645f98d4217e434e53198236095c0cc8162a62f19fc34f5315812e4c4e18682e0823b058c010811b020a02fa08dc11d0236095a988c8bf133226023f4c5e30d8213b23f3c7e710021fa296ec27f06f64b72987c6e306694c360ba83e5036d4c2e1868322a5ff4bfc45353098ffe1b444d39307935225ca982c999121923fe42388fea607266445353018d020b424b1c17704ad24a642889289097212c4b1499b8dc60cda461c8511185240642589009137226c4cd88c0922b245445552ff9332259a97ec8250da14bee4cd889aa5f31b6c33a491590aa245244cc999113122a64c488a8a5ef2544432c97b10c94bd60bd817f00514bce0be817900514bc60b9817100514bbe3d281d70b2d4bb606380f2a5d7018c15652e991ae26a44ce52e788d211fa972c09b061e0b92971c373023e0d22970d2e107a60eec1e78cf0a5c34b846e983bd1a154b861e083d719cd4b7e96f92e107b20f0460652e1a5be374c1df8c24a5bf0f4c1dd83d1182d4b7608f86f306914b6e11f824704454b6640488070406083c12b52d78482092411152d5895a12cc85352d1a5a64b441b1835124214b4e1af92d2a5a34b44969c36906ae481a968d1ff06b648da967c3d107a6281a966c26b08f9) (ReplayFast.packedGroup 6 0x50e648c8860a86f043404154358ae217d2a19c6af061550c632693d0a85f03cc9c586d0a85b219443f542b925223e2a14c7970b05509e4ba87cca84b1b141945423849e06faa10c5eb0f9a4fee4c1894ca7e302ec10f48ad915a22229eac85712954f0e029805504ad214e4298886a7434e0c0fc539989e236c29c8c23b12b94e2e434897ea6eb006403d5373817200a29b5c79713214d8606480f2a6a716942f5534d82d64b32998c8e112ad4cb609586fd06950476021811ca62b010c9b044e7891e139a966c5d52659495613d93d4982f097c9c549b18c564dca4d7c62b26e926b623a93fa93571e8c92a49a988de4f0a4d3d3f1182d268623493a089271214249499f85ee4e624ccc685272126462eb936a931300e4998497b906a4d324aac03f26a5213e01d884e8c4300fc3104855906e21524a4c27d262912062348480861311bc184493b84ce4bb21cec46d07390c2e237830a860b11bc18244bf891212fa1ccc46d07310c1e237830691e711a4966447d88d211f223dc46908f511e623484788a1f122c287449f890e127a285c48b0a151436245850c8b0b175c2c244e18bb61382442c8f3110923c647988f091c323cc47048d391e6234a45ec8f3117921a647988688477255411d488192aa220248fc955123d242e4aa893a90cf255443348e592aa242a43cc95510f10036472800c912f239444b485f91ca217a463c8e5118d214e4a48852928b25244a2485d929221724bcc97b12f124764bd891c917325ec45c48b192f622c2451c97b114523264c888c8925f26444974909932224224c1c9a1133d24de4d0893691b3268446c49599352256242bc9a910ad24d64d48934925b26a449649199352246246bc9a911ad232e4d488ca92e325c44c1494392e2250a471c97111c523564b888d4928326244a049119312244242dc98910b5222e4cc888a908b266442249239332248a3ffc9b10ffd257e4d587fe92bb26bc3ff495b935a1ffa4acc9a70ffd180e4ad860291172564301488992be180a443c95d0c0508ee444823a910b222c11d487d910e08ea42bc8850475003642b800c90a7214c006484d909a0032424c84900192116422800c8bdb097c2ea85ed129a268443e81c703ee267c3cc87cb129626a446b835d0801504627284cca70318ac9c0440588d61012200c46b0801100e23584028b0f175c2c345838bae160a2a3c5d90a8d15162ec85448a9317642a444df8bb6137a271c5db09c512f624484bc8983122426044bb891212ea288c48b0a2117ae2ea85ea8bcf17542f345e98baa17a2a01c27d28214ff61359402a7c311c49fe531d8bbe4c729e8c27b27a14ed62f093b4a79b09f49f053c188e24f329d7c0bb27814e7e134939ea69720d49a542a38d0a4eba06fc0df05454e3e37e938ea66f121499b53718c5e4dc24b4c27112d14cd613f9334a68711ac9a152ef8b7e4bba18dc475063513b62f184ec85bb09f416e42e184fa0b8216fc27d05bd164e2ef8592899b123c26652e384fe4b8a1d8c47307610ed623983b4876f11cc1db442388e2108a20ec4710839106e238841a855b09ec15642a984f60aa2157c27b055d0b8e13e82e2a5cb09f4972434584fe0d121a4c27f06911476248851c854f09ec15344a9891a12a22b0c5e10ac1157e2f0855e8abb17842ae43af88e60eba1d9c47307650d3613f834c868f09fc1a3434b84fe0d2a172c27d05c912ae24684aa894f123425344a3891a128a252c48d094915662f085588ab717842ad45f58bba17d22cdc5df0b35165e2ef85968b2b177c2ca45998bbe1662a06c48d281950161f49404a77709f49dd532f8bc24cba113c27f044d1c0e23987028d3b09ec34e541f8c6e1ccaa0ec94f10eb264443a541b82aa06e2a0cc6110e6522864c888a0a82f2344499c9551265233e4c888cea82b1c34a09c8fb13095046187809b05c1503e4378984a81b018c32b84aaa81709fc3d387a10699502606f80db0051501e309801f05555016239874702ea0ecaa01c5d5106a17aa441c25f12ae07dc479888283eb07dc17c81f4a80309ac9f253ff84e606da9fec7a708394fee16c841c8bdf17542f753f98c9a19da9fbc6b30d62187a9fac47302ea0eba9f9c94f131f26444c753f1a7e24fcc5ed83c717b14fce1ef83cd19cd4fc61f083cb07ba30329f7d093205607b481f53ed80ae4fae020807aa7d30c5436a832099e3200c40587de982f33c460b53e7892214e29f2c5d5106a17ac9f1d35f25cd4f86247868f0c3d4f7e0218084883f11c420f53dd847a091c0db48ad91ca22b2678d3dd07b60f1467853dd9a160f246e953db848a094c0db4c17982e2f941e18c24a7b34f3c136824704414f5e00b801f00f54f5632a93d0a7a7006c03d53d180ae0ab232ac6550ca2207a9e7c26d036d4f363d3841ea4ab20e492a53cb84e606fa9e4ca5513ee0f6c57e53c7808206ac04053c584f6193415453c3818e0c2a9e0c26f08ae17449de442188e210829dfc4710f4e10829dec1d504454eee34780a105c536666cc92dea7731afc35d861ea5bf022c1695297a5be4a842589296a69f0bc49a752df896612bc95844e789ce13326ccd30310b1302696f8c092772364c1ef8d98a7730f141e68da898134b7c6048bfb078e2ff29dbc80b10021e429dac1770ab94ece01b8492a76308f412381b8a75f)) (q (ReplayFast.packedGroup 6 0x3bb4238847306a20d641ad83571de23ae478f8ef507da0fbc0aa872108bd568e2388473068e546c3798eb906da3c7aad0c3eb02b606eaacfc47308ea567602b82a6ab3710fc4d0559988d61e644ac549984ce5262acbd4b905111bde37d86f68f9b1e643e655958e321cac9dc55938e761d72ac8c1770371563e11980f2ab1b02ec1378222923b0324498892d123a252c27187ef2ae5562e0b5882d2b130994ac3c18f10ea253c2f7558583c21ec42cb5583906e1c843c653fb904e4feaabbc5c5107e55daac0d463090155fe0e3957d8f321002abdc74f076d55e6413859f0bd555de13885f4aaeb20d4ab94da984d236a2ab9c2690bdd55c639f816f073955be22682c929a955b62d281f88a8f05ac39d8546aad7225c44455698dfe0e3219ed2f300520cf41d9487f92f221fa9a2c09704fa4d12a2bc25f03921684a2b85eaaab30f34aac5567879a05a439e839caacb198c693556398e235ec2d08c7898e3167c2d28c70aac306042b0555f8b3e2f4aaaec2650325556e39d8760aab305a4aa9555783a20872092c129024a095aaaac1610439554e41694bf84ca52faaa8c1d508a60872aa7c263087e20a41e8847caa9b11c40ea8256aa970754210554980e636c2aa3cc4b0b3e30faaa2c8310d2a1e5c2cf87cca827504c383554388520b24a4a5541869e546c968545f8806517c97354f38806517e46c88e89163115ca7948af84d6517a17dc2c908520bec45788b1116623b418487ef25cd54fe0ea93c08cf70eec5cb46798cf2181433d53a184b6219c44093a0aa7b032412d94d7a9ae54ee97b80f0aa73052c0ac8028aa6f09a4a5ad4b501e554d601f80beaa67144c2ae53d58baa05ac9ea85eeaa4f549c0ed8344aa6301cc0c95527844e549c1a3552f8d1a0b8aa96c13704b207daa95c25f29ad54a63cb87ccaa17542c0fb55278df6165aa92c80b266a0ecaa91c91d12a154861d7874b0695547e0e8814d043d54760b5823aaa37047c1a255198302157aa8bc1770abd4fee2f593fb0f95545628e853aa843209ca1055138922123c2ca551183aa08829b9c5cd048e05cc0b89471297a4dcaa87c23501e5531e00d81629237531c48d5439a87203caa86c5670abd50b6079942d03ed542e44088deaa13010c05f45ed8b4a17b2a83c46b11ae215c200816506560ecaa82c513265d540e45082c4aa0302c40e2c85f11f904ce09981c4a9ff01049e18028a9fb06a402094fba78601eaa7cc4411b8153de43a946591d61202a1fd095056646ea9ccc17503753716a31934a9b834b9c0fc8dbd910223ba6d4c0c901e1367e496894b0bdd321e14f834100512e3e5c784ff171e13f46434ce3838e338a6a2c1d103a600a2643cdbd190e09ac6d44c87990e36f2671c43929a5321e5c78dc1106251949cc8c8704de02ec6718da91a8a50fc6e2897f277a23c46cf842928bd4e665c78dc11062338c6d48d45287e11044bf88f128bd36c60b48192971f4e6427d8dc1171e20cc6d44b8f971e36c41338da89b632e3c9cc84ef1b6203246e086a519c650be3338075285d53d6a5d80f2a9e707549df539986522e3c6de82691b52338c41a94b5273153c60e8814d044153be2f7941d032953b6401880b0fc953ae34f93e590be25ba6e2c59d0ba24f942218dc4a9d31d2440f46f78dee207aa73c6af06115396425888ea823504426b54e391de254c2f754e1806e02d2a6fc7af084153762898597101615722d8c7a50b621f92a6dc845111a0a32a41c445290524264a7890909695366409831aa9af169441385eaa9ab071ca69c7990805258e2f08962a9a320a4a67d2e70f9a53364c188e8a99705440a38028a9930b2420154c7925e1522a62c07301e5530e0aa81bca88f511c36754c184d201cca5fc5ef283a064aa5ec0bd02be087aa5dc87510c552e644b88fca96f01cc07a94b5a5ee17baa59c8b310c152c612781b6a95f11f4a56d445032552ae97983b4a953034427154a784ba16949f254a58f62166a0e2c1c503ed516612f80ab273e51644a8823310ca03c2a51c49729431cfc0b78548a93f05d41d9549d8192138c25886d0a937031ca4cd2e728c603c2a4bd4490d9d52560e7879f0805524e87582f723f1524603a9360a91f090412781b8a91b05d41da548b80ae0aaaa44c2e10845521e32682aaa90b06d4041548390524b9a2ccc1d70b31138635284e0a90301d4079547f8cae12a2a3ec1d508b951ee0e485a30b0b1e5c2c2547981921a9407982c10da151de31782f728eb4dc4a39d37b0d3d516612f9458a8e309b40aa821ea8bb5174270546f846651b61748402a8d707843d885988da7204c2af46cd8da61fbc366546984ba519e41992e6a8cb338c2128da928ca36f441a826b25ce23bc4339467171e51a49ccc075273151a619494679b52109467194651b7a13fc6d4842504d6338c41a92e711da25e46e0943f89e650faa32c4fd09f613bc5c78dc11b6201d4133883301924b9c079946390ce23baa30c5e10a264bba9ccc0f301924e62a2fc83525cd517625c84d6a8b71cac3ef5459a73e515e9c481f8a8ab06f40ba83eea8a72194079545190621a94a2386d0a89f18dc33b544d92f21b42a25c1c703f15126478897ea88f50ec2f7544590f223baa21c497096951069e1807ea87f36c433386a50da150f62f5943b92a625f29c5d38b01e5) (q (ReplayFast.packedGroup 6 0x129ab04c2f32c11584e30b82e2ac23101c9dd560f86d20bcc146560d880e0b8ab05c7a50b2558261b381ed26560a32b03c2e12c0b183c1555603811a02c2b00c1b30342095aaffc407069512fe046867f097d57f634082f125bd57ee1cf82ac90934bec42455f9873e0d22afbc92b2beb21c40a055f38e5a1f82af8c7512ac157be04582e905a64e5c01e828cabdb00d40179024913704641ab833711360a32af5d42b26d157a697d888eabcf016431055e5905e11f4af1d5db0ec157267d6828c913722fc44642cf859e223414585fb0bee0cd444d8298859f226445f95c8859b0b3c16695e185260a544294dc184ba3702aefc1190dd614423dbc7b712b957762168d3cabb723c44cb55d992e225aa463c337118e2222aebc263090157564178761132e574e4788480aba320bc24055cd888a3562047d5cd0285013e047804f0019573e2bd8510ab9b21b447c9368ab930a642ff8334ab8f226414d55bf8d021a6aad3d36926b21a6aab5cfad0515539636d8670a8eb1d643864fc98026006c3df4fad9caa22527cbc8cf10c539de17b82889ce31a044d74395a6f61a6a183c5a3262d0abe1838e771ce20e5418382af1f2d39de1ca8307055e39da1cac3072b3e0e52743c5210f210e561ca8e871f923eb27cbc4b11f2d3f261ca8307055e12cc2578fc8a82f1d541fa53c58ef619c29cec36305154ca608f834c9e3f040c78cc041035601f2788d31f031d3c3e40488171e131ca43c54f03ab4e335a780c11502813be62b983ec9deb14bc3c84ef18c2e1cca776d4e50cd539de25684b31ced3ba604580b09ce3567c7384e77ab3e39da75cc68111150e561ca83069d2f1a1425f4e618c660d6c14547b78bb6034411d4397822a0d6499442af88e611d432b8063055d0e56239847527890c1e77c803d0c6a0e5c75c8307072a0d3c9b488fd11f2225c4b8828b051a572477a837d07063bc478f83dd0f6d36f66de81f68eaf023444a885d01691c262a586ad80b212a2233c0910d0a13021fec08d01690e5e1fe8709111a22fc4498971072a0d3c01c889510de050c0a086ad072e119c78f4397860e09741ca834f072e1c3c386844510520f7c77a847d1de223ac1b888cf1dda559c19a44679e12119c2958f0e8e131d5c01c8395069e1ab414644678e123c7c23387571311119e3848f1f072e18cc1fe8039072a0d3c44a889310de25c4233470987fa00e41ca834f0e123984774889510de050c0a081f103123a5a774ce6100721ab41ca834f051a0a2cae482bd1d2f3bd41bf8ef08e1300e41ca834f08ea3be431a8f01112a0a343848ee905d20c7c0808e969e0318d401c8e5591f64da2233c1430e1e1ed42334d8b820601f253dc4391aa11efe086807c8f6f0e5c3864307860e1d5e3848ee905d63c62384d3a7282d0c1e18386ad8c5e3c62233c1e508e207c42308ef4860f0e541a7830700720a3444a88fb060e00e49b48ef8872f1b8c1cb8eec87fb045c08a8f031dda11c4239812b82561bf41a6439788e211cc36f86e1069a04ac78143079d723c641ca830707063c7c31983fd072e3a5c17b87b687fb0e541c18f1f08e21ed43e0846104323c3a1cbceb91e323c041ca830706ee3bb41c18f1f0dc618cc1be8ef1084a0d3c72a881108e22024233847308ea029410a93a708c23ba43da87df05d6167469a8a7b1aa2352463583ff07fa0e5c0fd887b0d5a1c244c38897051a00f477c46ad8c661d5c1e58959050e1ab4ab54307860e3bb42388473023e0d3436f839506f63c7c31983731dea0d3c78c87c30f7e22f642888928f7f3c6478f86331dea57241ca834f273a0a1cae38e608f6f3c041ca834f28e90c1e77a95c9072a0d3c72a847108ce11cc23a8f190c5e3c4474b803526e22234448930326ae3c0434f95bf0d364e6c3db87bf1dd21b1478f83270702039c77888bd1b8e362c1cb83069e031a047808ee89e233bd4ae48f10ab9756f405855c985ea3c6245ec395069e18bc9b88f01112a224442e9357016e10e434f43078d4e0c1c45e87fe9e2311c46a88f11274f11c423a95b8918b1b8c08a95c9066a231445f886f13024e9c0a055c987920f2c0a0940f0e19571e77a8ef11e3e20444048473102e3c643f087c31baa0f241e58c271c4206ac3c655c58de60d1aae1c42b1b41570604580b49e0311c423a867d0cfe0b940508f00ab7f0fec34092deab7b216c44855bb98fa31ec2168c88ab73025c16e532982824ca442355b7807256d60a09329051556ce32584a8ab63055422f55af980a300c2cf8c0aab5b364414555a592e21c32ad1c28d1b231c346c4c97111250e56ad1847308ea0e546c484711b2234e41648ee905ba025ca0bcf1905ee3a5a788c3fb1dd10e567848473072a0fb41dc95a52b461e1c0da856d1e22398416084b119ba1cfc0b79571282e15221cad5a52b46202440b8ef12b4e0e542b9878c872b3bc41ca82bf057a3c447308475021a56ae36d8326872b3bc423984712b56546c7768397072a568cad38809048656b4ad78cdf0a6217d2ad7d5a52b4605543908531189e33942d28f0eab5b568c66c95a50ef606ac2b685751e22398466e8cdf04d620d42588d9f0a9156aead18ef12b4e569412882430ae606eaad4d2f72ae5569ead383c307922ff2ad3cbd7078a3362ad2d5a308e62e3c1f78ef1078e0f2c66c55a3ab46) (ReplayFast.packedGroup 6 0x3ac42038bf905d23cd2608d00703d6300c24d901506d23e3a601cbc91dbe401c2ee85df03d605845e54bc9a02a401c2ee85df03d62f2c0f28bb3048a0934097822117920d3c1b88f4f022a1b8c01c8633027621ac43788bf130a0cd43868391282d2f2680381eb202a0db424dc5dd0bbe56ba0f5cbc9200e32c476f8c11195230041ac8f4f1b6a3fc43798c3303d6115c1a58111202218bc01c80af0bbe178c3908db7185e30fc7e6857b0a0e126c7f04bc98bba17845e3c755179107ae6588edf1822401c2ee85df03d640541b68c05180616845e141eb99623b7c01c8c1117660ee480380af1cae17742e985df0bc61bfc600901106b218bc7a78db51fe2122c08b87211b6e3f342a18fb126d223d447e8871027a07ac0f38bc7187a30ac61f849d105a1d9c4228995019608ea5e3ccb11dbe304460083591e9e36d47f89007178e32b26dbc5e30bc217743908577094a0164b1c4db58bc2177cb174bc7a00e2f1c6588edf182230041ac8f4f202218bc01c80af0bc2177c247938f1fe2045c283849b1f9a345e2f085df0bc6128c252860f0032133224dc48b0bbe178c24e849b1f624da447a888b108a19f404384cc978f17742f18bc70b4230b2658cb25195132b62bd8fe09953203c40387de98ff101c22d4c3b807a30e6acb9368986730cc4078807164a1f8a61ac00f094930ce608880f100e1f8c6008f8f06ce3b7a608cc11176530760a0940f0e1d304640788070fca0dfc3ef4bb38bba201c40a8bb30f1617845e44bb3a00e17742ef8bb3180230443978bcb9796307461e85a5188130762d085a3188d30465d98c011ee6401c122824d182205841104c1184a620542ef845906f20ecc60e8c11183e0f1c3948c3e983b17742ef8c1d1842304c1e38729188930762cf8c2718320f1c39495469803401c2ee85e10bbe3014601859f18161c845e4c5771ff92ece7b9836116ab3b7c592c52f1ff902be2ee85e10bbe2c947b980af186630d45aa90070b42167c5e48c3b18021c843978bb31871300640788070bc220543c587e3187211645d9cc0107a630725aac0af164a201c2ee85e1102a3ff429581f58f1615da057cb251ee6094c1228b551f6202bc0aa8edf037600ec28f852b1fe24054370811706ca57dc28740af96aa3ec463f8eb1006e12142e5859d164a17742f085e320224ecc47e885f099e3f840468ca9195a02bc7218e3f0d2a58ec05840af8cfe12149d988f5260a023426081c9097e23f442f80370bc2097c0578e452b4e55e4055894d17664e1c08681f5025e4f6a057c08d0d4a02ba656ccb1016a1a546564ca9806e178436284ff2b4e0be46549401193202ac5d04cab81a2539a654c5dd0bc232ac0558bb098ff13545aacb251ee617742f085df200e32a476f8b551c7231fc65585a31c86345c1b08db698ff17842ef85dd16aa38e45948b2519523b7c803824d03ca51c426890111f623f8401d862d26d215ec47e8ff110e24e3c09e81151e9d2d565928ca91dbe401c1268b5528e207942ee85e30176140c26886c520223ec47f0803b0c5a4da433f88f511fa23dc982887126ae04f434c800b0b3e13025aacb2519523b7c8038b5518fe345e40788070e5e1f7a657d62f0a7531fe7b9836118fd32a68038f730bc2177c0aa815b1c7a2d5463f8363202a1c8465485a11c760f5c68b4ca9995e0f5c62c4c7f8bc2177c6da85a118fd2d5665485e10bbe2d5271ec15b1ee617742f08db71c7a14bc1b190149c7b201c2ee85e1102a1e4472083d71a3102beb1f8831015e35ce12f8d69ac7a17aa5aace3d0b4232c2592cd731ad21b145aa90112c8a401c59284d11f623f84316867f007a124c47a88fd11ee4c1443893570d32167c2d28ca909820554005813d1dbd2c9680390110d8a178412685df1d6251c417b8ca90bf225b447d96470b422c949d98fb0ac8f17846374ca98bc2177c2cf85a51951591626784d51fc23ec475880372c870bdcad34d73ac8635a436285dd0bc22ec48088d73099e13542e68fe11f623ac465580370156569a6b9cb552c8617742f08bb12022177c71c8b29200e35cc05284d11f623f842bd8ff1271e3d3cb228cab02aa3b7c01d811509264e969d2813cac8b178c2ee85e11c4a03242ef8e390772203c403825b0b4603c472188650fca23b421284791c1135ce2ee85e1049a35cc7589471015632aab21c4ff1ad15906a268480ac7f20c49cf963da8761b42426c85b109935a61dc85dd0bc2178cb1e8d751ae635a441886a50da225fc478934b1ab958f680882f71d6230de084832896ab0ee42ee85e10bc630a461a8b55186e1a9441886d112fe23c49a58c1c96ab17845ef84ff01062d5403a8e8aa89b5134476563b81ce140aa66d4cd0f9558e67fe8e832c6f12cc7d3562dac5a3ac2b1ac0572c6701040d487beac63048428e562f89224e3a751c36d05153a66751940d1d3158b62f085e3096612b472d8ea32c57016425256298e7605ac41783df090223ac43a892f131e064cb13c54909621d92b12c7b103c21082a67c8290f2e533aad3c67f2abf18b4ad346e98dd21e6419b547f80c651fa9e0c45527812f2e5e5955f1799588e41e87908f2720e43c956218b5616a43dd94beac3f0fe4171561d80a20a6ab0dc70d0eaa19dab0cc2f71311585e46c8400a0cb0ba4832503386b60db481956158c96)))) (q (q (ReplayFast.packedGroup 6 0x79e0278ffd0a5e3b7c05785dd0bc206142bb877f1ee60624745872903ce094c40a85df0bc6016402b8fcd076a125c6eb83bf1b59079e0f385d389a23f822a0c75d0a23263c4ad41e79f62013c7fe852f1dbe14ac80385211fe2045c2bd850d1822404209cc4dd1fc1013e7d8803d202a18c49b488f912e2013c370813903ce0db43864509a7e61d920f4c2f12b8104e609c81e78bba17840578185178d04e676f9015009e1b84318936911f225c438385090f824042027c1e7202a18c49b488f912e223d445f88fd015e395c2f085d30bbe3fc4248938f1e9e013c09c8ede809f1b8c4388631090a0d7442781150e1e1c3412c81c90dd20cdc19a85a30b0610e40b48939127a233c47088852ace013ca6a41e7a02a18c49b488f912e223f443888f5117e12140578e570bc2177c0f48ff109224e3c7a786e30a22401c7fe85231dbe0d7442781150e1a09640f383350a82169438745418bba17842e985df0bc638e4716816f0a8e032c497887c8a23147c7fe41e9a02a18c49b488f512461b8428881171dbe07a4284c84d200d07a605790150c624da447c89710dc223d4491850b0a22045c76f811102d6577c7a7894311fa225c0c281e900ce0104284834f06c6058c0f296208a1302bc2ee85df0e1e1c343dd87c51f1e0ddc6dc828b04ca0f8499141e98c624da447a89230dc2144408b8edf2bbe3d3c28588f912e223f444b80af0bba177c0f4870f0e1a1f147c783771b720a2c1f0958a83d33a2c318936911ea248c3708511022e0444057850b02d623e44a1836303d21eec1a78edf015e06142f085e32b1216a40f284af02c630d47e641e9928625c431885a72b161c1a057c1e91fc2404433f8fb1015e401c2848ff10af630442a090150dc21444005800509822f269a484928a8314247f880af200e07a47f0857b1f62404460895df1e9e150476f837b1791304633f89271252244447c84c10006124a5e4c5411dbe3ec405790070a123fc40f48fe10af64044316867f007a124c47a88f7260a248c9ab84c12bbe02447a78f350de6047c1a584071f1e1f1c17a869e8a833ec405790070a123fc40f48fe10af6404433f803b022e124c47a88fd260a248c43884c12bbe04f40a080911e9e07940f8834f1e6a31fc7c74509a0223ec42f085df09224e3c7a781391dbe00ec08a8541092504e62918ffc815f07a47f080af011a135475840af819e304447e88711f62213476f803b015e07a47f090110cfe23d498284c117923fc42848489202a14e409c8e8b18623f34026800c986317842f184a5008e00325e4cfb10076304447e88710bc2177c248938f0a4a3d3c5e49014983b01649c94c11a0223ec4249803b109a3b7a601c04b10893006438813c97e317842f1962a9797214447c4bc9822a0d740a041398272147c0da8ff11ee6045c1b281408f73039c18f41e98bc2177c2f184dd1e6a07a47f887b91dbe048429385291f62147480390150c2e18c426680991d6200dc9b488f726ae40445d9c2f11ce1282630b851c932357d447e47b98bc2177c24781e91fe24e3c7a7811520223ec4316803b26d2150647e887106b205020f4c1e909a23ac224ec3f908c507a609c81e91dbe12747c7901105ee203c403815b02aa150429890070fca150e3e381f318f115067c79011101e201c80a87e106d21f0c6a3449d827207a476f815509ba127479a44dd8bbe178c269c0a10d1e133224ed0111f62122c34082f70c5e4ecc9a788fd11ee0fe444b935726e21a7c1a787b508bd07ae379834a83d340440f48fb10066045c24593a5276507a60f784cf200d04e62ee81eb0b3a04e47fe852d0a3e14ac24e8edf1f623fc480a811700761b8499b88f511fa248c438851102821e5c1b284dd1fc22644269893d126a404475888f112961ee40f4959b0bd6308226ec1eb1ffa127428f8ff10a564054370852d1dbe045c7d8933711ea248c28881c902721e5c982803b090a02bc72b85e10ba6178c26a8eb1202207a404687b9097e136c7e684a5008e211226dc5430a82137426d93908a0f006405f449d8a5a147c2958edf1f623fc480a803b266e045c9d2413983d604e4067c52b1ff9032e06580cf108904e62ee81eb0b96311c2e68bd304be177c6208a091dbe40440578807102a40543158bb30eaa1e2428f849d1f623fc409c84930a0e504a5d9c5dd188e07ac2ce80af18961cec4168ffd0bd612744a78365131e1d92504c1eb109b14b47fe449d8a3e3ec47f8803b0c62045c3708c1c83d712740f59010893b2c9424e41eb83d621342ee90070bbe12745e58bb3048a093476f822106fe126c5fc8bf114112136803884d093a401c2ee85df03d62f2c5d98245049a2f247c7822108920e046004bc9893a401c2ee85df03d62f2c5d9837f093628248088bc9042a3b7c5f8c2eb06b23cd42038f4e97930bdc7584a0986fe117224ed0070bba177c0f58bcb202a2f2476f8c030936304410a8eb106b63d3c24e82e91e6a101c22e449da00e1274426c5dd109a167c5f9484d8bbe2fc224ecbc91dbe401c2ee85df03d62f2c60882151d62300c24d901503ca02bc2f18c41141230c40a6835b006a3d3c6da8ff10a1215ec7f08c330696184430b84cd010e006405093931e6a3f3417495c1093a2132619d00703d6300c24d901506b63d3c5e48edf0bba177c5e58c11042a) (q (ReplayFast.packedGroup 6 0xfba32fc10d17e23bfc02b865f0c1e17742ef85e30a061b1403f8fd1002200ac01f84cd1d323e6cb218fba927b0854a84465f8cbe30cc7b98edf183a3bfc32d8e8b1e9e0d8c49e8cb09dd718a46db4e8b8cbe30cc7b98edf057e18a460e8f9b1b6f00f4ab5465f983a3bfc02b8253102a0cac32f83b305592d5645f888b066e19f4b0f465f983a3bfc9e8948b0cbe18a41ac82fd1dfe015c1868f2f16aa188474c4b5580720ba4045828d111a4c0c45f82d10c0236da32fceff0cb602bc6588e711d3107d632d863b0c8619047758e65183a3bfc0fa80af19623a6432f8c331d1639c476f465f8cb618ec32186411dd6399460e81f519623dcc76f865f127b24f42978b5483eb190c3208eeb1cca07d431d8eff1e9f0d641b08c331e9e3b7a7c7c51d0a713a2e1a881f4986717842f18e8a8cbf0d8c0fac1f5186517de160828a83eb19043218b5503ea17dc49e877f0cbd36de1c8839f1e86045419a465f8c82190c5aa81f5096636dc73245f78cbe00ec2fb465f8c82190c5aa865b196214bc01e893d0bef17dc2ff865d0cbe56b27c5cd8905153dce5f88eff1e9f015cafd4f3783ca3cd639084649de700e40a04e8b9e86503477741f583ea19043218b5483eb190c32081f51de532b632d8e8a83eb19040fa8cad0072190c76f85f718663eb401c85f7057e0a2a0fac1ab03e93bce7328eeb896630ca732c5e10bc639e4a068e6483eb14bc32d88070bba178440a81f49dbf17842f18f61281a3bca74cc5e10bc63a6275cc09705c13ac610a8e409d1714bc6584e7bac5a3a82738c1a902024fb2734c39f068d02662ef85e30132133272bc4ad1f4d39163118eb89c77406480687c71f2935ee1e88c71831e511423e47078f821c1a5e3c48517664d649d94421876a546a057c0af009e10845e34c478042058a5e3cd171fa212b47da44219962311c34080af09ba2f1c01a804f0c5210840f28c708843311c34080af09ba2f1c01a804f0c521084638d5c110be21744b788950d36199c73b4421815e311c21084dd178e013c6bd84cf0d0213745e380350c5217742f18e3b0d361a7c36287b518e239047b882bf0512225442e963b1dd138ee4b3896f2606225cafe937107f20d3c22d4d7b901e201c2ee85df099e1f947c58c711b0216846bd4c718bba177c2d18c711aed108634084dd178e013c314880f100e09342128421099e1f9472281f31c763eac34f844b087257ba722c0352b8231a463c885d086622549b84e3b92ce25bc98188972bfa10c49b84c47815e137475f84dd009e3cdc5e380350c523cb47d680350c5239dc15f8f27006a18a473b889b056a39a4b1a8eea978f0bdc1748f36917b047c0b141c5a6d2071405a437b84b650b2057c0af196238ec45e8c470a5a0dec33f8035009e188c2938e4511362f1c7414e458912223444a88fb26d23e8c7dc8c330dc2222a5e3c06706f600d402786231cee0afc15a8bc70cce569a721d305097d311e057853119612f1e73a8f5d2c6a3bf245ec03506f614c40278fe7117a3e045e38c46917b149c7ec86e10c461f0c9c0836911792f1e2938fd9009e188c5e38807102a0df40d4852d0f120fda5e3cfe70dc2013c7b282bf0eb20d8c6c882888ba7190c02582bb05350dee01a804f06f63a3c2e988fd112e226e314937686f73f8c1bd88f50ba51efe31482888ba7013c7da862726d10dee020837b011a12242938ff50f7e174c00d8057108a04647a8889b035217340b1489b84a620541da92dd1c851efe02385d380824d421fdc0410f7d0dee04684890a4e3fd4027834f06f60dcc7a880350ba604644468845008e0fecb198e8e87f717842f1804d00963f44a068f1c86f70d3c2938ff5009e094c40a8f771c8a0e0c1bd8f9307663d4431480350ba60464375889b111a21141fd88bf008e3cdc19a8393178e3c72722cf77069e149c7fa804f2032189437087591b22174a71dc0af19620bdc71d82f31f2538ee2938035043214c47fa90190dc210940278fb50c520ba479b936911fa23e444b89711c8a0df471d4e45a032390c720845b0f6a101c387835b1ea1390e7bb804f100e205480c878b0eb20d8c5c74e4186fa119271ec52d1f0d38ee1298815069e211c15f82b505823c9c7ab8ef31cde0ddc02b830d07660a9a623cc471f3d375e135883509024d7c9fe4cb199623b2c256804e9b6f17742f081b50aed32c67658cb1009d36b60558d6a99633b3c5f884b31cbd32b62f085e30c86190475e940d1d9d32a680287591edd312e0d59436988f12cc73d4c41819254da61ac7550aed30ce2f085e30c861904618cefd281a3e6a5e3c30d054d2d562f085e31e1a50347e14b2580ae020249ec5e10bc63c8ca068fd4927317842ef963091c3047c1a5487d821a140a427c1ad0aed21365f88fc68ba718a401a828c827315ecaef40cf8de6047c1bd834a815f029426b404f809e02bc75882f72021013e0278b55027202bc758804f03de033c80341399f6218d40578eb1006e174c09c93688ba7033c0274139815e21348038edf1f623ac401b88fd10be174c05a8f35011a04e2426cb25009d1eee00993d28ba702bc7588fb1006e07bc17495c083cf0bc4ae081c5092502be0278ffd0a4214ac7f89007015e079c2bd85d2815f013c7fe852f1dbe02bc2ee85e1030a15dc3bf8f7303123a2c374c03f1b15) (ReplayFast.packedGroup 6 0x47c425691f6ad6744a488c84ad223d5ac60178035205950d62e0943489bf12e426f56afa25240b4258911ead5b20b4b5156aba17e4a9c25792b8ad53115c3f256a7807a4272b52c16f120d5a8e13485ef2d434bdc076561d8c8a5872b4fc8cb073951764a9891f0bce17bc2ce822d28b95a768c5835924415a6e0939668ad330974b4bc445134124de49b88e8ab7b1734a384003806a000cade8288acbf1e1cb2f5695a16e5a4e95184af256557ce3c38678831704dc0c55033a066410c1ac9070a67f4cfc26041fd880e0e2a0fdc1fb045207f20cac80d100a57ca0c8c19504560642b48c23103ed5a3e1b6932a8bdb209c2f6568d8b9a135ab45c40708c15a262bb851f0ac15a1e5c983c11715086e10d8464ad0b20bca57568398460f6470e568187c2308ab3fc05f055933be5f18d09078a33baaffc3792bfd59f6932908309664912a57c263295d595e04a9656acf720b405b56798b761f7ab3bc1e1084559d603182aaace71dfc1fb56718e3e1192990c73d26425522b37c47d2cdb576c3b252d59b4e59146dd50afa16a4b5484c50a1a15e430425690a0acd701842a984a8acd310241a5566584ca1cf40b4882d2cc9599e2da85130a6559962f7894f10ea233c4c7839b031e0d743b0566390461c143b056618e7a05a49c8565f8efe18e2b2ec82d2cb709942f74507801e141ab2cc3d1198d595e10280beac63010cb185655a6b2124a9bac01126e9594e42f9602920f125ca218549125a241ab27d64f1991594620682e2ac9f125c665563b84c658ea4b4c57112d1593613580b6ac9704dcac356498e7e591e24b8548ac8b09acb1d5643823e0d22b1fc11b02c54a6e25884b3253523ce9fe935f11e558ee41a94e311e558e62b78502ac671d649635631842a058c01080beac5b049428e450982b60e3a05bc5090bdd02ce39e8764800702dc00180b2ac430164b0a53f3a7e617ba288c5110ec9587e4c7897686330c643614d59ac3e10fc2138d58ac3f35442198d66998b331c66a842d198958261d08123069157ee686843719e957de02c84a6abeb34342268c54abdf045498755ed99aa31342228cc6abbf006417048c586ca2312a77c26529dd4f5613293d4990f09fc64354b784c252da273c68709cd51d631294748e0f18ac383559f80764da21cbc039072d55b612f956caa930984aa45373847e4dcaa4dc267293517b621985eca4ab567c92a424b824e092a2fbc6290bed573e08095349cef00d473b4f3180723cc23c9c4710f25572601b9368ab6b18b498b55a18ae65682a5ec5cd2979516e2e5945aa6030bc498049fb8ea227eaad7c44128d1226e017889aab3700f4af6557f887255faa41c25d290526b63d789aca76712149d948f3906a23caabbc56f2aed4bbe2ef92ee9e2b3a2c78a559788ba1194ac5c1d508454cae31a932aa603022c98055198ea25462abcc6370ef64fe2ab5c6470c92207a1cdc73d073555860eb8596a83709b4a0d555b80ee0f24aae55478c26182c338551b80c21292a7cc247047e087aa73c64f094d535602e8256a93b0d9c1ab9148a85b0f9c15454178c860a6aa09d413244e0db48a5541386b60d648ca51c5896612bc8e2540f86e60dc4110424b849a092c9f6c6f706954f6e131818e93f755840c085210abd27e64fc89fb0c3d2d2e12e826704c62d2a9e9c941124d4f468368357211d4e9635280c911de23b4433891f12f2527407946b98d72187a9c9c25f106a53e29c7c695104a1b3a9bbc0c90d4a138a9a4c6c50a054cae01e95c8a02b025c1715011900a20343ef5007906e1e227fec7a70676115420f8247075d3fc6394878e9fcf097c0fb4fe384d255e27f0c25f03f13f76416955a9f9b23c49a54fbb9fce137479c4d9f905a09946cf85469f5b045cae742d585aa395c32f4f479246143a79bc37506913cbe08b81151e8d3b7e2f085df1ccb1bc428e42d59e6e0b547da4cad8de61cca463c03926560a2a16acf370c5214847d18edf1d16197c24381f5195a045c01c88c7051222347978f2d1f5a3a842688f9f01222114023804d1cea00fc16a81031cca56d27d6cf3703ea197c2438e8b1dbe18a46568f2f1e5a00e42908fa3118e0a2444a886f111a045c0458845009a39d416a8fad02853cbe01c85211f46231c144889510de223426e8f9f0cfe222c36f86eb1e8200e42908fa3022e3eec7bf8367028607c47974fbb86f2101c1a3839f1eba0d8466048c7822e0bdc17582f51d423cb47bf8097061a252416e867d07f2101c7a086eb06b2231a7d8c21527bd3eb60f78f2f8a563eaa76fcf37195a3b7c15f8f5d05821dfc73a81b51e5d3b7e79b82bf1f5a3cdc74582c11cea3b7c7ae4fad8c5200e42908fa31efe3a8408b96089ee71bac7224f4f861a101ca45860f05bd3cde256865e9e630d841454d8b807e362a04cc88b0cfa0262797c37f07ed3b7e01f81b51b17015c6c54e99880e118a745c65f095a3bf2732c18500f930ce0108013017d26264c4939713310b561b68fb906b20d841a782d51dfa3d747a0839f0efe06d41f942d586b20d841b3834f0072177c2f18f6f1e1a3e1c7a480571b6a1bcc1cf95fb054e3fa41a483470c1e0bf408b802107f2101c2668f311fba1a140488c1d07da0b540c288ab10de3cdc09e4c3188ae1f8a32fcc310cbe12cc7324c318bc2178c6184c1d873e))) (q (ReplayFast.packedGroup 6 0x5ce63979738aecb50045f65331a6625d92beac8312c795136419944d28d15f4e6f484351ac15f460e38dc0af9f056c9ee57cd879a372abe5c2f724c93c461e68f10aecb5dbcbb257c985ee4432887d10f05d247aabd1c82f2f461202be3c73b2cdd5f16b6b86632c795f0e33186d0af83204c327817f2ed15b16135826313fd206eb62881aaf7f07242d08fe6aebf20cc240574b8e765d7ab62d6c507be5d2abdec73d073150eeb6a943b0d995eee6f083c518855ee6a71934aaf6f12bc88e57b582c20e3aa23c831288d5ece1358d55906a17bc9af88ae99233554648842918e55ec6391878a8d9720cc365944928cd3556220842b1aa95ebe41986cea6635dbc131825d179937e66fc842d088a32426fccdf9085632ea28bc5170aed37ee3cb81c90b46160a671d52b2662338a40dc81b140d324e6fd842d088a324a6fdccbf085637ea9f9c82d27e63f72bd6cb6317515eae2579114af53091c12780a325e15e9e1cd823108015e960eb9470af47576c3b157a19752112c5c553d583924f52bcfd32d2be15e76028829caf370584112579982c25caa9a9c82326a5241e03986630e7605ac48356178bb21cec9c84b6396c62d9421c8b98919b585c466556daada338abcbc23f0be95e5638d838caf2710c42198ca2acd320bcb344b63885a11145b157918ad606eaa1ac27528695d0e1e997429937167c64d51ffa2a20d648ff578f84d617bab50d6a10bd55e36416873b016d5e2e1088278ad0f421425792468cf719ecb438ba68cf719ec1e983c7171119ee33d8b8eaf13054c9e7578782a60e3aba9c33b2ea6107abc2c73d078e59bab5fc0512d7d5e0e01f807cac9b09a4b3d4b91905e59325b0cb91087e11145b04b9196d610f45c856a3905a01cca6082352d455e0612e97809f1f16d47c75781887a59babbfd32d019e14d2bbed11b0962448a111c2230a5a0872b62d74b078e27bab34c8231c354ab601a92aca68f492c9a3925c90372c4c1e28ade9033206c40c8813076e095cb34881b1032048cb62577b905e11f2bbccc9d1bd210e470d44ab8c9e12aabbbc6f306915dd6416882f1c2d59be417966eaee70354032404d809a012c8e157718a2e1572bb7c26b04be09945e2576d88963882bb5d28124da12cc8475683ad06369abb4c64f09455d8e30297629c2b328c2d08e14a59f5da49678b8f07be27aabb4cabd16260f644fa5767884e10f421f8c94aecb308412c8c9c98e305ac63857638c0e1b0abb0c8291ca55d7e39e8ddcaebb10f421f8cbeaeb7198c85d92b7a56e12bc952570d812a024c12b535d9036206416f970d26b94a5e02e84a68a931cec24b92970a915d6634482e0ad834bc4b608028aeaf0d8c963575586764f04ba9c24707655d462599028ae9f16d42c954af87be52baab6d2e90f994b362d081c925994e262d293892ad95d36b0f876285bf1a2416f574b93ea0f3456757498b3a14eaa0ed41d0bd1548e24b95230bdd5d1e3238674aa47548ca545745803a129aba1c25d087a11f2b60c149036d0cfe1f2833eac4f0f4cb60550b826e10f4a8554af82d61cec131882f088a2684a5788eb125e263cb13550b84b211f447588ef10ea2204a854f1182d21cf4788574187a22e3a542c491091a57c4542573fae7e31942158d3aae7f10f42138c68ae7b0ecc1d8817d05555cee41381370b4a55fab9cc5cb0fbd5cde1ef954f0e0a578a28ac5150ab95cd6123931cae6715a4a8c57318086058ab97c1d508a60cec20f572d81765cae2e68224ad2309ec13f83b0aaff09642f5894f129a21d49c3950bad22063a35ed57f0872071ca8546b98d7a1ae2b94cc75088a3612b93c44b18d55c960b79646ad4b5a94b724c7184c631c2b25c16904ca0efcb2557238922123454295f114e931c609b843d18e105fe2ae855902fe129ab90c491091a1562b8fc9e513ce187ab8eca911526187a546ca8b151a187ab8dc3c701655c6699783ecae2f05d41f493ca867f0cfca4f56a58e7624b44c587648e7f1cfcb5252ad8c5e0a223b3c6630cd233423b1c7670fda1d8a949d0a3255a12cc949571583ae087ab89c25f16c954360bb950cae2305dc2b395329fc33f842f4570f88ae1f82b86c09b05c1556e0b4955a923703440b7891aae17110cb22570988860f7c4d056ef931e260cb77563b87be58eab77c7052ddd246e24b873f12355bf6b7e8576ae0f47148e0570582d2209ca5f5703ae060f7c1e98be8ae072fb41ec8d3cae03045c46356ff888a31ca25bc669096d5bf628995f09e233c443b056fb880e0b7ab7cc82d0bdd5bde19d8702adeb06041db4883910617aab79c26504c22dd29c4d3890bd55bc64168d2c9fc34e247f056ef8f921fcc3b056ed847a165a48dc91b09c54de69bc8192add7169422288f2add3170c29e518b825e14ea8c0d177230212b48c556e782d252fab72c16b2db55b8e12383b6adc305a41cd56df86560e6aa25c25f086a512ab6ec43b2c895b6e24b96d98e7615224c6c98313195b5e41885eeadab20c42f356d38ae2170c2fa5297846a138a857d297215d5b462238c9ead9f00f49b456cd8236060ab65c73d079a1d92b64c835297d5b1e3988638ad8b049c12b56c38a2615dab60c43d11e55afe322849ead7b045c287531f83264c7c3b056bb83020ed2b5cc8752a915ade01e828aab8f571c44656b5a3fa) (q (ReplayFast.packedGroup 6 0x146e32584a283bf077c28d58d384da06e2c68c5130b2936b66d68baeb19f14ac2ae58cd83c21ec420f49a5934a23c497357bbaf76385a28dc1db005105fe3d4817f0c3e131c2c9417f8a361d240bf574f898e5d3a990c3cd264152960f094a48f531ea43d6861eb19718cc3e283692fdd632631895c8b18f225c73b58c5861a59d2c61c51f2011630604582d0a8eb0d94a3a58afb16a62bcc5b58bf907a1d143c4539d857e4e7225ec5db0bae12f2c5ec5271d4d62ee10b9508b1731b842eb85d90a154f4e2eb85d90dc262dc9e9850ab16f175c2ea98b681ff0254b86933901fe5e0aa15c5d70bb21b84a158492b16f1f042d3542ba856142ac5ac5db0bae19fc25d58b3857e3cc225ec08d097962c62eb85d9022e1432c57d305127d04860908028b15b08fc2ad407980f24f2ac55c67f098161b62b6986cb13b11cc3a3881e80c7018cc4e58a988b21f9ac53c66f0cda187ac52c7450f15628e1b6835b228947b68f691ef09624172c50d115223612b4891589f96de01cc5eb589d8cae129a9cbd3970519626e03b807516a162663a6855eaa5f103ca9758978c1e181c33b58958dee0d1aad1c6332b451bd637c86f5103d624e3a4881f0df21582974c64d05591bbe97484028ddb1bbc376881eb123096c22680ab03f1623e3d38422b11b099c22192e6a903099ca40588b84ce10a497354338ae6560a7b7c0d128653dae7b78f6b04ad622641a97b8b10f23bc4a99572b10b198cc41d7c30ff21d92c40c8332f7161fe3a187410c3d61f6240823511d621d4a98587584ce61d2c3dc3eb0cf161e61f4948cb0ef1d142b28788a64f580c99384beb0eb560407956d982d65b62a98c2612a615116a22975eb0e720c4ab95871906e1f7ac37c3df269561b63a2855e82bb057405e8224ad0f128cbb494cb8ca6207a9d8d3b1043d494eb43925282a305440a384752812095c0e994cab0d7198c670586984f60c6ac33d3bb06355d36331974d2f855366a6c83b6b0cb13ecc31c4fd0651399629e8e650a69618602e84a4b0b7099c97355dd8cc61a9caee9592af8720acbe149778d4a20ac33186d112ee25f4497985ab0bf5604078585d82ea06dac2dc91f0a9161663318764b0af576c23d57458c2a5d12c2ac6a53021587e0aa8220abbb587c3684d3b9a7657746a3585380b201fab36d66d0901614621f8829299a553ac27c7210f1561362e787e6af8b20acbe2584b8e5e1f9ac24c721200d611e41797b984d65ee2c22c66f0cda4e12a2fc17507ed22d621482c910661a9c45a8309045a08cca2f48b5916a22cc46c88e7080608a4a33549785aa013a962c833292e11ea0a2c635022e56da09fc145000a04fa6b9c8311ae54ad696284b12569484e08b811524254f1632393c498a710b4629584387b60f0c609577998aa343421c8cf49bf337e4bbc58419062209c70f583f993a60f670d85a31c1d60ee33386cc86331a2418c5669905a59a228ac7490a295dd64159774adc30f34b7056d384ea5b4aa54c6af295117de01785f69cef18bc73b433f8e960cfab5dc7512d7559d632b9674aa7f115ca9f44db8bb6136ac1cc6c10d6a0c82bead7d52dad46b692e82b5235913a627494e6a3930afc15891c8a36b0ad48da51afa35e0ad4931510fa1ca443a873c2f705d6439ac1bc2c5114223aa872c2f521c947f68fe9128a1cb0bdc17590e48d87191c3615835906a342ac19d10d05d247a2c18cd890e2160be0c9981ba88a11e2bfac0572fe9603612385969283250447b5493a926606ac02c3dd188933de0e481c719ed574ec0683c307ba378aa24d80505820acc8e6543d9b9e0f2461048ad9ba20f2461146858d0a22b44cc46cf906250f4367497fa8925d7a328c83304c6574c4bf43198ca20c628efc2eb23bd5fa6bf4901eb05b01dc611582b85e643ba80ed02b05724072c14c15b0379609e6638cd3078e330ac12ccc717aa0f7c6695823b04642fc15c9054b0470b0c15b91ceb043608415e82b120a9608684182b32365607e88482e923c15fa617b97e8b03b42d415a904eaab3330c6678bd52ab2334a80fc2f7203d5fa615997e8b03747e41749124b03360648e782b3217d606616082b520a95f4e83991a7057648ca648cc912fa5605e15991c8b02b317c2208cd0b027341c62e8441199d6046a249466b01f408425990feb01b38641e58dceb017341c67683c71a516026135825f18a95ebe03b8192a04f409c256902aa57712cc25792baac53098cb1456a58cc620acb525449a8925eba74bc0911d2d601e88582e923cd601682882b52175600e15990dcb0030af415991b490a7014442957ffaffa0ba482257fda03a0ad481557fb87ba0f2c6a457f9871e0e7c1c657f3a3625fcc15f82b120a55fcebf99080a3630af416082b323615fde314862f0c6a4a9abfac65105555fce15a9046afe31b8c3875045a0c60ad482257ef8dc21c3abf6d7ed21260ad482457ed85660b048dc57eb84be3f8238dd07d056646b20cac80d100a1f840ca871b27ed5f4621597d09ad320c46b4519d85820acc8ce501f85d6407a607c3c7181d5fa617590d2a3fb0ba48fe5065a0ca40b2a49c2eb29255f9e97881beafcb0b9c94157e385ee51cabf0c03920715f7e317828aa9d71a04178808b29d602c2beec62d03815f4ebe98c9cafb70bac82c57d985d64762bebc80d100a) (ReplayFast.packedGroup 6 0x650c5824c178b8e13f453e996714462c2c12f85c70922172cc459721014a2c1427f85a103922c3c4188c171fc204bc223853b0e5e2af2cb3c5c7091e02ecb465965891e02ec908c5d109ad450e8a19210b2c71234248856b0ab552fe0b594beb2c327f4a5289f0b0070b04c01595f9062072409b9926b2bb1234248816902d6656e56d9959abe22ca2cabc6950f996556caa8b3f10622d0acaac82b105a2cf2ca9cb4716462d245058907165d5a862b296a0b2a36064a2487c72fd95b4e30e860b092214d4b698532b297652c5a0594f804e005c24885350a661ca40b1594d943657c4514594b8b422ce2b90c48f0922582ab59c6a5288d28b651685a30b4a2cca516ca310b3e28b2b56c1770ab55a863a2972094a31234248873d0e762b3caf88b008b8f171c27d8b0b091e5acc4e584d7004a005c05f96a1162e0294a518afd0192124452896ad16261c843f382150a755a86c9c8b05014a528c57e82690192209c2cf8a512d4165160b0853ab28364e458256b38b9a5aca528c07514a15ace51189cb0b8e009400b8a7d017e02ac53e89cb003e005c24686db14a201fcb598075203e0c34bfe56d382c21cca7f1c5b332712486be28b128b8f171c52845698e8a15a4b9045c7a9462bf458789cb0b8e2c5c4908fe330ca2c2a490c0751395171e24784910b8e650458245c7b28e272c03a85c690d320ecb6945c7961e528c57e80c9328a2c2c41d85c709c2248443480f304b60984511896913e9171e587860b0c2612442e386750cce42ecca4c57b2165651e00f801700fd651613480f310ca2544c395943891e1244ca0c7a50b76164ac9fc5bd3271528e360993ea73f2b9c3cb94a516093f8e064826901e621944a8939f1fc654ac2ce8b053272288a48ec497123a528ac9fc48d091e038c276593d848e08fc110593b891a123c35a84ecb1ff63fc51e588b891e135a9afc8352aea4d7cc45593983ae544a94cc4b1253152ce6d494b319551fa607187e8b26f09b40a98220b26b0cec88c58ff948610ec528459583d64cb4093931c8a8b158cc7f44df892e591c2a285ef0ff214144a585951232137ac86d825321907f60fe838eb26709b4aa65767888a56eaae1d5bb2ece570ab8ac26d2e2964c61f396f6b25f09941358c22b25b0f4cb22592b8d5a0ed2c94c54b0a751ab632987510d593b6e39e8edab24f097c2d08882b24b10b43e659238a7658bc1c459218b4a097ca10584f906e613ac8fc09f0999647632987450d59646e1e883bf19cd64660b483cd2ab9645eb758b5cb22b0f6466c5149a31e0d6c8a4591386c60d7c94255838e8e560ac86cccf198e3134b758cd49de3181c7784d979b2e64341e283bf1b4d5dc63a29770b223204c4028790b21f1c4c38f861eac6758cc961590d980e0eec61140db88ea036c04f82569b2f365c60a83d11ba1642e10a9730aa034ecc01b9500b213183c26659078e8a1572b6ccb73078e2dc248ace97122a26629bcc16b26f25b62c82c1770e8a15b42ae44db88de136ca5459038796364a484c9092dad5be613496f8b20305d4b3f4b4fb2022db403b8b4eb20301d40398bd4adeb1d44b7a58ff8b8620ec2fa58fd85fa4c02c7dc4e500c519be337987eb1f3028434782e0b1ef1b6c33c58f5803200449a8514386b60da41b69142a42363d41ac8367242163d68b88357229d61663a39878af3f1cecc2c5469885651a2bc9d79f0e0536c61e28db0a8e751cc14455bbab765d9cbc98c8eb1e7225447d95c8b1e318443048676a9d31784a7458ef8dee0d3228cc3f70e05076e0ed85190b2963b618982aab1d710241a6560f8c66583ab02c6352b910486020812081eb0c34b02894881df03bc11680f4b10720ac47588ed131e25e4c4158e988da05a444258e7848609440dc58e5848e107abd3c8290392168c6e0543984ce4dde064943926ed53ce2159469038e53caaefc2a9054e183caef443388665e9ac71c5d1315163861ee934aa9ef064413194f6b1bf2e3c55f96e5158144863ac9120ad9b5b3412b50ef85ce43bac51d8a324320d648be58dd8c6a18a492158698c5a189c31892caad030f74b4056ef98920f6c70e569f8c1e181c33851f184fa61a288cc7470765439e87391f105d24462424c8490535570615a8396ab4711d4a27c32109fe0c7a9f2c4e52c41403601981ed0169402e31783951ced3fb6238847306e60d127e3c77b289d3eae131826716ad3e2e357891a9db720b433483cb052202cc05b898b04565a7a757c6810d3d3a169f295c0987317842f1851a909b3eac4268fc71d09213661c804f095a213261ccc390bba178c0818fec927324e42994c399d5e00d47c58c391db61b6c2f1900b1d0a177443e4c399f563abc01a8f8b0c6a30e2805cfc71f5519ce32686db0ce53fb636d85029f173eac7e38e851fda3e2a7e3c5e10bc612cc257804f0a363f1a7f6cfab0bba178c5f881031f8e140c25686db009d3e2e75782f720153dc63198f8b2fdd3d3604b82150212542276dc04f057e0b0415a8f711d0a525c745900d1e9a3b6c1b686692b453b6e76d80af1ce23aba7a6c6e30dc23d346da8fec934320a41e989a111d65bbc47455c7ab8e0a22bd3c3c1065a1cf43cc97a71316598abd3c8cb11ae5e9ac6dc5a504be4feac6cc7450ab11c5639287150c3d635e23a86bf103d63561c1837f0375))))) (q (q (q (ReplayFast.packedGroup 6 0x50a433094a50b72287c50a8a1b2b321d94b7098e92ace0c0c31e811500920aec14d814310de2272330c48d09222b5cb6584b109664a521c4ca13329e123c24883890392071c59c94a515f10e265058265169220b4509859d0bd6253c4c788cf10ea1edc1a7848d09220e24097813127ce28b429f95f115c60f34b7099192d9619843e586e3096212cc38792951e8e2602516c5e50aed0e26132882d0b3a17ac4a69387129e21d4442818f031a3f9c1dc83cd00ce10945718abd0a5a0e2419d8a97086a2be2509ca0b110a2d2413287b70bca123424885330a7604bcb2e894f10ea063c1e68ae32be215da442c48d092205ac0b488848f6f1edc5a48a0b0dfe284c4ca87cb07c229aa509c9532cb91f2e416848d09221d847ee873d11091ede37f87cb151228b43db85c72d2e284c2478491088a5bac2d2997907be1e543cb859313f95a5e2478491146a11142d299790f2a1e5c2c98b368f6f1f2c5448a2d104e1bfc2f2848f09221edc2c9994b09b65dbc9fe894f129a255c4c7898311e25a5c51a8b37088a622ab4bd69713be28541ef8760ad2f1114b4b988b07be27f23dbc5e50f6e544cca586ff0f2a65e4cb78a12abc71cec39e9722952712342488a572be2291a50ac48d09221cec39e994c8f6f20343ca880b104e1754246848f0922070c12382490ac213b454985a513be28d450a8a29144e0994237816b0e761eda549c48d1016124412385610f2a1bfccbc84db27fa11144a789df146a28a44c783df1fb928b637f8a93104e17942ea848d091e12442d28a2d13be28d4a5295130b26099450f81c3048e09244058795101a11ac2768561144e28a40b5873b0f6e28542e3970907be578a3dbc6af0f6d2a4e26d848f092209ac22193fd27f625344ab87950f2e260c478859332f627f2544c52b16251f2e37f85cd32721f2c2cf8a89166e27f426d84432c751f2e4138a930bce64e4413894d12ae260c47887cb04ca136ccbdc4432e12622c59b47cbb27227f43cb997b0f952a4e413861d0c161864309971f152609942f5895711e261bc26d4a89b272167c544597f87be136acbed40109b565ee22184dab2f3636c9fd826513bd65de22297a6b2eb1114a005973848e06ea06cc0d909d965c6414987495db1e643cb8aecb2df111426d596d88d211bc2e38aa8b2d720cc36859698d4a1a9ccb3cb1d29462aa2cb2c60b0c2619d2cb1c5c51469653e2e685cb147136f66de985ab28f1ca40ad83eb071d6506bbd844115196396414847a83ef09740e481f6b1171e5c41487ca8d7b096c35e5879821a4eb2bcec48d09225ab2bb3c0ab1b815ade18e807ead43187430585cb0e6504e601e8635027158f617b9102ab934e7c55e4139abd604e2ae1c6352d6d56863a383b0aa77226449054dba60a23d4ae454b383aa106a9cfc10d27ad4e2693b84ad25014d3627f86749fc300d404694da987718d461d4c1786920e4414e4b17863a501a589cabd021a651c55e4b0faece570a585c4910b8a14ca582d20306b64982580d3350b252bf636284d90a052b9e4139388959f295c24b8a54957b182c309848d25f242ba551c33b07620ebc40598e494fb085405f4a518a62135a511c6a70d4a2c844fad4a31559272e40588010f19256e41898730d4a58f2490c6452f39221657195f1165d136e26d8b1732d2171c55189f515fa0344357895b1616272c511825f0baa2214237848d092207242d085e912962464a548857092e059458084ff0ac22c3c3a2892093eb13cc44249cb89b62c5ccb288849347009430c82e11161256e27e88858b8e0c9426d8b171072272c2e59721311613ec58280a5161613c41348afd110a288c0e485a11fc210943f287e70f4e1cbc57384311579221605289cb09b62c5c2e38aa3004a18641708a7d116252cc1648ae68b0b09a407844db8b0a619458584db144616742cf99408b0b136c51185cd30ca2c2c41385c71546622c05288850b0a272a442c4db0176288a2c2c0c70b0709a4a9d85ea89b74e7c2e38aa308de268c5898a511046305cad08b0b09b6160c4af88d92ade29f22c1c5db2d41136ead08b0b09b609644fa8583160205dccb1458389b608acc3c89a31626208c60b85c7154611bc9cf8a510922123c57394a5160a175c4ad892f2db5136ec3c939f0922123c57394a5160a168c0e489a31626208c52885c7154611bc60b85d712ba242c2c18585123e1ffcad08b0b269a221456784db16012b3e0b2848d092257c4cb18acf02d227d2c3cd5a116165a862778afca73f123c2488799273d568660b89a31626208c52885c7154611bc24784910baa097c2d285eb1296254c4ae9599273d305e2e38aa30d4e1abc58784f115f9268e9a689a31616209c60b8b052d422c042e38aa308de4b340b5816f13ea2b3c3a3940730f14d362e38aa3018e03444e584f315f9305eb508b0113462c2c2d288270b8e2a8c237848d091e1244a5285b515ce164ca8981c7101a08f4123824909da2bf40688c172b424d344fa4c1795ce17b455e49a383ca20fc2b785c1286a653a2e3cc170b8e659c58b89a315ce1e64cb6996b161e288c53e8695324213f458549a3982e171ccb38b1732d62c3c4128491091e52945828a230b4665b453e86952a52268c4a984fd2a562c2acb6d967182e2c5c511844d14f965ae18e85c6b29728b4ca58a38b2d3) (ReplayFast.packedGroup 6 0x1be06c8b49009205bc03741f98d5e548a0b7ca6b0cd203b4597873b105a05bc3b284db1f9a265a0b7c1f914d50366037804901da056c413816f327e15045338a5b0f2e167c06c866114791d761e3984681b3295c39d826d01b21d744a585e68ebb295c00f8017123224b42798a55159e1524a5486a5147e5adc53140d98baa1234247930d148e179c236894f129624bc4ac97250d46036452a4661904e26ecab9895711e2623426d4541b27e0124076815b0a822cb459b859f104e136c9fe894b12a224644bc86611686375c136801f002e0ee41e18adf30ba01fc27c8b21092e52a4b5b8aac8cc3199c51186d08a83012430586130cd219dc0fc81e501da056c0c2834f09b615041f2826b17225e3439e8ad28a8309ac248925922ba045c09f8b912f1a21ac39b8f4682df01bc024816f141e28d40768a2909b619a413583dd2f1905becb7806f0b4a65f2037cb1300de01240768b291682056c5188b3f1046182c3098a610cee150459e866113aa04341398823261a2b6c0b783cb2f3e265449996db09e62c72330d96904b60c0ca17454194c219a424685410cc2275403a90ab092e13c458e466184e613e49868b1d15b63e2c18e8aa88a832984334801f002e12340da807f09f22c7424b924f03f30f7426d40ed8ace5e72037cb3f0092056c248993f0b9a5b4c29d85670dfe2ca403780cb8cd22982037cb4110462ccc2eb879700de2cf413681130eba265449988e509e22c74b928adb261a019ca21406f822665b4cb486630a810126024806f167e032c51880ed167a05845a0882309221734b69853b0dfe2cfc0898a0132ba123424884ff13aa15dc13080732be24c7c1e68ada81db1b140764113891a124439d873d32b503b6024806f019628c40b08b3d32d22d0459f882332da123424886630b9a5b4cc9c853b0aee2ccc37f95f10bae1e5c2a0873d15b501be27e80cb003e005c03e8abd0ac607e403789df136e28a409884ef144d01be00f801700fa2af42b1811309f603b42488fe302c21714330853b00de1b9413084ef13991b9627789f683f3007c00b807d157a158c08980cb09f603b42489963140e28d44ec816104c201bc29d40ed904a208c5a1406f9fc61984246848f00de1b9412480ed0d4613b458f89f7139a2c6459086a70cc601cc552932307be171a076cfe300de22743e586610dfe03b43db81f90a8224c433189d69263031c49894a30b8e27dcb148b189263198c55547b793b22c8406389f481db3f8c330806f0dca070c44e87cb0f6e24c411280a503f2281c59689d902d601cc42b886101d907e600f801700fa551c30e860b0c32184c247873b13f2273c595838903f124c6247820509ad1b9637f827104421b9421288e913061f242778b1f0d2a2a02483c4532a21227623484da8f9717642eb8b2680df1e543cc879715da5cbc03789d1166a2cdc56b866326411ede7f1866104e2256447386e503864e4427789f702d62c62372c22109b610949734661803e005c03e9547026b123424881350712125c33086ab0f6e01cc4eb86e513b11ede2468491140e280c372c6632eb615ec95746ab891a1244854857b214919864e88b3513fa241c59b43898c3a182c30c8613091a12444fc8b2d139e2cac59380730cc66524bad41358c3a182c30c8613091e04d424b89f9165a273c59581f980e6198c8584135891a123c949413180e60324130816b2db6514c4984113819612445058b49147205842e2853b2da61bfc2b18b2f022613ec5a341138e7620ac331875d132a264c49989792dca2c8ca5193631561032e02480cb168213f44ee84fb09de57242b19952819701240898a01167e1aac4ea80cb155213cc58e80d10d5e0e22065c6ab13aa208c12c995d0906123424784912946171c58e844507be19842ed88eb11de239c47488751102242c4c193db026204d418e8b3d32d20e2411980cb10b207e459994a50b6a164c57895131016566412385610e762ca20fcc5a326d654a40fc86952c051aaecae8303071265a459e84f1163a1abc55485c7088a0f7c03996848cc30f7cb4c438990460964cae996d091a123c2488389166616d4a8985930386091c40587950ac2585c594438990460964cae996d091a12442eb8797039208ecb30895d15b61ceccac43038192031ccb3411383ca009400b811309fa02fa089c48f0b82135a037c48f09226582024c38900921694413825f0bd6255c478948309b501263db84910092044c4ef40498f6e12440248113146901260248875129e5972024c3890f6e123424880492be201bc08985e5145205acaae8067039b15dc55e406f8f6e0f8450784910225012602483e1079a291a024c265104e1244037853b0b3a17ac4a7898f009264642e68a1a80df04bc0b0818f02d2286a024c265104e17541a784830922233c024806f039a05a439e96e12d96559c0c78761022a189415d8643009604bc01693330a7621ac2ce8899117e222c2f594170f96252c3559598839b124450d811382c2173429d406f8dca1c043b04049919e09941a7848d092201240c78169143605848ba84af22fd012613288270baa120c248812f005a14ec2ce85eb1296255c0248113028621ac1818661039a01bc42247cb8e7a5b844cd87608607120c2478491294a16e450f8a1b0396300cab34049926a1674016848f0922)) (q (ReplayFast.packedGroup 6 0x2c84a518aad01962cfc27a8b4328ce01cc47788671275032e0b3806f00921edc196404980de059c4ec80c900920cb459f404980de059c4ec80ed140e0124ca18b37003e005c246848f1076170c0658b2d00fa01cc24b86ab21450cb6234806f01da281c0249943166e123424888352c8a206c96795f108fa2cb49ea8a3482cf01bc27e8b3f00de187430586190c265c7403780ed140e099426d88352f1e02dc9f14113826e5efa076c4db00de187430586190c265c74037804910d22cfc41a978f12ae23c413592e7016f01bc024843b08822e3c23e8a3480df01bc08980b702ce03b452b84db07ba611a0e6c669079659320b3c48d0922059caf88113016e20b426d881b2f71059e9cf81cd022713ec30c861300de0124434860b0c3a20ec2e180cb13f22cac3318113003e005c27e807c82270124434883b0b86032caa3994309fa123c4e7838900e642c2065c48d0922158cc5685f4816f01bc024848d0922044c59495f101da2b6c50083cd019602dccaa8b3d32d2059c518832d10f226543b2866514c10cb60768a0104b2123424895f115b605a4024818f025e04dc562872f0261059e56d99431666175ccb681130c3a009c23e8ac5069254fc578879f065a1ffc46996e0816f02dc13184da816f13e458e83cd02d2650c59985d732da02dc18e8aa901a2215c0e481cf1462268c57840b78226239c0b38af106d628c423e8ac509b6109c05b436b89b610acbbd41678c3a182c30c8613026a28c4ca084da826b173c22b836e819703b4500848d092257c456d83cd02d2650c59989d504c2032c43995488197275418185d732da232c42b85c50736073c195953f15e101be024806f019621a430e860b0c32184c54680490b9601240378869019604d4562828114c1032e0658049004a005c24785cb02ce02fc26b4167809201bc2e58135105a059cab9895711e2253c4c7836b0c061bfcac9866309b64d7c34988af15722b1c212836e82cf01242e580cb009201bc09a816713810dae024806f0b9604d453881678d26136a09ac4910e5e056c29d40cb82ce0124037886906d6124426d80cb026a2b12065c3d30e7628c4065978086d7059c0378049092205542e7847d0c0614d437f8571158a136c39d882f07a61d844ca8997132624cc478897906d62cf4cb497c286d720bc27c8b1d2db608ac240416780de0124416836b09b65e3c4a7898f02ce1a4c50b86030dfe564c3348a428d2720b4bc7895711e209ac1e984808c0712440aa85498b9e14ea0b3c82d2f1e255c478994302ce5d0c5614167905a5e3c4a58919129e24bc2d0962702ce2a6ca518abf0a921a9427f8ac682cf09ac416816703f22afc27c97c5158d0dae24881358e5e056c098406f8a7e01241b5806f13d61cbc09a80490922172c2bb8532826b14fc03780490b8604d22e2ca3132da27540e4830310ad01be037887511d665fc26d882f2bad01be024806f0e5e05ac248997f09b64f6c09781308a8313f42bb41318b9614ea037c36b0a82005c013816300de14fc2bb849127ce5a8429a406f809212442e1853b0dfe01bc27e89c080df04c455f94a309ea2a6c0378ac68a830dac024847d13d64b3c0b5804908fa173c29f8541158a1714a9889c10a0213dc56396a5157d1716439887710f224b44bc899531be13d4563882b310915060b58491105a09949f995870dfe462a23ec5cf09221cbcca2436b869e0dac23e8a01259e136c30e860b0c32184cb6e971e88fb11f41b5853f009204d6b90801f002e13f427d807d2a8e04d4372447d8b9601221b5c16b07b21cec02484db105e098c63880b706d651921b7c8390f4e1f921b5c3d910ea263c0c7836b0ec102de131882f07b2124423e8d7b11d623bc097898f12a61d8437f853b0b3a173c2e193fd146101be41595dc809301bc54b804900de2b245a480b714160f64442861d0c161ccc24884db105e180c131843b147211f46bd88ef025e254c29d859d0b8a4ff45a04339a26a0d6c89f40b7809201bc5a48ac909b62c4c1e9882f01da2cbc39d8571168209ac05b866914d5059e35386af158e13e455f406f8c3a182c0248733004e005c03784db259e1f2c0b38b8f13d6098cb8488eb11de21d44a9836f158a0ce40b18a1727ce158ca578ac0867312442e28b0b0a76158c097833915810dbe9fe859f2dd62b0cc9f8a1682cf012403784db0f9620a496785410c1618743998167140e553c47588ef10ea254c3018a3506de64fc59f8b370b3e4ff2301c027002e12440f2950b02c65d221b7c491146a658c585853b0ac604bc596833982d64f6a0b3c82902ce0ce4c2b96628673187430586190c261234248873b0e7a27e4af889ee82cf1c1441484830922553c131973711d6239c4d087f30e6e1ce439e88751192235c34997dd30a2167429d812f27b60dbc118816705d6180c20188c306711f2e414861d0c1618643098a7113ce5c74af197368cc30f541f08b8e80df0124037854189b610fc2218a7080df136c024861d0c161ccc0378027091e12442a094a5327e0d2c22f866125a216d42488533035a14ea330cac5294e285a2a0c61d0c16012439984910a821674ca581550a751506a008b3f158a2ccc08983d30e0a622c4c6966280df12442b885c10a650126248804902b601bc2b885c10a6905be41398873119036641394e308fd) (q (ReplayFast.packedGroup 6 0x120c4eb848f09b604340248abd0aea1c1459e448f8906275c0128add0712009c0248a0302d2136c39b8263167a064c2b484f710e62cac58f892d2c91120e07381f90712007c012801700fe120c56e87b9157a012439c8787003e184c15680272946171c568826714ea60649b082f510ca1f2a241c017003e039c03f8abd03f20e240128613055a012424686af0efe1e1c850848f090642ac15a904c891f2af40248787213a0ad48254483871207e400f80250c260ab42569053052a42fc24890b30dc2123c8588631157a01243aa84830cfe222c47a8981266e1c1c81f852d21751abe1c48017003e039c03f8613004e182c246907520ee12b497c908083f30e240128a63148e1abc4dd87b713c607e4530881b8e0a136a3dbc02702d254c4130887710ca03cc9b080c132762952357c31d147e140435789e302d2009c53096c909b51abe27c8a550d5e012424899051236295a1c4c04900ce2af42b983888e0b009cc44438987121edc27f87048f6f0e240338abd00921e1c00f80250c260ab424687b709f20c743f1881b14aa291c51f8f8b0aca295a40dc07713d20a444f747e3ae0e471425891bc8f6f280c03b8a628713208c3db89e2804b0124012801707ce136c1c4848d092257c4013801f01022af43bf87870fc6098c42a8b2b14c62b1c0b580770326206cc0d485589b6005c00f8081157a009c024885514862b040b580772d9215bc562485589b6009c42a887900ee140451e96dd14c121e6013861d0c161864309881b0a025914530828115192156013848d10aa23ac43a882303220db4850485589b6098c01384791036208e03b80731375206e246836921411f8e012804907120f9c4f189eb0502279a3e5c8ed08f100961c480250e0b298c5018027003e182c3098017091a020433a807705cb1aac83a40258712009402487050b86501ca5193d7091a1244af882e50e7201dc3dbc07513651c169eb848d092257c4013861d0c161864309824f32760b943db89f9136627dc03a87048f6f01dc39cc027091a41d483b84ad0db64202172d3d7004e12344f189bb159e1ce2012c389004a123427c8027003e005c4f38a85147a2a0404080770e0900960248747107a123424895f107122c4c1728017003e020424684f9004e012401286190ef60c7417094072fe62b3c08491db05d244023cfc56f13a91ce603990768e6f009cb644705892e41da355d077095a4202284c4af0966493a23ed7db21050e26024801f002e61641c486ab157a2c5c03f438980920fa424680270c16184c3558675268d0b9636d878a804f05bc013804905ca280400b801f010211f21b7c747286507e6024801f002e14040fc42e5804e1c14172838909b6009c1dc8049084a110421d842906de0f0c4f198ff141e1c8cbc3436f8712009c39b87a706de277c4f5972f13dd0dbe1c483b90092142455a8a1730b20dbc45845098e46142239bc04913e22ae45658a1f0e4661640a997f88713136c1358027077201241c4873714d6282c1e783c31aaa2b24571842902ea64d457c473789b6036613580d88e0b5ecc26d46ab8ae601221c4c02705c905be00f801726a205bc02442e580922c4c2b989e683f301fc2ba8abc82df15cc55e4027804e1ce4355402782de0ee4024861d004e184c0fc834b07121d1c17285c72e790b960b781f904c60f445628ab90ec229c20fcc70503f21b140b783b90092182c309874709b6098c1ed8a610cea292c399873714d507e626d81f907b629820fcc2650e0a0e44172818509b60f6c41a8a63152613e49e481f9063a28fa382c70509b51d862148d548e7304341724737885a3552399c8372f611c161e283db148d1b9606494b485cb00940b786190dca0b9400f8017030a01f424683230e0a292c4dd8a3f147a01cc164905f20ba12b436d90628e0b1b941919407003e005c0c2807d07721bbe36d97f28dcb007c00b818500fa05bca5185c7078a0f6c9e48a931376125c03980250c3212341718a3d20be0bac85646ab957a1a9e2b780488d27407c8324665896647d22f3c83d064905be26d83c507b605bc52345c5a5ee24ea0b7c4db07a20f6c52184db04c60f6c2e2816f00920ee419d993502ca1d1cbaa849108d2123ca528a5b137629ac414879709fa2984966859f141e114c51e838708861bfc9fd416f80921d1c26d83d107b606141dc80e714865d549eb8a6b157a05bc2b78a6082df05bc51e45c589b60f441ed83c50b8a528c2f380c914a9179e26d83c507b6179c52346038f4e11542e588548bcf136c1e2826307b60f442e283b900921d1c2f3975514d626ec414831d0922012424794a514b61d1cbaa8a6b14c6659427e8a610bde1ca44a6878b13062004ba984252a8a28f22f3c4db07b60f4452145c5877217142f380c10092009430c848d091e031c0648a9b154a64d419d86648bcf171406083b90092009430c848d091e180c4df89c1326a0cec2f38665848e13b440694888c0713cc51f85e781a229522e2ca9d018e03444e184f315a1170e3a383b488fb15bc55e438987122ad41ea8a4687130f241df8a4286df0c34a03436b905a179a196c73d078e1d820b3c80b0fc503b611486ee819710ac97340b784c65d7a037d09b215212b485d404989b601bc30e860b0c32184c02480b72e39012603780ed140e059c4ec82610092) (ReplayFast.packedGroup 6 0x1d844ff4501803a0bf44ad8501063d0bfe00e846f04fe09ec14882ff14e65bd4c2c8a8313ca1764a8e495b803a246e17e8320864f13ec27e83268b8f2a5413f827d0836075450885c7088a29e22e3c01d1236171c498c2911475246e30a8a728b8f09ec13f91a104fa466c20d81d5083a1e5426d83f914f228ec5438a110786168c12e97a70b8e533c01a835b0c664e5cafe488585d6466a3e5c01d04f609f488791bb23d6040416490950566292230ac27f04f609f420e841b10165b8a306d19b05d646ea213c2c915210c7613d827d0566466a176c4f114a5054e00e827d086e0b2482d40f185fa4d5200ed86502a62c1c17698650f9622140a98b1b003a09ec00a860d063a1b6c4e98a5d0192099c21380a501e2219403f88ed2fe60ee423c44278c2a61940a9827b0f96183418e8a5d084e007413e801500fe5fa230ad86502a609ec3e5860d063a297436d801d002a01fcc0c460d884e0bb4c3287cb110a054c58d827f04f62cec3528329021a042452e860d04c627fc30a92c507721d861e193f515b118560a9986514ba09ec13e97e88c1b61943e5888502a62c6c352842705da09ec13e97e93021109ec32815315150bb60a998650f9610944988aef160e10a454541538f96054c06b91f105da1094498842714f22b94499842f2fae2aea213c4270852110c21d8af72fae2ada213ca77085a109c54a97d714dd0bb617687cb02a6035c8f886a3063a18345478a79106222bc47689790cce1b42306c2ed0f96054c13d827d0212043418e860d0c2a19d4bf4981885db1f2c0a980d723e2203451d8a4d137e09ac3b08a4882a7054c4ef8153137209a46aa8a4c82a71f2c442827f003a09ec00a815305da01ec48d97f3077259144e38afb13e609a4038936110c621d40c9816902d62b34b7a8afe9237054c48d42ed82a60bb448dc65b0db65ecc3e58885138e2bec4ad8b0c85db0bb40a9827f04f6275cbf983b907d6591455d89c7123606b43bf80752065246e0a9827b13ae5fcc1dc9645138e09a43e5888515f6276448d46e5a39246b20a9c7cb05da09fc13d86e5106a5e3c4ab88f126960ee41e781532b42278a372c7cb05da22144e38afb04d21b9448dcb0d106261cc4a8886512f251e2372c7cb084a24c4572847504fe008c13d827d0d6e0c6c36d8a79126609241208255085e2aec3918387071a1f9ca7e98bb12350bb63e5888504f609f44f489e113be279c4e38afb162209a441696f912a2219453c86e505da36a24f3c9e113be1f2c13588350bde255c478934b07ba0f3c0a98b8e93bf1f2c212893113be29324f0c9e904fe09ec4f38a4d14ca5914b1d83b9078e27849fa8a4493d3183430a94e493cf1f2c442827b13ae5fcc1dc9645138e2bec58889b384d220b403a86e4923709ec13e891b2ffe0bb6176919c82a7109413f827b07720f6c1ee83c3070a054c9fa95a11409054e4f681531365278e52083c31565277e5248429147527760bb986c93b309ec13e87cb0d6e0c6c127824114f21b6c5268023002a275cc0c81b92fda29f4bf449d7803a005403f49d58e421e3a4dfc4db126226fc52c8425141a1684a0049d188b264da4e7d88f08b52736414988c93870324c3a497f8d4a25fa429cb0d106a2d145798a8f04fa1184519910f0b4a214a4e0d1b3056a49924dfc27f04fa562a4ddc26307b60122012c267106600924dbc663289926ce2128931134629e4510843515c9268e4d18a11085629da4d1c429088228724d0c0c90f6d266e133975e931b13ec194495d84fe09ec13e824704925362499ca79162a10dc572493184fe09f420d841d049220348f8491b84f62466c0197fc91a7435415990209193093c18d489d885a616a442c0e30d8247c23e5c885113a1f2c6aa8aa091870bdca6748b789e20c9244ecaa104d62216c328aa690f31a94135981090ab042405f47cb94da2a84214844308762a7c55787cb1531214e05297d0904709fc945835b2419206e2d1988a8f93209434a87c88fa32094cab47cf82b60e2a26dc1e109b51f2e13f827d08aa4f8235dc6bb06351ede41798748f3f1f443f587ce89c7125c48c892d09c61fe4b2345c58b8a55d23bbc34108451ce641680b28e6f152ca3f4705883e106c357c68d1d711ab618683208d4f301c34a8c0a8ca31dac3bb881e8c3b3c7c081933b00aa014c98a46198d5a5232309c4570441182e3a186588b8f20a4a66847a8aeb005c3d587af314d15a632288528ac3097c12e825b1749136e13f827d0f62108a181c1810ea25a24a8c416f969611e2024c8332c81009e0139087096249c2013c4af095a424a012d3a52ebd005e40d80171626012430e860b0c32184c2b78a8c802f136c3828016803f098ca2293da802f05bc0c28017003e02043058613004a1b1433a80270ac22984cb4830300ee199c084902b05ee0bcc96284da82df2c4c024881b02de15bc50045618d4e2c4a27bc65132d512460868328891f497c17591dc891b20c4ac44303b2ba009c4ea830300e60984a7a9530890712c491c4389a20e12b488041f9afee56da012c48f090607e41c4801f004a012400b84db091a01fc55e87050f3d123627c831d0a0212343828ada891b1244148848c89231c14554448d8e0a2aa40138049091a124458e8f6f116e21d44679571165264143a28561140205941318192891f)))) (q (q (ReplayFast.packedGroup 6 0x4bca498c01725e1237600b92f48053005c014461f802e187a37cc6f90b121472461c7c10bf122ee17e944e91730ad48ae48b585d60bdc869489d8b424e4a442d19f05d2437a011c01d05fa008c18f4883a33a411242bc263305d214eb7a83f49047435415a9106903715940c147ef84be2b9a3e8c82911391f2e222881a8f73110cc7241cd8e7a07323cfc7a52cf11dde314939c8ec30324a40461b8c6e4f1217dc31105f518560ec87768c1b00f499e45c98aca5dc22d8c12731d5140601a960e89f318a4c59407982e601e226dc26b1f5511be41a9840884f025ca974321823e3fb218ec01705fa0074a0443019f1e14f217fc25f11050bee344935c85db112cb9d423b84b24d4a0fdc82f2e35054e1ec966481db18b434c402389fe256a00ac0ed002a14042e8958d03ae02ec011861b09e6133400a921101d900560a984fd047607ec0118015142202fc4eb423b84fe09f407693e103f6268c51041fb82a613f411d827f04fa03b49f08023002a26f44e280bf03f508ee17680e704fe09f407693e10046005405f823b221e29da11dc30105fe0bb40a982fb0392175c00e825b018e09fc13e80ed27c211bc190885704760c7447388bb11be29ccc2d847926861fbc1c989a8864309fc13d842714e65bd4541816b0641109e0b4832190d2279217dc0e70046005405f82fa86030bfc07381530046005405f80ed06420bec1808a8685f7096c00e80c704fa02ac87282fa864303b413f827d27c20c04575431d803a031c237827f04f6215c11d88e71176616c23c87ef105e0ee418495a1084e2bd2180c83b0b610bfe073827f04fa03b49f08ae50046005405f81fb14f10bb6176842b086a29e2176c27f04fa03b49f089a315c9054e176815304fe09f407693e1134629e20a9c2ed1516284412f827f04fa03b49f08a77038e054c28082ff14f2007445788e711663dbc2798a7e85ff0074180827f04f65bd45418a79147622bc15882b511de0bfcbe38a90860324c453942ed82a609f4011801505da0bac4f1827f04fa03b49f087ca85db09fc13e80ed27c200741648a1d08822b920a9c15304fe09f407693e1003a0bf453c8a8b063e0c844d188350ec2239c45989d282a709fc13e80ed27c200741768aef15ca268c0a988af11ce22cc65584f315d10bb618e84350602007417e832109b6293452e88af11ce22cc65582ec89b709f44ec431d860228bc00e891b04fe09f407693e1003a28844d188af11ce22cc65587d0860309f40118015017e43944eb827d305507ee13e8435221d054e00a8023017e09fc13e80ed27c2268c88740ed803a0bf418f84fd02a603b426d87b90602007427c85c9059207ec18e45c9943a169457744f99442169458341fb8f72054c26d893303f60c0218ec15309b624cc3dc830104fa47ac34a8853167507ee00e88290ec2239c45988d7195613c4574956f1449054e13e8933003a0c040a982c905fa443c05d832509e21b6cba291e923c612b48f241538602007426d8ae50f7220a4499827d221e029405d949b138903b626d89330f720c040a98ae501da1a5457984fb28022bba076c4db02a62b9407689330f724a242e485bd15de2bac13594ce82a703b44998301003a09f416491eb003a0bf418f827d060202ec87240ed89b624cc3dc8301003a008c13e801503f6288450e82c901da439405f810102a60c7450640ed8f3220a4c9280ed29a107ee26d89330f720c0400e81fb15ca0b240e3861483f71ee4180801d2906239c45988d72ade13e41758301003a1ee4a4188e7116623a446b956f09f2260c47788810c1a24cc3dc879f0dfe136c180882305d207ec55b460d8b6a183227cc4db1266007413e8cab15d247ac26d87b90602008c13e80150d2a439457984f9017d183618087b91266136c306801d144228ac50e87970592550c45a88dd11ae28cc45c88e7195626d43e8c4f91449183626d89330f720c0400e860d16062bac41482c92ada0bdcbe8460d89b624cc3dc8301003a07243068ae505921856ab788df11ba235c44088b9133a62443e889c7161a13e46558afa8c1b072449987b9060220a412e88c31b81136e49987b9060209fc13e84db083618540ea860d110a2b5450c825d0b46230cbd3488593ce09fc13e841b03aa136c3dc888509fa27842d289de910b09fc13e841b03aa0c044ed80a513ce007430687b91052070c20e8795126609ec6e089e9141a0a4444249e9a9a209ac27e8a2e93cf0c0413f827d083607544998023002a278e05f910e93c328ac2cf8a2e93bf168c598460d84fa18545668933060209ec306801d052229324edc9330602275e13e910e92671ee4180827f04fa110c2268933296628823dcc30104fe09f458a87b90852110457b94b3146d1ee63dc89db0602007413e8a6913ae0a44570861515ee0b244ecc31d20b6040488749d7860209ec13e860c8f73007417e87b8937f168ca9649b59052616ca4189b483f709fc0fd879f025e55a22e3d6c5160e09944f94501803a0bf418f43018a02171c00e82fd14f22a5451d8a77151620a4216826b115e23ac47388751166256c18f83011ede26fa180c8b3003a0c044e9ccab137f13e453f430184fe09ec00e829114e62a2c2ea83012b321cd41db83b102ca05d41dc97af13c926e6136961e8ec309fc13d92e708f622bc13183b914ba) (q (ReplayFast.packedGroup 6 0x20637485e10bc60b54a068fd10ce63e6c01e828f0cbe013c040859d0a6624e47ea86010dbe1c3a0b1c04102c51ba604082d5130e58d450486e9009d282616a86730c9a020497c89fd8b3a182449c4673851e19cca4b498781020b542ce8987009e19cc29e49878102395a4c0ce930f823a3a40ec37f0a791ba62588e82863f2824266408185aa16742ee85e1048a09342ef831f101e013c40e8057036a5214b1a857701023f243748cb10a7652f428e850509fe18442d582ad07ce39ec0f78c850cce313a40ec2d5051e203c027865f096212b473a480f8db657ca18fc28f103a203c40389fd1f8e525a16ac2d5009e0c7c45ec77d31ed0b5645e8629063e0b5415a85dd0bc2177c4c085210efe15dc0c281b52b82261c7d18e75022e12c4adb8f9b06ce345c7cf857b1a3e3414c968d22930f18a416a82b503ea17842f184ad2d9e36dc25988f5069e39e47358899094a1bcc023801b182d260609786290b3a14d47d38db5148e36da45ec65b063e32c42978e571f4e12cc5318e82910f167c62d48518b3a24e436f900514aa3e9a427c1a9010516ae2ef85e1148658bc5228ed2863f16ac2f085e3063e213c28d8fd4909f0c7c2d5884f0bc2178c28d8f9a909f0c7c2d585e10bc6213c3e0851b1fa1213e31996cf11f225c418f85ab0b3a1374300853b109e14ca300c5e10bc636d428d8f4289bb18cc1ad97f0863f0c7c2d5859d090e221c300863309ba213c7658ebd0a765b3c32285051b6a21443718ec089bb121c2ce8533127214146da86df09ba191478e8efd1dde00f4387c35b1451137631988512d9e3ed47a0835b0e1e2604445867f0d023e7c26e8f2c90a318cc47a88f9111625c4387835b10a219fc34088bd09ba3c92300c5ab063e121c2ce8f231dce40647dc86452fba5b3c47a884f12721b7c300484f8bba178442748878b560c7c2ee85e1130e221c77349878b560c7c2ee85e10f823b8c443c887109f1e1c4274887890e167449c86df20025f743e08f231f721914b6788f50c03222c33f86811f750c7e18f862f0c66406218fc039025e16ac2f085df0bc618047919019130e36d45218a5305ee0bac75b8fbb091219fc53388952fbe0acc7499621007e04047ea8329063e1914b5b888700361b7c28e4a6791f64da47dc4a53a6563ee24c3c12f2e911806097859d0c02141429d460186da00e4403880f0b3a1f7c3008f071e3a36d477781150dc626c44c08985130e22fc4378897066e050c9c083f903ca118477b460186da00e409785ab0b3a17742f085df0a7a14ec30087870aee0accc788185036a147473a8a3d8222264245ec5e10bbe3d14b178fd88b57013c78a8629056a16ac09780390c0121462f085df1ea258bc7fa46018b3a14ec6da8a431b6e0a2c7dc8fb51e82224c3e086e310a116ae0278f15056a28f4314859d101e201c65886010b563e543ef8eb08b57013c3148f15147a0ad43008cb10086167440788070fbe3ac47c98f7f0f825b3c01e8db711fa23e41a7835b1f0e225c4a18f3d035a148c14488bd1f060bac0f28f290b5613745294601884a167453386011f724064b6782f511fa225c306460186d236dc7da82f5050e224c448897126ae1c3c300939a947b013c314859d056a29b47dc8ea1015e07bc097836d0a76231c6da8a3c94db013c314859d0bc2177cb6788fd112e570c5368eb7015e04bc6578a4094db0db40578e7a94d72dac5b3859f16d129a677c83ee94cf1f1471d4a658c4e567a4c8d33700762642531cbf11f8529867b58e8303123b5a52ed5c314b718d4a5c96ce90fb17742f1887c94b312cc0274a57ac5e3da252ac631282a5b3a529c57b1f01293600c807e949705acac44a4984ca0f649f94a4786b23d22522c36d1fed290e5208ee706b63b02520c36d06b23d5251fc1f11f0524e649c853c947b04547a04a3b8dc21b8c7d18a399b6a3d0251bc5cb0e4233c251ac3b5076e0f941a54a33904e5302518c36d219d28be39188370f4a1f7a393c03f29f51c5e39387170c3d28b610880849457047cc854a298c621f045e58492801300240bd855a944f320c2d18db8944b2104a1a430986121fd4a644a238156535a510d45f076d287e1b69140943b15cc3c74a1b8e8a1e324dfc1c9137d2866136947102aa65ca50bc8310da11d262d18748942b144c2ad4a13a70e6242508c9310371280e2de81d71405283e03094d4941b02aca4c4a0b936a087a503c9e9043d184e0ea8612940b5154a0d4a0384de4fc2500c26d27ba08724ffc95711e261ba4fec28f0caa1934a4b40e181c200a24fcc3e5273116fe22c81d70b7e64da4fbc441280124de2e587e68b6f144ca9985b72e691d260e49429126e5a62004c5592a321d241a44001800200240a049f58822117a4f9d79300c65aea4f8c813100a1e2a4f7c5af0ac617d411f953293db0984039938b2f8527ae32686748c9f193ca654017802e643a337c0170cdd048600b81208e2b005c38a417f802e05fa3d4c0170f51077e00b81de93d3005c6a249e7802e61124f2c01730fd054600b815093c7005ca5549e1802e5f9a0cac0170329277e00b97a893b7005cb6046b9802e1ae24ecc0172b290cf600b833c93af005ca9c49d3802e4d124e3c0172771271600b9372937b005c64349b5802e53fa4d4c01727ed268e00b939492b7005c9c24933802e) (ReplayFast.packedGroup 6 0x525c14783b5009e18a40fa8cb1015e14a496e8e9d1eba3da479d84852d9e04e437588f501323d92088c081102a094c0a18353292e0a3c1da804f056a0444658852f0ce50446040881504a6050c1a99497051e0ed402782b50c523cc41b095b7112a04444378edf1e5e28243798a6086a7050c02786290b3a0d4c15f88c1025e0d841cb853b1b6e28e2460c353066a050c2ce85e10bbe32c405788c1069e0d8c1af83511d263adc7aa8f952c5e28ac0d585329183050c0278353057e205404088070f1618a42ee85df1b6e3ee43ac8b8f02b605845e88c3f0b4231121a9c143009e18a419a80811eba39bc7bd803d2d9e23f447c889712e2230474e8353196227f479d835b1cc21b8c38682b519523a2c513c1ab1b1527f60a1804f0c5202047ae96cf11f225c47bd859d0bc2177cb1785331ed206acc658f5706ee28aa1a9c143009e18a40408f5d2d9e23f4438803d0b3a04bc1a9853b130f36d479d48c18286013c31480811eba5b3c47e8871118202ba4c0c25504a609141268f6a918302042f085df03de00cc09e8353022e295c79d4353810204540a0835306ba3dea383cbf11ec1126e2ce85351b6a3d2219ac143009e020419a84b31eb90cd60a183351962177421085e10e0e15dc0ad849b13020d8c0a183351962126c460804e9303050c0278b8f0eb223062598fb88e0f050c19a804f1962126c314842100ce020412a82530bba091412685df037e32a461f8c451ed640142cf8363306217da24dc143009e02041298815292e14bc14782bb076a24e2210c1430102201c40a8ef50f150cd60a18081100e205419a842109363a1c3c5449b825e09141298067010206dc0a1804f0bba17842bb96368843050c52c8fa2866b09141298067010204bc0db8143009e205428282d5066a613c39484b309360d847ae4335848a094c0338081036e16742ee85e10aee14d216ac1430102167440385dd0bc220543c585770a6d050e38382d5028614bc19a8fb901023d741b18421066a39d416a81430a5e3ee42918fa30dc202047ae85dd0bc200bc31982bd0516224c4b88c350e19108619a8e7505aa050c2978fb90a463e8c0408f5d0bba177c0aa815b005e0d8c15e8f7106ab289c2d2859f19010cd619a82d5028614bc4c380810c6a5b3c47e889706aa36dc306834f06c60d441af8f551f2a298c1298815035628ac75b82e91e72101c7a7842086ab18d4b6788f912e20cd415882bd05aa050c297835506c6148c3838e7f13025fba383c2d51896050a1aace931e46015c9e3433585aa050c291852f010217742f08f691ef61b8431883351cde06ac2bb87552d9e23e44b887071eed0cd625789868287261c040859d147e14ec6da88c114860d5401d8a4102863dec79d86e314523dda0a1c3550076094c04088151b6a0ecca1881431eaa3c8c1c989fd022a17842ef88f511fa22fc438833502821b7c0c28fc90a39050e1298081102a36d41d99431090e17842ef8631266e23e44b88a531dde01440a181110a3a184436f86092c35050e529933711fa21c447a803b108a050c04381e503de573c74d4a53a66e23d445f811514a50d561298081102a36d41d994311d8a3b9c7608ebd0c620d541c996cf0dc617842ef88f511f222fc4b8930f0e1a04443aa98f10a39290e460859d147e14ec4c38a4314ce12bc72f4a678102299c2578e6e94cf36d4533836506a63d52533cdb514ce04542578e6a94cf29b4533886b11ea050499b81891d2529b67358f5503122642533c8bf14c6294e3718a532bdd298e2578e9294a718c499b899111f20f34ad248c184a6020440a859d147e14ec6da83b31eba3b2c7dc8f4106ca04543718a53118239d40c4814110de26144d88fb4918304540408f5d06ca261ca188efd0c8a01441c9930f11824bec158829c947f28fc01e8a5380723b2a521ca43007600c472f4a439d9600b473a4a3f947e3b2c16a85211f46045c0408f5d0ef617742f083610aee0614779957910da3bf444982b12fbe3ed251fca4314a618d4b678db711fa21c416a877b0c6e148404082530bba178440a857727f263c40c283b5147e298677981111e5e0de41a44a5394860d3c16a877b0c6e020412988150c6a5b3c47b935714c20d841ac8f3b195a1bcc3da8f77148e294c7934a61869e0b543bd86370102094c40a8ec506a23b0465686f30f6a3b8c5238ebf14a7101c1a395790769291e1758eae948702045218a45948a3b141af8ec6948b0d841b38f5694870b543bd85dd0bc215dc16a852101020614abc89fd11fa21c444b86350516282451fcec505623af2504cef3027e045c51f49fd8c6a4da24c3c2d518723e6c0408f610c6a00f49b488fd112e261c7988db71d9e0d8c2978fd4930f020416a8c391ec2167412985e1102a177c15882bd1dfe39e4abc943100ae0ecc9e38cae85ab020412a8253048a09347b582d518723f0c786898720023b5c1b080390562014424380810bc2177c31797df111a225444c886f12420e4c7a4962f1fd2045c4638141108a07940f7865f010e573c755498785aa3c34040881504a60ed41588673200a0d8c3198db71f4d24e6040825504a609141268f6b0ce74b747d386731e911c3e31a83611b6d1ba61df8dce8ce718d41a88db685ab193416a92f88cbf09541298245049a2982300ce83095e3e9a16ac63713f9))) (q (ReplayFast.packedGroup 6 0x1922553c837154b256c3ef4aa18d4a513254fc7291e692a76498936487830f046e74a9b9c0a0f146ed46498b860ed43248670953318cc01c8ea295232a449dd48c3a6f6230a54bc0352c051b863708d90952b205c404878c849b0bdc12640998e2a0262549c67f267d2a46ac284d2946328c48954a8f8dee0d22546d48d30b2192433b4a2f9b7e11146d24603803600643018a2f03c516462c88a8895172a2c88f82e923ed2a2e17582f721d11b5636a974695131a2c2664a878f8e17e2531ca6316f5106620c82e2950b60dc2404a8399ba336c66b8cdf123a2dba540c62b0f82230caec87108aeb11c42ba833494ff02341264a7da65a51acb174a7985ea077e17991248147077c26480a294ef03ec12b4a75a2920db41ac922294e7116c386846494e30d641b0920294df0774536c1d90051299e84784af24ed298e6a081cd1a71298621497b294b30904a584a5788e605d412b49ff93fe59721b7c3e906dd2956137870894a705240ab831c948b09cc06b8256933701c413083db295a266a521c3e52f112906289974e8b17144c2da95848b13101c99645578aae16242c58a3f866a013c274427584ea05dcbc84a3b8c6a5b3a51cc31d063528ae18698f89453017c02d8256941f1b6c2484a0b86ba57ba504c1ff04ad27f604e8256831709741e8818a850f18bc14349d3a5c2335c5c783c719b1013e0278a0e8e4f013c393464f809e193a4dac04f14151876027861c8ca3013c32849ab809e62524d1c04f2c7d036e02780da9323013cc994987809e5b32350c04f0d41260602796009273013cc7748c1809e635a07fc04f01fd21f6027989290a3013c9f64151809e0542427c04f2e191bd602786f48ddb013c376484d809e5a1a40fc04f28812056027989c900f013c99c4793809e55aa3c1c04f27511c3602787928def013c37b4709809e5532383c04f13a5049602781248ce7013c4da465f809e4f0a32ac04f2629182602789aa8c03013c32a45e3809e49522f0c04f0f05177e02789a28bbb013c99245ab809e4c4a24dc04f2635108602793188237013c08d411d809e047219ac04f103d095e027825683eb013c37a962c8313116439797b4813327943c64081809e283c25340698c961c22027c42103ea013c2f185e100d258ac2568627013232c401d849b00ce0624040884d0a56147c5328fd51f7e23d447e88f90dc2045c491887112e251d44c896bd26660cd438640998132126a210c42100d1126e2f185e100d258ac7e18e57009e108636d887c879b1bccaff42d5821a213a165c6db30f5094e02b948683eb0b5475081f51f720624040884d0bba178c31982530a06133c3628f9f1f6a4dc417b937b26dd094e0868068849b4dc401a95ca848b0faca1b41418c22182433a40af8c8a222a034c081109a05040578e830102213429680af1cea3a4c03483b90312020442682530bba178412281b70aee147c3aa8e7f0dc22952057c06907720624040884d04a6201c2ee85e1048a205401782bd049a0b2c296851f036e15dc3aa878b187202bc31995ad14761b842578fbe849b020442681418a560b2a034c2cb049a0f34034814101320624040884d0bba178425984af0aee013c295851f030a30e40578fbf1d9e045c4c841418f0e2962034c2cb00d202647654069879a0b541658ea11f6a06249b8889510ba21bc31782f7005e0204426851f1f46122c08b84211f3e3f84b0180690281108604084cf10990f3673a82d51cb60624b0288fd112e4dc474742cb9d060b2cb1b804e866f1bac19b43538392649a12ac6a51ae5093612a8253048a093473783cd025e06dc7b58081109a14ac1a943cd8102213412a8253048a0934762852d1ed50d4e40385dd0bc220544c085770f163d7461c84af1ec10cd612c937885ab020426a884c859730e43008fc2831306241a78081109a172c2e6846483130624040884d0a5614c47c383671dad07d6040884d0a563e9a0c4c1891f2a0d9c80280991dcd0626040884d06d20db471e8ec6828700841714111801e531a057ce931f7212bc7ea4099810214b4426408184a620540408143013204440c494970a5e0a3c1da81f5015e0f5449c41f58312050ca4b804f010207d47ae8629056a36da0fac081102a094c0a18189292e0a3c1da81110a5e013c15c8938831302640c285dd022210842f08577031207d41b1900483eb0624040859d1ef614cc1ad8986831302040a1804f19522142088c099030a044416a8db50a0a050c40a8081100e1e2c057804f0b560e2c3148661171e1d646db8fb8822302640a18cb1015e06240c2804f03ea17742f085e3292e0ae4088852105960efc1e6833506a63e8c3148f31022e223c463884b0aee07bc3358ea10d8a040cb1c435382863bac02743358286013c7758e74859702bc0a1804f292e026465881890596299447e889709f10b2e15c8e750c523cc45f8888d2a763e6a088c0af0286013ca4b82b91962026404085e10bc6197c7d3849b14ca0e4c47a8899124258ac7e140af81023d740a1804f096639bc2568706813302040888143009e0d4ca4b82b501320e5c79d812f0c52177c2f0962f1ed2045cadb8a45102a094c14783b50de60d3c1a384071e4e122c01c83351cde3d74b678bf111ea23f47b08899112e0144b0e82890596003204cc11101022054129814306a6) (q (ReplayFast.packedGroup 6 0x2c0c1b380269f035dcc4eb43d787ae3dc46b24f7f8aee148caf84f7b88160dc44284f519ea22fb252ac46514aa11725f5c3db07862faa7bbc531037935ee3978d7a9ee30f3c1ee8b8e9edf10acae64f6b888a31927b4c7a71af53d961ed98889ec362246bf4f098e8e3c227aed88917e53d5eb7f8d809eab607416098169ea32fe42228bc09e9f10fc21e8c789e930af415890489e8f3d1c15f82bd21253d1e91982c120e53d167a29093056e46e27a2c2c305724122792cf25057e0ac48dc4f43905e11ea0a4c157029200a2126c08b04993d0669e8d472dd6319279ec6b30e29273e4e784649a9f5fec6b283c31a9d3cee92e82c120f93ce679c8d6507b62fda79cc3dd07c22fb2537c9e914dd3cd66638bd5078a330a38bc2bd0562413a300c6b10d661c5c4f842a9851e0aa4157c2af0c013cbe6a098891a793cb65f68077198d2aae555845c9e53027c0144f27a4e2421c15d91b69e4b469c15a92329e47424416092869e3b355463e8443191110d621a8c7c882f105c093834c98f710a42208c7a9e2b601c17982e721d53c361c695510699375668683c91ba93c1e77688469dff05a442b4efd8692565a77ccbe11a0e0f146764ecf88ca1184597c33b165d2cee232846116763b3a77bc87d3132187a775c6611dd60f3c1eb8c249dd73bac5c74ef58e9a1962779d1a9056a490a777c2b123a13bae1f083dd17f93b9e35b97f493a74b844e94ee3802a005c3f04edf8e4261c276bc2f505d647a2628cc6118a20f1c62a4ed3a3ae0bac91a4ecf8676108a765c41d03c53b1e17582f721d93b1618185769d830bac17a905a9d7f24cc49883f49d7b443c17990ee94f329e48854a6f94de118264dcc9b13c13ae6bf291f89d6f341c2208c5c9d631194230837116e13aae8f082e7246932566c88c95191e10dc6514ea39c7a3a8615e86928ad3121c2b44e9d8d1a0cd274dc2bd216d077e0ef92829d2760146104e8fa696576c39c4e8ba0420bdc8414e8785e64422741c2f505ee43f273fc2f72489397e41e8789102e397a73dcd2b1cf35ecc6864abb809e2aec12b4e75958e62944264e5f907a1e24c5f8e5e95b70fdc56d4e6fa4e64254259928c9cd72c9c33282f115ad39865938ad705f2009a72fc80b1099396e03184a32a3655ea72bd6f500c654625f2cbd717b60f4c5f249d393a62e3c1ee990299e733cc68683c71a6138f6c0f82f705d6438a71dd63d24bd376e2b395909b835fb417a98189b732b5c17b8b269b6f3644add4db583021d4419d83b68df31be429c4d99853e00a264ac429088632526c8c441089a10d46f7406580ca27a26bdc8390fc135ce37686f70719355621d84470892328a6a2c09d2ca1345e1be963099bb101c1a386172029336e16c840715fe0eda66bc5670ea62c5e3768b169963008416e4caf8d22187a655c24304a206da5f8c46517e21182654c09d05c5326e02181bc990f20ac3b249db82ae276a642c6ed0dea14e2640d0292f56446a638c813100a1e3262dc7a508c130fe23883350f5716ac3d54c39902e09442af49b1a62226c25c8c80b172130d69229083095e494260bc9e50f11300e55a937497e30dc42114bcb8b4a326a5c8c69115fd2e26095853a96e31ec4b3b454d8a9a15da5b3d3dd0845060e00c818296a315442bb4b4b8e0651fa5a4c55110992d1e8918759224d2d1602784a89687041442781e2968309bc10f4b3f9016102c1db47db8fae1f6a59ecaff06692cee405840b07652ce623097d708b52c9e593902709665eda59bc3b5076e0dc41fb4af195e2457a59ad0b7254612cc9614b338e8e0f9c3994b31906e2052596cb2d16992cbe1f2949e965b0f145b84b2b878a33ca594c60105592c9e889911709624092591c3a70669002611380088dd336943748c208f571eac30f4b21a9d21d3430f43c18782386258fcb8b16a20f145c4454d8a9a14ea58ed77d20512c6e0398c20963309945a94b178dea14ea58ac01713e11ebe3d7861e95df0b8c3078aee9627464c8bd84b320811f6e3ed83349623172c26b4b0d80c642ba585c40d040a1182583c64f094d2c0e5819179207e12bc8c14b03960612cc256903a960740e4258917295ff1d3c3a5861e95f70bf400e847505ae1034498825695f30b8c57bc61706992bd6345833495e70dfc2324af186b24812577c6170ea52bb63b6877906692baec5190330966504a0c1c02103052ba62aa857695cf0cd421186f70ea52b9637b92e295c7103422d4ae18ee61e1419a4adf88ea24c45224add889a309a529c241049e294c0db4517a04243fc2579100829f1cbc28b814f0a752b6eb5d857695b348bc94087592509084e1098271325215da56bd6ab2536427c25690ac8ccb47b456b866520bd2b5e25684af20c52b062569250834f066c0d38256804f009c560926a95ab448cba8911495a7603c8834ad18cb2256a566cacd10161cca382c0970e0a0b72567c095017d2b363918acb906e1f82564c24904820882563c80b10021e2a562c213040e095a561d5f50882110c6314ac1a4f212cc8444abfa46e0db48a84abd823e2a3a2efc9e50bbd2aee2a984a4957306bc0ce884e956f06bc0ce8256956b067c0d88256956727a412b4ab1823e00a2082c10501ee095a557c6290c5e44a2556cd991dd12aae13781d5043d2aa6124824f025919260f5834702f2) (ReplayFast.packedGroup 6 0x339223fc47f19b125d629b8eeb12ea3fb65f086cd08925ecc5ed49758dfe0f44683872112ea1124686497587a213fc13287c99a123434b6b8695129a511c4c186618fea1f22324c4ff2b461bfc32d86370eea1da4ba383350f2a3bac3248be30cc21b363908be68cc3112434a87c912ea1b32324c4ff0e420f4431b86750c9a568c3b487752e8e0cd40a090ab1a123434ad086950892192420592828a6f198429b8fed20fe449624c8f3b27f21c6a83fd26124be41f483f82f722060424b18915906da2e3c66f8bd72d462dba83fcb4f19a613fc3b3867924b92a564168a94a0cb0d8c85c4fed97ca14de29b926120fa496c3c78c7113961984c38925f0f823fb427f883d169e205417582f723ba440c66e8b0531362c7a7f6c4990cea193438d8d2f1a5662046864bdda0fe1f048414b1f99be2dbc6728bd7104e2a560398783a96e0bdc85b466f923a13c45ee4537963e19844e5987100461e3c54a845d06521e0ca27883d0cde14dc16c9596963f272c775866130e21b2e27f84250d962b6474d86a707b636ac34a8da695b3337cbd98cd88d971e3c32d975709fe119422e86cb07aa0f3c7f6869518451b2e27f8425017613cca4986cb080e1ab4ad090aa8d972f9c5f18be117ba2f6c34a826b0d4a1b2a330c661226a4492330cb1f15b2644c3304ad9b2262e3c83286db22ea2b62832cb8f0cf24194940917585ea58ca58fd135163e4496892911aa29341cc17a9082963f44d48a48c7113963bac194883d102a2c7c781807522e742dc17a908ea2934b4489a8537107a0ca229bca9518e2272c40a8536a26b042489a81df20fa42245f48077198144d608481df1dd54226917836924c119865f486611981418e091834a9dd742248318eeaa2531b6c1945125a45e0bd492f511fa1fa0bdc91a4537951e089c08f8536a2372d3c83e4a6d883a107c16b8a6ca1c7438c6f684391c4143ae8759176a22f0d64904433986720d641b691d4a1d70d6490a47798ef21bb4875511385e644a2887d8891ac5442e89182f72585442664a9101af924a32877d32b254929e6ab28d2883bf077c17b8a789e530c7435d4ad1a0222b4230ac4230c2a3ca2876ce1b0d2a3582872c63325953af68728ebc881f103c22e50eb8f662bb2874c3a10812095a4c4d2a9253e47bc4c49178a1c7324c65044abb07212aa86fc211040a095a5c8c81317213f5630294188247048c7ea50d38d661962864c7d30f252bd657a8bdaa1673364b228cdea1632f641dd8bda9013205c404878a8b73075c2dc4f35a0821c5259ecf35167916e62dc8b40a15b593c6698767256142ae1ea991aa1530a8430550a58b1a135a851ccd93112337a84fc7d30f4a427654484d6a11334f45f483db198141dea35932ca0cb2e3c334986aa0c70f541e78bec981b0f541e783bd18192bd6b228be08d0f1a1c57a505f826e0642829c6870d162b82556c68115593baeb2c8bd497cb3bac5f2905320bb0f7cba05053b22a342a827c8151651413622684411b554106346868915d93bde40a83ec8da71b4c77b4f4f807a410279ac6691e9e387259ecf4f1a1111ce2398b3c98330f6c1e18c1896572cac6ea4beb97d63cd2825c74f291540668258be320323422825d6812ddd411630786070ce92fae5f58d4907922fb27dac68d2a5e3ed41715041806a00e4864503badce35227aecf5d17d92fc640697d717e140e640588010f1140ae9dd98cd09a533a65ee8ce9078a34021b9c3730a79409e28e8532a03f48b491984ad245540661ef8d2c9e9f199c3318d0a9e6f3cdc1b3835722953cde907835922d9355641489c28aeb20f42ba4a0d8882283251ac175146903fe04980fe82a309b40a84a47948e5cfa63dcd551e9d291e21d8c7a948b18bc523432d905e0cb20f3c03703cd29063d68a4094871bcc79b447588ea29122e4c1751485105e37d841682f705ec2e442af851e0aba6dec25b1b7903fe00c80fea0171104bb3500585ee402a342c4890d09400613693b0867b5a4419e4195802a06527fbc36706d245827fac9e92a693ce679c98249fbb5894b174caf804632ba2d8c38b0b620e3a526c01114993f667ec8fdd087e11146414fe99fd230846d283d51a0d3fb61e783d5184d3fa67f483d1079e2f827f4cc0507b6337a7f1cd03092e34027f0d669104e38821d9c3b32d2224ca1f0c3e11fc128be5178c829d275db465043e19d260f6c1f08e189fc3341c69483df17c13f766d2844b19393f6665d8e1b087a36fa4f1d69113c5304e920924d095e41fa374d23f20fa12bc92545df8dd2177c60283bb1825177e1e283d11b29005e2ef801715293f5609382569fa320f43c54fcda46641cc7e1c4b32455314e7e18c529bab37546134b2b96562f9a7e3c25d2f0a59bc39d8cea9f875de4222842b19fd314e6318c5318a93efea4e916906b2482a7ddc72b13513ee65c4838c9f6b10541c64fab91ba1572657c9a9195d3e9e6c782911ba51be637c853c961f2c3cbbc4fa38ea254327cfc43f19a92fdeb818bf72e8235927cdcbf31afe0f7c6b04a77895a498a085c10b14ed2c8659083349f2b3d3c7a04f6b9a8e3dac69e4d3b9ab234ea6bdc4550f4e35ea7c9cf9317e53d3e7a797271acd3e4e5f68bf92dd62f027c7c9e530913d067a08d409f1764041398a29148a0aaa7c3c8390fc93d5e7ab8d609f07)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cd427f8e8704861b5ca278b0d0635166ead48da8848744a410d807931ee5c5c97482430db63a0a128c1092251090e10d81bd02aa086c9d681bf225209cc1218c7f0db663dc6388b3500f206f413e825110f613b2128d8f704a218dc4e5944f04364eb40df912904e6090c63f86db02822cd403c81bd0e0e4f2c0b897170cb619dc2cd8aa109ae16744ed842528021fac66349db843606fc0de8b350e0e19dc9d689db069a55041c38b0e93b709f416b841f13b60d22128d12909e644a410d8079037a2a841284b0f83be3302550c27d10f702844eb42518cee196c36d912904362cd41398079037e06f4383859b04fa4114c7b89e5289e31c426b82510fb61194230815715f5166e6678d2718ba341c75b8aa11a21094636d8141043606f48948b3504e601e40df870709ae149c2ce827d208a63dc4f2944f279605c4b8b82c70cee04bc9d6887b13961e342cd883702b605641a48a6d25a22c3c1288c4e90f73ddc10d47eb99020bdcb4a425199ee3f9c17f887b0fd620c446b840319f5090e36d821b02ee4f2c19441bf848609440df4eb9853e513a665cccf1986332c5b6891d19913a6e4058741195d3a1e13e8043012e4e9c4988654966b0904a114717adb22dda33bc6770436568c9d68b350e2d3a0e63887109cab056c22d815915f531fe3258b4498e331c431b974697bf0ddc63f4b358c9a3e2c89443d79ee20f5c69e401788b6119416c801693ff38f4368c15b13a51b066679889198d0f8636087e901c6619a10dc21b0da23fc4368867707c2333c5ea8cd313fe331a368cbdf09e62f7c08486db07c2196c10d86d1166a039c1a7871700ee338485b9029049a41825efc3e104360d3c5a7932b21312cd66678cd119920994a2846d197e62fd45f788310d4a1b44a2e897c8e37185c26784c7204d1c5e38b871a87c30f846708e8329250f861f08e8308ff2b5417b8b3487c3086c1f0847f1d06077cad18717292641146a28e55216e2f7cb494e55869e566c31797df05ee225472a9114968f5aec251951b0ca60ed22fbc2f7168d174e96190b7239617dcaf485d29d0704241f083289b271b046c943e184360f8436d8ff096df13fc28384f1094d19de79d82bf0ced0f861f086db161b13c45864a959d720bd417591e687c313fc5b786db1eaa2c7c1f081df084a5ecc6858bdb152a2dca6c9c0e306352dbea2786b704361b6c36e8b1f134e42bcb5d8b6f0636364c3078653118240542138aa29b2713c42514b6fad76093c9c6874f07690b0e5b7901d05860adc86e4ce1861a513a606c2d91e512fee18695de8ea70cd4327875297bf192c19484f3021e02025ebc031007640d25b7d10720420aec86a4b059d063a1c88f4abda7762c424bac1230699252620981e28e230ca4388944e8fa7172c397853c8e2303f418d470b8b9614f208ec7110bf61c2a07bc0f702391f269db99110f2220543a189e52cfe0b6435d478389e60ca2374d0ab21611b6604b86d586225d62366c43f2c891b2e60686cb17fa0f0c5fd46cb87b60f246c94649a10a0d6c1b69067157a40d22f5c6a51ad514de2d18bb48437086c775907d169e13fc83e897508ff1264374421b8a6e167410d847f0c922e3c66f8bd7105a09942f5895711e261bc66c464984362f9410d847f0c9241fc8444677857a42d2324c21b0a6e2f94ad18499163e19e4c78941f0cee1b64864447f84362f94892821b8a6e11fc3c7865b0c92086c66f86cb0db63382365c59d28761a542e58ce48437192429b859d0f0611fc10d864920ca01cc1e8991318e2272c8558b7316621b2a324c47f0f1e086c36d82bd0e2e411474d82f705d640a44a4906088ff086c29b864932224edc36686d519be11fc41e88151e0511fe2ce8ce12daa255c478847f19ca2cc478146d58436192436685370b3a1b543c1cbe10f062f6a36ad3b732221b5441e881521551b561e88d07276e644437f826507a242ac59887c88cdf588c19446498a6e167432d86370daa192466f8bd70cde568c5b784ff2e8e33842ee943b0fa61a5467246498daa086c3248fec8f0710eca0046d58d9a086e58f8bdf0a6e16743c1821b19be375c66c421b8daa42245828837043611742038e3c97bf126483e871b1e760a04326934d31351b5624c95a30daa1e0c4e59261160a20541b686f70692047c8ac4bd98b96119229bc53717ca2c7c29b98f68cc3452423e82f7084e408229bc6610a6e2c7a5a6c7452c4514de5a686610a6e13fc88d45378a6e18dc33086e98cea192c3744b4d8a6e19843c18b1fa0fa25d69bf925c8f0718dcad186d50bba497c17b82eb05ea440c8ee8427245d198629b86610d9b1b3441e87832fe664449db881525d642ba3c1c6db0d9b1c5c15e82bf216a18dc4f5466192ea14dc3308cc10e422c7a337c07319821b6c67088310f0519864ba8537226a64449db8eeb22ea2f845a6866117c620f4b1188150e8a2f645ef866f1699198637f9873129a25444c189790d9a1124330938ea2eb4edcc8886ff2de60f44683872121561f2441e88148f93343422487c8a26b25d429b9135169e45d289ac53712ea3fb67f69175226a01cc5ba51758eea18dcad186d506be0d841a885dd0dda423c81e906d0816238289ac6ff07a21c84b798d0d08921b6c3e4497589fe14dc4ba8cc119be2f5c67082652dae255c478847f0e42) (ReplayFast.packedGroup 6 0x39ec52987ef27ea06fcb4580268fdf314438b980b0ac2288c11987ee94a73f342418427160d0f1ea2786d714a50f061e08b8f1b4a0f1c6ca4dd589d602026dbccc719a60f4c6604d4fa12a12bc93d4ce998d6622463943c187820eec1e98de2836f09b401181b699972bfca464b35a942340a596d6550bf12bd69fa89d293fb026c4fe4a5394a60c6a143c5f926f60a1a56ec0bd017224c20dbc155138a06da566c84f2a111aae08f88508a13142472a8bc48a13110456e44838906142435546b18f8203b210dc4fb0435019696d822325ae0192330c72f26f9145e17b851685cb159425242bb95ae0bac332421b84360b943a3883d2b421b6c3c582bb0b8605e40f5824f107a513c36b831b082a2052324cdb71a750b9615d86e905761b6c10d883d00460b94ad085c30e8e05e43c581eb0b5619242058f3d102919262e1883d0e8e56843c5817903d62b34358870c85cb13fc10d82bb0db65fcc00b95a305ca109441e86d715ea2d8485985f72cfa01cc33086510c912c56295822485cb1b6c10d82e516591ac601186b10d662c52172c72105c92cb615d86db159b5fcc3f18fcc946f05a451947e3966a33047cf8cc685771b6c10d883d1e121b6c10d8f0f0575088611084d504390b0e6208d5a8577086c36d82bb0586353c41e98a5084a1bbc77c97b319ce340c27f8b2d09e2247467442b7856e1f8a172c83d146e1e2a161c2bb04361b6c6a784ff107a10942788e752fe62d8457a807305c90aee15d8d4f058510765e083c518cd0b0e36d821b083a0b0c27f883d314a2b342788e752f32332c01342c39baa0b0a15dc6db0436353c20e82ba8c03359cc448d8085771b6c10d84ff107a629456684f12f320aec6658fcc883b008c300883d0f161d0c3a08ac7314a1354268841d02c21664c914ccb9586332a72ac44317a5090e20a82429bcf1d0c74d4dd597d6608c17c8f4485775f4c15d8f511eae1954c4480711a925c146b3441d89fe5b1c1c787c927be10726a7c72904352cb65968b7299ef01cc5ed4c9b8d020e5258bc565162e5452076c0ed0925324e1b4924696c32dccb228b7496bb2dcc5ba991716f12c2e5b097a116c92ba65b98b5d088a2de23f5d3a71d3a405232acb7f31122e02241d243090641d22aac0372abd154e01b86812abd153603989c28437153410d85772d76269a2a6c54d0db6086c2bb96bb2fe613fc32a967d05ee2b4a2a6c6db043615dcb5d97f309fe19542a9854d08fa2c3c25991df24c9153636b86dd0aee568c27f8427012e0cd449e8ae9289e5e2c2aa830f04ae13542068b0b0a9a1cbc22d455389fe19542a98a668cab2d3caac4553812e1b5c36e821b0aee568c27f9149289e0c3c3f585530aa2195419a868d202a10541c28c9316ea01cc5f04c9397ca62246858bdb19b2054c6734c818b9a53e263fcd2b3112343259acb351a1a10ec6724c45999e2db46648c4d2a7a335260ccc4518fe30646104c7f87b20f4470c4c718f4e116a32cc659187d0aeebe982bb05f20b0a622cb8f1b4a0f7c6024c1987a631125efc4370886379a5a3c14d03fe013c0144b358892110c66c4555884e0c3c19a855521bd03b69ac80ec9657168c7244b1d8a5a14ac1c74b0fafb24912443c5a5110d2a8629587e094cf3aac17a8ed28e331c64395861e8577420c8d982bb24c927fe2d08dd6872b18bc1ca828c93b742141b69034939748041ad92468f930e1c994838e8f67299c93646e98d961ba4781441d804611c461f880b195e1bdc20e4783a3320acc82c47079926438a368cd4f304d19de3338d828ba7375460c8b2a89570bcc81642438d1a1eca00bc0170486618a211d7cb220d090e27d8016837f018c5a34079a272431c178916e809b0a84a4640178436530c121842332221e3c10d8b35037a12ac9e5944f23e2005c1c1845b08ca20dc38f87c8802f090c2119911043612ac0de878f2e2e4b7403c93b7002e06fc33b93ad083e0134388904f106e314c0848ebd199e313466394a719a90136255821b275a06f412184230f1e5c5c96e93b7083e2cd4c88944f23e201342e944ab802e0ca2211c0170cee086c19493cb02ea108c6678cd319a2331c66183c73101108e10d801706524f2c0ba81bd084604244ff4423a89e086c00b832904e606f42118b351ca9108e00b87830846005c121867704360ca403c93cb02ee12ac54a90ac8957503425587108847005400b821b0cee06f40268329279605d4368404d966a06f4743809704e6326a00bc4f10e0e13fc121821b0cee06f49d6804d0f1e64449db883d2c4620543a292dd002e108c6658ebd070628dcad8487b8636513a00bc21b037a055400b47eb95ae0bd40134017809a090cb118743322220f49db88150f1e1c1c011821b037a4eb4a2787eb070659c400b47eb8f1e4b749db841f0ba74eec528404d843606f40aa944f0d6e086c59a804d06360bf4383867700c6174c21294930bef333cbd98cc68ba71c1c1218677043606f475e86d1199e334c6639519308e2c74b2791f307a6267c959404da89e0c3417e87070486086c33b81bd009a2f7c9fa875d084a38ec97089d33016174c1c197b30bee342a026c707048619dc10d81bd0da25aec5a381df19a6593c95890a72566470c317802f0cba0134ae346d18da21d766678cd3198e1d7466146d18da22c12383c21b037a)) (q (ReplayFast.packedGroup 6 0x3d0614f957b1e810c7e2b983ee813f027c2c7831ea04f498c8ae81ef220d33ae4e98cea9bcb409c8d74c8d9bca32342d18dde95ef101c57b96fa9e87568c12b4a7594ea337a518c2e905d628c27a0c4a32ee53cee011802892bb3cec4ae835b20da12c490d4949813a2522720c3b91e811eb62f086788b2756149dd82e30f5a164a4aec35b24411086ad1944f1c82116c21087a703ba2574c3883ee92bb2574232845b20222bec0ec8d9906353c8e7918d291a0e349c7a18fc78cc6620a791d8092c8a3f1a74dd7ed1e462fec8449645167a60cc8868e9b18d542267a29833221a3a6c639507f99d6604cc0498891f8f340c6858b3d2f193d1633486671e8933ae6758fc72eea60d2675cfc73012591459e8ceb1a153f1e6948c5d1a0e349c3318fc694f3622453c4fdd9fba4a3a6e0cebd17f63702832c76719a53b1e76391fca0c30a2cbef90e4a0a3119422d85cb0f4e61c2826c8110fc129be5378256a05311d4a2750278562473265ad56319692c6693e928d14fe443226dc4db163133ae2f7978d129e33ac4c787389f2b136c7ca8261174940762d185a51a3d337e66c940119bd403617590f09fef28e4a274f9589b62c646104e15904e17ba67fc429088633fa666cccd199e167c66a4bcb9796385278ecd491bae352a464c60f054255ec17188c8801354640044ed3a09a3c7258cc2691631322663d8f94825b008c014812d017d2a3e7698a8e86ab1d3c460420fa8922464bf6820f06aa07cc6444c0f981e306a712c5d50bb2176c7124fed84ce56040754b6b96d62e3a7f3c9e51fa13f768b693ab24fd3deec21943c95530c6c5548a389dff3bfc7f392d108e21bda096c9e90259324e1af8c9295373f7454d4effaa822afa73ac6bf215135664008efe94ff0bdc53f415f82be35622c8c09f0b212ac613f8ab099af200c66b4ae788e22b9a109c26d04252d0e0838b428c07172c3014809901239d266dc27d19b53bfe4068f7a9dc720dc7714cbfaba6602a65cc3c51dfd32d66c08d770b4631ca595cb2b197232fc2cf8cb49fcf2afcb2192d09fbb0f7cbe641f19f3e07cc0f890c4991f443c6be442f888e291c2178c8e9f2b3e547ee8f1c988f00446234def83a6088a224c6d50669057e21d842f089237ba0a6c15f029a00a2726cc332e612cae59585a50b4239327eed04d1f293e7e8a8923103de43f27c5cf8b088e10f46b04f8b98e610ec64e4f77ada2358a08fc11f2c861bec1a247e98fd20c8a786d5571e19050e0a18334824f0d241a38127277d10d65238d9d086a34f218bc31706493d1672798891c392afe7a28ff7157d205e40188169eaf09a4b894f4586c20d7c1b19170973b200cbcb43cb87ba0f2c5c94b6b98fa0f7c5e14b6382460d12215d7ad16c62e742158b6a9b6f36dc5c74f3dad36087a3a4c5050e913cee95a90b89e534e249364f0f841a080432f4f09825200a2781c3a308160cd2769c47106893b2e02c84e893eb117c23889f49d6f04dcabf49f584ae27d419a4eab80c6009a74ec871027d2d1e1058b469d3707bc0f9916c96572cac7294e939a6234a42d28c609d070a7c1f74e558b8214f26f1c249048208726dbd75d1d25365686082b323a1362616082b520ad0dce96e82270a6903861ba837281bb0374070406580ca057c1124d71ab3618cc1468d8909b9059e40181669aa7277c0dc4a2194420fba655d2eb2891083e65597ec8407083c101825699e7190cae346fb8df6552a65dd883016d32ae1ab836920e20b049134c51a12249bc25992869693641499783ee964305dc2ae8a159006285258fc2652d65285640588131641157e2af8a1510163b2a57ac00b201929661c6853b1fba3ee240bc80b1026205c5904a5387ca50da500c155279d0f5e1eb8db68fdf35c46ad842d1aa51d765c78bff07be368a34cd0a125764a7425892a88437027420c41438d1a10540a18938836f06dc10d8573002d0f1e18e944e856f055450041b7843606dc1e382b710721ed434c86db0436008c36284f114a6135c3ae948d0e9e06fc405874b19e22b5c593945b0e325ce49e6867d08b639ac33283f90bf24bfc96f475d856e294c34c84d7078e1d7410d87ef13a50f1e3ae82b710721a6410d84f114a6135ca7687e5291a1e944e984d3078d294e2e582b68ebb1b6c27882b70d321d7458f86d7090620e410d95a30b96135c3f7845b0f4e2d2438647ef88aa4eec1e3475d8db6120cb3e869915a613ec27881bf1f9a0be4bf9875c8ddf14ac00b454394b23d5a15cc571002d0ade52986ef09f613c43f786990db61b440df8ad7164e0adc2a197f30bed0ade57a82b721760ae482847ef89f613c436d97f30fdd1bbe27d86ef0b3a13c43f78af5989a33546639975199d296652c8e1b089a327252cc443088232ea3f7ca530d321b6c3f781bf1b71288e1348a228fdf13fc62887170eba33cc22680ab0fdd294e37786990db613fc27d8ad316ba13c424181bf0eba2b0c0558e7b18aa5c2c62e4699843613fc34c80432a122b3c04980172b46069a34cc21b14b2311410d86db14a61bbc3da8cab0d8a5fdc6ca8b0309062b5c798889126ae17e434c82f50cfa009c80a840708aa2bd26cac4ff09e220e42838b6f160e183c3d3901494a7086c52c8a53188b513c36b831a94a71bbc27f821b09f613c46558507014a1b6c36e8c451586) (q (ReplayFast.packedGroup 6 0x7422c845505ae5bd4311864e85af1ed427f86ad00c60b5a00ec0a3003a5bd42a092a11eaa297200ec2fd003a0e9414f8a6e94f34eec26b4a7581460fd20ecc0a309fe07647ae8c8f13ae620c03b80b727de31aa311d3bb0c450b5e07382d68c9f513c1b8864e85730e9c15c4623814613fc07385770abe188a327c64f048e5362536d6291a3503de05180f69347425c93a84b3251d041eb228d6281f3028c02180bb01f2041c4d14a11942230141318da494af14b426b4a478b4a359a3fcc7f92cf5102620492c8942309941358bfc8c474b0c311912293d331ccbd98c6a93bf0e84094825693af3d846b24435ae52358a218c431087a3542217c53d0a76152c53e414b948e10bc0a58434937b2b845a842438dee090c19a498989a6106a4a4ca7b1acd1f8e3ef8cf115a11f863f08b10853b190c14e47e18f3e2a243ef47cf9d06513a3d9c805101a1f823bcc3af2096527a3b3cca906351be631c8c168cef18bcbf18e768c9f13fc5f887108c4b193c254462394fe4afa2e4d8891b7d16e604698aa8abf2cf47a28a788a2b4d6c9d944759c7a0afc76341c18c6a0702204c2eb23f50ef6bb1974685af5fdc16b431f8d26439c2598ec686330f3c1de8d4885af566c204409d813a048c2098af884e70c545914129813a104cb09906281a7369ca008dba8147043408480a302aa034c2e6900081a7028c0aa8273025217240ba80451bb6513c17e80d708ea00740e989e9053e034cbb941298146055409493dd2b7904a6051815504e6376c2e684f32e5656f4534837f0251034e2dc84f32e56034c5888a5485730c6419a424d9006202c55094ec837761a40dd92a90c564a9a0ddc6230c4a4aaa0cdc35706d241c20b8cc7b03350566390893681f730d492987c1182503562b381770375028e08480a281a7642425140a38146056400a8171049e034c06a89d701f64ffa0b8c10d02e2028c00b419b9da63daa0b8c10d04e605c452b85730ace0564051819b02b64ffc12684f32a35093627f8679049a120c5938ad705f21b42126c4ff0cf2009a0cdc27302e2295c2b985710ace056405184ff0cf2274c0cd907f1e8a48cc8ae910724ca07b417c8ce882e3028c9ee852d02b214bc0ad85730ae2159c0b880a327ba13fc2b986790a5e091c07384f3037e0b5c12641718fce274c644817082b3043405182b902b105c627f8679063d0566051851502b64ffc27f801709e6159ca8d944f05fa00742af84cf0ae619e40ac80e7008a2b7c05084c90cee1cbc23083f902e119de0ad853b2c5e1f3a2afc15b002e135c588852b08c201140fe89de8a2b056428a819b8146005c0cd90288a2b028c00b85730ace09ccc2e84ff0cf2109418f44218d26439c2578a8a82b3028c0ac857130f107660ec906488330ac48e041d98ece19da0acc10d01464eb42b984ff0cf2028c9ee93ad0ae6159c0ac815b0492091c212831f00460764a27424d8cca2c9c56b81b904990c7e27f89d319d65fcc107d47f090506e624183630d31028e08684fd0145052e6a8843118d5028e051815b037206640d6814b289e2d2423a85270a2613fc27984d7208a647a0a5c0a302b605640a581b9033206b413984ff289e2d2406b84750a52149c28984210fce0c7c3568949041e1f8cbb5431f814606640d6815b02b2052c0dc8515289e0bf400e8b490a5218e44e3827301ae149c21084ff0e2257e423a827309e6135c03180db0abd0b6e1ad8d7085af513c17e801d08ea13fc16d41dd8c925fb20dcc0a303720b5c27f86790046513cad181dd0efa24dc05181b905ae13fc33c81ad0046513cad181dd02b60ee464487b283bb066423a815b08ca116c3d381dd0bc2275c18a977285b71ab404e8f8085af028c0d690af0373028c0cc84ff01fa513cad1847502e60c4404e81b9208a10643d641b98146056c0cc944f08ea03f40b98ae305fa00740d681b905ae13cc25142d78c0a183c7c7976b18f63b4c72041b98146056c0cc944f08ea03f40b982fd003a02744eb83ef09e6128c7a08611082623820b9d47f0636364cbb44171964e2c0c0198e6b0cca2c9c5568ad6814709cc18f81b92b2213fc279951b014661ec85740a384e60c7c02281b902e205d44c480151422028c05084d70b6a167458884fd291e639cac884ff07de513c35682db06220b5c3bc8b630c921be453a87ad2fd9028e50881b902e605c4a4795911aa6028c2678e64931311943858a9f07dd102656b8b2729d6199218fc02309fe0ee42b98571063e513c1f2856720fe3d140d0847530f60d3c0c284f308122624295872f1d36150c6e098890c0243bc2d28c6a93130e3420b8f452b4604a449b8dc10a3e210c3008fdd109a1a6430ac7c315ad102627984ff077215cc2b8831f289e0f942b3907f1e8a068423a82fd30f60d3c1bf81290b96133c230840d1d8e4cac4c441298a76135c04fc129013d076622d840d03b207742048d9929b10c7e27f85730cf22c6429584f3034215c42b383b904e6568c18f944f08ea035c02284d701b6164430a8a6d0de6048c83189bd03c23034c8f4a6d808a3d0453684a527763af47c18f2e8c2b164422d840d08123d0430a442f885e10d258cc0fd09fe15cc33c81a10ae2159c1dc80e720da172c2678a5519123c8cbf68f45183a504c58c506d84e6568c4c084f30ace14ec092809f09ad) (ReplayFast.packedGroup 6 0x82c0b0884f03020fc21f9d5a3078e025404981a709a2148c06e861d07e6006404a8093065213ec27881b70aee09e455d8b5f134e4ba424143f381720f1e4c695a3004654240a681ff041628a40aa816100862d1c26880dd0c3a0ca41f981b681bb1594ad180230086037436d9639078e00642838b470fd10f1ead987e884af169429b40dd8a5a15cc2f396311c9a082ca7881ff2b4618742978023008618e4274825713e22b1c1e38cbb0d22037464743c78046025c0148a2916c5095e2f3852d0ae63934b18820b29e2010c1e385e70ae6393410581ff2b46008c0218257017224cc53444e98ae6393410581ff0aca568c0118043168e013ca3f84e9012e024c43d45e78aca15bc2b995a30a5e010c0b08acf010a542428380930c72261c5638cbb02e6179c312498787ce261a65dc02313e22b1c2768691191f3f9cb1c4c89907a1e32622cb91293d2b766228328838b00dc0e2408f8076023a10ed015195208720afc15f15ba36ac6a384291b412b763da8d3b086e110c6ce49e180462b72238c1d52b7a2784051826d03aa11c401f881e98f70c3ca2749e18ae6008c4e24673804619cc4f04c79857e3bca63bcec7151612b487346c386221b0a63ac0a307ed25a605184ff12d22f6a639c34f1d322afa637c1eb157d31b65e5983e963f33fc66249699a12341c58f8d009083028c4b488410651060e0c189fc98d720bc1ee966c986f20b403a94b4942b28542ac49c582aa2714c694ab983da009242dc54b2b652166319802f06c60af4145427b821a614a0a3c2b11e6102c605891a5028e0acc15a9071141e489a0a3c147112a23ec51d9218828f09ec0a390fa84f709ec128922684f748640a390fb021212b4259921d244641c402c978310b606d442c414784f6051a42cc4f9240d09ee17b9228828f183490c412d80ae1882058c12d244e02c45079070816302c487d8c37025a1b6c91340b1825a02c4913412d825a41c42599218825b18a4a27830d23aa0c4c17e8f5324520bac0a3812d21f64c04981888d12ce39dc33395be825b015c13d803f1b160404738819d035e22a40968f0904ad051e9148057289e0c348ea82fd240e4d4401f804121f6453c1b0899e81ef03dc72640e78146051c61940b181ce48a417b802f061a2ae48ea88ab2606022c42e888d016201d473b40e7ab5648a401780e705ee31ac05888592606513c55cc2fd061a2ae2635c08d0116487c51591d495734c048ea48a995724dd242dd3c7229d10e604588a910b64d5cafe80b508723aba634c2111baa437a633c03f2cae29344aa881e927b00fcb2b893d0126201c9ba4be99a2e08540d28199159911165f4844b088a33625f4cc4f087e315251bcd391a8e35045bd8a3717d131963cc84393241316667a988919f1080e3f3820325b24132626c7a72d512d4679e822493430f5c69f8b8f16f634f45a889a0981b40546064c1d8b22134410f4c178d221c62609c03f0206207a606cd45043d2ff67a7936897e313bc269494192824da25e0cac70fbd2d8e0db832896bf06fcaf84757806a1d5c18e4b5196f601d46604b49a35e0afc6f24b23887a10ec0124b1981460fb20a8c10d002d01ee020815100f527a613492ec8ecf09240ea876682a3065c0a84877844e5614a9347d18fce54bcc3843cf81460ca2012c0251782028c1948c4d079e31ac43b80251782028c5af89e918e620d44e184f118d90f3e63587d1004a2f041dc83c3079e319c6328b1907ba31da58cc7472b063b3cca349e998d621dc0128bc101462d7c43484f518f23554636497b80ce005a3e8c025178215c43e88c7290ef00945e080a316462d7a3e8cc6b0fa2319c0128bc101462d7c134887718f238544ab88f112f631323e8c0251782028c5af826910ee31e470a895711e2179458c8c770e8e1f444f44b1998d600945e080a316be09a443b8c791c2a255c4788b1890ef31ac5a48c4d31120f7443b8c76969331346338c6b07866222519c8f526d121de3a3802517820fa4a1947d198d600945e080a316be31e40b887d1165e31a2012c02510ee31ca05bc827016e28ca4cdc951046a514a43bcc4d1eca31aa05bc2352a6d009605b8b5f18d60094637816b189a0f6ca98899b10ee31d4432876116c502de6358263004a31bc27f8c75189a0f6c05b88eb10ea10760b597ae804b009427e8b5e804b06145a48c7709f601cc2778c7518da31aca1c8025092a5ccc20e4b4996a22d245af4b6389ea31b25a8c4ff18ea198c63583df19752d266358b3584c201cc41783df30fa61d2591c0751899138e064936109c6218258cd8e118992b7e41688271b0d20ae41588312de120ae693882b1a510fce7bf83f295a339fc87f4449aa5e1122169c68105a52ab686182eb219d2a866dd83d1188529fe05184ff2f75261e13c898694fb29f462e8d2b1a32144c80e4a7d94fa16942d08d1d0a26349253ecc5918c6144c4434a7ba5ee03ba53ac083002d27be2d7851313de17d440596ec93570cd41d189aa863b00d4144427d84fa24c417182e1063a2642537c59d2821193e2e882248c4706d4a1b407f8026006c03f45418a963bd216bc0731eb9076659a8ce6820f041c6be401d821229d400e84fd07720e3419d9799126e13fc2af910901460764c86401d89e613f41a783b909fe0dc453a8109289e03f4087855f008a)))) (q (q (ReplayFast.packedGroup 6 0x568c8294c39ab4641025efd5a321bd1a1ead18686968b568c827410bab46042a5a1d5a31ae52aeead18aba8fb7568c3ed4b29ab463212583d5a316892bb6ad18b4295c3568c61c4ab5ab462ad2559d5a3160d29e6ad18b28947f568c5764a29ab462b822abd5a30aad26d6ad18a289303568c51f4105ab4604120fad5a303e9013ead1804e8e4f568c3934963ab4626d2328d5a30ca11a86ad186a09273568c4c0489dab4624e243ed5a329d12146ad1887c909f568c428484dab46213a37ad5a30de91bb6ad186ec903f568c4264807ab46207a3d7d5a312c51e4ead188068def568c3c94689ab461bda092d5a30249197ead1865e8c13568c304411bab46046a19ad5a3066919be0e4889c8c9b54cc289980c8bbb2f7c6fa84291c0d15d61a8836122964514256914686df0d8c09c4081ab46135c21085910c9602021a1d01514f1094e13094c4824f049c9f041bd98ce6164a0283e90146094c55980cf0cde1dec3ba81bd2b4601fc1a588511dce0502129c25307d21d1c05183431fa20ca21a1d8590e8e028c01193e90ae9094ea02834306de61641f480230e4a15cc337864d0bba187c4e3868929be094c9d6466f8ae60fa43a380a30cdd1776ad1864d0f5e17722bac57506510dbe1f4874706de11c4a198ece86df319c1b7845c992b11c422e4c6798ce651a644c2a1289d263664a898c98cf50141bc8ab38e8e0fa405183290ae63222548c2631b61263601289499ede252230ac6990c2a009a2f0d5a30bc11eae40587aa8ff35f1433187f8926718a46794915ab4609b455945458aca1d14a99427784ee151233bd5a318cd195ead180a30362207a2a0c2f9273513ae8b180798a8245b403c84ad22c9121e45d930080f3361c81b84eb090e45bc32b967513e2614c03198c505fa459c01f84d9227201e448a45419b0e283c81b44eb9b0e40dc275916d225e45a431198f722a21dec1588d4689d744bc8b782b509d644e41758c3a89d7361c81b84ad22ca45a489782b5090e15043628ceb22d624ccad18059090e45bc00a84e509d6459c33b898c8a83568c256916522d2361c81b8059225e0ad432d848722de00542a084e509d6459c33f9005131b431c01f80972f063fd455a45419b0e40dc765848722de57dcb1585411522459c33f9005131a431a548c4cf1521361e6c384b322d9361e36d8487065135c617595be9ab31c343f54ceb890e45bc2f884d50a06431c26c84cf1cee459c721888c890f0424863810d206e458c8b782f719d6454415e84869aa736b46534d47a2c62afc52e48b789e622da635cc6b05e60bdc9484c6ba2560bd48884c2f8cd231aa607c56531b12a6e54d8c0f185d34fe3e194769a77045409d44878c6a00f414484871129349612481d703e934769da97188f231e4c3c848b9917244b240bc8171f552f8e27f80a317c5007627f86790039346e47e8492805b00cc0164d17a11e42e43e190b68bf31f0c2fc95d9023933fe26b84f109a500b6016803b204933e6133873d18d533a608698531e51121e01b8ce8815f121c0574ceb896645b4407916899d323ec249407980f20bbc17c90c294634e3c34a8825284d0ce65188338895733a4255943e99d30bd417b90228d7b4d3c0f386bd1dd13396678900695cb256c3f24a43873e290a190c32115c919de31786768d871a2436140f9ab4603e25f4d5a317d1335e0518e8681ff568c07f4ccd80b663b24f7c56313dd136e7ca85e509b520464088d589977010c05f8a098416568c50440f7ab4603da647c26b0bca4cc40518f56962f2c5c29e4c398ae6335a032c01500c9084e1058212968f010c5a346d398721b4a566d5a3159914262848f5098c72f540518b6c96c7187c2638cae96bf06fca8c40d582aa03524cdc99b2aa5221e70f85a5193d11166668ac31cf6221c80e8c5c887b11146868ce5087a318a0f8c1f11f3e44140f6915a95ff5acc6d1430591660c12567c80b10065ce22aec55d0ab6194c253418b84c610f4c0d818a952709b450342d785ae195242dc57301051fa6a31985a8b0b56a42c2414982924faa308c5cd1591126e005813c82570e2c0fe812a8273463c09c87e9159e410c5498611057a0b048b095f3232904e657f918722fa2b3c8218611096612bc8ca91850c962d7c868813918760af433c86752cbe458209cc61109aa4644325966b232e45f477282eb05ea44fc8b88097084e1b5424d86072806405486f84070a0e02c442d813923112d7e8cb8acf208645f417b880f22c20af461d4aff959e410c8cb917d095e4614c7d9133056613444c390d0959f2b3c8688103007e283c8ca917d30a612b48c24acf821a2a4c5079195057e52148b04a93a32e0bdc61d917c93e31394afb4933ac56158c2814677811a39dc549867f05ee1d5c2d1867690f718a448b9305112e259c3df866726dd184643d90430db618448ca487b926621ec8c24933a2fa13fc49990d1131b00fcc2949339266465c4c3c2f7187524ce5079195057e4584311918e90f745f450784ad23291fa608490d08c3b015c9a845e18d42178400b4611896645f22f3c61100462bfcabd870d069514de3908b1689d317042bb43f38f2e167ca1043c78492090410f41a7844a00920b9d47f1b2661840b940dd89a20374ad183c7012a024c0d3898d0aee0fcc2748279109e06041fa44e9ab46) (q (ReplayFast.packedGroup 6 0x13c47168a41086618dc0bf864b142910ce2ea85db09e201a429482510bae38b4ac28df309922904297932f1bb213fc5d780230d8a026403e8fff0c5a4ecc47b935726ce10cc5908817185a010403993bb1ccd10ce03485db0baa5b1c392872b1b5e38d42198e3686cb176c2eb85d90baa38e427a8e22813301f42808faf01320d947d940999f66169c01180988b4f1b6c034863713d63bec33c864b1f32281c482889700d21df47ad82f705624ab204cc6db00d218dc338877b0efa1dd43b48687013114062808fb28b13200432645018a023ea403e80690bae17542c489430b5207bc764852f1f49162603e8893113639cc7d28e77057e188c7ad45019f6601f426783659f3a176c25f930512ce245c44b885f0ffa08bc11c87f10c5e0bdc73b8a97285e4dba138c5b303ae09c410f435b8a5e01a2128c53100d101f6754806900fa14bc74a407d9d663a7c01d8069092623d449198b11d4e1484754406980d21dbc280825106b618c401888ad06ca01f49b4858911fa225c42c407d8a020d6c0348031115a01f4804458984a218c49b488f91286175c2ea86cb0b4e3dd43e28be91f210d96280835b00d200c4456825106ca243c25789230b1262e42688913266e18ac7f988fd0e6e225c78d82b31531243e1ad8069006209443188a328b1309447e286cb1f9d0d961288ed90d963b821adc25106b63a7c7d9850106c901a6280835b04a201a474f8fb306cb3ea4c5784d11f39051e02a8053141101a6487850100d2402401e807d8b1213447ef4069921e09444a0803b0d963a347ff825100761b2c3b7807d201e04b478d812f0c62188c7ba80691f9e281c4828897028d01a628080690a7501f601f825100761b2c01184ad1ffe3f3c02c807d030a067c0da81b1109a3dd4014836514792506487825112823b84746812d05aa3c6c7ba82b106c629724a0c251007a1b2a487c501007a22b23b7c90f02120d6c3b7490f8a020d6c48789408d9718c4365490f8062243a4a0c1091d3d244e128863126d223e44a18589316e3fac7ef8fc5013e3fe2487c109115b0944318835b1d663ab4365c941316d18ae7ff8ed51fb600ec2c4cbc9316914061ad825109aa133c7598e9f1d4a62d44899305125223d499b8e95317262f21adc251115a18ac487803728564da436588f9128662dc1ad8fd7099e3faa1adc90f04a222b431586cb130a0d6c26785271da10d6e01b862b26d223e44a198b711fa225c47a930326e214041a7835b1f123d2c996858907f257f4799498584a222b448780370c564da447e88972c3125ae7238bb5285e347a4a2c5672d59243e4878f9d115a09444a28fa127a6133c7d44945899e3ea43e098b7128e250c4a2889712d626149b88501176613741a78f7d1e56162479f490f84a222b42ed84bf1226250cc5b8fa9097202942eb85d5162217342da85c11c9632cc71684f109e6243c6bb4a078bb61764b5f490f8d2a02ac5dc48ad9f6622b47ff409f8a9613942528e25013e17cc02748ad806e094431888ad1fe657acc5c48adb18609442eb85d5319223e44a185a903de148c770489b85ee226a3c0c5131c491dbe0868e588d97536c25e44bb857e0af47444251a02e12ec7db8251095e3f4a128c2511d6a0bdc25d802f0bb61b2c7f284bf264e245c03a98c68d9712ec7db82511d6a0bdcc7d8f21056630ea128c6cb04a2404a365cfb7096612ee7488fb709763ad417b90030c46312c7bc81390c8b0d8499544bb897613447f244bb807e040c2ed85d70bb219fc25d890f1202614c3108fd3008e015c24f86451e41174e0e68d6084a701cc12994bb0319050e374911917c9019608683b902865fcc084806501462fac5fd8ea08287019408480a309fe2fac0a186ad25d610820a1c3b9002e04240518065134e1e043bd876f289e2fac45686cb1d460c440a19821070e1a5422c85d280cb0194a27829f04de042401180a309fe3a0c2e68161008a281a741c6ad07723a8c7754065821209bc05184ff07725aec279801701fa13f40df85770b9a170cad094f900ca0584bf98eeb028232142038ea2982b1c2464248ad814613fc45680a309fe0f6c1e18c148eef1d6477687769cff099cc2f4207807e081c4034e7185ea0b9cb5a4aef95de1122726c04f0949064e0398261129e254443a8865032608d41294e438a0a37ea617c267185d390602796149c2b174480849b5936a29e26fac4ff0cf11b3e34a86ce9bcb18bca394c17855e305a6eac315064931c663887e69b630bdc5564dad908e41826d0d18d05ee432a50fca1f02720d640584a1f86b6287a638cc710fbd36764fe952e98f3342cc448d289047361c41144199de631e420c4d9985620afc8e74d8785620afc86e4d25ab46349200ed5a300391e46ad18790956f568c55b4975ab4625d2339d5a30ce514dead185368307568c0c14c03ab46300a454d5a3115124f6ad1893c9ae7568c7874c69ab4631a24fed5a313f9304ead18c12942b568c50a4449ab4611224d5d5a313551896ad1862493bf568c4ef4d47ab4643a215cd5a305710276ad1809c8253568c09449bdab4626f2121d5a3048533cead18f3484e7568c1394cebab463c0a3d6d5a30f59050ead18142968f568c5a34b21ab462c82355d5a30d552c5ead18b16958b568c5624753ab461d4a642d5a320c5048ead1812298cf) (ReplayFast.packedGroup 6 0x130c18c85ab0d661c62261c0e5097a30cc13f86f306f20d2420384d109910abe3ec87d504fe0abc1d586870e3112f6379837901ca30cc1a543478c6e1bdc33a42ab855e0aaa18ac6b9098a11ca072c0e509a212f422b80e527761bcc22c834b00420d1c06787dd0b2a2d4412084e706320eac56e40e5897a116422b87d90faa03944d583290de609fc7dd40e58de612f422c8457068e0d2c0bc801b0042130c5ef84f506320ed418a831709e2039227ac4bd08ae1bcc22c834b00420d1c0bc84c317be0b7413f84c98e562e4216ec30f05b9130e25e8457019e1bcc22c87dd0696004c00d827f15260d1c0bc872b09860eac19487bb036d130e379827f06320ed44d48dd4897b1cac19488390b9e313425e984b2b8912f62e78329107231340678ac9327a1bcc13f94ed15ca1c842618c8504da0fdc25e44c386ea12f664483b485bf0c4416f407b80f6513a000c0010a2112ee0009308893f0004a8343d780021ffa1ddc00112bd0d6e000895886331f643ea833485132cd46b0427184da27f413e42518f4e30c211cc7a72e1d015602a93ea845f3bac1eb822f037a0c6466383bb198508be6608d3d1dd60f5c1e181bd1a7108165638b44820715dc53a4099941a08cc805409597be1182049c0bd0172084401481250a7501f606e838c80d308146344001800201f432580690c6e19d436d807c800300047e0806906b600047e08f9900d228ec47a89233162127a03ec06900fa3e942978ec901263e8404c98b080fb01f404a84b31ff50256034852f012a3b7408185211fdd040ec58892904a10256259807d80d20254117807d1d0214bc72e8a3b11ea248cc5885211cf901f6138807d00023f040819484845f0254000807d00d2175c1178f6d1cda3d7c02c84d11e3e3d8c76185211eea3d9c60898b0845f02541448627047212ec52d822e86cb23ec51d422f9d0201a4798822e84730254144862700fa0d9408182bf0472245c44b95c31e620d7c76a893d1f0908e603e84d104710d96000806904e20d9424fc52f1d990d96144800104e201a427c888d124662c41adc5211f790a26000807d1f96579c7444095800201f47d28e731f32040c02c8253012a3c7c0da89171d923d6c44b84f91f5d09c6af3807c81330264493425380b25e0a04cc911012900060008fa500fa134400080991206244411ccfff316a3f6a04cc001095e281c04c417f805e0acc144400180d21484000807d00d23e842568fef2af23fcc7828a0712062444c5a84d11fad027e3bd98f6812b01f42688fb3316a3e72049c52100d1001604980951805000600280691f4a00042978ec8800300147d298b1125624944388901140e3bec2ed85d902fe3ebc04f84b10c820614739849f036a00041b08f5a82ff55e4034409f940e3bec03e8faf0962362c7394005800a23d447f8923095e281cc58817e800b175c2ec809f0a1a142c00285fb26d108be2978e5c813f249448084af140e027c0bfc099095a281c034817f045e55e42978eba845f01f476e8a271e2505fe257835b1cb9027e4928901140e12bc03484ad0132027c74495791cc5027e01d89251202281c03e812d09263c6a04cc07d1d0204b4785407d8472133c0bf809f1daa08bc04f8099086605fc117809904e213bc04f807d0bb617641b28ca4813308bc129809f047201f45f8809906cb07bc7fc4099813201f49d988f91286175c2ea85a903ce3cca129cfff013f01f404c85d70baa130c129836503de16a449f8943124623e4c5893b304723f3c04f8ff286cb08bc11c817f01323b3427284c91cba12cc76e85630a35094e03e809902fe01a41b282531dba3b849d984bd11e9094e03e80990bae175412944c9845e08e427285632c55130e0bf8ed9013201f403485211fd662c449488f92766402225ec8ff140e55e475d4365895a026211cc07d047212f498288f51476026211cc23902fe026403e85d70baa3f7c768825383de16a44a1825191f228ea11cc5c1045f175c2ea8239045e32cc2ed8e2d00fa13cc5da80ab1aed08e62da823909fe08bc03e85db0baa13c46a9423984a2094c117807d0bb617546538e3304720bc43c083651c01094e12985db0baa13cc6b543658bb617541178ca70fee5614a798df284a7140c128c4c309ad08e60bf807d1dc207bc804422f8b9a094427984f10ffa175c11782390fe2175426b84c312d5094612885d70baa176c7168e2502fe01a437f87fb045e133c1129715084a30b470085130a6a159471a83df2bc909462eb85d50bb638b40eb8e250b7a63420bfc06902fe294211bc0632be105fe128812f00d21bfc2eb822f0fe21754294852f02fe094c9978365046e139460789450ab2156c40582470b2e377c7248f11187908de12880690a5214bc0bf812f04a60d942ed85d51c664cbc6ec85031c02176c2ea80a3185a0f1411b801e86cb176c2eb836509ca10cc7178dff09fa2eb426485f5286a08fc6159907166a38c2264c7fd0bb6175c11c8803107e4ed471889ed185510ce4f788030b110d962ac8b9d0ab5094e1b285db045e08dc11c85d909de13f47138bab1bfa10cca1a8253185110ce2ec85db0bae388cac28df10ffa200441d883f2ac238ac7148ca5085a26da1b2c5d70bb2175471284c31c7105fe0bf836509f6130c712417f89f6008c034852f0a5209442ed85d70baa))) (q (ReplayFast.packedGroup 6 0x1f24aa59625196a012421a411f86765e644c64107845e3cba07dc80d0d460d3c07a842525a61ecc55f88e12a9605c207ac10d0cb613fc07a97d52f66358c7518d0881eb028c27f8fe91c7a1b047ae810713763582049d3e90146024c998880f09fe186c08480fd021e20344028813021a13cc3618e15029a03d410c82011302047c1d88377037a38f407d8600837b1084117411f8236058477e40f59026047c64080f51e85053627f8140823f32041da40f58b622952049c0a32662203c27f861b0212043c9f497b52662171c4098a11157e4b446f786d5023e0ed40be814c809300949988d691ac22fcca268c9100920f141e885430772352c7fe8d4080fb29ecb7c406191e20f5a02fc07d0126018436d814300bd01f603e8093825a1b5c01f805f09fe024c03f8ff6812720f427f827f012e00fc011808300fe31ec4988cd708e209c43f58c390ed62a7202fc4d500c220f427f80230dae017c01f8083149a188405f893113ba014c1368cbb1e86349429d405f80be01f607a81b680bf1b6c03084d509a213ec36b805f0c1620f40de863900fa024c51490ae80fb20f427f80230c721f8c1f383eb069e513c30583b90d8a379c56e87890cb2092412082a500fa2fa423080bd15521bd430f867d05762b5c34c82d7160618041ca87c10076426a152c689069a503c61941bd80c2135426886db289e1b5c02f860b107a008c31c87e3037a0c846f3865908ba0a92190c0230d12187c04982d9135506f641e80230c721f8ca27860b037a11741a082d913ca19620dec83d004618e43f1944f037a0924187841b054906f641e84ff0c72182c56e8093102a28a41f68cd70a79024e011880b0f561faa02fc06109aa134427d86db0dae20f427f80230c72513c189830d1bce0cd402f81bd1cea0e941f38aa5187e0ecc152405f907a1b6c31c84d109aa13ec27f86d7289e0c346f38789066a0c4c53483eb00be01f4190856514b1017e0118be90766017c0498c3310350ece5ef8c3304f23d0c426841118b6078a152c15f004d050e3bf90ae81eb1b6c36b86dd00c2135426884ff01ea1e3c5638205001e006400d80bf01ba166458b40f58e520a940a180f50c420f320a1c057002e15cc394801b151e015c02f814309050a96392872900461d1cb1185731b1610bc007801900360a941d98c3f03d510be07a83cd89060aec11742a98f162b1c3a382a885cb20bc73f4253905a1612034c89d07190186034857309aa13c427d825305ca006401183cd00c22d1c088406180d215941e6825300d21dfc26a84f109a213ec172806100c6128c217957b14d10f3612980690efe1e1c26a84f109a213ec172805d00c2006c00c883d07ce61dc40f9769079a2c5c3d2946b012a3ee21e6c4ff197501a6254872909e2018c27a872109aa134427d825305ca0174030801b003213fcaf3802300d2141c5a38bdf1cca5daca35815e80d313fc12995e709e2018c41e83cd00461c944d487210eda135427d82e500c2006c00c800f077212847d58c3f19e614a40f596f50a0e27140348a951f7e28da172d5e700c620f4a7384732c2a129c2528ab30c760b940bd883d0f121b1439487210eaa3d541dc90a30a0214a468e45019eaa5fdc29a85130a1a19ac2808965207a426447d8a648a1b4a84b4e8c3b1022090c54a4501896619ac8df90eb12c2012cbbb889907220a72129c4f100c613fc0db962104a658ac2b68500895313c4254450b8dae0cd2280d623323a06da27ac77d097b58840db44a98db6397a239c80b0e8a18921e6c6ed0de21ad4be043ada05a0bd481143a386e2214a1b9d37500aa4fac0298cba86df59a43b2402f805e5f821a0c02308ba1eacacb425794d6095c5db85a117790c5e1b0836e85bf18c49b442ad85be213c01082dd024509fe04b953484a31c7c38989c71661020633c87210fce0ca408684f3021e042421288370fbe09448228343010217da085d359148900ae3be83f680230de401580110fba0dca015c72b00561bcc1bc8319075a0e8c008969b04fe042c00b427f897a1f741bc80112efe101c015831907560eb41d18a75151a005cc95850d268d00aea27827f13b1004600883410de60de4b4d8315021e03f40f58f431a8e0eb418c8181014613fc30d84fd309e15da008c4bd01ca0d0437983792d361f743ec87b5055a135c0078011002600ac0f583cd09ea06f418b847306321d441d5874f0a4212a498e850b099a19f429788690a061b6c2868e3d13ae14040128669204d143663b822e8a17364c45b44f5a86e13d2280ce3d1876379492244f5855a14bc25e8044899717cc13c447390261b5c6ea948c862f33ac49c86d7062d0d0637983790692004c1568349062b043c07e8122855f15443a942ad8e561f643ea86f304fe0ab4157831510290abe13f86f3055e0c564d48328855f0de4072845b0fba12f426b87d9055a09fc3ea847309960c643a883a30de60de4b4d8521263a0c5426982af068228e4014832509f606dc2bb81b10cbd0ab625e87dd09ae1bcc1bc969b0fb21f5496e95c5069221dc203802109ce0c6432882ad099313c419442ad89ae0084273801b099a183c5738ae10ac60fc43dd8503055a06da262cbd1178a0f4c5e144bd897a1bcc1bc80e518660d242618407064a1f643ea835504fe1c644ec84d10d21130e25e87d904fe) (q (ReplayFast.packedGroup 6 0x31840628cd284bf334c2f285a7105634b42c28c6104be17bc4ab88f12b5e342a2d3c4ff16ee16146308cd30156169c691866f1a15169e27f8b770b0a318466980ab09e2344c6d4886511da20e43d285bb0fca10944578d0a8b0b342c669858501b234c22ccc31105c61e8c19a45859a161794669859906522984bd98cfd084a16122ccc0a3010231e22cbc4fb1a510316226825f0b4a1a5436787f5324101b603680c530e916563a285b68b131104bd94585aa7e13fc0728f688ab707bc0bc43ad875a0bdc17990948ab31cbc0b08459071901e61b0835f00f1039e05c8a9d04da07fc0738672828f00fc13f8fb1028e00a229bd68320ba301c1e98c48860b0c1443042ab97a20f4465042738faa1f6453c8273055514d65a595a08a37159450d4515821a216a0cbc7430cda434a02ac19700a9007e00f8d608a2300e401841bd9166235c0de450d9fe21ba2280c74713c5006600c800f12aa0404b2b865e89eb20dc29b44ddaa06253a0c8c827069e064411784dc83230d3c11785e509ea195413296d7129e21d4c4082ed004a1ed40c285011e5a0642280c0bb069e04bc2e683ca89eb1b34271cd6309fe2dfa26ec1932ae512f66a596451a9112be41489a53115069e19a8b43055d046e097859d03de069a014c01527be025c0ff820b156200a4382830f023512a63118f24894f1b8454c44a187d250da24ec4eb06c247fa24cd10105ea444a247c4eb05ea464a0edc1db160111ce01e849288e3192cb35446d8c223052235cdaf12fe36ea234cc8f0ac23272191c97b20fa11a402b8621093225ec83e8469021a11ac191830d091e477417e925f13d6497491f8635007a440c9809303111a259c3df86671ae111ae23486db09e2018c9a3446988d225ec83e8a0f235a48fc306889511f600f4249925e88d325ec83e8a0f235a38ec91f925f0212123c17a922f1f6200c452e834f002629c2219c10901b910be100820d1e85106e2d78432882309b40aa8dda881705dc2b394dc87af53e49e743cd906e1e7a1e5caab04490ef66d88aad05d244f21dad89b313d0ece080872687631a84a724387adfa269a1a4c78510850d161a286fb06910d1e19a840b109d0d061d28710867b0bac64d4321958657b20bfc717079605fa16fcb1f2bf63312145cdd71ac909c6236846908d6371a0f8c8b5110905fe5bb8ba707862e5a0bcce852b7d047631782f70ead00c68a9915f023a0d04018915d096609c408e817f206a0434018915d0cfe12b48aa808302f212fc26c80632c5622e413a9349200905e601b887a80631b6c2489035006204740bc817f899e455a0bcd1510cfe05e408e852b22b105e609c81791a7d047608e817f22aa0a2c0f8903527ca135a0f8c28b023a4314138803103e10a2e0bf9155023a43148a982710516047426b428bb1f622e461d417f823a43148a9827122be12b48ae915931ee1dec0bf427185ee457a0f8c1f1034d03c69b380f12601047608e810922b2454c04f915d04e20e1c81a4271a2ba00fcc2984ad22a904768a9803d22b6457c09c87c105be23f447c88f7112e25c49ab938109ba29148a89141226e101c19095b92b860474186875531ee22e20bfc179265500c68af83b122a612bc8aa86350062124c47e889704e24cac0bf8347225a631489b427185d644dc36d9153095e45648aa864b2cd609c417d8d9d0d425a7ca018d451e8509c68a9915f095e45548ac8ce1225a0acc1d880310be6043c13884d909ca455c51d91530c6a23d447e9305112e12fc145833d21890ec636d8067002e1dec33c43878966454a1a6c62f02fd0d1e09c915305d600f450f832b147623f447b885f26ae29143e0915b0d7a0d0626a90c4867b454c19091370d020bac0488a3b11ea4c0c45d82d086432afc50f834f002505e68a981390c662afc50f82f702f244dc20393bb22ae4ecc046867f11ee07149ab81e50d3e1ed46394179a2a60bdc09c8633157e1a0428a834f0f6a079c9a781e50939004e2039015012e337430b82dd06965a6c642801302f204145164309992a1192152c31713b509c62818063097909866b78bef07be356a10cc3d91c090626011871d0e6226a20aecf7b1df102060ae85d10e420ee441b8bc10312019427f98650101062641b87df1782008c4f3832882bb0ee40c48be50ba211640ae94ed04320cf405c979a8433003c00c8eb913c506261dc8189181106f60e382c9061105360b5826100e6138a0a0c9e70d41047e41794f6820f20bc0648e7e81f708f4cb940f5a36a499a049cab5286d01264a5895111ae2194ac78402805713f432384ff009200ac08498390d863c544068805021a028cc7b9045068e005c77183b90d823d7430080771a2d00ae0248425021213fc351865b014603d41dc98f7289e60e4188802b07ce5f5ca4980930d823d743008825137601dc81d8d6081eb01240a8402b89fe1b0c9f480fd021e2034051802b1632050440c83a1048e565c70a89ce812735f4bd98d62809313fcc1c8109101e13f404983bd27d213fc361861b0d46043432d80a305fa050407d8049084a03d40838ea31c7a10840df8cef2faa3be2083c4251026028c2fb9821020e2fac03283b106762ce2083c783133e234a024c4ff0282186c086865b0f663af408380490bee3d24a1f91d7133e43f2024c387101a1a8c05184ff023e) (ReplayFast.packedGroup 6 0x174c6b2400187ca0fac1dc8155108209b40518001120e1674006806d16e62e945c98ba70cd21ce44ca895306d501b6006815504da0004483859d2aa2029405181d507ca0fac1dc884100da02546e7873d1a0e01d433483b901de218c4c78c8706de35ec70b4095905a5be4129807d129e030403a892f131e1ebc67380b309620762036c2331c3201d430d8a7b0bd100360aa826d0002241c2ce9551014a07541f283eb077221040518dd7001a01b41198075012a03047f688291ca631ec4584095814621041dc83eb07ca00040ea815504da241c2ce8dd7001a01b41198075040e114c49c917280db099c0aa826d120e16746eb9551014a114c0ea88412ba223bc433806d19da01d461780eb0e7603043d78ddc80db099cae888eb131e233c417832d0dfe0e34195839b046a39fa006cbbb16ea2e54417866903f6262c4cb88cb11e21ee42408bbd04565b7c9e0400187ca0ee442080a3032a0004417800d00da23ac4c7988916ea2e5433481fa80db4d2c23d842917350036000819507ca0ee413395d111d6263c467892f311220bc420806d001a1cf40fd8c2f0cba316452f816d012a019c25894a10822346204ac73d04ce5744477886711d6233c3db893b01de08d406180a910920e72006c2672ba2239c46b88ef10ce62246e48ced085201d461787b701de1fcca374001832a0f941dc80a30002003467380751725003605188410e7a00345b98ba50cd220b4b3d80b30456262c46582b30739003639e8067108201d4683882d2ae659344a784b1125e10440ec4001832a0f941dc8155108209b405180951a0e2e946e786690e7a000416288a5113e228c43388cb132603bcbde876306de029419586ff08b25e547864001832a21041f280951b9e1cf468386691bd2028c5d283b902aa09b41478001065e05b40e78add043a038a000c841012a0f946e78d07161237a40518ba50002003404d82cb052a0a3c1dc81950cd20a0c142873d069e055442081e5030a08a433e95e11112072c43880a702760dbc22c848e8453028c1718ca9149a24e47aa421d86e225d430b821c801b210404a83e51b9e341c1488d8d032a19a46f480a3174a0ee40aa826d0dbe0cc4006897501c70b2c91081b520dd0036071800c8003210404a83e51b9e341c1488d8d051e0ee40518ba5032a0a0c1428de902aa364c56e8001001b003470041cf91a2232c433898b01de0dbc05284591bc5003606483310f3600340e780ef01e602941158de30736109446641cf90c2235c20082e708090036118822907363e5c9b040019082025414783e51b9e341c1488d8d1b2638040ca873d0cd22c246f48271077200340e581cf2bc2383c3ce86a90b7e59a4000400d9082025468383e51b9e37a41488d8d01460a3c56e81950cd2364c700873f0e7a2e9413883b9001a029c2e8836e814f26544c788e510ce12d407780a705e615a43ce8292801b092442083e51b9e341c1dc89d12cd2003470d4095832a0f941dc80a3105a0b245b98b9917262724334873d1db602ccb3d8b87132a262c115822912a6239446588d707360e741b584b7096a05b4198828f052a167431a803d092a0b341f08b9f092e2e840bb809515ba055405182491592274421294d3175102561f5834f02aa09b40f2818513fa0b8c5aa989710d604ec04a9180859320b41348c410ff20b240e68dcb09e23742164cd0909e234020cac3e507d60ee40aa8841014608cc1dd8e19174e374c6f6861b00ea0b241cc8865060a254414795730bd25b5c41085fb0b3a387422c89d129da065456481d30b320c6a1ccce19174e186c9b084c91c090c164208e1901462e9c4318865119e2544ab987ed0bf60e6419585588593363c7d389e9018e0b2418243bb84660ee4c4483bb1775100e0eb840a877737dc133842908f223bc4338761099238d2006c8411612028c5d281e50f3210dc14988a1001a0b12149c86311b651b4077400d85260a0c1428799086e1cf4467898f0ebe1c040b682cd0806237c46b88d910ce242c4ce83bb01de029c17b800d2bc21f3449589470d0616a4287858682db0cbc0b6839a85d71b0433489d6812b05540d081b51626189c17a82f705d613ac22c84530c5612cc80d8095206118ae866913b012b026c04a4627836a05541f28b0325d60ee44208627207e44c415986c08c4f12cc81782b50d81081e48382072aa11896a90948c8c3f009c1af84828c3709ac1348ba68c2358cc191460d99e21c32305c2f915711816890911c8bf720d47f045f59a6634dc2168d348be720e46ac45e784d230da2f2d91f131117761be837f0a75176e17a97c88237029408d4431888e10c2225c44b137d176632b94368baf36444a443cd8e861e4216ec7210799026e04d82dc805f00f401745d5820222a204ec249013904a612481288837158c20d45c78c0a179a2e0c02316c516f654f90508873303410e42ef85de10e22ddc813137916de6cc89c08293008c0a4418b87a2062a2d9c837178116be15a89328b5705d43bc45a78d7e23222cbc5dd0fdd08f60808676813b08f404e4129847a04a21d7c33b075d0d1e54783ab068d03d607a82bf1ddd161601882bf056244c212fd47f036d08ce12f823330c634a212fc5970467334c2c285e504be3a4c6988c610b4e34b427f8b77144654ac1198a131299169e12f8d310b0a))))) (q (q (q (ReplayFast.packedGroup 6 0xc4418698f7012a1b0482280eb0ece31fc7a1869508e230d218ac16109fa043427f809502121b04b3e869518fe116458241618212043418a806503ca13f405181611c7a0ecc0f3d08320ea079c810416182c209bc084955127765a3218ac16104de043427980bb2e5a280c2e6837f043e14f426b801d18ce647a153c4fd09fe035453f8e3c81d70a9c41b8723021e0c545998733158e03ac22c845507e229e430189b487e30424beb84ff07e10c56beb86a10f4e042427f831507e32af438843158aca196c08484fd021a028c27f947f0d5a0c542128459266213cc21080d5004a0fc47968d5b1aba358424b890887e313f4a2697b30bd50c5658e984a854f5f5c51483e70ee61c8c2b282a70fce14b41c6831528150a9e3d283e7106e5f5c39184ff06fa1f6c2ee8b170042006c7da8711054e035c08781f4879f13fc04a84fd084a0e6c1e785f687bf028c27f8a9b1c061fe470243d39c661a5471b43cf8d2a39ea1ddc38b03fa32c457b43b5830611221d9c0771eb90e7605184ff325e387c1f98e10873713f405184ff012a25a4bd98be11a22098cc2a43998aca005a1b7c0a309fe60b21b5c6630cce08ca198c331021213fc1b5867909fa157c211436b825e08ae27f80d5014613f400f822b05cd0ce671e8337881a4eea198c37d18e9007e27f80d51eba123400f432f82aa020208cc119066d051e0808146865b0df400a431799ee2dca182c4ff01aa32f42208e1e843308643ae42eb993a04dc6d242e793ae1fe46b0975f1f8e275a166c45f0c923ca2165c525319d0b2653b924c858b2bc41b083512299094e41b825285670f441df8c8a85572dac26283d905550a4e0848ebc8523309c5f680c517890a16507809f813e22f400b426b84ce09ac5c0422d8d4a0a0c11697d485071a9498384e084ef53b430441e783ce4162101c42f040501a603483ee84e3159c28e425399e21e3207bc2652fa9005600a80e301ed090679495f72ed508e60a587a702e10836194872100461b6c2e7937d207216ccc5488370472017c36b944f041a055435583ed04824e8c9dd8a5684831c8431c8aa6841b1c842e7820d0db64df481c85b3290a0ee43d087a3315220dc11c805f30ca2d4421c857304e1083639086db0b9e4df481c85b3290a0ee43f387a1315233c441b823900be1b5cc32823f048209b410683ed04a60edc670827184e23cbc1da869284e30ce45a7903284a7213c73480212a5e2b7211dc5cd043e51f4b954229971e298c660421d820209fa10dc1df02d9085675e816d999e2f54660819119a9054600a93de812b0ca4684821518be2f8c051821b02a208cc80c809502da09dc20d85631a5e34843a4932e8437349c10a98152f65085610a8d2f04de02ec2e6821b084a10b49de8cfa842b028cc3280810429086e27e97b31a4d05462b7821b02a102560c283f5046619e40b685630129086e27e83b9042b622469341119e3206ac08842078baa54d20fdcd3d171e611c6a041f78d1a086a0ecc1c10161073e2d5959c83830bdc80641638f764fac6b9816281634b1c0e092ab016244aca1b81ab036a04e493481cf31e63cc20e7d2c7286e06d493482bf039d02c631081d900ae474c02c92bd00a64b1ca1b8185036a2ad49348317056204e40e092ab1e62051444692c1113224841c8839301621bf42d8822683b3312c96341cf941e4b2a0e5c6110f1e08ca04ac0950a1a0c8a0c5c0a309fe308c64f81371b4d059e71e86c081d7172c0b340d5879e2fd40c583cf17ea03546ba84fd09de2e0c0a68d6c81ab03ac5fa80a3170603546be88410ad6009412d8869083636146bc81c90b46358c21a8829095e36f437f812f1ca903560758bf5039603542e5802501d62fd42b380d503b235e40e7870b025e1f9c21297bf270e23a44578d62839f073c06a87210e5e360c6a18d6307a6375a0ecc0eb17ea159c01197110a261d34b058533098e1c620e7c0eb17ea159c06a8023039600942d08d792e222904b33874d0e31072e248841081ab03ac5fa8d8501aa16742d2859f004a100c6bc40d581aa358c21a940081ab03541dc81ca81ab03ac5fa826d01a903ae075818b9ac633447b28d7c81d703ac6b195771b062cd427e8b8281d700940758d851ac610d40c58d4d078a5bac6be81cf290623a44c188ef121622042d187cb1bf6375c0fb86ff0a0a35f409785630a71062e0758d85004a358ca4188ef121606040ec8d830aca15140c541d981d636140128d63290623bc4a9823b07be35f42b1841b265e1d246bc41cf883635e20c5d32f1c8635e2075c0250316073c6b18d430e4620dc0ec8d7d01d6146c6bc83b913fd076613b8328839f360c0e78d7d04ee358c59a8b82839f360cb2e895711e261bc6b141cb9bae358a0c5c18b1afa00946b183d11646375c2d08d7901d658ec6c1418b804a096413b8d6317060f44591847900e623bc0c588672a1d0666a1b8016832b2cd45f0416d89fe2f8c5368d0881d715942ca40e3814606940cc8acc8187130c4e740b386f22e22054cb3f2b2d029e3568ebc812b269c1fa832280db116c3068464802b042405c8215002a2d1c0369129041607fc0aa83b3215d01b606e8215042e07fcac6400d8a320fc2000c3e507d60ee442080a300021b04175800d00da2e045c28e8f16f901b6c448d7f19f2352a006cb7f1a92) (ReplayFast.packedGroup 6 0xae015801d02e25eca015c01d02e2119400f83b909fa043405184ff0056177c70d8e1709e61a540df8d4f24e500ae00e8171014613f499884ff08de00ac0628c231c3e221c0c584f32cb60e6c17f83531c06253c6f581c31c2224bc2c583f0818b00ac00e801f014603141488dab07aa3432015c4ff0475007e27f802b003e03ac2ce814f02be058410d823b993e0dfc651421b89fe11bc00e81710146086c61182ed1c3d086e75b829082c313f427f82551c2d057e075859d003a007c0b884fd09fe23cc0af8255196d057e05184fd003e4cc400e817108f223bc44080eb0b3a23cc015825509fa028c27f8c431ca2112c2da8e46829f03ac2ce801d003e05c401584fd014613fc06a814f11e609520a7cd61029e359a075c4f3003a007c0b88465021200ac27e80a309ae03ac0af80251ac2359c2d2814e82bf043c07e8109003a028c58283ed0526028426985932776277c2c7858d083d03ae08484d709e6007400f846502be2c1400e8465052603ac815415f803e02b600e817109fe0354bd98254803f043c084801d04760424b468161097204bc27f815f01aa13cc05680fd0056007427e80a31eba180400f8191104a08d40b28d611ad653dc1418a551f85058626784f3015a13f408684ff02c256342c881d703a6647c273860f0f5a090415c802682c304bc05184fd02be03f400e8a5502ca007a0afc109005600742e684d70796057c96d81610212135c279810d1c7a028426985930a46005a0b0c24709e6043c084801d021a028ca2783f707da03ac3a381811c9a1084050840f08920c442f08a3f0f0a25720afc01d021e03f452a870927760a4a056c10f02120074053c42502be17349de402b8212098400e84ff0146058412c86a709fa043418a880f1bea1dc401587ad163203ac05380ad0d3a086c03b84aa862b007427f825902c213f408683310682398421283148683043c07e84f3021a2aec17b8ad48663007427f825902c213f41828315a5aa1a542e48daa860b05c40ea815e8573028c27f83490b760cd2130c01d04b213cc0b0810d021238f407e810f04c22b4c24182f90572091c52a8fcc8573043c07e84f3021a2aec00b4261960a11742068e410a2d096600e84fd0146284427f84f304b211ac6d2425989e6007427e80a3142213fcc448aff1b4d058600e84fd1e5d053e0c89764814f03f400e84ff14aa029c1db40eb821e03f400e80a307da0e844ef8a55052502b607e801d09fe29542078340812b31d400ec0950e5e0964056814f01d604341be801d04c20252075c09509fa043405184ff002e03ac33c857702c240644d385cb2d760dac670840882c313f404a810d002e03ac27f86790abe172c931414f812a096427e810d01460ae400b80eb0aee053c1bb8703134e0cc20a7c0950146167408682590572005c07584fd029e15dc27f867919e202b422a81610a765b0c2a5854f15da120c0518095021a005c07584ff0cf2269c59b8e6b14562c4215cc0950b3a0964086837d003a03ac29e40ad84b213cc15c809508aa0584086801701d602b215cc09504b204341be801d04c303ac3854259926e025208fc4f31c0502b605184fd266213fc06a802505ce09847cd96d70d4a255cbe288f11aae51a46b2409589fe0ae406a80ad09fa39440b08cb7089a028c62182591c2e20a497388eb10ea02541ed810d00ee107471f811f152237841f396f708c241ca08fc4fd014613fc621809500ee0f6c0b08cb704b2043472786790cd25e8c08f90810dfe04bc00e42b9815a058412ac4fd014613fc2a184f304aa0ae435283050cce43b44dd944d17990c1666786951a550ae61e98d6a84ab13cc27e854301464cc412a883325ce604447686a512f260ec688425589fa341c0518c2100ee13cc70086a50cce386c6b08c9d0a86043427f9095217e118401586790bc21e543d8983d146102b6182816104aa0f3ca95894b126a253c43a80c50b4a27dc27f839b1bd60c5404a844d104e556c6e8833b09e60e7434b82b91c22515c1a9947b0f2e37ec05280ad025e12e4c6d850509ae1bfc29c836f046e36d21b7c4ff09e6380c1b7810d0146382c27494bf092e0f9c29a88c520d50ae627f8255060a05841e780c50b4a27dc04a83152a56253c43a955b1ba213cc701892f073637ac05184fd2662209c0f083f106762dc43d887031b6a64c442182b887e313fc705816b0b6a137a1cec4ff012a0dbc086839d0b6a42f21e7c4ff01b2327c1bfc69506fd0c160b080a3079e0c141f88bd31eca328a1f8c161079e028c27e933104aa13fc23785ef12a2255c4bc88f12b5e199c50b86a509e6381a1e7c3211cf1095612a8cd51ace028c7b28bf884ab058401284ff01aa54ac2d2895711e2520c66384f31ab6199c12a439b98ca54ac4a693870b4a512c1788ce286ff028c27e933109e60dfc1cd80c52d66381a1cdd6b31ab50dfeb598c96860b13fc18297b31c3d0c5627e80a309fe14245e78c43294e308a0b0c39b06fe0c541dc816109fa13fc04a8c7f0d2a1b021cdc31508b20424327838131c50dfe1bf8459309a1cbc1bfc37f09e6058416f839a862b0c540849798862b028c18a808102c213cc1e7437f821209bc22981d52aa90c5618a8161021238f41bf43b38cb603dc27b8d6086ff13f4360431582c209bc27e810d09fe0c5407e944f002e)) (q (ReplayFast.packedGroup 6 0x3b1c04184ad29262a2c2b3947e80a71b6c08784ff007e020c0118a4d047a188409695e7126202fc533805313222b140898277203e0b7c17a85b6821f38f458284ff149a54bc36a86dd066a04dca27830f02be043c5678ae2821f1b6c08781530105057e36d810f026e020c230840d02a72ad49a3414f8106647427896230ada58aa09bce3d160a04dc0418d452b7904de71e868f2d19047e04181550046176454e411389fe01fc13e410f89fe293471e8b052a5e016427886dd156504362b9808389fe020a084c3bb071d03fe1b0833c81fb35845c089c31ad503e60118ebf11ba24c408140f78702005202ac37302aa015407f953481d7331cc238cce8197097406540db88a62a8a06cc4f1037d035e0aa83d6818b099c4e6946326c101be03792b709664a6205dc6291e0d029e24e835f06ce00c2051c633094d025626a946a80cb1094bc2401f801a12fc57e936e803b0ac482b400d801a019400e83b931110076032800d003e0074051809501022f94374944f0e8e5a44bd98425047209445654095801a6224032c4f3001a007c27f806501aa03142e58095014e06fc084810f054e2c4458280d9066e3932053c10d186a042428b4095803e172c00e8095106e1c8476f8b19014e40443d187a7289e093c1d283430635029e00f84f3003a31c43ef826f017603f426b820318390196279801f003a172c0328095106e1c8476f9011163231c43d187a7289e09bc05d834301ae135c3f0831b074a036a032c01f0b9613cc00e84fd01463fa403280a726620b9c056810901b3135c71e80d90b164eea06cc4d709a638f2056c5770645029e03280a309fa007400f8fe90b9604340f293af0176135c9dd8e3d03ce0b9c5f981870455019605184fd003a007c7f485cb09e620dc3908edf0b6631c43d187a701760d0c71e85eb07662fca006c01f003a13f405184ff001a385c03284f30b96029c07c8c4709ae03647f48e010d4a172c6b080ad1c7a1f4426993bb1c32162c4bb8e0881b313fc27e800d1c2e13cc70086a5003e172c032801d077202b43f385bd18e902b637f87212e9a3862053c4fd001a028c610801d00ca0bac6d28f8b09d616f460c8c750061019600f81090b9e028c040826f09fa00346b0801d09e64ebc26b93bb00ca38f406c821e801b02b427f80a3001a308c2798c1b0d4a2fb400f801d09fa172c05380812e5a02ec5888b41067203662c88edf07ed02b627f80a3001a308c2798c1b0d4a2fb400f801d09fa03e45888065014f4cc4be2802b1849019600e80f909e6007c086826f275e4eec210831f05260804720402b8b7a0562006c01f021213fc00e800d1b4e20c42798b111b4612e4116866719b1003600f80ad0b9e02b400f800d0e4203f4051808104de00ac032826530e21e9405396d7129e21d429d812f040605940c740ad801a007c2e5801f106e00743908c708057099427f802b1c2202b47bb8c9f022616849c3894d0bd102b600f85cf003e003407e826f00560194053872101fa028c040826509fe1524299812f040615940b28e0b031e562443987ed125a591c08f40a78e42404441b81f5024a06041018b168057003416e801e801b019400f801d09fa028c27f800d0a6e3874bba965d129e24bc0158e11014e062c5258e0b2a0a144c279823715b5029e27f826f25de075c07e85051e86151c0c08e0a805713fc0068e1d09fa5dd4051801d0a6e019400f802b014e382c5248a4b1b3e1bfc09785050a91029e00f84fd09fe3874bba802b09e6007405193af07ee27ca015c01d09fe3ddc64f818b06a50036032802b04ca007c00e84fd01465b5c4a7894d10ea4e1c053800d077202041ec82ab09e6111c09b8113037e0634709816b2dfa2d7c706400d814e0994b6b894b11ae253c43a883100ca007c00e80a30ff253bcaae94bf20be04bc11a82311c1a32843a8826f0b9e51843098109044a384c6f68425292a4d0c1ff832b001a127a053c4f304ca5b5c4a6938700ca00ac00f801d09fa043405180a7077202041ec8219037e0aac35284472faa044c32d8e132dfa42ba053c07704ca1fe4119406584ca13fc03280a709e60f7c3528b3d2fa9029e70e81531ba1019600e8b190056007c16e8065003a028c27f8081077e0acc6cb8dcd088e657a032c01f0e4220dc28d80a30212043c71e81830b961f42015c01f003a13fc06a8831005635241df815302d23594b259589004a04bc137872102122c6416e85cf06464044a8f84f48057007411784ff01aa00ac35180f70cce331a015c4ff01aa0994b6b894b11ae00ac418801f01462cc479687a50f4e53bc6af8d5106b20d9c9a1402b89fe0354132801d01462fdc3fc8d64803f007c01580a7015a13cc06c806509fe342434a84fd12d103660328d0c815b029c015801f0772007427e810d09fe02b41e283d104c603646df8dc31b3613cc05d81bf1b661a94b5997b301ee0be432d8b2681b3007c00e84fd01463fa406c80a6815b029c00e84fd014613fc27980ad18161a9c6028c0717fe110c43c40ad814e10ec00f801d09fa028cbd98fe8814f028c27e801d003e02b4075802b04de02ec05397b2815b007427e80a3029d00ae00e84fd014600ac056814f9a7a35845f681911acd02b601580ac81d735041e88bf28057007405184fd003e00ac7f440c5803a13f405184ff1541) (q (ReplayFast.packedGroup 6 0x569cbf686c50d590026097800d04fe023c00480852655023e13f923300a61c3c9858f248013003413f81e5007e04bc13d800914ba02161a78f37025226e4a1b4009807e28ec47e887111ea4c1401e862d0502188c042808f3156045408b8579241e49fcb1783750011021e946927d0cfe4a1c006928f0f8228ec47e803d112e1ac404186c523d205442758a9926165fb4254853c810b002c043936d017d020e085849280f713fc0514053800a014c03d822e80a7173404e805309fe01fc5268005010609b40aa807b018a304c11e81d501090316278808302aa00c4136818500f6079401186c512c65e9426b851103aa164427384cd0cfa183c303861707620d2cbfb8af10d3625b4138886f2abe484c09e409d800a01ec27d8f2e810b31bc053407b800a027427d807b010a13ec04e800500f635fc6b0882f09fe019c27880fc80f7020c27f8005013a01ec5c286c509c60614c4483dd18c501ee002809d018a1b4404e808304da00140aa807b00ce523430c80db13f2032c2e297b3106a1094620824d0b2e0f842fa40cb84d2359441680cb2df1031627d809d01060014134807b00ce275cc4480c5105a5be430c80db019731044a88d5b10ca0f8407980c71a6903164eb98891a92073407540b184d237149b0409d8db604347f8407b8106014c2b984ff000a0a3c27d806700f60274360988916fe359433484dd2df102766bf8d61199e20bc334826b150901ee04184ff0046015ca27831300a6067c48a8005007e2ad403d84fb00ce0274112842508b202c2042c085199d02c627f84f10bee021456f97b305862dfa04ec209163902166bf83dd1ac1014e041802300a600fc07340538b9a2862002c0cb010615cc02980050db6442a029c083010a027408480b109fe01fc52680cd00a6031408740b189fe01fc52681550082068c403840d0162078a087c9d3071607f457c4109819a014c36d800502121d6423a82328213027400281d8819b027436d8a1d0105027627f80c500fe027406587292eee1b6c278814f0106277402984fb057e15d454140cb809203144e98052813b021406280530706274c27f80830a620104c2981ab000a043c01181970e2a135c347809c8147083464a409d800a524a024c34f010a0014029808309f6031404e80a30c520afc0658383077a36840cf81b105f636747a78651108e225ca278233058e109427f8067061e05fc65f8ab50cba5eccb7c82691a8a10345278cf5009219f43cd88888197014c05182bf013a031400284ff019604e41de838b021207f43ac86b700fe08cc41e889c8197056c04140a3813a001436d808302b6028a058c46110721e7a051d0cd05ee464a04ec0c5069e0214002810f0db6020c0c2812f019a0bdc2db80a31d8e02741bc9225022a07e204ec38b021202741878ab50395028e08786db019a0bdc2db82e9007204bc062834f00a61b1431480cb01621d643bb80a30c86471c095919e8197014c27c888f1096224c46a889510de223445f88990c52043c36d80cd05ee16dc1a78085084a020c0c286c506f2044c321866b0eb6032c52e921682270bdc2db8185072e468a066c0c5069e001408786db00a6020c0c28d87019a43740f8811321b6435c0a2852121b1044e097834f21c204ac3ac80a321b1033636d8005155e014c0878d8700720314042842501061b1408986430eee03341bc912b224e07040cf81b1013a101c04d8f42819b0d3c09780cd0715044e36d8005155e014c0878d871e6222544378039018a0d3c0428083030a3b1c0898f0121f1044e04e840701362ad489140cd9e62223c425889311aa2254437888d117e22640c286c50c8619ac3ad80cb21ee43cc0a2852121e9032e01c81151a760e4c167829d06660f8c06681bd11ce032a062c08302ea043c2e18053010a1b6ca468113075e04dc27d88130c32026c9dd84ed27ea0de440588032d76109400284ff00ce5ce409f8153018a361c17b85b682a7447417b92b8827f019c09f82bf04661d6430282f7016104fe15f80c59cf63f8cbd98b75018a3442089c10f0106523440193f5010a044c09bc6db021e020c30c800518ed044e203890d080e0ab2042c005021e020c04293f51d7a077c089812918f62ad2089cebd15464eec0ef8b1d09ad03ee1718adc810b020c00280850ae6077a042c005010a3af4041944f061e01040298137156a077a042c083000a021408980050dae3af40418153027e03ec0fb865082a7001475e8053026e04fe2ec81de8227001436d84990106014c635875902260e3c55f8a1d171d044e0028083010b06ac0ef4005847a044c04284ff0046043c041948d007e1b6c2688b9102ea1d2c9fa861900aa04fc0d88005017e5b1c236413f9ce23ca2089c4ff0226047e5269534822708f4041826d010a13fc02a80a500a613ec0338113023e029c02f83c10cf601f45c7411f868a07441104113810609b404284ff00aa0e141c786f30226202caa5897504920882089c4ff00aa0e3c1c2808304da062436e8335082e0882042c083007e13fc042809700a61b6c08781130d1a1b640f289e12fee01540c2805f09aa1b7408f833503a2595c0ea94ed026e18941a7813f0b6e10642c28e9d0076346a09fc2df09d604fc43688931e6104de4e9809d0709043e02b862109fe043c02b830d149a581a087c6db21ce) (ReplayFast.packedGroup 6 0x3e60068b7e81ef00345c240ed801a2d6a074c00d1761039e0068b7481cb00345ca40df801a2d5a06ec00d16b1036e0068b7881ab00345c940d1801a2d92066c00d16d1032e0068b52818b00345d240c3801a2e8a05fc17104721f9205ec6e31362282a05cc0150582002204ecd0f18ae3454cbb8d00803b5fcc1429801003a421204dc72104a5023e1ba8cac801723f40058c0080f3129413a8502802b421c03c83ad00f2408c0598c3b2fda028c00a4079a10e00f484a84d1211619fc26a9091011e0d3c05c80b32ed6026c3589097013a10cc2758079159264f41ac907320d21bcc60a826d07ed027684a84d1211619fc843803d09aa424404d86b1212e02ccbb5808f069e002400680dd186613ac290835914ca423483480ed2abe23d404e857b2eee654444c9305209262ac1c880070539026e059976b210e023c1a78009001a026c06e8c3309d601e41b6835914ca41cc84b906911ea226405e409b8166002433186672ed6421c26a9091011e425405c800d03ca10cc275807906da0d64532909720d230ec47c80e50d2a250c2d698891c41023e059809b011d02f6059800914865ddcbf690490722190c45d82988173017c01d40b38db600ea057c8bf022a282c371829516a9028e006942481375fb484a809b013a028c186905b0d020e5401e9086814759d4013409d99c23b0204dc6670011023e52e9086810f053c12f404d901601344ad404b80ea01f2014c5cb0f6a012c9be87e7084e1b6c278823d005206dc03186c5090606e456b866505760a1c19e82bd057e5a9a014c8390046012c36d87e726fa18e4552823d00be13c421387a719e2513c19680870052434a043c6c500c60a8434c8ad70cca2c0c15d83ef2d1e02cc01798a3067900a601481728097513c27f86b700be012c07b8087011e02f404d83f704da2814403812d047a09dc3b3409b80be023c05e804b09fe008c05c8ebf01ca04d441c80f708b21cb47c3827715922b941a180df0b4e24541fa408f810e0a1402586b700be13c439784ff040e30cc283883907ee0fbc0ba90af00c62acc5b787a30b8d021e02584ff0046021c283808f04e609dc3978719054229a2047c08700961cbc02f86b709fe59cc1f7808f15ba24e42f98ae329d9023e41c84ff18661adc376824918f6023ca7693bf1469023e27f80c2810f012c35b84d11072017c37684ff004604d405c80bd01ca3afc043872f07de28843a7880b29da2f7c395809b195d021e02f80bd0096008c05c8ebf06261cbc3e789152ce5012e14286b709a213ec02f84f109fe02140db806306260c3404380b9017a03e45ef804b0905021e04281b7010e1f543d3872f0296009a043c8390046305a042c4ff00a6047a035c4db13ae19547ae82d700d60a22040c0b904f22132016c6c503762c0c0378ad70cca2c9c735802d0ab501ae4cd965c80ab05d402a405b89e22d7a02ac0531401012e1dc8081065e4f62021d53f08ae03943f3403b801a0ca2014c70b0a9604c200fcbd5177e2f6c2c48be0802b002425980a5075a03542788eaa801300ec025801f21260024052928d0bb600549439271006e1214014806b27664cac07488f511fa23dc982885f26ae133c93e808d2b4e12fc1fe95b5108a1a9402181328077012c00f8009014a4a342ed8015250e49c473b88972ed602fc2f8803a8097007c8498009014a4a342ed8015250e49c48dc834d112e5dac2f884cf0077016c93e40298012029494685db24e200dc014803b24fa594c48b403b803e0024946802924fa12fc26c8eaa805300542679286803f00a4919928d001249c401d808f251e02942ed932b1e6e1bcc9d988f726ae23d4982834f002a4a1c316800d286e01fc0f583f9099e4d3c93e91e9003e028c1878326802b49c4004928d009602942ed8c3b2fda00548f498c5004d0056025801509d600249469271178e4a3c297976a80970054275803ba4e200240528055009500569468009014a176c08d4009a21a1344938928d24fa003401d84d5010e05442758009010a4a3401d801509aa021c93e8009013a297201dc4d5007613ac014923301ee021a01dd28723d24a3493e8f8d0076124c47a88f7260a4d5c74b84670afe15f476b9303012218b433f95a72b6a0b4c4cc86a50f7a034497e84bb12fa25cc48f88b311ae52a4185957d0dce02ba02dc62d122e25bc00f402980b64a34938802909d6176c322405b805213ac1b0928d24e20ee4006932b00b649c401484eb07723d1c38740bfb1f6009a014c0bf07724a347a3804b1e8e49c40148ed7187502fe625804119d1028e0d78ab708263212047c6ff09d649c4b47849909a21354043405b811e3b5a02ac05505aa0a041a7822f246501569958499009f040402a404ba21a4a344c39270808721fc97e4029828e00349ef8029041607fc0278026802b176c04b834f0096010c00a923306a20d8c907928f156204a496e817d020a4f7c65d80e52806016c2808ef080970d3c2ed84eb1e6e0d841b6812924664a3c379804b2c120412025c3612466028c8dc836d251e0a041a7804b24e1028e1cf8bfa80971354943847311ea226449180a305fa134493e80092126012c14d82970bfe0e447d6822724fd028e36c80970d5e0b841928a3f1f0e3bc2014c04300510276bf6928d19c23b5a042d28d24e200f4268927d1876)))) (q (q (ReplayFast.packedGroup 6 0x20c900924531ba0d3c1ab8359139648ac0188529247a122c375888b1c8a19f48ec94031a8a1e4c0b14091a48a39dc30e8418811b4804009801931ba48ec04690ff012e476404880b5007202ba048c09121fe004c922801931ba22344489305013e4d5c26a802524820c1cc5540b5851a0d64057c04f0061027e009801900a64c0c48d8998812f4804c6e8147043a00c40f28053021e04541ac830d0832231a046c013248a48ec33f848924020064c6e92431eb200d4046809723b2027c446889511224c1442e9357097e16e405a960326de1a7c064879704b603cc36486c726ee21841ad86410dce222a04fce7719c2106204bd2010026491400c98dd2486025c73b937108320d644e5805700620fec0208529039e020c91e82fd0dd61a1204bc88d11224c0c9ab80f08113133c92040838c8209ec91c4003802649143e3803500326374921831d00062254449889110ba238c9ab80b5150e0224364987508a2113c1b38c9306ae0fe401880cf24010066c6e924515a22c3c17a803f028e025c10e922b006207940298211003233840878f3b08320c3c0928123247a48041ac9700806f208c0f78b48806746ac15a92568027004c83a401d83de00cc0f44013a106004c0639021006e18b474580d5003a2f74c6482db265623dc833836926ae005498b8407277641e2009c0130866005a01bc013099e41e401b82170dde00f48428a3b11ea23f49818897270200547a6905908fa020c151932b0f6a0fe41a78462806f133c83c867f0026027c298908520424ecc47b93570a8241ec04688f5260a13042c084bf11fa217c01b859d025e3a2c54b83fd01920dea04fc52700250076810801d130d004e072847d19c20394745847d05ea005421386d9012e005c01890750c5a12140db90470026027c3509085054a4cdc52e88f5015e5a7cb06906681cb00c483a80e5204203544c3968f0039039683a8bd70c5a039424988f726ae338482c80a32b7d0396009809f210a41d4b47803080275fcc83a8017086600c452e8c3b069e0d9c1ac847d002a004c83340c7818e421404f905920420bc483a80d52fe630ea063c0e520b241d48108bc701160bc401b862d27664d3c0f3950111ea23dc0e3930305de4c04063837a81cb408482c9075266e23d4981848681ab41d481080d50d8a1ab482c88bb26020d9445540d5a0423a2c83a855319c24162069c0630905034627d810d01a201d466c40d1807613c46d18da501a2310408640d1905a209c5c78dab0137026c2b7809b0056056439088692dd20df40cc409b82b200ac1a7872101321c2c1be809a818b397c857402b82fe00aa04cc159084a05fc00f80c5013231f4bd98c82813320dc390817f18e2167403c8159084a026406980290db603440858da501564e84477847907720014c528087164d03462f489f712a2043443280ab27065faa04cc09913ee51640864099821636944198098818b007c0ac84251a825ecc69e401f8326513c2b9803b0d6e0504599815902fe10942b282dd018603140d1815d024223ac43a807901a201d4039801e81a30514074841d01bd0316bd9818700ee01d406540c380f2030c0ae80c501a2218c432887511da11e461095491b9d034603c80ef26c202ac2788ca6818b03140728cb901bd030ebd98129020a034406580c301aa1684a0e955a82535ecc0a680ab025203bc6e68d05183e218c1e496b8829b32645e2814d09e2325a094c0ab0251064e01d817f02b201e42128025289e1adc0a08b330ae60b7408d8beb1eba12f409a8cb9032635846af85a10bd1068e58d80c48137172c04d40bd86ba02f20cfd8cd0bc9038e0aa80e2832f20f4102417985e205e20c8c34f1dfd063e157833482df055450241138226170205bc073016d04fe22e944f06262cfa098c4f10ab902a62e6800080f71b6c79481b5004d00060008155044a00a442086db02dd010e36e850a80031b6c4208001015220e4278815504da00a410f81d32f4a0f1c03d8043289e0fbc35b824b0b4e04c4b7a80631f4504c635b883903ea04c435b8029063204fc1d38cff0d7506360fd8b8f214619a4885404382aa21041368043120e1b6c054416f800202a60548425060a26e2054c16f02aa09b422e81d5043e27845ef807b07de117436e86d7289e31ec6758313015105be0aa822502de06d401f8ce882df055400489b903aa13ac1dc801502af12cc36e86d70582092c88b90a281db03b403a8be6808b055c022412983921684bf540798252323c03c816e831700840f540fb82d23d0a066c44520ee076a03cc2670199003600680fa809b003403c402380460132035c00d00d502060068080808700340214189801a2a0a0c3c00d062d060e006822882ff00341064163801a058a088c00d022105f601186f882df003423440f1801a03c20b5c00d04ad0506011814082d300342654103801a040a0b2c02318890526006814882c3003456e415f801a268203fc00d00fd054e00684da82a3008c32c414b801a2d720a2c00d16c104fe0118718827b008c6654139801a2ba209bc00d161504d6006865482670034215412b80461b4a094c00d0ac10486006816e823f008c090411b801a2d3a08bc0230e29044e01187a8821f0034192410d801a2e2a085c00d171904260068b6c820b00345b94101801a2dea07ec00d1701) (q (ReplayFast.packedGroup 6 0x29f466f83091f7d012603080910092001411786db0122053c033926524a212b400140918db613c403081b7011f018c56b40618772026c27884fb18fe0184039c073311220a46888be10a9a039a039cd0717b602dc08240618772026c27d808b18fe012485184f1107a02a41f48079087a052c0308d071a02315467383f3123a17b46828d0318b21d14453406189f60ee404d80a9029631fc27898891052344462e80c9141a1b02024c6db09f6018400fc029048a012400f84fb064217da00fc01f13a901861a784f109f6018403983b9002e026473d8d2b1a1a036c68a84770b360bcc66a40738db613c427d8073003e1c84062407389f631fa030c07300c20ee41cc40738db601841dc808715ad018639484fb0db60004b58834f09e220f43aa86c5037636b4446888f2606212c04783eb00c218ec3358072811f2024009926509624942030c4fb0db60fac0308073a17e061cc448be100e6039a030c3eb0db60004b58834f09e21d5436280bb0bfa190c31f863d0c820184031942d061a5abc8fb82fd1cd66302030c4fb02a6022c8e58f1720aa28a40c3879510520184240408d9b123652045c6b7289d02260008dc0810b01040428d11020e341a042c82d1bae160c0648d0080e3358407e8d6b1b0201c46aa40838a5e2c52040cad700022c9c24181b7289e28ac11782fd0cca0d3c4cf4035884a00d2015c3b907d2046c09a802b1eba3cbc30080b71ac265c421f823510ad01f608280770195014e79c805280bf08bc029c11b0025012e77b83f6808304146eb80e6807f00046dc40378002524a017c00100824eea000c00131ea573c0008029a86e02a402940018db60002007c07700ea0372000c05f001e000401784d509e20fd41fb90af01c2395c72d400f89e200dc11f800100be13ec2bb802f077200a41fa83f702d20204b63843300d6003c0318213011e5bd201bc05f000213ec219802f0aee0ee41fa83f7030201ac42684d509e2003c031854b2dea0dd429d400f8ea20aec4fd8fb500850006512800f006e00bc00083e5215e4bac7aa4037801e135401780a900020fac1dc8233006e5dac1be881c806f13c401480a5006d003e278802f015200041f583b900520294007804b046600de09c8c532cd200dc04e859b019200fc683404b801e00bc00084d109aa02a41f283eb00520294041807d28d61c1c099804b1bf101f6027816b165631b403e85672e9630ba007c02f09aa02a403c800107ca0fac01480a5001e02e423080370106013c0b58b2b18da01f433497851919020e655806e801f00bc0d081b3109a06b427884d50152020c0378855001e376c252408389e2134426a802f015200a4222946b0ace020c00784a508c2009a041c02f034206cc42680a910a9000601783b90052000404181ad00be0fbc1c8808509aa13ec26884f10112119427580150012009c73789a318a212cc03180bd1e4e0334904408989aa10f43248db7026e3f6401b8669311201d45e590ba810b02a4017408389aa020c000853c8107038c0174001805e038c02f800102de00a40178af31faa020a000c05f005e06cc29585710ace000401780290a563f540528af3010a10f47ec8db7009604da042c02f077200a400a84eb0012009c62882c1160e11140f08156810700a40b88b6f004d01460098a67023500be01786db09e2034c0db404f80ea05aa017c01708661b14a2786db09e206dc0178063061a199456b80ff1605013621e8cde808f3dc4068404183c2133c67f403f814a00a402f82e52ec239fa01ec0a90072278406b40398152280201bc4d1012900d60ac81708067018c94b831a806307b4437885d15ea04ea00cc0410c39001e003801300320104625827b268d006600380190016000cbfb803117fa23f40198037187500ce0188013286e0614c7a8003003200f4003803313e258ac30786532e221332019c85f10e20e2424d94e08017000cbfb8013286e061401e805700c64d44020803105920e240f78bfd0016071200ec4f1000e000c00e80630d8a00f401995a700690076001803d000e0074001403595824992019d257095a492200ec6c5187616dcad380328033004c042803a8007000c003ca0f0025000e009800321fe00fc00c9243009e09ec0189239007204b48d48051117616ba001c013248a0064c6e800319c24764003944e8007000c0099245247619fc00c98dd2352106418e811d02124014446825b11324c14a2784bf05fa58749bb40038026000c8ec944f248a134487f801931ba001e340808b05fa0b44981896701464d9a001c4d121fe001c5159611083248ac267924103e6000a003c013248a0064c6e92432402023426890ff006a011c020803106b24dc444a885d003a476451598f92352106417e86432b8e001c26793412481007626890ff248a4804023804100620d649b8889510ba0072023c4d121fe4804922801931ba490c048888d112a22449819357012e011c20c8a2b164a4764c7e81ce808f020c42e889909a243fc04f8031008e476400ec01d0111011e26890ff006a28acc7c80a123520bf4ae3961d008e48e479d84e51f925adc026409f917e134487f809f05fa63e48ec8681015e122c7b940afa47a14a492389af0111027e01a899f23b228ac9dd80a123520fe4ae38119008e047c91e409789a243fc048888d2486) (ReplayFast.packedGroup 6 0x2b5c30a8047050d002e00d83ab00860ea41cf84f10db6003427d8067005201fc002800b2a4a011c01a403d89e2018c00d86dd0db60004025839f07560ea402184d7007a1a1cc7a807f2a4a1332025c4f100c61b6c02592d1228658d401e404b89e2003400084d714563af40af403d80021b14acd8699004e00fc56b806f11864e0201ac445009900ce5f280ac803f0004b95401b8db600341f784fb0002007c4e98b05003600ae0758232803700344e9883909e20fbc27d8001160a513c35b81fb0036064401086ed004a00ac005830d00ce049c2188f468057000458291b11e4a007426780be803f007c015800d07de13ec0008c09160a05b2015c00d07de13ec000802102e2274c58285f6803f13c400683ef003600840b889d300e63c9200dc00d07de50dc604805117f65fca006c033003600040068ebd003e02a401a802a803f00cc000800d1d7a006c01480212f32017a006c033003600a436d883d00020034186801f002e020c154401f801a1b6c2788063003600a456b801f0066006c01486db017213c40068063007a1f0c0a18698807b007c019801b00521b6c05c80a9001a05fc27d803507da0e7c01e807701d900f61dc803d03361dfc9e8403d8b920342006c033003600a40bf801f0db6022c41e80012fe602a401a804b07da202c00683b7048e08fc1118f54806b00cc00d80012f3100ce36d801b0052007c2788033011e6062019c01b006600a40bf801f0db613c427d803d0db6006c01481e509e2018c6708034807b109400097f312320ee41f583e700ba0bdc7ae8601097a5c14048403580021b14bfb959b15ae2c9c0bc86648067006c014817f003e1b6c045883d09e20c2401a803d061200d4a27806302e600ccbf981610e8a23041f6824f027d00f600d80290db60004735802a806b3384207804b2fe500ae00d802909f6017c01583ec8037013c00f84f109f60004038944f061a00d400d872108ca3af4046401b807a01c436d883d289e00d4027808b061a007c0cb8ac70036015c14f8a8f1e8e026cacb403d80e200f4045877314e6007c01e862300e21b6c030407d927203ea038c4f1009e018c01e801f0db613ec1a7809900e201f42128ce10102023603c8025011a03f46b58d811ac201d49b088290fd10236bd98a470119024607e8d6b1a9636046b0807501920f0ccb8408daf6617a44a888651ab6524407c408180020014735407d809e01f40008ce11d7901f6038803d09e2013c03186db000201f42b994370102135a043c2bf001101f601e8071163901ce0318001160a002c03384828017000400e84cf001501c601e84fb069e026400f86db00020ee431183eb07ce01c46e080b90a86142430080b7026901c61f383eb003e00f431183b909f60d3c04c84f1009e018c36d8001084a3384735805d1f263ac465a86011e3a5c14038405d80ea01dc03e964501bd013e01e801f0db620f404584fb00e6021cbf98a29009e05643eb8099069e31c2027c6db107a022c00f8087007a5fcc514877309e215940278a6901220174b2f8150809f00f436d801f010e20f404580732fe628a404a85650ee60234c0c800112320d3c1f583e702d2013ca24852d012e090c1da838c812f0004acd98190d8a220c18f8c9a809f007c3aa84fb0d8a2a0402782f90185025604698192fe620f43aa80010d8a1e7c3d88091069e0f9c2308dc10bf25fb2048c45f03b9021e28a803c80e700f400f86db0efe1454bf9403d803e1b6c01e8f550db62c3401ec6db107a50dc03f803d0f1e1e24c5f81a90e820c0201ec6db011601cc2678067003e20f400086c5007a4edc002801d102a0f342f18d99012e361a01ec08b107a1c8403994370db613c43b68245094206740d782cb2c561c9416681512b3a0c4c0b8803d1e5101cec7a8073003e1b6c04584f1107a000426b80870122025404e93b7151209143d882cc813b205451f85e316910256a1b800109ae1b6c04889dd00fe20f404e40738db620f4000859d09ae01cca1b807f0122277404a809d8e3605f204ac07300021b6c00f883d01161b1404a93b7000a20541e685e30b6e208c04bc4190aaa19f408b40958002167426b86db010e01cc0488af3048a00d47944091b1ea50dc04586db09e2053cc8e962b1cbe28fcb888a8880e71b6c2ce80870002135c00f808b09e220f403980631cbe06dc51f868b15e65fb405f898d06ea067a043c72119c901ce36d90ae80c300d405c403d8e421db44fa4039805200f2010c00100520ada00fc0210db613ec00f80390772026c01083eb09e213ec0398c7e809313ec03040398db6513c17e8021069e01242788001036e018c6708b27133e1992010c6db09f60004010944f0072021c0db830d02ce00fc11740878072008436d84fb0772018601f86c08073008436d9437005200d401c862301360c24794403989f600a401a80050bed008641e808b09e2018c01c9437036e0fb4025809b0e8e0174b7a800d00c205ec408400d8486105434692e5266a0084006406189f6000410a405d80c6129472d801b00ba213c20a8160807313c403186db107a022c27d985900c258ac0438189094a546c2518039003601743a1809b151e10f404881ad034a27d4bb54091887a2bac3bf84652ed5018636d84fb0ada6414c5f8b4d044e02a4294856d317e1c8421e853f320a))) (q (ReplayFast.packedGroup 6 0x40a005c00b286e05d4004800500ce000c2788011075e13ec007401180160024278800531ea019c00184fb00ae052400883ab070a0084212808c8023002c004943709e2000c002806709f62cbc007c021131a0232005c00f00160024001800d09f600040db8ad7164e42bc762852d02ea5f3c5818ce10c162cec013400b8012000c0058067000a008401280112dee175c230808680230024005800500ce0084a1b800309f613c40ad8011067602342128384802300040058009000a13ec26b84f1286e019c010807f31ea000c0ad801103c613347328cb50c1e024c6668b488023000cb63800109ae4eec19f8009098e044c644813c801f002406c400b801213c40df800900060d3c00086c52b3606dc56b833d19c21992003c00900ce0014278801d099e001a004c00d077213ec0058233001e002436d801101d50026007800b00ce008401b800b00ce0084006800907ea08cca2780a9077213ec1878ab7000213c401784d70b3a010404280ab18ba375c62a4011800211fa007c00b289e1adc006800907ea0ee427d80010c461b0400788390db613c4024831f061e24e40fb818f10fa207a007c001001a00241fa80030c4601141dc800b09f61b040d981ad289e1adc054880f0dba012418f830f127200540fb81a68017003400483f50152000c1dc84fb0002002c31181ad0366011400784f1101e0044a2783f500020c7c044830f002b2bec230400f801a00241fa800b036606840d686230152000c1dc84fb000220e436d84f100220c7c044800f13fa1154577401180f200944eb81350cd2006403a93ef1ac201946a5400f8db620e4000803f063e02242a889fd0891002e006800907ea000c005800f0fa5002ea2786b7001a00241fa80a900061b6c36e800b02ee003c00890af10a2545cc4c807f10165b1c095801706ea2bcc4d68014802f1adc29e84cf195e0b642308068802b26347944011801a00241fa800f289e1b6c36e800b02ee13c400092eb1eaa63d40d780592bee04c4559860f0022155c852401189e200340048003077213ec0008a6f1512135c2928fb5006e024400c828a801f056c001400b89e21adc006800907ea003c85781a9001a00241fa8b290015003e975962b1ea9002e0548003000242bc8c098a100fe06bc0ce830131aa3ca40ef8ab88013000c1f28a530772003427d80010012109400583ad00d5002e005807700ea003c06f98470195002e11981873112065407340098db6000c1f28a530772003427d8009002a02e40c38233028a59140ca40098db613c400183e514a60ee400684fb0002002467080631cd601aa004c00314a6003427883e509f60dc436d83a30aee396c857400380163384006800307ee50dc0008be51c7a014a001c003015200341f7800b074e0024a2786b714e5000ea2780090006007c00b800b0d6e338422d8465002200ac03640118f4e14bc0088b6680572f64004401f8b9a00e2001c0090052000c41c846480070024005807f0002005c01481111e9e00147738067068e002400684fb0d8a08bc232800303f61ed459682c4802f005c002822f0645006e033800109e2001c26b400b80161b6c00f8067000a006c3728021801a13ec018401b89f60034004800b0db6006c00f8005004200a40128067022200ac018c2330212333c4168c4109e23322015c001104616140f78b490a560db407a4021971e33046a081010306179ca4693f50dca03043a5969b1569007e00581b68037002ca1b81b6801702cc00683b90012109427d800b08ca116c3d384f100861cd400d85f713ae04d400c8c2f1ac1006e005800908ca20e4278800d07de116c3d3944f06aa010c3a884a30036007c311803e803f00341dc84fb00020a040c6401b8016002400d8465107213c400683ef08b61e9ca27835500861d4425181750002007ca49945b19b5007e1dc86230091006e00683f68017003405483f6801313c400080090042002c00281b503bd002e00d800b0012000436d944f1d7a0c3c010801f00561d3c3a884a3007d00ae0ba80011d7a010c0fb948d00fa077a010c0010016006c00684fb15b6077a004c6db001a13ec0af822f00d600ac00f8009003235bc6b280f700ea02c2004cd7f1f1619a4004401f82aa007a00cd847026a26cc6ad400b8db6006c006800109e2018c01a8019006200841d580430066002c8578483004e020c023843c806700043d3818b213d00860188019006a1bfc27884fb003600345c7870301a200cc010949f00f21cd4aea8047189e2b64220815e8063003400c8b8f006a13c4031801b0db613ec00083b9074e010c01880d10c4663d401498471e52427c7ec40318db65fdc00090af2b36009c01f8b27051a14bcb398895160606140184019806a13c403186db00323e0c29790ae80331b6c2788063007a0064a1b9635036a3efa00cc019014d00f601a84f100c6006c36d839f07560ea4021803d0c3e0004c7a807f2a4a427201ec52b1e520d7c9a3403589e2018c00d86db007a133c01a804b073e2afc00cc0190c3d012e00092d1228658d452b895c806b1b6c01e8639099e13c4031801b001a13ec0258937009a1c0c01a8033039e0c340b2404d81a200345c784fb07720fdcc23807b015228ba025c4f100c61b5c36e801b073e0eac01a807f00161c3442740358db600343628483007e) (q (ReplayFast.packedGroup 3 0x1b6c00180090002001c00281b725d62fec7354007800e002400181b725d600343688482800f000c004800d000e1b4400d400780ce000c00686d10012133c00e40038006002c00480072d76159c00494370026000408d8ce11c79001e0058009000e083c0db40078016001a001c00b0012000c00684fb001e02b40039828801f002402d400b8016172c00580090022003c0018661289e5b1c0114011801a13ec00584f1001206fc00180012d761d445af823700861e947d1851f286e1cbc7bf80108017002400684fb0002002c014805509e206fc00796bb06062d7c11b83871efe1484008ccff0059003e004800d09f6) (ReplayFast.packedGroup 0 0x76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37720 : (runProg 6 (evenMask 217) (s37720,get4 s37720 0) p37720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h82 h84 h86 h88 h96 h98 h102 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3248 127),(R (R Z6684 u44 44) u118 118),(R u1 Z3 1)⟩,⟨Z703,Z4108,(R Z7568 u98 98),Z703⟩,⟨Z1470,Z4973,Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R Z5728 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3456,Z6826,(R (R Z191 u84 84) u100 100)⟩,⟨(R u18 Z875 18),(R Z4284 u86 86),(R Z7724 u44 44),(R u18 Z875 18)⟩,⟨(R Z1631 u24 24),Z5110,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6011 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3644,Z6973,(R u88 Z391 88)⟩,⟨Z1142,(R Z4532 u96 96),Z1142,Z1142⟩,⟨(R u104 Z2076 104),(R (R Z5260 u84 84) u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2966,Z6262,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z557 79),Z3842,(R Z7140 u44 44),(R u79 Z557 79)⟩,⟨Z1330,(R Z4795 u86 86),Z1330,Z1330⟩,⟨Z2313,(R Z5414 u86 86),Z2313,Z2313⟩,⟨Z3114,Z6504,Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3264,Z6719,(R u65 Z28 65)⟩,⟨Z720,(R Z4146 u96 96),(R Z7624 u44 44),Z720⟩,⟨Z1497,(R Z5008 u96 96),Z1497,Z1497⟩,⟨Z2541,(R Z5752 u96 96),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z239 65),Z3510,(R Z6847 u98 98),(R u65 Z239 65)⟩,⟨Z961,(R Z4326 u96 96),(R (R Z7760 u44 44) u98 98),Z961⟩,⟨Z1811,(R Z5146 u96 96),Z1811,Z1811⟩,⟨(R Z2779 u38 38),(R Z6064 u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3688,Z7008,(R u65 Z441 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4644,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2165 106),(R Z5304 u84 84),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z3003 106),Z6291,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z601,Z3875,Z7321,Z601⟩,⟨Z1370,(R Z4853 u96 96),Z1370,Z1370⟩,⟨Z2352,Z5531,Z2352,Z2352⟩,⟨(R u127 Z3151 127),(R Z6547 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3298 127),(R Z6746 u118 118),(R u65 Z63 65)⟩,⟨(R u79 Z744 79),(R Z4198 u84 84),(R Z7648 u98 98),(R u79 Z744 79)⟩,⟨Z1514,Z5050,Z1514,Z1514⟩,⟨(R u49 Z2597 49),Z5858,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z300,Z3555,Z6882,Z300⟩,⟨(R u18 Z986 18),Z4400,(R Z7842 u118 118),(R u18 Z986 18)⟩,⟨(R Z1896 u38 38),(R (R Z5194 u84 84) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),Z6120,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z483 u42 42),Z3745,Z7095,(R Z483 u42 42)⟩,⟨Z1273,Z4720,Z1273,Z1273⟩,⟨Z2203,(R Z5336 u86 86),Z2203,Z2203⟩,⟨(R u127 Z3045 127),(R Z6412 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z617,Z3996,(R Z7359 u98 98),Z617⟩,⟨Z1398,(R Z4905 u86 86),Z1398,Z1398⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5584,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3194,(R Z6583 u44 44),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3392,(R Z6788 u44 44),(R u65 Z129 65)⟩,⟨(R u15 Z763 15),(R Z4240 u84 84),(R Z7681 u44 44),(R u15 Z763 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5071 u84 84),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u36 Z2661 36),Z5966,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u79 Z344 79),Z3596,Z6931,(R u79 Z344 79)⟩,⟨(R Z1072 u86 86),Z4466,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2001 u40 40),(R Z5232 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6163 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z504 106),Z3793,Z7117,(R u106 Z504 106)⟩,⟨(R u18 Z1302 18),Z4754,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2241,(R (R Z5369 u86 86) u96 96),Z2241,Z2241⟩,⟨(R Z3094 u44 44),Z6460,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4054 u84 84),(R Z7432 u118 118),(R u79 Z660 79)⟩,⟨Z1414,(R Z4933 u84 84),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5647,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3225 u118 118),Z6620,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3252 127),(R Z6695 u118 118),(R u1 Z9 1)⟩,⟨Z707,Z4119,(R Z7578 u98 98),Z707⟩,⟨Z1479,Z4977,Z1479,Z1479⟩,⟨(R u113 Z2527 113),(R Z5739 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3465,Z6830,(R u1 Z195 1)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z4296 u86 86),(R Z7728 u118 118),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5114,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),Z6019,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3654,(R Z6980 u118 118),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1153 u24 24),(R Z4539 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2096,(R (R Z5265 u84 84) u96 96),Z2096,Z2096⟩,⟨Z2987,(R Z6274 u44 44),Z2987,Z2987⟩⟩,⟨⟨Z579,Z3854,Z7162,Z579⟩,⟨Z1337,Z4813,Z1337,Z1337⟩,⟨Z2327,Z5418,Z2327,Z2327⟩,⟨Z3118,Z6519,Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3268 63),(R Z6726 u44 44),(R u65 Z34 65)⟩,⟨(R u15 Z726 15),Z4168,(R Z7632 u118 118),(R u15 Z726 15)⟩,⟨Z1502,Z5030,Z1502,Z1502⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5826,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨Z259,Z3521,Z6852,Z259⟩,⟨(R Z965 u84 84),Z4356,(R Z7767 u98 98),(R Z965 u84 84)⟩,⟨(R Z1815 u100 100),Z5178,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2820 63),(R Z6083 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3703,(R Z7034 u118 118),(R u65 Z450 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z4680,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2172 106),(R Z5308 u84 84),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3007 106),Z6308,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z605,Z3881,(R Z7333 u98 98),Z605⟩,⟨Z1381,(R Z4858 u96 96),Z1381,Z1381⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5540 u96 96),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),(R Z6555 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3319,Z6768,(R u1 Z89 1)⟩,⟨(R u79 Z748 79),(R Z4206 u84 84),Z7652,(R u79 Z748 79)⟩,⟨Z1518,Z5054,Z1518,Z1518⟩,⟨(R u113 Z2622 113),Z5864,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3566,(R Z6891 u98 98),(R u15 Z309 15)⟩,⟨Z1025,Z4420,(R Z7849 u118 118),Z1025⟩,⟨(R u102 Z1906 102),(R (R Z5200 u84 84) u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2870,(R Z6131 u98 98),Z2870,Z2870⟩⟩,⟨⟨Z488,Z3756,(R Z7102 u44 44),Z488⟩,⟨Z1285,Z4732,Z1285,Z1285⟩,⟨(R Z2214 u44 44),(R (R Z5341 u86 86) u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3056 127),(R Z6432 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4007 u96 96),(R Z7389 u44 44),(R u15 Z622 15)⟩,⟨Z1402,Z4915,Z1402,Z1402⟩,⟨(R u102 Z2389 102),Z5594,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3199,Z6590,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z146,Z3399,Z6807,Z146⟩,⟨(R u15 Z767 15),(R Z4250 u84 84),(R Z7687 u118 118),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5076 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2667 36),Z5972,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z364,Z3615,Z6937,Z364⟩,⟨(R u18 Z1082 18),Z4482,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u104 Z2009 104),(R Z5239 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2930 49),Z6234,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3813,(R Z7123 u44 44),(R u15 Z518 15)⟩,⟨(R u18 Z1306 18),Z4764,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2274,(R Z5391 u86 86),Z2274,Z2274⟩,⟨Z3099,Z6472,Z3099,Z3099⟩⟩,⟨⟨Z682,Z4064,Z7441,Z682⟩,⟨Z1430,(R Z4938 u86 86),Z1430,Z1430⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5659 u96 96),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R Z3229 u118 118),(R Z6656 u44 44),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3256 127),(R Z6704 u118 118),(R u65 Z20 65)⟩,⟨Z711,(R Z4126 u86 86),Z7587,Z711⟩,⟨Z1483,Z4986,Z1483,Z1483⟩,⟨(R u113 Z2531 113),(R Z5744 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3491,Z6835,(R u1 Z213 1)⟩,⟨Z922,(R Z4306 u86 86),(R Z7732 u118 118),Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5134,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2750 u118 118),Z6027,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z406,Z3665,Z6991,Z406⟩,⟨(R u88 Z1159 88),(R Z4546 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2108 u42 42),(R Z5288 u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2991 u42 42),Z6282,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z589 u44 44),Z3861,Z7169,(R Z589 u44 44)⟩,⟨Z1341,Z4825,Z1341,Z1341⟩,⟨Z2341,Z5509,Z2341,Z2341⟩,⟨Z3122,(R Z6527 u118 118),Z3122,Z3122⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3272 63),Z6733,(R u1 Z39 1)⟩,⟨(R u15 Z731 15),Z4176,Z7639,(R u15 Z731 15)⟩,⟨Z1506,Z5035,Z1506,Z1506⟩,⟨(R u49 Z2549 49),Z5830,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3531,Z6860,(R Z270 u38 38)⟩,⟨(R u18 Z972 18),Z4368,(R Z7788 u44 44),(R u18 Z972 18)⟩,⟨(R u36 Z1828 36),Z5182,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2834 127),Z6092,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z460,Z3721,Z7065,Z460⟩,⟨Z1248,Z4694,Z1248,Z1248⟩,⟨(R u106 Z2181 106),(R Z5312 u84 84),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z3011 106),(R Z6332 u44 44),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z609,Z3886,Z7340,Z609⟩,⟨Z1389,Z4890,Z1389,Z1389⟩,⟨Z2377,Z5564,Z2377,Z2377⟩,⟨(R u127 Z3166 127),(R Z6560 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3324,Z6775,(R u1 Z104 1)⟩,⟨(R u79 Z752 79),(R (R Z4212 u84 84) u96 96),(R Z7658 u118 118),(R u79 Z752 79)⟩,⟨Z1526,(R Z5060 u84 84),Z1526,Z1526⟩,⟨(R u113 Z2633 113),Z5870,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3578,Z6900,(R u15 Z320 15)⟩,⟨(R Z1046 u17 17),Z4440,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5205 u84 84) u86 86),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6139,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z496,Z3761,Z7107,Z496⟩,⟨(R u18 Z1290 18),Z4737,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2223,(R (R Z5352 u86 86) u96 96),Z2223,Z2223⟩,⟨(R u127 Z3063 127),(R Z6444 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4032,Z7396,(R u79 Z645 79)⟩,⟨Z1406,Z4919,Z1406,Z1406⟩,⟨(R u102 Z2394 102),(R Z5605 u96 96),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3203,(R Z6596 u118 118),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z158,Z3420,Z6817,Z158⟩,⟨(R u79 Z788 79),(R Z4260 u86 86),(R Z7694 u98 98),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5083 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2694 u100 100),(R Z5990 u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3619,Z6945,(R (R Z377 u24 24) u40 40)⟩,⟨Z1086,Z4500,Z1086,Z1086⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5245 u84 84),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2946 113),Z6246,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3823,Z7127,(R u79 Z539 79)⟩,⟨Z1315,(R Z4771 u84 84),Z1315,Z1315⟩,⟨(R u106 Z2281 106),(R Z5396 u86 86),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3106,Z6480,Z3106,Z3106⟩⟩,⟨⟨Z690,Z4076,(R (R Z7451 u98 98) u118 118),Z690⟩,⟨(R Z1443 u96 96),(R Z4947 u86 86),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u104 Z2491 104),Z5681,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3235 63),Z6664,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3260 127),(R Z6712 u118 118),(R u65 Z24 65)⟩,⟨Z716,Z4138,(R Z7596 u98 98),Z716⟩,⟨Z1493,Z4990,Z1493,Z1493⟩,⟨(R u113 Z2535 113),(R Z5748 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3498,(R (R Z6843 u44 44) u98 98),(R u65 Z227 65)⟩,⟨(R Z939 u17 17),Z4314,(R Z7737 u98 98),(R Z939 u17 17)⟩,⟨(R u36 Z1771 36),(R Z5142 u96 96),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2774 u38 38),Z6040,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3680,(R (R Z6999 u98 98) u118 118),(R u1 Z426 1)⟩,⟨Z1168,Z4628,Z1168,Z1168⟩,⟨(R u106 Z2116 106),(R Z5299 u84 84),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2997 106),(R Z6286 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z594,Z3866,Z7295,Z594⟩,⟨Z1363,(R Z4838 u96 96),Z1363,Z1363⟩,⟨Z2345,Z5519,Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R Z6535 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R u127 Z3292 127),(R Z6738 u98 98),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z739 15),Z4188,(R Z7643 u98 98),(R u15 Z739 15)⟩,⟨Z1510,Z5045,Z1510,Z1510⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),Z5853,(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩⟩,⟨⟨(R u102 Z282 102),Z3540,(R Z6877 u44 44),(R u102 Z282 102)⟩,⟨Z979,Z4376,(R Z7794 u118 118),Z979⟩,⟨Z1871,Z5188,Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z6106,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z476,Z3737,Z7071,Z476⟩,⟨(R Z1261 u17 17),Z4708,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z5327 u86 86),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u63 Z3023 63),Z6348,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z613,(R Z3982 u84 84),Z7350,Z613⟩,⟨Z1394,Z4898,Z1394,Z1394⟩,⟨(R u106 Z2381 106),Z5577,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3188,(R Z6568 u98 98),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,Z6781,(R u65 Z118 65)⟩,⟨(R u15 Z759 15),(R Z4234 u84 84),Z7675,(R u15 Z759 15)⟩,⟨Z1545,(R Z5067 u84 84),Z1545,Z1545⟩,⟨Z2645,Z5955,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z335 79),Z3591,Z6926,(R u79 Z335 79)⟩,⟨Z1064,Z4454,Z1064,Z1064⟩,⟨Z1977,(R (R Z5224 u84 84) u96 96),Z1977,Z1977⟩,⟨(R u88 Z2903 88),Z6155,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u106 Z500 106),Z3765,(R Z7113 u44 44),(R u106 Z500 106)⟩,⟨(R u18 Z1296 18),Z4749,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2236,(R Z5362 u86 86),Z2236,Z2236⟩,⟨Z3086,(R Z6453 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),Z4044,(R Z7424 u98 98),(R u79 Z656 79)⟩,⟨Z1410,(R Z4924 u84 84),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5628,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3216,Z6608,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z172,Z3437,Z6821,Z172⟩,⟨(R Z810 u96 96),(R (R Z4270 u86 86) u96 96),Z7702,(R Z810 u96 96)⟩,⟨(R Z1627 u24 24),(R Z5087 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2698 u84 84) u100 100),Z5996,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u104 Z383 104),Z3637,Z6968,(R u104 Z383 104)⟩,⟨Z1096,Z4512,Z1096,Z1096⟩,⟨(R u104 Z2066 104),(R Z5254 u84 84),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2955 113),(R Z6254 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3829,(R Z7134 u98 98),(R u79 Z550 79)⟩,⟨Z1321,(R Z4783 u84 84),Z1321,Z1321⟩,⟨Z2295,(R Z5409 u86 86),Z2295,Z2295⟩,⟨Z3110,Z6491,Z3110,Z3110⟩⟩,⟨⟨Z695,Z4098,(R (R Z7481 u44 44) u118 118),Z695⟩,⟨Z1447,(R Z4951 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z5704,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),(R Z6675 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3249 127),(R Z6687 u44 44),(R u1 Z4 1)⟩,⟨Z704,Z4112,(R Z7573 u44 44),Z704⟩,⟨Z1471,Z4974,Z1471,Z1471⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5729 u96 96),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3458,(R Z6827 u118 118),(R (R Z192 u84 84) u100 100)⟩,⟨(R u18 Z876 18),(R Z4290 u86 86),(R (R Z7725 u44 44) u118 118),(R u18 Z876 18)⟩,⟨Z1659,Z5111,Z1659,Z1659⟩,⟨(R u49 Z2712 49),(R Z6012 u44 44),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3645,(R Z6977 u44 44),(R u104 Z392 104)⟩,⟨Z1148,(R Z4534 u96 96),Z1148,Z1148⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5262 u84 84) u96 96),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2972,Z6270,Z2972,Z2972⟩⟩,⟨⟨Z562,Z3847,Z7142,Z562⟩,⟨Z1333,(R Z4796 u86 86),Z1333,Z1333⟩,⟨Z2318,(R Z5415 u86 86),Z2318,Z2318⟩,⟨Z3115,Z6512,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3265 63),Z6720,(R u65 Z29 65)⟩,⟨Z721,(R Z4148 u96 96),(R Z7626 u44 44),Z721⟩,⟨Z1499,(R Z5009 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2542 49),Z5823,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z244,Z3512,Z6848,Z244⟩,⟨Z962,(R Z4328 u96 96),(R (R (R Z7761 u44 44) u98 98) u118 118),Z962⟩,⟨(R Z1812 u100 100),(R Z5147 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2806,Z6068,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),Z3697,(R Z7028 u44 44),(R u65 Z446 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4648,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2166 106),(R Z5305 u84 84),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3004,Z6292,Z3004,Z3004⟩⟩,⟨⟨Z602,Z3878,(R Z7330 u118 118),Z602⟩,⟨Z1371,(R Z4854 u96 96),Z1371,Z1371⟩,⟨Z2358,(R Z5534 u96 96),Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R Z6548 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3316 u96 96),Z6747,(R u65 Z66 65)⟩,⟨(R u79 Z745 79),(R Z4200 u84 84),(R Z7649 u98 98),(R u79 Z745 79)⟩,⟨Z1515,Z5051,Z1515,Z1515⟩,⟨(R u49 Z2598 49),Z5859,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3559,Z6886,(R u15 Z302 15)⟩,⟨Z990,Z4404,(R (R Z7846 u44 44) u118 118),Z990⟩,⟨(R u102 Z1899 102),(R (R Z5195 u84 84) u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,Z6123,Z2855,Z2855⟩⟩,⟨⟨(R Z484 u42 42),Z3746,Z7096,(R Z484 u42 42)⟩,⟨Z1274,Z4724,Z1274,Z1274⟩,⟨Z2204,(R Z5337 u86 86),Z2204,Z2204⟩,⟨(R u127 Z3049 127),Z6416,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z618,Z4000,(R Z7365 u44 44),Z618⟩,⟨Z1399,Z4907,Z1399,Z1399⟩,⟨(R u106 Z2386 106),Z5585,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3195,(R Z6584 u44 44),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3394,Z6790,(R u65 Z130 65)⟩,⟨(R u15 Z764 15),(R Z4244 u84 84),Z7682,(R u15 Z764 15)⟩,⟨(R Z1551 u86 86),(R Z5072 u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u36 Z2664 36),Z5967,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z346 79),Z3602,Z6934,(R u79 Z346 79)⟩,⟨(R Z1074 u86 86),Z4468,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2002 u40 40),(R Z5233 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),(R Z6164 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z506,Z3794,(R Z7118 u98 98),Z506⟩,⟨(R u18 Z1303 18),Z4756,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u106 Z2269 106),(R (R Z5370 u86 86) u96 96),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3095 u44 44),Z6463,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z669,(R Z4056 u84 84),(R Z7434 u98 98),Z669⟩,⟨Z1415,(R Z4934 u84 84),Z1415,Z1415⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5648,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3226,(R Z6624 u118 118),Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3253 127),(R Z6696 u118 118),(R u1 Z12 1)⟩,⟨Z708,Z4120,(R Z7583 u44 44),Z708⟩,⟨Z1480,Z4978,Z1480,Z1480⟩,⟨(R u113 Z2528 113),(R Z5740 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3467,Z6831,(R u1 Z200 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4298 u86 86),Z7729,(R u18 (R Z888 u17 17) 18)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5116 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),Z6020,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u104 Z397 104),Z3658,(R Z6987 u44 44),(R u104 Z397 104)⟩,⟨(R Z1154 u24 24),(R Z4540 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z5266 u84 84) u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2988 u42 42),(R Z6275 u44 44),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z586,Z3858,(R Z7164 u44 44),Z586⟩,⟨(R Z1338 u82 82),(R Z4815 u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2328,(R Z5443 u96 96),Z2328,Z2328⟩,⟨Z3119,Z6520,Z3119,Z3119⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3269 63),Z6728,Z35⟩,⟨(R u15 Z727 15),Z4170,(R Z7633 u98 98),(R u15 Z727 15)⟩,⟨Z1503,Z5031,Z1503,Z1503⟩,⟨(R u49 Z2546 49),Z5827,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z261,Z3524,Z6853,Z261⟩,⟨(R Z966 u84 84),Z4360,(R (R Z7768 u98 98) u118 118),(R Z966 u84 84)⟩,⟨Z1817,Z5179,Z1817,Z1817⟩,⟨(R u63 Z2821 63),(R Z6084 u44 44),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3706,(R Z7036 u118 118),(R u65 Z452 65)⟩,⟨Z1235,Z4684,Z1235,Z1235⟩,⟨(R u106 Z2174 106),(R Z5309 u84 84),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 Z3008 106),(R Z6311 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z606,Z3882,Z7335,Z606⟩,⟨Z1382,Z4877,Z1382,Z1382⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5541 u96 96),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),(R Z6556 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3320,(R Z6769 u98 98),(R u1 Z91 1)⟩,⟨(R u79 Z749 79),(R Z4208 u84 84),(R Z7655 u44 44),(R u79 Z749 79)⟩,⟨Z1519,Z5056,Z1519,Z1519⟩,⟨(R u113 Z2623 113),Z5865,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3572,(R Z6896 u44 44),(R u15 Z315 15)⟩,⟨Z1026,Z4424,(R Z7852 u118 118),Z1026⟩,⟨(R u102 Z1907 102),(R (R Z5202 u84 84) u86 86),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2881 u24 24),(R Z6132 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u106 Z489 106),Z3758,Z7104,(R u106 Z489 106)⟩,⟨Z1286,Z4733,Z1286,Z1286⟩,⟨Z2217,(R Z5348 u86 86),Z2217,Z2217⟩,⟨(R u127 Z3057 127),Z6435,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4008 u96 96),(R (R Z7390 u44 44) u118 118),(R u15 Z632 15)⟩,⟨Z1403,Z4916,Z1403,Z1403⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z5600 u96 96),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3200,Z6591,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z147,Z3412,Z6809,Z147⟩,⟨(R u15 Z768 15),(R Z4252 u84 84),(R Z7688 u98 98),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5077 u86 86) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2669,Z5980,Z2669,Z2669⟩⟩,⟨⟨(R Z374 u24 24),Z3616,(R Z6941 u44 44),(R Z374 u24 24)⟩,⟨(R u18 Z1083 18),Z4494,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u104 Z2010 104),(R Z5241 u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),Z6236,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3814,Z7124,(R u15 Z519 15)⟩,⟨Z1307,Z4767,Z1307,Z1307⟩,⟨Z2275,(R Z5393 u86 86),Z2275,Z2275⟩,⟨Z3100,(R Z6474 u44 44),Z3100,Z3100⟩⟩,⟨⟨Z684,Z4068,(R Z7442 u118 118),Z684⟩,⟨Z1436,(R Z4939 u86 86),Z1436,Z1436⟩,⟨(R Z2477 u44 44),(R Z5660 u96 96),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3232 63),Z6659,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3257 127),Z6707,(R u65 Z21 65)⟩,⟨Z712,(R Z4128 u86 86),(R Z7591 u98 98),Z712⟩,⟨Z1490,Z4987,Z1490,Z1490⟩,⟨(R u113 Z2532 113),(R Z5745 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3493,Z6836,(R u65 Z221 65)⟩,⟨Z925,(R Z4308 u86 86),(R Z7733 u98 98),Z925⟩,⟨(R (R Z1737 u38 38) u42 42),Z5136,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2762,Z6028,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z411 1),Z3666,(R Z6992 u98 98),(R u1 Z411 1)⟩,⟨(R u88 Z1161 88),(R Z4548 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2110 106),(R Z5290 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2992,Z6283,Z2992,Z2992⟩⟩,⟨⟨(R Z590 u44 44),Z3862,(R Z7170 u118 118),(R Z590 u44 44)⟩,⟨Z1343,(R Z4827 u96 96),Z1343,Z1343⟩,⟨Z2342,(R Z5510 u96 96),Z2342,Z2342⟩,⟨Z3123,(R Z6528 u118 118),Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3273 63),Z6735,(R u1 Z40 1)⟩,⟨(R u15 Z732 15),Z4178,Z7640,(R u15 Z732 15)⟩,⟨Z1507,Z5042,Z1507,Z1507⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5832,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3536,Z6871,(R Z271 u38 38)⟩,⟨(R u18 Z973 18),Z4370,(R (R Z7789 u44 44) u118 118),(R u18 Z973 18)⟩,⟨(R u36 Z1834 36),Z5183,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2837 127),(R Z6095 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z465,Z3722,Z7067,Z465⟩,⟨(R Z1256 u17 17),Z4696,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u106 (R Z2183 u98 98) 106),(R Z5315 u86 86),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z3013,Z6335,Z3013,Z3013⟩⟩,⟨⟨Z610,Z3976,(R Z7341 u118 118),Z610⟩,⟨Z1390,Z4891,Z1390,Z1390⟩,⟨Z2378,Z5565,Z2378,Z2378⟩,⟨Z3175,(R (R Z6563 u98 98) u118 118),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3325,Z6776,(R u65 Z115 65)⟩,⟨(R u79 Z753 79),(R Z4222 u84 84),Z7659,(R u79 Z753 79)⟩,⟨Z1532,(R Z5061 u84 84),Z1532,Z1532⟩,⟨(R u113 Z2634 113),Z5871,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3579,Z6917,(R u79 Z328 79)⟩,⟨(R Z1048 u17 17),Z4448,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u102 Z1959 102),(R (R Z5206 u84 84) u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6148,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z497,Z3762,(R Z7108 u98 98),Z497⟩,⟨Z1291,(R Z4740 u96 96),Z1291,Z1291⟩,⟨Z2224,(R Z5355 u86 86),Z2224,Z2224⟩,⟨Z3068,Z6446,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),Z4034,(R Z7397 u118 118),(R u79 Z646 79)⟩,⟨Z1407,Z4920,Z1407,Z1407⟩,⟨Z2401,(R Z5606 u96 96),Z2401,Z2401⟩,⟨Z3209,Z6599,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3432,Z6818,(R u36 Z159 36)⟩,⟨(R u79 Z789 79),(R Z4262 u86 86),(R (R Z7695 u98 98) u118 118),(R u79 Z789 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5084 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2695 u84 84),(R Z5991 u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3620,(R Z6961 u98 98),(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1093 18),Z4502,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5246 u84 84),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2947 113),Z6248,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3826,(R Z7128 u98 98),(R u79 Z543 79)⟩,⟨Z1317,(R (R Z4773 u84 84) u96 96),Z1317,Z1317⟩,⟨(R u106 Z2284 106),(R Z5404 u86 86),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3107,Z6484,Z3107,Z3107⟩⟩,⟨⟨Z691,(R Z4078 u96 96),(R Z7456 u44 44),Z691⟩,⟨(R Z1444 u84 84),(R Z4948 u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u104 Z2498 104),Z5683,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3237 63),(R Z6667 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3261 127),Z6713,(R u65 Z25 65)⟩,⟨Z717,Z4140,(R Z7600 u44 44),Z717⟩,⟨Z1494,(R Z5004 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2536 113),(R Z5749 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3500,(R Z6844 u98 98),(R u65 Z232 65)⟩,⟨(R Z940 u17 17),Z4316,(R (R Z7739 u98 98) u118 118),(R Z940 u17 17)⟩,⟨Z1782,(R Z5143 u96 96),Z1782,Z1782⟩,⟨(R Z2776 u38 38),Z6052,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3683,(R Z7004 u44 44),(R u65 Z434 65)⟩,⟨Z1181,Z4634,Z1181,Z1181⟩,⟨Z2121,(R Z5300 u84 84),Z2121,Z2121⟩,⟨Z2998,(R Z6287 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z595,Z3868,Z7296,Z595⟩,⟨Z1364,Z4845,Z1364,Z1364⟩,⟨Z2347,Z5520,Z2347,Z2347⟩,⟨(R u63 Z3137 63),(R Z6536 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3293 127),Z6739,(R u1 Z44 1)⟩,⟨(R u15 Z741 15),(R (R Z4190 u84 84) u86 86),(R Z7644 u98 98),(R u15 Z741 15)⟩,⟨Z1511,Z5046,Z1511,Z1511⟩,⟨Z2594,Z5855,Z2594,Z2594⟩⟩,⟨⟨(R u102 Z288 102),Z3542,Z6878,(R u102 Z288 102)⟩,⟨Z980,(R Z4378 u96 96),Z7795,Z980⟩,⟨(R Z1892 u38 38),Z5189,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2847 127),Z6107,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z480,Z3739,Z7079,Z480⟩,⟨Z1262,Z4710,Z1262,Z1262⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5328 u86 86),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3024 63),Z6404,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z614,(R Z3984 u84 84),(R Z7351 u118 118),Z614⟩,⟨Z1395,Z4899,Z1395,Z1395⟩,⟨(R u102 Z2382 102),Z5581,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3189,Z6572,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,Z6782,(R u65 Z126 65)⟩,⟨(R u15 Z760 15),(R Z4236 u84 84),(R Z7678 u44 44),(R u15 Z760 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5068 u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2647,Z5956,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z340 79),Z3593,(R Z6927 u44 44),(R u79 Z340 79)⟩,⟨Z1065,Z4456,Z1065,Z1065⟩,⟨Z1989,(R Z5227 u84 84),Z1989,Z1989⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6156,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u106 Z501 106),Z3771,Z7114,(R u106 Z501 106)⟩,⟨(R u18 Z1297 18),Z4750,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2237,(R (R Z5365 u86 86) u96 96),Z2237,Z2237⟩,⟨Z3089,(R Z6455 u98 98),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z657 79),Z4046,Z7425,(R u79 Z657 79)⟩,⟨Z1411,(R (R Z4926 u84 84) u96 96),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5630,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3219,(R Z6611 u44 44),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3451,Z6823,(R Z188 u84 84)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4271 u86 86) u96 96),(R Z7703 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1628 u24 24),Z5103,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6000,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u88 Z385 88),Z3639,Z6970,(R u88 Z385 88)⟩,⟨(R Z1100 u24 24),(R Z4522 u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5255 u84 84),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6255 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3830,(R (R Z7135 u98 98) u118 118),(R u79 Z551 79)⟩,⟨Z1324,(R Z4785 u86 86),Z1324,Z1324⟩,⟨Z2300,(R Z5411 u86 86),Z2300,Z2300⟩,⟨Z3111,Z6492,Z3111,Z3111⟩⟩,⟨⟨Z696,Z4100,Z7483,Z696⟩,⟨Z1452,Z4966,Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z5707,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),(R Z6679 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3250 127),(R Z6688 u44 44),(R u1 Z5 1)⟩,⟨Z705,Z4114,(R Z7576 u118 118),Z705⟩,⟨Z1473,Z4975,Z1473,Z1473⟩,⟨(R u113 Z2525 113),(R Z5730 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3460,Z6828,(R (R Z193 u84 84) u100 100)⟩,⟨(R u18 Z877 18),(R Z4292 u86 86),(R Z7726 u44 44),(R u18 Z877 18)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5112,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z6016,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3651,Z6978,(R u88 Z393 88)⟩,⟨(R Z1150 u24 24),(R Z4536 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2083,(R (R Z5263 u84 84) u96 96),Z2083,Z2083⟩,⟨Z2978,Z6271,Z2978,Z2978⟩⟩,⟨⟨Z565,Z3848,Z7144,Z565⟩,⟨(R Z1335 u82 82),(R Z4797 u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2319,(R Z5416 u86 86),Z2319,Z2319⟩,⟨Z3116,(R Z6515 u44 44),Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3266 63),(R Z6721 u98 98),(R u65 Z30 65)⟩,⟨Z722,Z4158,(R Z7630 u118 118),Z722⟩,⟨Z1500,(R Z5010 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z5824,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z247,Z3514,Z6850,Z247⟩,⟨Z963,Z4340,(R Z7763 u98 98),Z963⟩,⟨(R Z1813 u100 100),Z5166,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2814 63),Z6071,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3699,(R (R Z7029 u44 44) u118 118),(R u65 Z447 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4675,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2168 106),(R Z5306 u84 84),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3005 106),Z6300,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z603,Z3879,Z7331,Z603⟩,⟨Z1375,(R Z4855 u96 96),Z1375,Z1375⟩,⟨Z2364,(R Z5538 u96 96),Z2364,Z2364⟩,⟨(R u127 Z3153 127),(R (R Z6551 u44 44) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3317,Z6764,(R (R Z87 u82 82) u98 98)⟩,⟨(R u79 Z746 79),(R Z4202 u84 84),(R (R Z7650 u98 98) u118 118),(R u79 Z746 79)⟩,⟨Z1516,Z5052,Z1516,Z1516⟩,⟨(R u49 Z2610 49),Z5861,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3560,Z6889,(R u15 Z305 15)⟩,⟨(R Z995 u24 24),Z4408,(R Z7847 u44 44),(R Z995 u24 24)⟩,⟨(R u102 Z1900 102),(R (R Z5196 u84 84) u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2859,Z6124,Z2859,Z2859⟩⟩,⟨⟨(R Z485 u42 42),Z3747,(R Z7097 u98 98),(R Z485 u42 42)⟩,⟨Z1282,Z4726,Z1282,Z1282⟩,⟨(R Z2211 u44 44),(R Z5338 u86 86),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3050 127),Z6420,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4002,Z7367,(R u15 Z619 15)⟩,⟨Z1400,(R Z4910 u96 96),Z1400,Z1400⟩,⟨(R u106 Z2387 106),Z5586,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3196,Z6587,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z139,Z3395,(R Z6791 u118 118),Z139⟩,⟨(R u15 Z765 15),(R Z4246 u84 84),(R Z7685 u118 118),(R u15 Z765 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5074 u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2665,Z5968,Z2665,Z2665⟩⟩,⟨⟨Z349,Z3613,Z6935,Z349⟩,⟨Z1075,(R Z4470 u96 96),Z1075,Z1075⟩,⟨(R u104 Z2004 104),(R Z5234 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2926 49),Z6166,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z512,Z3799,Z7119,Z512⟩,⟨Z1304,(R Z4757 u96 96),Z1304,Z1304⟩,⟨(R u106 Z2271 106),(R (R Z5371 u86 86) u96 96),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3096 u44 44),Z6464,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z671,(R Z4058 u86 86),Z7435,Z671⟩,⟨Z1423,(R Z4935 u84 84),Z1423,Z1423⟩,⟨Z2454,Z5649,Z2454,Z2454⟩,⟨(R Z3227 u118 118),Z6627,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R u127 Z3254 127),Z6700,(R (R u1 Z18 1) u17 17)⟩,⟨Z709,(R Z4122 u84 84),Z7584,Z709⟩,⟨Z1481,(R Z4980 u96 96),Z1481,Z1481⟩,⟨(R u113 Z2529 113),(R Z5741 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3488,Z6833,(R u1 Z201 1)⟩,⟨(R u18 (R Z889 u17 17) 18),(R Z4300 u86 86),(R Z7730 u118 118),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5123,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6023 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3661,Z6989,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u88 Z1156 88),(R Z4542 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2105 u42 42),(R (R Z5267 u84 84) u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2989 u42 42),(R Z6276 u44 44),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z587 u44 44),Z3859,(R (R Z7165 u44 44) u118 118),(R Z587 u44 44)⟩,⟨(R Z1339 u82 82),Z4822,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2338,(R Z5460 u96 96),Z2338,Z2338⟩,⟨Z3120,Z6521,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3270 63),(R Z6729 u118 118),(R u1 Z37 1)⟩,⟨(R u15 Z728 15),Z4172,Z7634,(R u15 Z728 15)⟩,⟨Z1504,Z5032,Z1504,Z1504⟩,⟨(R u49 Z2547 49),Z5828,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z264,Z3525,(R Z6854 u118 118),Z264⟩,⟨(R Z967 u84 84),Z4364,Z7773,(R Z967 u84 84)⟩,⟨(R u36 Z1821 36),Z5180,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2824 63),Z6087,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z455,Z3716,Z7056,Z455⟩,⟨Z1236,Z4688,Z1236,Z1236⟩,⟨(R u106 Z2175 106),(R Z5310 u84 84),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3009,(R Z6312 u98 98),Z3009,Z3009⟩⟩,⟨⟨Z607,Z3883,(R Z7338 u44 44),Z607⟩,⟨Z1383,Z4878,Z1383,Z1383⟩,⟨(R (R Z2374 u38 38) u42 42),Z5561,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3164 127),(R Z6558 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3321,Z6770,(R u1 Z92 1)⟩,⟨(R u79 Z750 79),(R (R Z4210 u84 84) u96 96),Z7656,(R u79 Z750 79)⟩,⟨Z1520,(R (R Z5057 u84 84) u86 86),Z1520,Z1520⟩,⟨(R u113 Z2624 113),Z5868,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3574,Z6898,(R u15 Z317 15)⟩,⟨Z1031,(R Z4426 u96 96),Z1031,Z1031⟩,⟨Z1923,(R (R Z5203 u84 84) u86 86),Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u40 40),Z6135,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z492 106),Z3759,(R Z7105 u118 118),(R u106 Z492 106)⟩,⟨Z1287,(R Z4734 u84 84),Z1287,Z1287⟩,⟨Z2218,(R Z5349 u86 86),Z2218,Z2218⟩,⟨(R u127 Z3061 127),Z6436,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4020,Z7392,(R u15 Z633 15)⟩,⟨Z1404,Z4917,Z1404,Z1404⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z5603 u96 96),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3201,Z6592,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3417,(R Z6813 u44 44),(R u36 Z148 36)⟩,⟨(R u79 Z785 79),(R Z4254 u86 86),(R (R Z7692 u44 44) u98 98),(R u79 Z785 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5080 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2678,Z5983,Z2678,Z2678⟩⟩,⟨⟨(R Z375 u40 40),Z3617,Z6943,(R Z375 u40 40)⟩,⟨Z1084,Z4496,Z1084,Z1084⟩,⟨Z2029,(R Z5243 u84 84),Z2029,Z2029⟩,⟨(R u113 Z2940 113),Z6242,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3816,Z7125,(R u15 Z524 15)⟩,⟨(R u18 Z1308 18),(R (R Z4768 u84 84) u86 86),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2278,(R Z5394 u86 86),Z2278,Z2278⟩,⟨Z3101,(R Z6475 u44 44),Z3101,Z3101⟩⟩,⟨⟨Z688,Z4070,(R Z7444 u98 98),Z688⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z4941 u86 86) u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R Z2478 u40 40),(R Z5661 u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3233 63),Z6660,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3258 127),Z6708,(R u65 Z22 65)⟩,⟨Z714,Z4132,(R (R Z7592 u44 44) u98 98),Z714⟩,⟨Z1491,Z4988,Z1491,Z1491⟩,⟨(R u113 Z2533 113),(R Z5746 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3495,(R Z6837 u118 118),(R u65 Z225 65)⟩,⟨Z926,(R Z4310 u86 86),(R Z7735 u98 98),Z926⟩,⟨Z1765,Z5137,Z1765,Z1765⟩,⟨Z2768,Z6031,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z414 1),Z3668,(R (R Z6996 u44 44) u98 98),(R u1 Z414 1)⟩,⟨(R u88 Z1162 88),(R Z4550 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2112 106),(R Z5291 u84 84),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z2994 106),Z6284,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z591 u44 44),Z3863,Z7171,(R Z591 u44 44)⟩,⟨Z1344,Z4834,Z1344,Z1344⟩,⟨Z2343,Z5517,Z2343,Z2343⟩,⟨Z3124,Z6532,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R u63 Z3274 63),Z6736,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z735 15),Z4184,(R Z7641 u118 118),(R u15 Z735 15)⟩,⟨Z1508,Z5043,Z1508,Z1508⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5833,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3538,(R Z6875 u44 44),(R Z272 u38 38)⟩,⟨(R u18 Z974 18),Z4372,(R Z7790 u44 44),(R u18 Z974 18)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5185,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u127 Z2840 127),Z6099,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z470,Z3733,Z7069,Z470⟩,⟨(R Z1259 u17 17),Z4700,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u106 (R Z2184 u98 98) 106),(R (R Z5316 u86 86) u96 96),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z3018,Z6340,Z3018,Z3018⟩⟩,⟨⟨Z611,Z3978,Z7342,Z611⟩,⟨Z1392,Z4894,Z1392,Z1392⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5572,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3177,(R (R Z6564 u98 98) u118 118),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3326,(R Z6777 u118 118),(R u65 Z116 65)⟩,⟨(R u79 Z755 79),(R Z4224 u84 84),(R Z7662 u44 44),(R u79 Z755 79)⟩,⟨Z1533,(R (R Z5062 u84 84) u96 96),Z1533,Z1533⟩,⟨(R u113 Z2635 113),Z5891,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3585,Z6920,(R u79 Z331 79)⟩,⟨(R Z1049 u17 17),Z4450,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5207 u84 84) u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u88 Z2892 88),(R Z6151 u44 44),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u106 Z498 106),Z3763,Z7109,(R u106 Z498 106)⟩,⟨Z1292,Z4745,Z1292,Z1292⟩,⟨Z2225,(R Z5359 u86 86),Z2225,Z2225⟩,⟨Z3071,Z6448,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),Z4036,Z7422,(R u79 Z647 79)⟩,⟨Z1408,(R (R Z4921 u84 84) u86 86),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5607 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3210,Z6600,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3434,(R Z6819 u98 98),(R u36 Z160 36)⟩,⟨(R u79 Z791 79),(R Z4264 u86 86),(R Z7696 u98 98),(R u79 Z791 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5085 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z5992 u98 98),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3632,Z6965,(R (R Z379 u24 24) u40 40)⟩,⟨(R u18 Z1094 18),Z4506,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u104 Z2064 104),(R (R Z5247 u84 84) u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2952 113),Z6250,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3827,(R Z7131 u98 98),(R u79 Z544 79)⟩,⟨Z1318,(R Z4780 u84 84),Z1318,Z1318⟩,⟨Z2287,(R Z5405 u86 86),Z2287,Z2287⟩,⟨Z3108,(R Z6487 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z693,(R Z4080 u96 96),Z7458,Z693⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z4949 u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2503,Z5686,Z2503,Z2503⟩,⟨(R u63 Z3238 63),(R Z6668 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3262 127),Z6715,(R u65 Z26 65)⟩,⟨Z718,Z4142,Z7604,Z718⟩,⟨Z1495,(R Z5006 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2537 113),(R Z5750 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3505,(R Z6845 u98 98),(R u65 Z237 65)⟩,⟨(R Z941 u17 17),Z4320,(R Z7740 u98 98),(R Z941 u17 17)⟩,⟨Z1783,(R Z5144 u96 96),Z1783,Z1783⟩,⟨(R Z2777 u38 38),Z6056,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3684,Z7006,(R u65 Z437 65)⟩,⟨(R u88 Z1218 88),Z4636,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2135,(R Z5302 u84 84),Z2135,Z2135⟩,⟨(R u106 Z3001 106),(R Z6288 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z599,Z3873,Z7304,Z599⟩,⟨Z1366,Z4848,Z1366,Z1366⟩,⟨Z2348,(R Z5521 u96 96),Z2348,Z2348⟩,⟨(R u63 Z3139 63),(R Z6539 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R u127 Z3295 127),(R Z6743 u44 44),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z742 79),(R (R Z4192 u84 84) u86 86),(R Z7646 u98 98),(R u79 Z742 79)⟩,⟨Z1512,Z5047,Z1512,Z1512⟩,⟨(R u49 Z2595 49),Z5856,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3543,(R Z6879 u118 118),(R u102 Z291 102)⟩,⟨(R u18 Z984 18),(R Z4380 u96 96),(R Z7796 u118 118),(R u18 Z984 18)⟩,⟨(R Z1893 u38 38),Z5191,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2849 127),Z6108,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3741,(R Z7080 u118 118),(R Z481 u42 42)⟩,⟨Z1264,Z4712,Z1264,Z1264⟩,⟨(R u106 (R Z2188 u98 98) 106),(R (R Z5329 u86 86) u96 96),(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨(R u63 Z3025 63),Z6408,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z615,(R Z3986 u86 86),(R Z7353 u98 98),Z615⟩,⟨Z1396,Z4900,Z1396,Z1396⟩,⟨(R u102 Z2383 102),Z5582,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3191,Z6579,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3378,(R Z6783 u98 98),(R u65 Z127 65)⟩,⟨(R u15 Z761 15),(R Z4238 u84 84),(R Z7679 u44 44),(R u15 Z761 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5069 u84 84),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u36 Z2655 36),Z5959,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u79 Z341 79),Z3594,Z6929,(R u79 Z341 79)⟩,⟨(R Z1070 u86 86),Z4460,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1990,(R Z5229 u84 84),Z1990,Z1990⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6159,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z502,Z3773,Z7115,Z502⟩,⟨Z1298,(R Z4751 u84 84),Z1298,Z1298⟩,⟨Z2238,(R (R Z5367 u86 86) u96 96),Z2238,Z2238⟩,⟨(R Z3092 u44 44),(R Z6456 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),Z4048,(R Z7429 u44 44),(R u79 Z658 79)⟩,⟨Z1412,(R Z4929 u84 84),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5639,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3222,(R Z6612 u44 44),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3452,(R Z6824 u44 44),(R Z189 u100 100)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4272 u86 86) u96 96),Z7709,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1629,(R Z5104 u96 96),Z1629,Z1629⟩,⟨Z2700,Z6007,Z2700,Z2700⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3641,Z6971,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1129,(R Z4524 u96 96),Z1129,Z1129⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5256 u84 84),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2958 113),(R Z6256 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3831,(R Z7136 u98 98),(R u79 Z555 79)⟩,⟨Z1326,(R Z4786 u86 86),Z1326,Z1326⟩,⟨Z2303,(R Z5412 u86 86),Z2303,Z2303⟩,⟨Z3112,(R Z6495 u98 98),Z3112,Z3112⟩⟩,⟨⟨Z697,Z4104,(R Z7486 u118 118),Z697⟩,⟨Z1464,(R Z4968 u96 96),Z1464,Z1464⟩,⟨(R u49 Z2514 49),(R Z5726 u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),(R Z6680 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3251 127),Z6692,(R u1 Z8 1)⟩,⟨Z706,Z4116,Z7577,Z706⟩,⟨Z1478,Z4976,Z1478,Z1478⟩,⟨(R u113 Z2526 113),(R Z5731 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z194,Z3463,(R Z6829 u98 98),Z194⟩,⟨(R u18 (R Z886 u17 17) 18),(R Z4294 u86 86),Z7727,(R u18 (R Z886 u17 17) 18)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5113,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),Z6018,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3652,Z6979,(R u104 Z394 104)⟩,⟨(R Z1151 u24 24),(R Z4538 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2095,(R (R Z5264 u84 84) u96 96),Z2095,Z2095⟩,⟨(R Z2986 u42 42),Z6272,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z576,Z3849,Z7151,Z576⟩,⟨(R Z1336 u82 82),(R Z4802 u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2321,(R Z5417 u86 86),Z2321,Z2321⟩,⟨Z3117,(R Z6516 u44 44),Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3267 63),Z6722,(R u65 Z32 65)⟩,⟨Z723,Z4160,Z7631,Z723⟩,⟨Z1501,(R Z5011 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2544 49),Z5825,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z250,Z3517,(R Z6851 u44 44),Z250⟩,⟨(R Z964 u84 84),Z4354,(R (R Z7766 u98 98) u118 118),(R Z964 u84 84)⟩,⟨(R Z1814 u100 100),Z5168,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2815 63),Z6079,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3701,(R Z7030 u44 44),(R u65 Z449 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4676,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2169 106),(R Z5307 u84 84),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3006,Z6304,Z3006,Z3006⟩⟩,⟨⟨Z604,Z3880,Z7332,Z604⟩,⟨Z1376,(R Z4857 u96 96),Z1376,Z1376⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5539 u96 96),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z6552 u44 44) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z88,Z3318,Z6767,Z88⟩,⟨(R u79 Z747 79),(R Z4204 u84 84),(R Z7651 u98 98),(R u79 Z747 79)⟩,⟨Z1517,Z5053,Z1517,Z1517⟩,⟨(R u113 Z2621 113),Z5863,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3561,Z6890,(R u15 Z308 15)⟩,⟨Z1023,Z4412,(R (R Z7848 u44 44) u118 118),Z1023⟩,⟨(R u102 Z1905 102),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2860,Z6128,Z2860,Z2860⟩⟩,⟨⟨Z486,Z3749,Z7098,Z486⟩,⟨Z1283,Z4728,Z1283,Z1283⟩,⟨(R Z2212 u44 44),(R Z5339 u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3051 127),Z6428,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4006 u96 96),(R Z7386 u118 118),(R u15 Z621 15)⟩,⟨Z1401,Z4913,Z1401,Z1401⟩,⟨(R u102 Z2388 102),(R Z5587 u96 96),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3197,Z6588,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z141,Z3397,Z6806,Z141⟩,⟨(R u15 Z766 15),(R Z4248 u84 84),Z7686,(R u15 Z766 15)⟩,⟨Z1553,(R Z5075 u86 86),Z1553,Z1553⟩,⟨(R u36 Z2666 36),Z5971,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z353,Z3614,(R Z6936 u98 98),Z353⟩,⟨(R u18 Z1081 18),(R Z4472 u96 96),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u104 Z2006 104),(R (R Z5236 u84 84) u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2927 49),Z6168,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3810,Z7120,(R u15 Z513 15)⟩,⟨(R u18 Z1305 18),Z4763,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u106 Z2272 106),(R (R Z5372 u86 86) u96 96),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3097 u44 44),Z6471,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z678,(R Z4060 u86 86),(R Z7439 u44 44),Z678⟩,⟨Z1424,(R Z4936 u84 84),Z1424,Z1424⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5655 u96 96),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R Z3228 u118 118),Z6628,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3255 127),(R Z6703 u118 118),(R u65 Z19 65)⟩,⟨Z710,(R Z4124 u84 84),Z7585,Z710⟩,⟨Z1482,Z4983,Z1482,Z1482⟩,⟨(R u113 Z2530 113),(R Z5743 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3489,(R Z6834 u44 44),(R u1 Z206 1)⟩,⟨Z917,(R Z4302 u86 86),Z7731,Z917⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5127 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6024 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3663,(R Z6990 u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u88 Z1158 88),(R Z4544 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2107 u42 42),(R Z5287 u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2990 u42 42),Z6278,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z588 u44 44),Z3860,(R Z7166 u44 44),(R Z588 u44 44)⟩,⟨(R Z1340 u82 82),Z4824,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2339,(R Z5462 u96 96),Z2339,Z2339⟩,⟨Z3121,Z6524,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R u63 Z3271 63),Z6732,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z730 15),Z4174,(R Z7638 u44 44),(R u15 Z730 15)⟩,⟨Z1505,Z5034,Z1505,Z1505⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5829,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3527,Z6855,(R Z269 u38 38)⟩,⟨Z969,Z4366,Z7784,Z969⟩,⟨(R u36 Z1822 36),Z5181,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2826 63),Z6088,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z459,Z3719,Z7057,Z459⟩,⟨Z1247,Z4692,Z1247,Z1247⟩,⟨(R u106 Z2178 106),(R Z5311 u84 84),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z3010 106),Z6316,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z608,Z3885,Z7339,Z608⟩,⟨Z1388,Z4879,Z1388,Z1388⟩,⟨(R u106 Z2375 106),Z5562,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3165 127),(R Z6559 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3322,(R Z6774 u44 44),(R u1 Z100 1)⟩,⟨(R u79 Z751 79),(R (R Z4211 u84 84) u96 96),Z7657,(R u79 Z751 79)⟩,⟨Z1524,(R Z5059 u84 84),Z1524,Z1524⟩,⟨(R u113 Z2632 113),Z5869,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3575,(R Z6899 u118 118),(R u15 Z318 15)⟩,⟨Z1032,(R Z4428 u96 96),Z1032,Z1032⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5204 u84 84) u86 86),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6136,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z495 106),Z3760,Z7106,(R u106 Z495 106)⟩,⟨Z1288,(R Z4735 u86 86),Z1288,Z1288⟩,⟨Z2219,(R Z5350 u86 86),Z2219,Z2219⟩,⟨(R u127 Z3062 127),Z6440,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4028,(R Z7395 u118 118),(R u15 Z634 15)⟩,⟨Z1405,Z4918,Z1405,Z1405⟩,⟨(R u106 Z2393 106),(R Z5604 u96 96),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3202,(R Z6595 u118 118),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3418,Z6815,(R u36 Z150 36)⟩,⟨(R u79 Z786 79),(R Z4258 u86 86),(R Z7693 u98 98),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5082 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2684,Z5984,Z2684,Z2684⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3618,(R Z6944 u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1085,Z4498,Z1085,Z1085⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5244 u84 84),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2943 113),Z6244,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3817,(R Z7126 u118 118),(R u15 Z531 15)⟩,⟨Z1311,(R Z4770 u84 84),Z1311,Z1311⟩,⟨(R u106 Z2280 106),(R Z5395 u86 86),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3105,(R Z6476 u44 44),Z3105,Z3105⟩⟩,⟨⟨Z689,Z4072,(R Z7450 u98 98),Z689⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z4944 u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5662 u96 96),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3234 63),Z6663,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3259 127),(R Z6711 u118 118),(R u65 Z23 65)⟩,⟨Z715,Z4136,(R (R Z7595 u98 98) u118 118),Z715⟩,⟨Z1492,Z4989,Z1492,Z1492⟩,⟨(R u113 Z2534 113),(R Z5747 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3496,Z6838,(R u65 Z226 65)⟩,⟨(R Z938 u17 17),(R Z4312 u86 86),(R (R Z7736 u44 44) u98 98),(R Z938 u17 17)⟩,⟨(R u36 Z1770 36),(R Z5140 u96 96),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2771,Z6038,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z415 1),Z3670,(R Z6998 u98 98),(R u1 Z415 1)⟩,⟨(R u88 Z1165 88),(R Z4552 u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2113 106),(R Z5298 u84 84),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2995,(R Z6285 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z593,Z3864,(R Z7172 u118 118),Z593⟩,⟨Z1345,Z4836,Z1345,Z1345⟩,⟨Z2344,Z5518,Z2344,Z2344⟩,⟨(R u63 Z3127 63),(R Z6534 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3291 127),Z6737,(R u1 Z42 1)⟩,⟨(R u15 Z737 15),Z4186,Z7642,(R u15 Z737 15)⟩,⟨Z1509,Z5044,Z1509,Z1509⟩,⟨(R u113 Z2569 113),Z5834,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3539,(R (R Z6876 u44 44) u118 118),(R Z273 u38 38)⟩,⟨Z978,Z4374,Z7791,Z978⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5187,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u127 Z2841 127),Z6100,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z471,Z3735,Z7070,Z471⟩,⟨(R Z1260 u17 17),Z4704,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u106 Z2185 106),(R Z5326 u86 86),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 Z3019 63),(R Z6344 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z612,Z3980,(R Z7343 u98 98),Z612⟩,⟨Z1393,Z4897,Z1393,Z1393⟩,⟨(R u106 Z2380 106),Z5573,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3186,(R Z6567 u98 98),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,Z6778,(R u65 Z117 65)⟩,⟨(R u79 Z757 79),(R Z4232 u84 84),Z7664,(R u79 Z757 79)⟩,⟨Z1536,(R Z5065 u84 84),Z1536,Z1536⟩,⟨(R u113 Z2636 113),Z5942,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3589,(R Z6922 u98 98),(R u79 Z334 79)⟩,⟨Z1063,Z4452,Z1063,Z1063⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R Z5222 u84 84),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6152 u44 44),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z499,Z3764,Z7110,Z499⟩,⟨(R u18 Z1293 18),Z4747,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2229,(R Z5361 u86 86),Z2229,Z2229⟩,⟨Z3084,Z6452,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z648 79),Z4040,Z7423,(R u79 Z648 79)⟩,⟨Z1409,(R Z4923 u84 84),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5627,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3213,Z6607,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3436,Z6820,(R u36 Z161 36)⟩,⟨(R u79 Z793 79),(R Z4266 u86 86),(R Z7700 u44 44),(R u79 Z793 79)⟩,⟨Z1619,(R Z5086 u86 86),Z1619,Z1619⟩,⟨(R (R Z2697 u84 84) u100 100),Z5994,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u88 Z382 88),Z3635,(R Z6966 u44 44),(R u88 Z382 88)⟩,⟨(R u18 Z1095 18),Z4510,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u104 Z2065 104),(R Z5253 u84 84),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2953 113),Z6252,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3828,(R (R Z7132 u44 44) u98 98),(R u79 Z545 79)⟩,⟨Z1320,(R Z4782 u84 84),Z1320,Z1320⟩,⟨(R Z2293 u100 100),(R Z5408 u86 86),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3109,(R Z6488 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z694,Z4092,(R Z7459 u118 118),Z694⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z4950 u86 86),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u49 Z2509 49),Z5703,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),Z6672,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3263 127),Z6716,(R u65 Z27 65)⟩,⟨Z719,Z4144,Z7611,Z719⟩,⟨Z1496,(R Z5007 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R Z5751 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3508,(R (R Z6846 u98 98) u118 118),(R u65 Z238 65)⟩,⟨Z960,Z4322,(R Z7745 u98 98),Z960⟩,⟨Z1791,(R Z5145 u96 96),Z1791,Z1791⟩,⟨(R Z2778 u38 38),(R Z6063 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3686,(R Z7007 u118 118),(R u65 Z440 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4640,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2163 106),(R Z5303 u84 84),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3002,Z6290,Z3002,Z3002⟩⟩,⟨⟨Z600,Z3874,(R Z7305 u118 118),Z600⟩,⟨Z1369,(R Z4851 u96 96),Z1369,Z1369⟩,⟨Z2351,Z5530,Z2351,Z2351⟩,⟨(R u63 Z3140 63),(R Z6540 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3296 127),Z6745,(R u65 Z62 65)⟩,⟨(R u79 Z743 79),(R Z4196 u84 84),(R (R Z7647 u44 44) u98 98),(R u79 Z743 79)⟩,⟨Z1513,Z5049,Z1513,Z1513⟩,⟨(R u49 Z2596 49),Z5857,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3553,(R Z6881 u118 118),(R Z294 u86 86)⟩,⟨(R u18 Z985 18),Z4392,(R Z7809 u44 44),(R u18 Z985 18)⟩,⟨(R Z1894 u38 38),Z5192,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),Z6112,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z482 u42 42),Z3742,Z7081,(R Z482 u42 42)⟩,⟨Z1265,Z4716,Z1265,Z1265⟩,⟨Z2189,(R Z5332 u86 86),Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R Z6411 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z616,Z3992,(R (R Z7357 u44 44) u98 98),Z616⟩,⟨Z1397,(R Z4904 u84 84),Z1397,Z1397⟩,⟨Z2384,Z5583,Z2384,Z2384⟩,⟨Z3192,Z6580,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3380,Z6784,(R u65 Z128 65)⟩,⟨(R u15 Z762 15),(R Z4239 u84 84),(R (R Z7680 u44 44) u118 118),(R u15 Z762 15)⟩,⟨(R Z1549 u96 96),(R Z5070 u84 84),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u36 Z2657 36),Z5960,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u79 Z343 79),Z3595,(R Z6930 u118 118),(R u79 Z343 79)⟩,⟨(R Z1071 u86 86),Z4464,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1998 u40 40),(R Z5231 u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2912,Z6160,Z2912,Z2912⟩⟩,⟨⟨(R u106 Z503 106),Z3774,(R Z7116 u118 118),(R u106 Z503 106)⟩,⟨(R u18 Z1299 18),(R Z4752 u86 86),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2240,(R (R Z5368 u86 86) u96 96),Z2240,Z2240⟩,⟨Z3093,Z6459,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z659 79),Z4052,Z7431,(R u79 Z659 79)⟩,⟨Z1413,(R Z4931 u84 84),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5643,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3224 u118 118),Z6615,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3455,Z6825,(R (R Z190 u84 84) u100 100)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4282 u86 86),Z7720,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1630 u24 24),Z5109,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),Z6008,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z390,Z3642,(R Z6972 u98 98),Z390⟩,⟨Z1141,(R Z4530 u96 96),Z1141,Z1141⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5257 u84 84),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2965,Z6260,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),Z3832,Z7139,(R u79 Z556 79)⟩,⟨Z1327,(R (R Z4788 u86 86) u96 96),Z1327,Z1327⟩,⟨Z2304,(R Z5413 u86 86),Z2304,Z2304⟩,⟨Z3113,(R Z6496 u98 98),Z3113,Z3113⟩⟩,⟨⟨Z702,Z4106,Z7567,Z702⟩,⟨Z1465,Z4971,Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R Z5727 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),(R (R Z6683 u44 44) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37720 ok37720)
