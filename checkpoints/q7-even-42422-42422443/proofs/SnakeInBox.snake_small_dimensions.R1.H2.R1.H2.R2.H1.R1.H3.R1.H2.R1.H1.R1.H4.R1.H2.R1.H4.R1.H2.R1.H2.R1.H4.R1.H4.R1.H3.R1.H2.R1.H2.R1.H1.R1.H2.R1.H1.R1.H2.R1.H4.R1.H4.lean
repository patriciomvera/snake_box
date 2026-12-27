import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s23307 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981891933633462330) (lf 90117) (lf 90117)) (node (lf 4362346525) (lf 7896071250339426730030) (lf 4362346525) (lf 4362346525)) (node (lf 15906611403) (lf 103364025614356) (lf 15906611403) (lf 15906611403)) (lf 14020102025499227422780)) (node (node (lf 92368641532036) (lf 9297915697060171284496) (lf 92368641532036) (lf 92368641532036)) (node (lf 12617859212) (lf 963883576398102606) (lf 12617859212) (lf 12617859212)) (node (lf 8929206032956583854226) (lf 7305757421183091310630) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3522847)) (node (node (lf 114909770817673) (lf 954863182198259736) (lf 114909770817673) (lf 114909770817673)) (node (lf 104465887019158) (lf 111057050353712) (lf 104465887019158) (lf 104465887019158)) (node (lf 1826911) (lf 990907372917112888) (lf 1826911) (lf 1826911)) (lf 3342685)) (node (node (lf 10537361555) (lf 927827291588378652) (lf 10537361555) (lf 10537361555)) (node (lf 70922862534689) (lf 74770549178376) (lf 70922862534689) (lf 70922862534689)) (lf 16175177963) (lf 117658683621400))) (node (node (node (lf 1597587) (lf 1135014321366990912) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 9298239972726016966702) (lf 1400995) (lf 1400995)) (node (lf 1062970471896088716) (lf 990883183660941348) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1007735)) (node (node (lf 1206980094371930122) (lf 7822284257551779889168) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1071961176664260750) (lf 1080981565830070358) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295802005) (lf 936846584397054000) (lf 14295802005) (lf 14295802005)) (lf 3424567)) (node (node (lf 12013723795) (lf 981897974504865816) (lf 12013723795) (lf 12013723795)) (node (lf 67623924949035) (lf 909830485197799484) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 115461874925636) (lf 876647) (lf 876647)) (lf 3441009)) (node (node (lf 85837127663781805736280084) (lf 7600842277067709333544) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 8707800026287440527368) (lf 1728707) (lf 1728707)) (lf 16040943791) (lf 107212853477404))) (node (node (node (lf 13221601413) (lf 119859854442586) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 864793389479493690) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1712209) (lf 111055640920100) (lf 1712209) (lf 1712209)) (lf 3162371)) (node (node (lf 1171471) (lf 1080943082923098128) (lf 1171471) (lf 1171471)) (node (lf 3959840787) (lf 860285395295158292) (lf 3959840787) (lf 3959840787)) (node (lf 104576584825608357357895706) (lf 13959299120) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227973)) (node (node (lf 85771907383428) (lf 6715371533333206204444) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 945870277333106768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1958119) (lf 120960372670546) (lf 1958119) (lf 1958119)) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 9297996775047603634216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575395639430) (lf 9395634188) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175177937) (lf 1080956280485314600))) (node (node (node (lf 7305658333200028598407) (lf 1134986279256260624) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 8855392024062220468288) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 13959299108) (lf 1728595) (lf 1728595)) (lf 3375377)) (node (node (lf 1187857) (lf 963862685005709336) (lf 1187857) (lf 1187857)) (node (lf 4094107685) (lf 12818251812) (lf 4094107685) (lf 4094107685)) (node (lf 51133398294557) (lf 120958225186866) (lf 51133398294557) (lf 51133398294557)) (lf 3457359)) (node (node (lf 31337759301653) (lf 8855220867485170778140) (lf 31337759301653) (lf 31337759301653)) (node (lf 139100906021021) (lf 666607514057605128) (lf 139100906021021) (lf 139100906021021)) (lf 15906726091) (lf 927848735286345744)) (node (node (lf 1319055) (lf 981877084186689576) (lf 1319055) (lf 1319055)) (node (lf 12175328519691862294538) (lf 120955675049996) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8389615707) (lf 878304194132918326)))) (node (node (node (node (lf 1106053) (lf 1135009371618508858) (lf 1106053) (lf 1106053)) (node (lf 6509830169) (lf 9298023799943902789678) (lf 6509830169) (lf 6509830169)) (node (lf 14027366541) (lf 8117459186528457113620) (lf 14027366541) (lf 14027366541)) (lf 16980599005)) (node (node (lf 5033271307) (lf 7822203192758487072784) (lf 5033271307) (lf 5033271307)) (node (lf 129754989936780) (lf 1135020364117311566) (lf 129754989936780) (lf 129754989936780)) (node (lf 51132995624981) (lf 846770192460939306) (lf 51132995624981) (lf 51132995624981)) (lf 3326245)) (node (node (lf 936836693155233932) (lf 864793387331960856) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3825655833) (lf 105015306289202) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 1062970465587003448) (lf 778319) (lf 778319)) (lf 3440993)) (node (node (lf 12550627475) (lf 954848889352650780) (lf 12550627475) (lf 12550627475)) (node (lf 106115624304800) (lf 7674647250169005228040) (lf 106115624304800) (lf 106115624304800)) (lf 16980517101) (lf 138551552344088))) (node (node (node (lf 2483101701) (lf 1135020366734786638) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 8043645207327418089526) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 103358119936036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 909407)) (node (node (lf 9731940491) (lf 8855301925681393827856) (lf 9731940491) (lf 9731940491)) (node (lf 26941189333009) (lf 1135039055815114848) (lf 26941189333009) (lf 26941189333009)) (node (lf 12618104422856248672278) (lf 114354578456624) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3440955)) (node (node (lf 14161436819) (lf 981901273039798296) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124557991190806554) (lf 1062952873400983612) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990887) (lf 111063962566726) (lf 1990887) (lf 1990887)) (lf 3539313)) (node (node (lf 86322065875085) (lf 9297942731852075089960) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 666609713886167052) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8855513644349823500462) (lf 1135014318951071772))) (node (node (node (lf 2617319431) (lf 138549404860512) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174565) (lf 954865382027067450) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192783) (lf 120952453529636) (lf 62128917192783) (lf 62128917192783)) (lf 3227907)) (node (node (lf 5301739535) (lf 864776894657298456) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 846758100181942292) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855819) (lf 15838576688) (lf 138003407855819) (lf 138003407855819)) (lf 3162439)) (node (node (lf 954848892909928580) (lf 7895963154052764991516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723839311931) (lf 14093639762) (lf 68723839311931) (lf 68723839311931)) (lf 16040911015) (lf 107212047581200)) (node (node (lf 270351) (lf 864783493874843688) (lf 270351) (lf 270351)) (node (lf 5436399625) (lf 891789696731381772) (lf 5436399625) (lf 5436399625)) (lf 2056435) (lf 864786790262095907))) (node (node (node (lf 22541666230281) (lf 7822122127965194256400) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452171) (lf 8855401031261475225664) (lf 11745452171) (lf 11745452171)) (node (lf 102157552558725185994768402) (lf 14764703780) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3522833)) (node (node (lf 26939175837705) (lf 819750793317302296) (lf 26939175837705) (lf 26939175837705)) (node (lf 1387141674337452068) (lf 1564708) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 68725987057693) (lf 891820483057057848) (lf 68725987057693) (lf 68725987057693)) (lf 3195219)) (node (node (lf 84626873552489231146975240) (lf 7822257242551085383708) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1135012671898730652) (lf 882780298319003656) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16846250187) (lf 1080971122617221136)) (node (node (lf 1269903) (lf 9298239969427482083368) (lf 1269903) (lf 1269903)) (node (lf 13893197963) (lf 9932406804) (lf 13893197963) (lf 13893197963)) (lf 16980599019) (lf 927848737836482614)))) (node (node (node (node (lf 1597573) (lf 954870336271843392) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 954858784957300782) (lf 10805813393) (lf 10805813393)) (node (lf 15906611397) (lf 115458653700116) (lf 15906611397) (lf 15906611397)) (lf 16980484285)) (node (node (lf 10403029131) (lf 9297942718657935556624) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810471) (lf 9298122900026426048596) (lf 61026049810471) (lf 61026049810471)) (node (lf 1531274456545656852) (lf 11408965674) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 3162411)) (node (node (lf 1543675923) (lf 954868679756480536) (lf 1543675923) (lf 1543675923)) (node (lf 4362543145) (lf 14966734898) (lf 4362543145) (lf 4362543145)) (node (lf 12987084341976450695248) (lf 111063291478076) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3539297)) (node (node (lf 14698373275) (lf 981870487116922908) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 1062924286098341896) (lf 1597507) (lf 1597507)) (lf 7584211023) (lf 819744752848519196))) (node (node (node (lf 4630618117) (lf 116559172075604) (lf 4630618117) (lf 4630618117)) (node (lf 96218610196615) (lf 927841585239539766) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967695) (lf 846774590507466788) (lf 131405666967695) (lf 131405666967695)) (lf 1958079)) (node (node (lf 9731940485) (lf 8855364976076177129488) (lf 9731940485) (lf 9731940485)) (node (lf 62125695688721) (lf 936823495659749384) (lf 62125695688721) (lf 62125695688721)) (node (lf 999917328870719638) (lf 909830483788398640) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375425)) (node (node (lf 1946361877) (lf 117654187327512) (lf 1946361877) (lf 1946361877)) (node (lf 103916399583387) (lf 13289119814) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925315) (lf 120959567364166) (lf 1925315) (lf 1925315)) (lf 3219847)) (node (node (lf 121508719763613) (lf 7822239234749645635624) (lf 121508719763613) (lf 121508719763613)) (node (lf 5839118407) (lf 936825693676011532) (lf 5839118407) (lf 5839118407)) (lf 13577380161132323242064) (lf 864783491727163427))) (node (node (node (lf 10134560903) (lf 783705503086870544) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174537) (lf 1135009369001033786) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510223377) (lf 936856480001851428) (lf 6510223377) (lf 6510223377)) (lf 3211529)) (node (node (lf 11745239183) (lf 1080949679992307736) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376418857106) (lf 1004418175557320724) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675162) (lf 1062947375842525234) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424585)) (node (node (lf 5838675991) (lf 6715398554930970476572) (lf 5838675991) (lf 5838675991)) (node (lf 4362575901) (lf 14967079004) (lf 4362575901) (lf 4362575901)) (lf 1974441) (lf 783715955024183312)) (node (node (lf 516123) (lf 8855364989270316662824) (lf 516123) (lf 516123)) (node (lf 180324605132808) (lf 8117414146134136815628) (lf 180324605132808) (lf 180324605132808)) (lf 16846315699) (lf 963865988708352046))) (node (node (node (lf 79790579942186610048679940) (lf 6420223621556246741008) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15771984011) (lf 9298140903429819285568) (lf 15771984011) (lf 15771984011)) (node (lf 133605092925651) (lf 936839987327270950) (lf 133605092925651) (lf 133605092925651)) (lf 3391773)) (node (node (lf 82208726765350394861289480) (lf 954858784151683096) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65424767508519) (lf 860285396503117862) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733455517) (lf 945864778902454328) (lf 121510733455517) (lf 121510733455517)) (lf 3359063)) (node (node (lf 10330428900450345598984) (lf 7600923335263932383260) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516143) (lf 1062924286098178056) (lf 516143) (lf 516143)) (lf 1941613) (lf 92369915805720)) (node (node (lf 1564823) (lf 8855256906177794457646) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 882786895388868628) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846315707) (lf 1080963977066709046)))) (node (node (node (node (lf 1597575) (lf 107215269396544) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 981880382721572910) (lf 303139) (lf 303139)) (node (lf 1062970472298791108) (lf 91263223513124) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 1056891)) (node (node (lf 13624500363) (lf 7084387473004291375120) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 1080980466318442580) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112149942421) (lf 111062083518506) (lf 117112149942421) (lf 117112149942421)) (lf 3440943)) (node (node (lf 10134659219) (lf 1080969471201902616) (lf 10134659219) (lf 10134659219)) (node (lf 11511056563710617518104) (lf 122609640030264) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 12987084341976450596896) (lf 108864805060676) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3244397)) (node (node (lf 51129237020685) (lf 9298239962830412316700) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 108860778528776) (lf 680003) (lf 680003)) (lf 16175194343) (lf 878307490923020316))) (node (node (node (lf 9463472261) (lf 1135023667417153620) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 9298113876334496874550) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 990889780730806308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8658067521)) (node (node (lf 10537246853) (lf 9298113855443775946768) (lf 10537246853) (lf 10537246853)) (node (lf 62126769446929) (lf 1062924286098661384) (lf 62126769446929) (lf 62126769446929)) (node (lf 51133398278219) (lf 990899676335603760) (lf 51133398278219) (lf 51133398278219)) (lf 3506497)) (node (node (lf 46731190509573) (lf 131948912312344) (lf 46731190509573) (lf 46731190509573)) (node (lf 7010609527555859234970) (lf 936859779543466058) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693637) (lf 115462277578826) (lf 7315693637) (lf 7315693637)) (lf 3473789)) (node (node (lf 6936696433977169445004) (lf 7084387486198430908456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393151111) (lf 91268860657676) (lf 118211393151111) (lf 118211393151111)) (lf 13577380161132323012656) (lf 927848736896958504))) (node (node (node (lf 13355835527) (lf 954842291477086224) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061833) (lf 8855365002464456196160) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027448465) (lf 13288128548) (lf 14027448465) (lf 14027448465)) (lf 3244301)) (node (node (lf 11745222791) (lf 837761893560287256) (lf 11745222791) (lf 11745222791)) (node (lf 3825623061) (lf 1062930883168428052) (lf 3825623061) (lf 3825623061)) (node (lf 53332555817045) (lf 107764085456946) (lf 53332555817045) (lf 53332555817045)) (lf 3293515)) (node (node (lf 12282159239) (lf 7822203199355556839452) (lf 12282159239) (lf 12282159239)) (node (lf 12953559227) (lf 630578717038575624) (lf 12953559227) (lf 12953559227)) (lf 7315742763) (lf 878304191582781456)) (node (node (lf 778255) (lf 954855486422417448) (lf 778255) (lf 778255)) (node (lf 50033081278475) (lf 108861046964236) (lf 50033081278475) (lf 50033081278475)) (lf 2072789) (lf 95663954616366))) (node (node (node (lf 79174032212100) (lf 7600815242275805528080) (lf 79174032212100) (lf 79174032212100)) (node (lf 12684976269) (lf 8043735292514105196622) (lf 12684976269) (lf 12684976269)) (node (lf 133605361344659) (lf 882796790993584166) (lf 133605361344659) (lf 133605361344659)) (lf 3359007)) (node (node (lf 82209907429036952849072136) (lf 1080959575597105176) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407855638) (lf 14966636582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353237) (lf 13556596792) (lf 16980353237) (lf 16980353237)) (lf 3391835)) (node (node (lf 6107144219) (lf 864776896805077020) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 91268592222216) (lf 1564847) (lf 1564847)) (lf 1639378441600868458) (lf 107214866432024)) (node (node (lf 8191210140627507527822) (lf 8855274920576303972398) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14027415693) (lf 97866467393556) (lf 14027415693) (lf 14027415693)) (lf 9298289549712696230074) (lf 878307492936286266))))) (node (node (node (node (node (lf 155653) (lf 102265520914490) (lf 155653) (lf 155653)) (node (lf 6509830173) (lf 8043645202929371578414) (lf 6509830173) (lf 6509830173)) (node (lf 15906463885) (lf 107762072190996) (lf 15906463885) (lf 15906463885)) (lf 114852675792889672121417788)) (node (node (lf 1138699) (lf 6715398548333900709904) (lf 1138699) (lf 1138699)) (node (lf 15839232170) (lf 981897974907617358) (lf 15839232170) (lf 15839232170)) (node (lf 8929206034056095482002) (lf 7674692302657953431590) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3178789)) (node (node (lf 720655664502898824) (lf 963870381587218456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 104465886920854) (lf 114355585286192) (lf 104465886920854) (lf 104465886920854)) (node (lf 794719) (lf 1062964968028782648) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 10537361547) (lf 8855364982673246896156) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 846751500763267080) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16980484331) (lf 117660831105048))) (node (node (node (lf 7158066364012550996100) (lf 981897979403911246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 7084387493895012302902) (lf 1466531) (lf 1466531)) (node (lf 1062970472298741900) (lf 1062940778772611108) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 1007727)) (node (node (lf 1206980094170578948) (lf 7896071233846752313360) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176664227982) (lf 1135024762163822678) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990909030104334484) (lf 11945787440) (lf 990909030104334484) (lf 990909030104334484)) (lf 3277113)) (node (node (lf 14161207443) (lf 113256140750872) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 936852082962071612) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942187) (lf 120959433146436) (lf 942187) (lf 942187)) (lf 3457393)) (node (node (lf 85837127663781805736280076) (lf 7822203205952626606120) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 120955406614536) (lf 1613893) (lf 1613893)) (lf 16040911055) (lf 1080953531236483100))) (node (node (node (lf 13221666949) (lf 1080983768276009050) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 8855301948771138011194) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223439) (lf 114354578456612) (lf 6510223439) (lf 6510223439)) (lf 3187075)) (node (node (lf 1140973579) (lf 9298239956233342550032) (lf 1140973579) (lf 1140973579)) (node (lf 102816619585683) (lf 801722103908155412) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 990906273405468720) (lf 138003542139091) (lf 138003542139091)) (lf 3260741)) (node (node (lf 954848892909928580) (lf 7084306414808068325404) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 13959422032) (lf 1548349) (lf 1548349)) (node (lf 1892551) (lf 129757136912476) (lf 1892551) (lf 1892551)) (lf 3506559)) (node (node (lf 8117414157133615890572) (lf 7600923341861002149928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489704943750) (lf 990868890009862156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507124990160) (lf 1134999476013858856))) (node (node (node (lf 1122313) (lf 6198808649475800924176) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 9298113881832055013440) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618231379) (lf 990906273405468708) (lf 50033618231379) (lf 50033618231379)) (lf 3440913)) (node (node (lf 9346855575561) (lf 92365419511832) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094107669) (lf 107764957872164) (lf 4094107669) (lf 4094107669)) (node (lf 68725718605853) (lf 129754318340146) (lf 68725718605853) (lf 68725718605853)) (lf 3490127)) (node (node (lf 31337759301641) (lf 9297942725255005323292) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559197) (lf 666607514862911496) (lf 12953559197) (lf 12953559197)) (lf 15906726059) (lf 89619862126608)) (node (node (lf 1564833) (lf 8855419032465845207080) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 801722100888141844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8389615675) (lf 864791194952532022)))) (node (node (node (node (lf 1138821) (lf 1135014320964337722) (lf 1138821) (lf 1138821)) (node (lf 4362346513) (lf 927837187193028654) (lf 4362346513) (lf 4362346513)) (node (lf 15906611409) (lf 111060607123476) (lf 15906611409) (lf 15906611409)) (lf 16980598973)) (node (node (lf 5033385995) (lf 8043564121643404345360) (lf 5033385995) (lf 5033385995)) (node (lf 15839232140) (lf 8043744303011894837332) (lf 15839232140) (lf 15839232140)) (node (lf 46734814781461) (lf 936842186350526506) (lf 46734814781461) (lf 46734814781461)) (lf 3162407)) (node (node (lf 936836693155233928) (lf 927843783054671896) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558569) (lf 882810542271004722) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 107764756545596) (lf 1827035) (lf 1827035)) (lf 3473761)) (node (node (lf 14698111123) (lf 8855392004271011168284) (lf 14698111123) (lf 14698111123)) (node (lf 12953567420) (lf 97865662087176) (lf 12953567420) (lf 12953567420)) (lf 1974509) (lf 756694358065217564))) (node (node (node (lf 4630585349) (lf 1135020368882270286) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 864791190456238134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929432590) (lf 393252) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 115457138689183988937637950)) (node (node (lf 10537246859) (lf 9298023783451228373008) (lf 10537246859) (lf 10537246859)) (node (lf 62125695688745) (lf 105013293342740) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248573974) (lf 115454224302128) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3506491)) (node (node (lf 7748434236364146507923) (lf 116554675683352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 1004418178778546244) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 114362497499206) (lf 1892547) (lf 1892547)) (lf 3252619)) (node (node (lf 103914386186389) (lf 6863008542915004121128) (lf 103914386186389) (lf 103914386186389)) (node (lf 14295801989) (lf 81373255860236) (lf 14295801989) (lf 14295801989)) (lf 1974385) (lf 783718705078321192))) (node (node (node (lf 4764803079) (lf 1135039058432458864) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 8855392020763685584954) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412305) (lf 129749620293668) (lf 53331750412305) (lf 53331750412305)) (lf 3285391)) (node (node (lf 5301985295) (lf 954848888546885656) (lf 5301985295) (lf 5301985295)) (node (lf 837769598262853778) (lf 909808494965243924) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407790235) (lf 846774590507515954) (lf 138003407790235) (lf 138003407790235)) (lf 3211591)) (node (node (lf 116558702747780) (lf 756690505747988508) (lf 116558702747780) (lf 116558702747780)) (node (lf 4094124061) (lf 14966997074) (lf 4094124061) (lf 4094124061)) (lf 15503777959) (lf 734172510832263184)) (node (node (lf 778273) (lf 8855301938875533361192) (lf 778273) (lf 778273)) (node (lf 5436383241) (lf 936825693676175372) (lf 5436383241) (lf 5436383241)) (lf 1990867) (lf 864786796906020910))) (node (node (node (lf 1677860873) (lf 702640713149677584) (lf 1677860873) (lf 1677860873)) (node (lf 15772016811) (lf 9298122889031309770816) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020455122562727954) (lf 15838576676) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3424537)) (node (node (lf 44531361882121) (lf 837765192095219736) (lf 44531361882121) (lf 44531361882121)) (node (lf 1387141674337452052) (lf 778276) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 68725718556701) (lf 936856480001851448) (lf 68725718556701) (lf 68725718556701)) (lf 3227987)) (node (node (lf 10330320810210796666888) (lf 837755299040804892) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 532543) (lf 891787497707962376) (lf 532543) (lf 532543)) (lf 16846250155) (lf 1134996725959720976)) (node (node (lf 1564827) (lf 7084369475098456277038) (lf 1564827) (lf 1564827)) (node (lf 15772377291) (lf 8117315071340380995604) (lf 15772377291) (lf 15772377291)) (lf 16980599003) (lf 963877534855512118)))) (node (node (node (node (lf 1138823) (lf 963877535526600768) (lf 1138823) (lf 1138823)) (node (lf 12953329821) (lf 8855392014166615818286) (lf 12953329821) (lf 12953329821)) (node (lf 14832672909) (lf 120956211920916) (lf 14832672909) (lf 14832672909)) (lf 16980353213)) (node (node (lf 11476770955) (lf 7084369458605781860368) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 981901273442500692) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785989) (lf 7674728333653995716650) (lf 121510330785989) (lf 121510330785989)) (lf 3195179)) (node (node (lf 3422724115) (lf 963875879145439256) (lf 3422724115) (lf 3422724115)) (node (lf 4362543129) (lf 107764957872184) (lf 4362543129) (lf 4362543129)) (node (lf 12986944728738600452128) (lf 8117477222917199183932) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162467)) (node (node (lf 1286173) (lf 9298140883638609985564) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 103363220307976) (lf 565315) (lf 565315)) (lf 7584210991) (lf 878301993364799516))) (node (node (node (lf 2483200005) (lf 116554675683395) (lf 2483200005) (lf 2483200005)) (node (lf 127005338443943) (lf 8855364996966898057270) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717255) (lf 936846584397053988) (lf 131405532717255) (lf 131405532717255)) (lf 137454927200446)) (node (node (lf 10537279629) (lf 8043735258429244735504) (lf 10537279629) (lf 10537279629)) (node (lf 35737416572945) (lf 12818907144) (lf 35737416572945) (lf 35737416572945)) (node (lf 122060220809366) (lf 12616958000) (lf 122060220809366) (lf 122060220809366)) (lf 3408193)) (node (node (lf 46731190542357) (lf 1080981565829988376) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393259) (lf 13288333382) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990851) (lf 129755660517446) (lf 1990851) (lf 1990851)) (lf 3375485)) (node (node (lf 103914386137229) (lf 819747497601056808) (lf 103914386137229) (lf 103914386137229)) (node (lf 5302181895) (lf 945832893064970252) (lf 5302181895) (lf 5302181895)) (lf 13577380161132323242032) (lf 864783498371137576))) (node (node (node (lf 11208302727) (lf 819734300642705424) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061861) (lf 7822347334334842257472) (lf 31339370061861) (lf 31339370061861)) (node (lf 7583965201) (lf 13153894436) (lf 7583965201) (lf 7583965201)) (lf 3260681)) (node (node (lf 13892722831) (lf 1134992876326060056) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 9932890132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 7674692309255023198258) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457353)) (node (node (lf 5838921751) (lf 6862972507520915324956) (lf 5838921751) (lf 5838921751)) (node (lf 8389140541) (lf 15838576735) (lf 8389140541) (lf 8389140541)) (lf 16108011688) (lf 878297594512916496)) (node (node (lf 778267) (lf 9298086847040151207976) (lf 778267) (lf 778267)) (node (lf 180325276237832) (lf 7674728317161321299980) (lf 180325276237832) (lf 180325276237832)) (lf 16309182643) (lf 981880387217866798))) (node (node (node (lf 92918464454791) (lf 6715371526736136437776) (lf 92918464454791) (lf 92918464454791)) (node (lf 102816082649227) (lf 1080969471202164800) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211795902611) (lf 11140464678) (lf 118211795902611) (lf 118211795902611)) (lf 3440925)) (node (node (lf 82209907356971112272592904) (lf 963865983540641816) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 30239992635415) (lf 105014500982822) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353243) (lf 13288128568) (lf 16980353243) (lf 16980353243)) (lf 3408215)) (node (node (lf 10330428900450345582600) (lf 7822284264148849655836) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1581247) (lf 747672308155727880) (lf 1581247) (lf 1581247)) (lf 68727060930667) (lf 95668450738200)) (node (node (lf 1826967) (lf 7084387489496965791790) (lf 1826967) (lf 1826967)) (node (lf 14027415749) (lf 9932505108) (lf 14027415749) (lf 14027415749)) (lf 16846250203) (lf 1135007172595253302)))) (node (node (node (node (lf 1204363) (lf 1080969474624847936) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 9298140893534214635566) (lf 319523) (lf 319523)) (node (lf 990906280788394124) (lf 846767993437601828) (lf 990906280788394124) (lf 990906280788394124)) (lf 1056887)) (node (node (lf 7453250302387237781643) (lf 7822257235954015617040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 1135023662652194900) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 114360618450986) (lf 14295916693) (lf 14295916693)) (lf 3506479)) (node (node (lf 10403094675) (lf 1135012667535654936) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1564728) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 111063828348996) (lf 843877) (lf 843877)) (lf 3342701)) (node (node (lf 51131384569869) (lf 6715398561528040243240) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 111059801817096) (lf 1614019) (lf 1614019)) (lf 16175194319) (lf 927831143905607708))) (node (node (node (lf 10000343173) (lf 117658683703382) (lf 10000343173) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 8855401025763917086774) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297806) (lf 103358120001572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8657969249)) (node (node (lf 10537246853) (lf 963849491537641488) (lf 10537246853) (lf 10537246853)) (node (lf 11216124835161333678120) (lf 9396019212) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 50033349713947) (lf 13288128560) (lf 50033349713947) (lf 50033349713947)) (lf 3522881)) (node (node (lf 5704491029) (lf 138546787385368) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150620029098) (lf 945866978798223434) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693605) (lf 120959835799626) (lf 7315693605) (lf 7315693605)) (lf 3506557)) (node (node (lf 8117288054694580748428) (lf 7822257249148155150376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127007486173319) (lf 93467883945996) (lf 127007486173319) (lf 127007486173319)) (lf 13577380161132188794928) (lf 963877533915988008))) (node (node (node (lf 11208417415) (lf 981863889643962384) (lf 11208417415) (lf 11208417415)) (node (lf 10920724719606218145800) (lf 9298086860234290741312) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 132505178595473) (lf 990900775847247908) (lf 132505178595473) (lf 132505178595473)) (lf 3260685)) (node (node (lf 13892706439) (lf 864783491727163416) (lf 13892706439) (lf 13892706439)) (node (lf 4094058533) (lf 105014500835364) (lf 4094058533) (lf 4094058533)) (node (lf 68725987057755) (lf 108863597101106) (lf 68725987057755) (lf 68725987057755)) (lf 3342667)) (node (node (lf 14429642887) (lf 7895990175650529263644) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187741) (lf 630578718380752904) (lf 106115557187741) (lf 106115557187741)) (lf 7181262891) (lf 864780748316999696)) (node (node (lf 86441664369572614215221262) (lf 8855392010868080934952) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 114358605185036) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16913416404) (lf 1080959579020197934))) (node (node (node (lf 756683911430455428) (lf 7822176171160722800656) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15906349227) (lf 954876377143345230) (lf 15906349227) (lf 15906349227)) (node (lf 8929206034056162730178) (lf 11140530214) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3408159)) (node (node (lf 82209907429036952849055752) (lf 1135002771930857496) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 100617327796375) (lf 11409285162) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 13959299128) (lf 14832803997) (lf 14832803997)) (lf 3178845)) (node (node (lf 3959644179) (lf 8855301932278463594524) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 8707610875103090622472) (lf 1581121) (lf 1581121)) (lf 1639378441399517284) (lf 105564055535640)) (node (node (lf 1318945) (lf 9297996778346138517550) (lf 1318945) (lf 1318945)) (node (lf 14832722117) (lf 846758097833099284) (lf 14832722117) (lf 14832722117)) (lf 2072701) (lf 927843788759089210))))) (node (node (node (node (node (lf 286725) (lf 107214866743354) (lf 286725) (lf 286725)) (node (lf 2214797329) (lf 864786792409727022) (lf 2214797329) (lf 2214797329)) (node (lf 14832771269) (lf 8117450179329202356244) (lf 14832771269) (lf 14832771269)) (lf 14020102025498287898684)) (node (node (lf 1812045835) (lf 6862972500923845558288) (lf 1812045835) (lf 1812045835)) (node (lf 15839084684) (lf 9298140911126400680014) (lf 15839084684) (lf 15839084684)) (node (lf 1744981) (lf 108862791794726) (lf 1744981) (lf 1744981)) (lf 3227941)) (node (node (lf 7674566190327676371080) (lf 100062001020952) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4362543159) (lf 120952655151152) (lf 4362543159) (lf 4362543159)) (node (lf 778331) (lf 14764703800) (lf 778331) (lf 778331)) (lf 3375457)) (node (node (lf 12550643867) (lf 7896161312436369653788) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288176160) (lf 9127198728) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1941739) (lf 10939531288))) (node (node (node (lf 872488965) (lf 113260637192270) (lf 872488965) (lf 872488965)) (node (lf 10773348921001831055364) (lf 7822257256844736544822) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 846770192460890148) (lf 1695823) (lf 1695823)) (lf 1007711)) (node (node (lf 1206980094371930116) (lf 8043645186436697161744) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8781505959233624260750) (lf 1080983764853325914) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003847) (lf 107756703383600) (lf 65426781003847) (lf 65426781003847)) (lf 3359035)) (node (node (lf 12013756563) (lf 1080977167783411736) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 14966816828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 129755526299716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3482023)) (node (node (lf 85837127663780156267462668) (lf 783718700582027304) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 6778691653) (lf 129751499767816) (lf 6778691653) (lf 6778691653)) (lf 16040911023) (lf 1080971123422527516))) (node (node (node (lf 882786900221427845) (lf 1135026963804553306) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1384489) (lf 9298023806540972556346) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 115454224302116) (lf 7583965263) (lf 7583965263)) (lf 3195139)) (node (node (lf 1140973575) (lf 756690501989793816) (lf 1140973575) (lf 1140973575)) (node (lf 133603213631667) (lf 105013293023252) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 14093533232) (lf 121510733439131) (lf 121510733439131)) (lf 3293509)) (node (node (lf 116558702747794) (lf 7600815248872875294748) (lf 116558702747794) (lf 116558702747794)) (node (lf 4362575931) (lf 14966980688) (lf 4362575931) (lf 4362575931)) (lf 1892519) (lf 107215269134371)) (node (node (lf 270363) (lf 7822284270745919422504) (lf 270363) (lf 270363)) (node (lf 5436399685) (lf 97865930522636) (lf 5436399685) (lf 5436399685)) (lf 1990771) (lf 819750800632234030))) (node (node (node (lf 13745036271623) (lf 6420169578360718196752) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736881380117200906) (lf 8043744292016778559552) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63228026183699) (lf 14093533220) (lf 63228026183699) (lf 63228026183699)) (lf 3457297)) (node (node (lf 26939175854093) (lf 1080956277062172696) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825508373) (lf 122608834625572) (lf 3825508373) (lf 3825508373)) (node (lf 68725987057749) (lf 936852081955274808) (lf 68725987057749) (lf 68725987057749)) (lf 3539279)) (node (node (lf 31337759285257) (lf 7822239228152575868956) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 81372987424776) (lf 16980123837) (lf 16980123837)) (lf 16040943819) (lf 107212048171024)) (node (node (lf 1826977) (lf 1080956277062631464) (lf 1826977) (lf 1826977)) (node (lf 14698537163) (lf 81367618846740) (lf 14698537163) (lf 14698537163)) (lf 8255135803) (lf 878307492667850806)))) (node (node (node (node (lf 1204357) (lf 927847087293972544) (lf 1204357) (lf 1204357)) (node (lf 6509830161) (lf 8855364992568851546158) (lf 6509830161) (lf 6509830161)) (node (lf 14832771213) (lf 114359142055956) (lf 14832771213) (lf 14832771213)) (lf 139105067180221)) (node (node (lf 5033517067) (lf 783705506442493968) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 963886874932985940) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 11408900138) (lf 51132995510293) (lf 51132995510293)) (lf 3211559)) (node (node (lf 936836693155217544) (lf 954865381221548056) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737953558553) (lf 12819251250) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 108864268189756) (lf 1827031) (lf 1827031)) (lf 3490145)) (node (node (lf 12550627467) (lf 9298113862040845713436) (lf 12550627467) (lf 12550627467)) (node (lf 106115624304800) (lf 936823494652919816) (lf 106115624304800) (lf 106115624304800)) (lf 2072813) (lf 878294296783290396))) (node (node (node (lf 1409392645) (lf 981901280086278228) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 8855301946572114755638) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912858300615) (lf 120952453464100) (lf 114912858300615) (lf 114912858300615)) (lf 2056431)) (node (node (lf 1155211) (lf 7822347307946563190800) (lf 1155211) (lf 1155211)) (node (lf 35737416622097) (lf 1004393985495842824) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211661586583) (lf 458800) (lf 118211661586583) (lf 118211661586583)) (lf 3522875)) (node (node (lf 1220629) (lf 1080980466318344216) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 13154115652) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892515) (lf 8707800060372300988486) (lf 1892515) (lf 1892515)) (lf 3449251)) (node (node (lf 88521223348365) (lf 7084369471799921393704) (lf 88521223348365) (lf 88521223348365)) (node (lf 116561454579844) (lf 76969572335628) (lf 116561454579844) (lf 116561454579844)) (lf 70926084186161) (lf 819747502097350696))) (node (node (node (lf 4765048839) (lf 702640708586242064) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061863) (lf 9298113878533520130106) (lf 31339370061863) (lf 31339370061863)) (node (lf 62127843434513) (lf 936852081955274788) (lf 62127843434513) (lf 62127843434513)) (lf 3318163)) (node (node (lf 9731956875) (lf 981870486713761816) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322978) (lf 936830092729516052) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675210) (lf 936846584397103154) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227975)) (node (node (lf 1237015) (lf 8855193845887406506012) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 990907373118521426) (lf 8389107771) (lf 8389107771)) (lf 1974503) (lf 878287698908119056)) (node (node (lf 221207) (lf 9298023796645367906344) (lf 221207) (lf 221207)) (node (lf 180325276237892) (lf 9395699724) (lf 180325276237892) (lf 180325276237892)) (lf 1990835) (lf 864786790463569966))) (node (node (node (lf 2751602697) (lf 8855139796094808195088) (lf 2751602697) (lf 2751602697)) (node (lf 12550758539) (lf 981890278326222912) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222074355730) (lf 91263223595046) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3490073)) (node (node (lf 44533509398541) (lf 864786790262095896) (lf 44533509398541) (lf 44533509398541)) (node (lf 1499191) (lf 1826852) (lf 1499191) (lf 1499191)) (node (lf 12839366271999406669852) (lf 13153894456) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3277139)) (node (node (lf 10330428900450345598996) (lf 8855274910680699322396) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516155) (lf 936823494652755976) (lf 516155) (lf 516155)) (lf 15772246187) (lf 1135014318145765392)) (node (node (lf 1826971) (lf 7600878309163263246382) (lf 1826971) (lf 1826971)) (node (lf 14698504331) (lf 801722100888240148) (lf 14698504331) (lf 14698504331)) (lf 16980598971) (lf 981884785264377910)))) (node (node (node (node (lf 1204359) (lf 981891934036115520) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 9298113871936450363438) (lf 12953329809) (lf 12953329809)) (node (lf 15906414733) (lf 129752305074196) (lf 15906414733) (lf 15906414733)) (lf 139104127525053)) (node (node (lf 11476787339) (lf 819734303461523472) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 8855419056655101018196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832804051) (lf 7674737340853250474026) (lf 14832804051) (lf 14832804051)) (lf 3309867)) (node (node (lf 5570207763) (lf 981890277923356696) (lf 5570207763) (lf 5570207763)) (node (lf 3825541145) (lf 122608834625592) (lf 3825541145) (lf 3825541145)) (node (lf 12987084341976450695200) (lf 114361826410556) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178861)) (node (node (lf 15944730714125) (lf 1080949679992864796) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 8117414143935113560072) (lf 581699) (lf 581699)) (lf 7449731119) (lf 837759151358033948))) (node (node (node (lf 4630683653) (lf 116561319559252) (lf 4630683653) (lf 4630683653)) (node (lf 100616656707719) (lf 7896161326730020814902) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532684431) (lf 945853783786012708) (lf 131405532684431) (lf 131405532684431)) (lf 8658067569)) (node (node (lf 10537279629) (lf 954842292282884112) (lf 10537279629) (lf 10537279629)) (node (lf 62126769446953) (lf 9127583752) (lf 62126769446953) (lf 62126769446953)) (node (lf 122060220711062) (lf 990895278289027120) (lf 122060220711062) (lf 122060220711062)) (lf 3440961)) (node (node (lf 1677893637) (lf 119853210615832) (lf 1677893637) (lf 1677893637)) (node (lf 138001260109995) (lf 14966898758) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 8707854103567829532742) (lf 1990819) (lf 1990819)) (lf 3391869)) (node (node (lf 121506572181645) (lf 8855256902879259574312) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 9395535884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13577312605488510795824) (lf 864783491928686632))) (node (node (node (lf 13355786375) (lf 837748699420622864) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 8043708263219759530048) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192721) (lf 936857579513495588) (lf 62128917192721) (lf 62128917192721)) (lf 3178765)) (node (node (lf 11745222795) (lf 783718697226534936) (lf 11745222795) (lf 11745222795)) (node (lf 4094107699) (lf 14966489108) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956382669815962) (lf 103366038880306) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162443)) (node (node (lf 12282159251) (lf 7084333436405832597532) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 1062970465587028060) (lf 68723839311901) (lf 68723839311901)) (lf 1925227) (lf 819744752043212816)) (node (node (lf 188431) (lf 7896161319033439420456) (lf 188431) (lf 188431)) (node (lf 180325276221448) (lf 107761535320076) (lf 180325276221448) (lf 180325276221448)) (lf 2072819) (lf 95663954444323))) (node (node (node (lf 92918464454789) (lf 6862945479326081286160) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167055019) (lf 1135012667535917120) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361361107) (lf 801731996895559718) (lf 133605361361107) (lf 133605361361107)) (lf 3490077)) (node (node (lf 82209907429028706310520840) (lf 981880382318559256) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 65424633258023) (lf 122606687027238) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853149) (lf 990900775847247928) (lf 14832853149) (lf 14832853149)) (lf 3424599)) (node (node (lf 1269787) (lf 7896071240443822080028) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 6936723444023752441864) (lf 1564859) (lf 1564859)) (lf 68727060930661) (lf 100066497314840)) (node (node (lf 1564815) (lf 7822257252446690033710) (lf 1564815) (lf 1564815)) (node (lf 14832771275) (lf 7231925398996240449556) (lf 14832771275) (lf 14832771275)) (lf 16846250171) (lf 1135014320695902262)))) (node (node (node (node (lf 1597579) (lf 1080971125838446656) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 1080959575597514798) (lf 352291) (lf 352291)) (node (lf 1062963874826322060) (lf 945847186716147748) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1056879)) (node (node (lf 1155085) (lf 8855274904083629555728) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 9298239993616737894484) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832804037) (lf 97860293378096) (lf 14832804037) (lf 14832804037)) (lf 3211569)) (node (node (lf 12013707411) (lf 954876376337989656) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 1826872) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 114362363281476) (lf 876645) (lf 876645)) (lf 3285391)) (node (node (lf 85835946946058649289785356) (lf 6862972514117985091624) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 114358336749576) (lf 1630403) (lf 1630403)) (lf 16175194287) (lf 954870333855924252))) (node (node (node (lf 13221568645) (lf 117660831187030) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 1080963973644025910) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125265038) (lf 107756703383588) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8657969217)) (node (node (lf 1155205) (lf 981863890047156240) (lf 1155205) (lf 1155205)) (node (lf 1466419) (lf 105013292859412) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 990900775847247920) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3547567)) (node (node (lf 117108525670547) (lf 1135039055815114776) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029082) (lf 13556768842) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778560549) (lf 115462680232016) (lf 6778560549) (lf 6778560549)) (lf 3539325)) (node (node (lf 8117414157133615939732) (lf 837761896110571560) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035945575865442498) (lf 76969572433932) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16175194349) (lf 981877088682983464))) (node (node (node (lf 13355901063) (lf 79171279847440) (lf 13355901063) (lf 13355901063)) (node (lf 11342766217) (lf 8043735284817523802176) (lf 11342766217) (lf 11342766217)) (node (lf 16174948497) (lf 945866977925742628) (lf 16174948497) (lf 16174948497)) (lf 3293453)) (node (node (lf 13892968591) (lf 927833887449874456) (lf 13892968591) (lf 13892968591)) (node (lf 4094058517) (lf 122606686879780) (lf 4094058517) (lf 4094058517)) (node (lf 53332555816989) (lf 111062620389426) (lf 53332555816989) (lf 53332555816989)) (lf 3359055)) (node (node (lf 14429905047) (lf 8043564128240474112028) (lf 14429905047) (lf 14429905047)) (node (lf 12685107357) (lf 76974940848136) (lf 12685107357) (lf 12685107357)) (lf 16040960235) (lf 878307490117713936)) (node (node (lf 1319067) (lf 9298113868637915480104) (lf 1319067) (lf 1319067)) (node (lf 12175256455500754599946) (lf 8117504218126684389388) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7986667575) (lf 1080971124630487086))) (node (node (node (lf 92368171745412) (lf 756683908678221840) (lf 92368171745412) (lf 92368171745412)) (node (lf 15906201741) (lf 8855392031758801862734) (lf 15906201741) (lf 15906201741)) (node (lf 8043744303020015894674) (lf 990883183661088806) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3440927)) (node (node (lf 114908697059465) (lf 864791188308672536) (lf 114908697059465) (lf 114908697059465)) (node (lf 855784546461073558) (lf 990885382885965866) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353181) (lf 990906273405468728) (lf 16980353181) (lf 16980353181)) (lf 3244381)) (node (node (lf 3959644171) (lf 9298023790048298139676) (lf 3959644171) (lf 3959644171)) (node (lf 35738222010417) (lf 7674611221371986198536) (lf 35738222010417) (lf 35738222010417)) (lf 1639378441600868452) (lf 107215269134360)) (node (node (lf 2214830105) (lf 7600923345159537033262) (lf 2214830105) (lf 2214830105)) (node (lf 15906463941) (lf 936830091722686484) (lf 15906463941) (lf 15906463941)) (lf 14020102025499227553884) (lf 927848738104918074))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080966176089964602) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 8855301942174068244526) (lf 4362346521) (lf 4362346521)) (node (lf 15906513093) (lf 108861583835156) (lf 15906513093) (lf 15906513093)) (lf 16980599021)) (node (node (lf 2885787659) (lf 7084333429808762830864) (lf 2885787659) (lf 2885787659)) (node (lf 129754989936780) (lf 1080977167783559246) (lf 129754989936780) (lf 129754989936780)) (node (lf 51132995625029) (lf 114360350015526) (lf 51132995625029) (lf 51132995625029)) (lf 3309861)) (node (node (lf 936828446616682632) (lf 1080963973643681816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825655849) (lf 129749620613168) (lf 3825655849) (lf 3825655849)) (node (lf 778327) (lf 15838576696) (lf 778327) (lf 778327)) (lf 3408225)) (node (node (lf 14698127515) (lf 8043735265026314502172) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268019740704) (lf 990866690986606600) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16980517101) (lf 131952334995480))) (node (node (node (lf 1409359877) (lf 1080977171206242382) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 7822284278442500816950) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 3758489636) (lf 44535523139655) (lf 44535523139655)) (lf 974959)) (node (node (lf 86321394720907) (lf 864770299735310352) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416622121) (lf 1135026961187078234) (lf 35737416622121) (lf 35737416622121)) (node (lf 12617996332616565440534) (lf 111055640920112) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3391803)) (node (node (lf 14161240211) (lf 1135020364117164056) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 990895278490615868) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 8707854102468317904964) (lf 1925351) (lf 1925351)) (lf 3506545)) (node (node (lf 85837127663781805736230924) (lf 8855220874082240544808) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5704818693) (lf 666609713080860684) (lf 5704818693) (lf 5704818693)) (lf 16040714415) (lf 1134996726765027356))) (node (node (node (lf 1105927) (lf 131952334995552) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 927843784262795322) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465169) (lf 458788) (lf 5436465169) (lf 5436465169)) (lf 3219847)) (node (node (lf 3154255887) (lf 783712100156669976) (lf 3154255887) (lf 3154255887)) (node (lf 133602945163411) (lf 81370236256276) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139035) (lf 14764703792) (lf 138003542139035) (lf 138003542139035)) (lf 3342661)) (node (node (lf 116558232961156) (lf 7822176177757792567324) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738222026781) (lf 990906273606893648) (lf 35738222026781) (lf 35738222026781)) (lf 16040911047) (lf 89619861536784)) (node (node (lf 270359) (lf 8043645199630836695080) (lf 270359) (lf 270359)) (node (lf 4765294601) (lf 882782497342423052) (lf 4765294601) (lf 4765294601)) (lf 7718199347) (lf 837765199141748782))) (node (node (node (lf 13745036271621) (lf 7084252365015470014480) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550791339) (lf 963875879816708160) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222141603906) (lf 990907372917112868) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3490065)) (node (node (lf 26939175854089) (lf 1134999473395925016) (lf 26939175854089) (lf 26939175854089)) (node (lf 4093943829) (lf 111057050353700) (lf 4093943829) (lf 4093943829)) (node (lf 53332555767837) (lf 12616958008) (lf 53332555767837) (lf 53332555767837)) (lf 3162451)) (node (node (lf 31338296188937) (lf 7084387479601361141788) (lf 31338296188937) (lf 31338296188937)) (node (lf 16980091037) (lf 74770012209160) (lf 16980091037) (lf 16980091037)) (lf 16040943787) (lf 1080953530431176720)) (node (node (lf 1269911) (lf 1134999473396383784) (lf 1269911) (lf 1269911)) (node (lf 15772278987) (lf 936830091722522644) (lf 15772278987) (lf 15772278987)) (lf 16980599027) (lf 927841589735833654)))) (node (node (node (node (lf 1335429) (lf 927848738507571264) (lf 1335429) (lf 1335429)) (node (lf 6510092321) (lf 9298086850338686091310) (lf 6510092321) (lf 6510092321)) (node (lf 15906513037) (lf 8117504222524730900500) (lf 15906513037) (lf 15906513037)) (lf 16980484317)) (node (node (lf 9597722763) (lf 8855220860888101011472) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 8855401042256591503444) (lf 26941189349415) (lf 26941189349415)) (node (lf 1531274456545771540) (lf 801734195918815274) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3424553)) (node (node (lf 1204243) (lf 927847081589604376) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 11946156082) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827023) (lf 8117459208518689669180) (lf 1827023) (lf 1827023)) (lf 3514795)) (node (node (lf 14698111115) (lf 963856088607408156) (lf 14698111115) (lf 14698111115)) (node (lf 12953567392) (lf 9127264264) (lf 12953567392) (lf 12953567392)) (lf 1957999) (lf 783715955829489692))) (node (node (node (lf 2483134469) (lf 116554675683363) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 9298023804341949300790) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967751) (lf 97860293378084) (lf 131405666967751) (lf 131405666967751)) (lf 1958111)) (node (node (lf 86321394720901) (lf 927820694518611984) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446959) (lf 1004411577682149384) (lf 62126769446959) (lf 62126769446959)) (node (lf 122060220809414) (lf 120952453529648) (lf 122060220809414) (lf 122060220809414)) (lf 3350935)) (node (node (lf 1677893651) (lf 1135023662652096536) (lf 1677893651) (lf 1677893651)) (node (lf 138001394393267) (lf 14966882372) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 115462009143366) (lf 1990891) (lf 1990891)) (lf 3187075)) (node (node (lf 103914654638229) (lf 7600878305864728363048) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 882782497342259212) (lf 1630279) (lf 1630279)) (lf 62129722499121) (lf 837761900606865448))) (node (node (node (lf 9597689991) (lf 756683904919994384) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 963872581281824826) (lf 26940786663433) (lf 26940786663433)) (node (lf 7584096337) (lf 891820483057057828) (lf 7584096337) (lf 7584096337)) (lf 3326211)) (node (node (lf 9731956871) (lf 85768349646872) (lf 9731956871) (lf 9731956871)) (node (lf 1089971177395601554) (lf 945837291984273428) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191345281055680184474) (lf 11945836594) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375433)) (node (node (lf 3691192343) (lf 9297915703657241051164) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860061) (lf 14764728412) (lf 68723570860061) (lf 68723570860061)) (lf 1892521) (lf 756694357259911184)) (node (node (lf 221199) (lf 927833888658145320) (lf 221199) (lf 221199)) (node (lf 1477224662940811272) (lf 103363488743436) (lf 1477224662940811272) (lf 1477224662940811272)) (lf 16846315731) (lf 878307492130979886))) (node (node (node (lf 2751668233) (lf 9297861653864642740240) (lf 2751668233) (lf 2751668233)) (node (lf 15772115115) (lf 8855419045659984740416) (lf 15772115115) (lf 15772115115)) (node (lf 120410953392339) (lf 846767993437683750) (lf 120410953392339) (lf 120410953392339)) (lf 3375389)) (node (node (lf 44533509398537) (lf 927837185984806936) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772796967) (lf 120952655151140) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853205) (lf 990899676335603768) (lf 14832853205) (lf 14832853205)) (lf 3424597)) (node (node (lf 10330428896601853558792) (lf 9297996768450533867548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516151) (lf 9127100424) (lf 516151) (lf 516151)) (lf 9224444023324234301610) (lf 107212852920344)) (node (node (lf 1237135) (lf 819750796135940142) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 81367618945044) (lf 129207314800843) (lf 129207314800843)) (lf 16846315739) (lf 100066497658934)))) (node (node (node (node (lf 1335431) (lf 105564055797824) (lf 1335431) (lf 1335431)) (node (lf 105563922071696) (lf 9298122879135705120814) (lf 105563922071696) (lf 105563922071696)) (node (lf 15906611341) (lf 91262686642212) (lf 15906611341) (lf 15906611341)) (lf 1139548160517701820)) (node (node (lf 11476885643) (lf 8855256889685120040976) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 9298140914424935563348) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916741) (lf 108863060230186) (lf 14295916741) (lf 14295916741)) (lf 3359023)) (node (node (lf 5570453523) (lf 105559559241752) (lf 5570453523) (lf 5570453523)) (node (lf 35737953443865) (lf 111057050353720) (lf 35737953443865) (lf 35737953443865)) (node (lf 106390194929471084095471648) (lf 8117504244514963456060) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3195245)) (node (node (lf 33537050976269) (lf 1134992876326617116) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 107761266884616) (lf 614467) (lf 614467)) (lf 16175194347) (lf 864780749122306076))) (node (node (node (lf 4630814725) (lf 1080980469741125716) (lf 4630814725) (lf 4630814725)) (node (lf 127005875314855) (lf 954863183003811894) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297862) (lf 11945787428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8658067553)) (node (node (lf 1187981) (lf 8855391997673941401616) (lf 1187981) (lf 1187981)) (node (lf 62125695639569) (lf 14966390792) (lf 62125695639569) (lf 62125695639569)) (node (lf 1794139) (lf 13153894448) (lf 1794139) (lf 1794139)) (lf 3473729)) (node (node (lf 5704458261) (lf 1135026961187029016) (lf 5704458261) (lf 5704458261)) (node (lf 138001260044443) (lf 1062972120894373958) (lf 138001260044443) (lf 138001260044443)) (node (lf 1089999768120737954) (lf 114362765934666) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3416479)) (node (node (lf 121508719730837) (lf 9297978760649094119464) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 747674507715854348) (lf 127008023109831) (lf 127008023109831)) (lf 111225898279995991998988336) (lf 878307491728326696))) (node (node (node (lf 11208351879) (lf 864770297587499024) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 927847082797678656) (lf 31338833158153) (lf 31338833158153)) (node (lf 16174948559) (lf 945864778902454308) (lf 16174948559) (lf 16174948559)) (lf 3195149)) (node (node (lf 13892706443) (lf 819747494782369816) (lf 13892706443) (lf 13892706443)) (node (lf 3825623077) (lf 990873288258060308) (lf 3825623077) (lf 3825623077)) (node (lf 1810525) (lf 7674728338052042227762) (lf 1810525) (lf 1810525)) (lf 3244363)) (node (node (lf 14429642899) (lf 7600842270470639566876) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 5460866824533992112136) (lf 8389107741) (lf 8389107741)) (lf 7315742795) (lf 837759150552727568)) (node (node (lf 778263) (lf 8043735271623384268840) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 7674737324360576057356) (lf 1663051) (lf 1663051)) (lf 1990869) (lf 95668451147822))) (node (node (node (lf 756683911430455428) (lf 7084306408210998558736) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 9298239982621621616704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 846767993437749286) (lf 133605361377491) (lf 133605361377491)) (lf 3522845)) (node (node (lf 82209907429036952849072140) (lf 95663954444312) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 11140849702) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103053766813) (lf 1062958370958917688) (lf 139103053766813) (lf 139103053766813)) (lf 3359067)) (node (node (lf 3959660571) (lf 8043645193033766928412) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 7748380183268449107976) (lf 1564855) (lf 1564855)) (lf 1639371844329750628) (lf 107214597963800)) (node (node (lf 1826959) (lf 837765194645454894) (lf 1826959) (lf 1826959)) (node (lf 15906513099) (lf 7674647256766074994708) (lf 15906513099) (lf 15906513099)) (lf 16846119099) (lf 864793393975787578)))) (node (node (node (node (lf 1335443) (lf 1135012670153392192) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 1135002771931267118) (lf 1368227) (lf 1368227)) (node (lf 1062970472298791052) (lf 11140382756) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 1056863)) (node (node (lf 1206973497100812292) (lf 7600923328666862616592) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1071961176664260774) (lf 981902372954128470) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832803989) (lf 846774590507466800) (lf 14832803989) (lf 14832803989)) (lf 3424565)) (node (node (lf 14161191059) (lf 963883575726948376) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 882808887433527356) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 8707800059272789360708) (lf 942181) (lf 942181)) (lf 3408241)) (node (node (lf 85837127537679366701088780) (lf 7084333443002902364200) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 8117504215927661133832) (lf 1663171) (lf 1663171)) (lf 16040943823) (lf 89620667432988))) (node (node (node (lf 10000375941) (lf 119857706958938) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 7822284280641524072506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 108856349229092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8657838145)) (node (node (lf 1286285) (lf 9298140877041540218896) (lf 1286285) (lf 1286285)) (node (lf 3959873587) (lf 81370236092436) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 13556596784) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178821)) (node (node (lf 117108525670533) (lf 6420223628153316507676) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150619963546) (lf 990902975072010314) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6912794663) (lf 120960238452816) (lf 6912794663) (lf 6912794663)) (lf 3359103)) (node (node (lf 8117414157133615939724) (lf 8855274917277769089064) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035941177349128326) (lf 882782497342357516) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175194321) (lf 92369916264488))) (node (node (node (lf 13356032135) (lf 1080943082922508304) (lf 13356032135) (lf 13356032135)) (node (lf 11342758024) (lf 954868680561950784) (lf 11342758024) (lf 11342758024)) (node (lf 131955422773392) (lf 13556596772) (lf 131955422773392) (lf 131955422773392)) (lf 3326221)) (node (node (lf 7600842263877932630150) (lf 954855485616750616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3422855189) (lf 105015306240036) (lf 3422855189) (lf 3422855189)) (node (lf 68725718605909) (lf 114361155321906) (lf 68725718605909) (lf 68725718605909)) (lf 3440975)) (node (node (lf 963870385950048390) (lf 783712103512260636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091067) (lf 8117197971152999383048) (lf 16980091067) (lf 16980091067)) (lf 16846266603) (lf 927831143100301328)) (node (node (lf 1319063) (lf 963862685677174824) (lf 1319063) (lf 1319063)) (node (lf 12175328513094792527882) (lf 115458116829196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2056315) (lf 1135002774548742190))) (node (node (node (lf 92368641532038) (lf 8855193839290336739344) (lf 92368641532038) (lf 92368641532038)) (node (lf 15906349197) (lf 9298113889528636407886) (lf 15906349197) (lf 15906349197)) (node (lf 8929188018558074372242) (lf 1062940778772758566) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3490079)) (node (node (lf 114908697043081) (lf 927841584031383576) (lf 114908697043081) (lf 114908697043081)) (node (lf 104465887019174) (lf 103360468844592) (lf 104465887019174) (lf 104465887019174)) (node (lf 1135028616763703452) (lf 14093533240) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3277149)) (node (node (lf 6107389979) (lf 7822347314543632957468) (lf 6107389979) (lf 6107389979)) (node (lf 35737953509409) (lf 93467615510536) (lf 35737953509409) (lf 35737953509409)) (lf 16175177963) (lf 113262784528408)) (node (node (lf 2214830097) (lf 7822284274044454305838) (lf 2214830097) (lf 2214830097)) (node (lf 13624713357) (lf 9932570644) (lf 13624713357) (lf 13624713357)) (lf 14020102025499227553852) (lf 954870335869190202))))))
set_option maxRecDepth 524288 in
private def p23307 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bfe39b87348df31cdc37c46a78e6e1a9a33fc7410cfd193e3a0864e8def1d0437b46f18e821bc236ec7410db91a963a086a48dfb1c7437f46a38e3a1a8a373c72b0df91b5e39586d68cb31cac32c469d8e621a72292c72f0a49190639786408d031cbc373462b8e8618aa33fc73f0c551496389852483b719fc0ed467d8d02076a33cc67d03b5193e33c81da800f193c00346498c92001a322c645000d190632080069c27080c28185170e0e1cdc39a85e30c010ca61b68328864b0db4192432786da0c9a25fc505097d12a628384a8894f141c25344ab8a0e12aa215c50908550f761cb83dc87c30e5c1f043db872e0f6a235c39908d5145628185148a23140c28845138a06144a701c20f1c0537e61ba8df8875b0e6c1d641458a1605126f3c21f1bcd37c61108df09bbf0dd46ef4ded874237b26d9c20d1b65365631f8d949b87156c6e14da98ba636a26b9c2231ae5364e1b68d929b3b142c6ce414b86f2052a6a6c4f71a990a7e1bc829e854b0de4152443f8a1e10fa266c50b09990fc61cf83f08873143c21c44378a1e10da21ec50f08790bfe1bb82fe86070ddc181447b874211ea1a0c37506810cee1ba833a86730dd419c4241843e090211ec21f0479090e10f82428597088c16542cf84460b3a241c3a1090511f61d0847c8477087c11d43c1873a0f0225ac50d096912ce28684b285fb0ddc17e430186ee0c02169c22305a50b3611182cc85a3088c1684277844209da1dfc39d077d0ef61ce83bc89030e8424044af8a1a12ba258c50d09610e2e1b9838a9a93166c6a444d58a161352268c50b09a1133e28584ce89a7142c26943c3873a0f0a6f2c3a11bc935c62868d708387088c0e14d7d86ee35f2708c7370e6a18026f5c03b1bd60502707c10b00ae08fa706c16d1c171c24335c72d0cd5382608f81488cf719ec0ed468f8e5a1a3a350c72d0d41381e0c281b8853718cc14d81f88787017c2a583c29c0b036406a80229c07140c31f851488ff0e8423f4e0186f203440a54dff840637f638881a10cef1af433b4df3841e37ca6fdc17f0bca118c25f4df98bda0cea28cc5030a310eb601e83ac9bef16642cb85369beb140c10184e70a2929be5308a6908c629ba23fc5d3025211fa6f9c5030c7e14546cb83849be30e7c2b68536867b0dd419e4def80a601da6f6c11f090137ae00a80769bd331942438c529bcf014c1204de58a16143423d4de38a9218ca6f0c2670675377e2f6833c9bbb0e8423f4ddb8606056403e4dd9873a150c1df4dd7843e151411e4dd5818e0a5219fc375067d374e1ba85ed067d37460c281be9b9f0844059810885470de4151438986e6084c1c44dcd853e372e2d285a10a6d099610e808704c92d6e5ad8b8101d62ef25adc0ed01de2d6a6e4c6350c01371e1ba85c90b9a0d026e2c0311b81370e10e808d04c9370629c83a88d2314e42ac8393043a021c01882650d220ea2362c7030d8936fe29385290bf1352e2a58d4a9b7b04ec0d04dbb88aa18ec2c98db98e1636de39287230b710a4e2c983710562031c1494db58c720e0a6d9c5030c76115428b4db1842a0e326d7c6cb0d0536b62f38632821b02341314107821a07840834dab85560ad4443410581a604126d4c12909050be61b782f89b2b0dac6ca4da78046353c16383009b4b14346a88023030207e234bc7410d2d368e2818517033e368638386718e6e19c22f3c5e90bce14da6cfc5650b5108fe10f823e9a97087c6a5438f86e60e3a21dc50f01ba10ea6cec5ef08ea13426cdc0d1020d3666281820f1b2a145c6cbc6b90e1b1c3c3864d95841e0e1a6c9c5e502fe0c926c8c5970c65363e28583750bee18ca0e1c5d302520b3a0e0c1c103ba070a328c7310ca1363607f807a9b1716742e14d89807e361e0d981409b0b1c643424d838aae15da6c0c5590aed1b0636087198e561c626bdcc91051e32b2348cd7b0d2135fe2068bcc9afb057418046d58daa35ee39786be9af32e3c0748cac9aef004c00580789aeb03fc03c4d738ba217dc1684d7182ba12ca6b7c20303b6145433c87410e0935b636a872f0ca935ae0cc80a49ad3115c6b3c59b0b8515f60ef83028297167415141458bd61342040c14b001a051203fc081001201fa2bcc57d0a3a15e26b2c11b0281358e2ab857a9ac314dc2d48d5f8b9218ca08dc11b023207e221dc5a708750a861bc82a09abb143c2d3843e99a7088c66946ed8a1e10ea36cc6d90d211b2639786d48c87190c36446cb8e5e1a42002c00500021564131464b8c961bb2323c6470d95356e36b872b0dd5193632686949ab315ec6abc6d50db31cbc38a468d8e621a3214ec3790539193632686d88d271a3439886928d171cbc3454d5587360eb26a9c70b0ccb1c943324d5182ae056c0114d4f82b20554011438d86e60e326a6c5eb030e13426a5c05f04813526285845707ca10ea1c2c36b0709351e039807500453396676848719fd334e08e85cd059d31360ef81e7037d2e9e0f081e9037d089610c82248fbb087c29482c504850b6e16d87dd05aa0b8461947dd99a60b5c62647538ea620743ae82b10f9d1d4e3a987dd055a1da25b0c2af0572221216dcccd18860b6c6724753855e0ae43a94b5980ae016c0fc4b57807e0522013c02716ae00940148ba696af009c5b0802f16ad009e013802d00662d626a2c20f0705) (q (ReplayFast.packedGroup 6 0x3ce61b685e30cfd3bbe0f081e91ddd394e31e820b0572394a14fc221043e0a7a79bc5d10c6508ce15082a304d608cc29b4ed98b26114c76c4e8d81963a3279ac4db0bc218dc1018e7f06ae3b82799c0b5042206fa798c1910bee1342771c6371dc53cbe06680cf004538a671483869e5b05dc795c5e30649374e1af8dd29e5318dc26d8516832b07fc382870b0c9e19940ca80f29d4b08342258ea49e4f083422885189e4b08541c74f2389d2068a354c6a10d511cf6274873c9b6b36d4302473d869e1cf2790c4e309c22a6a4c1c44f0886260a720c15d0961234e26d88d282e317847204127841205c2091c127024607e278fc03d00f93c7623784ae9e3700ec0a14f198016004c03e4e678412399a78bc4e307c13c5610383530c723c4e18983829e230dd40c281f89e1f061c1f584d29d3701ac74d4f0d89f602ec0c080229e17169c06e843c85f3054c17c46a7864e1a9c3594e25841e3892260c5e509813c261b3858d017e0a2a783c1851bbd3c1610582930c7a1a5c35883869e0705e42708dbc9e03354c07b4d918c7608346c84e9783fe04c40358e9702e519ce23784b281cf05dc1b681ff01ce067407280e90cf219ac0b440e78ce619bc335864f01ce05a277bcef703160b2a76dc5a71db53bfe14e81ef05f93bf603581709def070c77b82cc9df704c40fe81a09df317843014ec99d92068277bc5d109a13bd601d80789de7055417e46e18dc21c2a6e8c0bf06ba3742778c4fb017e06060c0813d03753bbe05f81b89ddb0afc6c94eeb857e0c92774c4e504123b8a773c11d05953b960ae84b49dc71454770cdb50c01189e36e86f10c4e10aa720c6371c813b7e70282a29dbb0e841cf84ce9db703741514ed9856216e276bc17103aa03e217cc5dd05f13b5623784cf09660fb46a84eb5829e114475a4ed3807601e4768c015028139c673886de8dcb19f43724ecf89a63b360f486ec9d9719dc0d14e3389de38ca764c6750d551cf60bb85e30e7a068a763c6770c01384e2748e129d8b0db4352864f064a053415e83009d8707a42694ebd845e3af414e4ec187ea135275fc22f05463af60f783029d77152c02f83c09d470d647514eb984ce373606e8dcc9d6f027c32f86c69d6b0c247344eb38bea09bc19f4eb1807636640114eaf9b6a1452756c66b0d6a0e1a71bc5eb1c6d38861078e209d571be43834ea9870a068c753c6750d713a9606480f69b2316440648d909d47099c1c681dd03c239ea750c62d1c9d3a7e0c081831a8d02be0578da49cf305dc73c4e9d8302060c0114e79869e39e274dc14f02e1189e31384aa9d33089c18146c380da1b0a74bc66301f13a562bd8e938cbe1c6a748c6390692394a747c26705013a362ca84289cfb061473e4e8b8062028a744c0bf050d3a1e02a80789d0b15ac13b4e8386aa18e41c24e818da20f4a73fc4e90c6e145a6ddc2b11b7539f61338e7b9c9e18b419f4e798bc60c9a73bc639070a180c73ac6ff0d6539ce369870a9ce31bd42554e6f80d603e2736c1871c6d386670c85b69cd71cec38685109cd308340358e678a32382c0b840bb817604fc0dd4e658c7637046d94e6387ae10a2331c66b0cc5390e0358e4301f5198634b86609cc339747124e5f9a9e0c0a72ec6b90e1a146272dc0cb0855396622a85189caf17dc26a40b184fe041a054c0b10152008a72ac4550572388270ec5911c39394e1c28e2901ed0b262f8818905920d02728c0d11c9f099c150467b8ce219ea39ec6030cef19dc39e4e4d82fe179419344c182fe1302725c2770509392613082849c8f03446e74e4580a608fa721c6650e161462720cdc10a2d38fe2a2823e9c7b150c21b4e3b830e134a71cc591085138de1f284d29c6b36142bd4e239c4610a2719c3e51c6306442fb84d28c3b04cc0d045bb816e04222dac5bb0c3a16d2717c2030a2d38b61008e2b8c7a0e12714c6670d71389e06882a09c4b18fc1c24e2387ae1082710c63f070a387e6cb85169c3b03242144e1b8b220ec421547298d761ca270ccddb0a3119b633686b89c2f0ec41e94e1582f217846fdc463097d378628b8ddb8e1a1c9a6eac59d054137362d382a08d8703e433485b88c97192c3614dc18c0636d637f87069b57354c07c4da7816a06ea6d1c213071d3666027805103f118ae0ed862a9b2303dc2db86698cd21ca26c6c63709d214526b7c58b1b1535ae2ce829e8d5b1ab43884d458252174c1684743813a041a14dc37905351d061bb8da68e7f140c6b7473786ee376a39ac3791b991cc61018da28e5f00b46b5472d86d63662395c5051bf51c962f48d908e470dc46ea471d86f23782387c2b71b551c0e1b58db48dc70e4c6e0410d8ab604322bec1e30af90f8e01c8d8c870f0dac1c34263843a098a1cbc39707c5145e2818516845b086c116422b843608aa14ac37105290f7e1cb83de86470db419146bd86d635121c1c36b07050ea61c983a8876b0e541da44678732119a236c39908d911a61cc84688983141426044298a1210a225ec505097919f635e867c8d771af435d46ad8d7a1ab2334c6bd0cd1076e38781da8ceb1c3c33a46af8e1e1b8a333c70f0ccd19b6387866c800f1abc00346898d5e1a2232fc6af0cbd1976381865c8e271c9439146e18e4a1b82369c7250da51bbe39686ee8d3f1cb434f46f58e5a1bd2368c72d0da1) (ReplayFast.packedGroup 6 0x10ac36e86ce9a5b135c2894d1f9e961a0a5d0c01500f115de68f8ba0800b15642bb87150e361b2c34480050449347e68f83c71a593dce0a984aa992b354c0794c938a7e3dca5becc93192a0f1c5be4e238e1a1abc288851909ae0724711432d824a0cb2801c3510705071631d81c4a00300bc6998f5c9d9700bc0008d3396ae08920e2cfd70a31069e0bc8ecb1df106965d28d25078e34ca0b9c1a5038a069a0b7c173038e05ba7ffc1cd03413ff62748e6d1b42069a7fdc6371c253fe60c48d469fef24cc1d889249feb06441a04ff380be08fa7f8ca59088629ca628cb6f049e307a378cb6d0de23142196c32d05a13f7e10384431fbd2ec65d880e916d91a4e104851884571a4c1154fef890a0202740ce810dbd31565b78c53078e3162378c3c718a912ae1d88e1709561bc43674fed885e3fae02f8dd89fd3385c739ce730a313f9e0988fe59c1a14627f1c13702d93f861078fde9c0707bc0814d979c06365c35e4fdf8c7e397435e414988b2042a052c4fd0291028632e8f6e8003029400080a09fbb01546ec4fdb842202d40814fd981a20a727ebc70b0e2616c27eac2990b513f4e0ee81e9020506e610881b89fa301541df4fcf8422040a7e6c13b0e6136de2298db68467372c1194e43840a390a3a0c5330e812cc601a8b3082e3136c0b84d91889a3642791c2031e453ba631b8ee89d37081474d4e6988a239a2709c34d1c253ed62a08fb49e0308347804f9989ba3e627e5c02f04493ebe01883a89ac714e46b14f2189ba3c82782c2b91e0939f61ae8e7c817713ec05d4e1b888a386a72ac20d1ca938562708e148c1f12543074f2d82b23eba787c34f1e593a0e27a8f0e9cff08047414e6d840639fa71bc4f31c6d371627a8e6c87270e4c6e2410d843a043235ec63f0d7937b624d8dec9a9b142c6a64fc983ba07a40844fc79f8e3f2440483470f4d3f261a483550f293f1e3fb881f069e1e5a7e2c3e901ae10e27e1c5410c65234e1ae826711a53f0628b86e108553efe0c384d09f7b00f403c4fbb80de0c3c09348b18bde22c25cccb9907960f2468c4b9997320f145cb4fb983ce077c0dd48b1830e11dc27a84d0915f22c4457844708a62a1a457c8b1115e11144604fb78aca0fc27dac55d0a6d22c6228844f088622c27d9c547077d3ec602c81f89f5f08d41814fad828e06ea7d5c211019e07e27d4cf3705a13e9e28780d303f11e0e103816c8f031e043c185368dcf1b9c3754fa589ce304a7d1cfa3027604c44884fa3919204dc4b942eb857e0baa6dbc5911b6d3e861b28db09f3f167c29b4f9d8c5a1bb2780c2b1018e11547808db28e5b18fc3964f9b819211342c8842a8b7708542dd4f9982f2374a7cbc2030341374e10181a28907172c2414dc3856e03e24c6c98d131136be53e8a99089622da235c4b908d62b825a5c2671ba52bd62448b4a95bb14342878adc955f36bc6e14aad801235521e1c50d0a1e2abc1e18aac950b14342878b1507862bd253cca7909ca2a127cac0531e3d3e4e1898f9182da3e3e33683829f1b006c0a44f8b8326028a572c11d02812b7656e83c315c9119632084650a492cd60068d548dcb1b942144af98a1a143c57c83c316693e262438b2e9c3318ec70c4f6389723d8a7c3c5cd1e83047416846e38b9a3d0236ac6d50dc53e162ab84b907b53e0e04c856d07e13e0630984fe9eff17341684f7d8a163df2589c037162523364668f7f126a13a449b4f7f89ba138c49d4f7d925224ac26e88ca9ef70e3c5334f799b6e0e1a32cc63b08aa36e46d946498cb219226dbcdb70d6d3dde029807c88fb1434285847c9bcb172c6f2447d823e11f26d4c3a11b51181631b8604931b263426d898691a717dc0c8833e8d8314e436048cd919a234c4674f75892e0eb27b9c04d045511ae291846a9ea702242ab8f529ee317ac2664f6f8112027a7a0c32b05a13aa6044855707bd09962ac82649ab302242ab8d5907bd192e32583a89613091c1124ac195d23d045604ac584023aa2560cb09158a2b027b1c1171ec52b1616b8ac496130b7c1728b089ec7171c2354d75807235d27abc57105053a461058e909e971a2c11546c187521b042bb4b1396260892598c48b07512c4e7a5868695c3022425c83e095bf36142bb4adb8caa1b241ef46958d2a19747a34abd85620ae44764ab395b62acc5898ae115be2af2589cab315b63d8c5898ac505be2c22589c2e51edd2c2e2e58ddc95670ddc56d83790a8a090c559801500122b8e250814695672acc1bb8ae31626334c16b8b0a95672b6c1bb83791bae09745598f57078e2cc27b7c2d71ec62b0256fc2d91ec62b7a7b6c28b0502158c13b4f6b836e050a7b4c2b9056227fa7b3c5cb023e126c6ee4f65801200540a34f6386ea0ddc1bc82cd059614a47b0c01504853d7e04982769ebb021c04f4f5b8ada026413b4f598ab60f7a7abc37706f23d562a5805f04853d4e34186870d0a1b2432e871907be027c22685769e9302247a44f5180aa0f027a7c08d0ab60f827a6c08901453d2e36283a89aeb01546ba4f498d0e19740514e49813a3922578c45d02112b6e5788ada9e8f021c0514af38036051a578cf4115e20b5c5794b578cb21a120dac1b516ad183e2e5860f0bb53d162a183c09e87047c0a34f4186ea0ddc79fc5cd05993cf62508f3b808635526f6c5cb1bd9))) (q (ReplayFast.packedGroup 6 0x135287dccbb196e0f1c5c250e5a1ca330287cc2ab11d943de53982ab140943d64f282af134943965c283cb196d42f65f48165188d423e601816519d9174e2e990bc9d2b14f480045598ab2021c74a809ea0ff4394847907ea1e7151c0ad8e02a1e3083c1038784a01f05e426e8f969fe33fc4227900e9087203c3be881d203220623d1c7a309ba210a877c63d070d43b631e85b69cbb28f418689389b2b39746ca4fa582663e92875c20f1cc318fc73050e987ca10e22d9c63d0b66439e3948e2aa1cb423c1038201119d438e05b841ca1c3099c0c2835d067d437e2f181770ced4376133835f0505436e04e82808cef19dc30146ad9cda1ab473c50c7988e0b7c66750b9a16a26641ab90b8a13718c4317856704ee426c04a81f8a16b431c15c90b4a1b312c440950d7979603a45c650d58b1641f2869c221050122ae1ab88aaa1a335dc13b504f8412413a867cd451c8108b6026822ca09f413c7fe4e139eb60a124f8c3670c5a13f4709461d89d61872441c9f1110543361a5834d12f9432e06480c7141543261ab8a50a18b0ac45084f699ed2431453050c7a16a0ab451050c5855a284a854c1312151332e45088b7055e222261dca09069a27ca5fdcbfb19960b7c61d50c3841e146255ecabd115542c637f85fc93e342c415c89f0a1830d0c709c58d0c2d325664a85168b5b16b42278e12a17f0abc43250bd8252120285dc369050542c68588a2ca17325ec85bc2b112a942d653b82b114110ed602683b4a16700e403c48839126220c44b50b1856227aa857c6371f8121be1a9835110dd27c615689f091070abc4414abd91220abc46148c191822af415c90b2918342bc4604abd94e60ab450e4851a1622af442b82af10a142ce1588a04a163246442f82ad11f142be44682af114d42b65b783c918b142ae6a28f8709452eee5dc828f1775422e2be838e973b2e748458cfaa06718b481950a9857e37f2853c39f0736429622e841ca14733ec67690a1878a33ca84fc44f088a248a841c2bf09d2420a84ec26d01353fe60c68ff8a137025c6954e739ce60f4a84cc0370066300a84bc081025542561578a1ea1271734167509181a610e2642c62d04f20cf4695404980960124642447388e612ca847c20f04060824464508d9a462e8c1e38d309a57159c13b4b9997322e7468e83c71a5541e683c8978a11705946064e038a8e0ef2067c1df1c050186067815900c1422646483571235421e49c8917055e23da842cf2d0e8140de820903692df0d141a8835312dd042e0ef810aa10704c46fe5081850a0a2c1ae8276a0ff245c0fe8978a0fb0884142507b816e041a83cc995055e257a801c20106a2400c753819c92db0d441a2896c93332664157907786a20d4c4b1499986a20d4c4cc50738c6218b4317907281230d041b4408f8122023c0fc487990fa110c43c507580b20efa808c2bf05f1376e6ed9010a0e7378c12150718886203a837c3b111e541b609d88cea0d707a41a04e0d826613ac31b8e0ca0a7077c8295069875e12c2824c1912091419e26e81790e7d41962778f309c1f383c17e506380a2057a824c4ef1b393f4627890489dff088410f82231dfd0f3e223820500d60f3a36fc6110bb5129e2a08fd0879f0ec40a88e5b0dbe19ac36886f502d60f3c24584a6a0bf110c1d8905f0a3141862a08552a063139c099820500d61144289904d0e0e0734818505f8dc2396a801c2012005417610f825e9c8b09545bc438389ca39120b6c13106a207f40b68382a0b704cc103835509d61c0c0b6c6b50d7219ac33a816ca0b30c4c7f050578e221aec78a4df58c7e0c4c6fa505586020bfc0ac823e9e5f18dc09884e91c19042e0f7810a830302d427d810702123f240c081bb00763cba829c1ef021137d61a88df4a0a30d2c073447188e212ca827c0e9205140b6275902c9b7b05dc1a58dbc9fff084406980b508b2042223ac47507ca1332764c21f04460bfa706c1fd0a2a1c24383866b0ce205b67ff816c9bfb3c3c1a781771d9137d610481311c1a139c6fa81cd1bf93e7e2d18f9ea09b139c09985131c17382c0b5504b9806301c1e38b649f230c4c7c8504988ea3efa7c8c2071f21411e117825e9fcf053c10483091fcd411632a80a29f2304c41a88f90a08711c40adc4b3095e056c1df504187420e74257503f84460e842e98536a07b0e3c117857ca07700e403e4e0d841204cc7068df4a073088410f8fd8a06f354425a40df81be07e281ac13b091d408e81185129f5b12d47d684aea06713540f384b09f77053c7dd50318ce23e5a738c0cb02a639c2817c5e102f240b630086778cee0682191c5e3064539c61d885dd1ce139161a98d969c1f39147074e3b89ee38ea324c64901453ff60988ffca057057417e502982620d5c73684e90e121c1c335867102d607347cb4ffd86ae3ff2757ceaf0c0912a60a984a89b6b13a473683571b69409e0988137131537fe6ff8516a04b0824102887ca04736846e9502180aa10e2738ce710855407e23184a8a03b08447d3501b89d20d546cb50198892405e10481c49f5b055c24041838036060c7d6501583ce0bf270fc63f1c3e1af2809c63b0a31404631d8510a01f111452b500d8b1e402e104844f03893e3e103813106a23e3c0b75009824a07e21dac53f0769401e0c88189090140160ae83029e97) (q (ReplayFast.packedGroup 6 0x4c44a6483b89be1caa37cc06b02d51bce37c86f29063175c29b45018a860ef20c7c18f22e9020e2808083106220ec6aa80091bb120ee28180830a1220942838a810a0a2a0c24e83ab1daa079c33948318a12140c041850715021414541850122e23c741d64501810645ac7ee916c87df2c9c58f848d1591020e220808310760fbc2e588310a023e7425945018a0a140c280483187de020c282850307ca14062eb8a9287df110441d883d108220c404185010a06457c1f7484187420e7c1ce903287df3e7c8bb915d0a6e0fbc37681f50c6520f6418883b01061414280850308822104549883f092a12bc1db8f9f0a6e12cc0f781f10dda15a4319483190762aac1db883d0a061414418883f01062a4c2eb884122cd2aae28280830a0620c454985d7107620c42828503107e2104220916e907b140c2828831107e210441d8441107a459421b85cb1f3d20f641885050106140c54985d71062140c282883f10823e7c28188310a0a20ec1db883f1082110437680d3117a114c55285370afe35a2418c83b0106140c22083e522c63b0c1d085cb08de0edc418883d22ba3b3a41ec59f221520ee55580830a06141c546883b107a141454f84411a9a11d41f28f9f1d9a2b1a6a6c5050a06141c54f83e50a0a140c2838a9f0882150c7614ac7a2ba14dc1f784d29557141c2818083151a14142778a9e898706442fb833c8107020c28385031262020c28285030a0e2a7c261898f026e2b1c5518d4d1ece2aac71b4dc58bee3712563c5fb0a0e140c04184c3131e141454f84850bb617246e244c38a0e140c5638a6706e618940e981cb0c3e38dc2618aa29c6f141c281883b107a141454f85010bd645043194ac78266064c242808106262b1a261c3570c6110d62a18f508107121404181ef03ea034c21a85050a02140c45e8453154a166c6af84b3090200346aa859b088245ac2a89124886b10d422083e5086e0edc1ce808303ea14046af80db01a607bc24286330be6131425984c3083642cc8b54435810607bc21a84b495f73974539463189d63b1c30e44c59aaa003c29b40838a12141428384c50c62169c71b85c50b9a172c25784b30866079c59e8b49161e045c23686eb0dae02341ee914f15f6020c6428aba9c6f410471b8f9e8c63131428084410dda10f431883b71c6e0e7c8b34e378a0a140c41f44c5888213148b446319abe172c0f884b2898b110431885cb2082167c2d184c50a6d18c625784b308663e72262c62d088213140f383e521fa10e2262c00f0b3618c42428503088212d425984331aaa211c22987631c6e3e9c26280b7083538de29a848503ba38dc2ed51778a5214b41db916ea2eb062c0115173a2ba11dc29b83eb099945c659983c9156911de23b815aa2df3e7c21e81ef096945b659683c5166545ae59683cb15693e760f381ef1f3a13528b4c3e50dd904161088104a2cf0f9c29b5165887207bc2584ec3886e10e43168ec2a2c71334267862d1d99395e0c88e56a2c313cc266515f89de20c2819d033086d45762f785f30a6d456e2cd86eca2b3034c21e51578a0a141c2818a9ea2ab1424283850307ca2a027c6c43309613a1e0058f8c8ab700f4743439780763a1a046c5090a0a02342ad8396a2a70a347aa514f8a1214148a751518a1214142ab83daa29f02241ee46e78332452c37384eca29b0664276514b8a0a141c08a8468a2930f7436486faa28f155c1f04b098a7a2c228a2c4e906aa39528a1c63b0a2d387e1078e1ea28317547cf513f86ee18ca2c0c5810a6d44f62a6853696b32d64121513b8b9e18ca770c545048111d62f78474963b18dc27285e31dc2144258dcb1d163607e26cac63d041e113c6ca5139870e075435a866b1df916de2c8844d0b6d38a61058e28a26f3dbc6b68ea8a26b082c03482b31c5338a407c4efd840a3bf2336c66d21dd396631d820d1cb112b6256805d078144ce23c84d49f1f0c4c7c7512f808235527b4d12f134e21fc15689ca99973da466551318ac20fc2897d12f05720abc438512f933e0ac443b512d853e008c702805305450a9610f82a4a1db082c876512b873e0e6c21044838906128a894c34d06a628fa1c2c20b070936de105863d1b6e0e12893ce2901ed41d62949074a24b01ec0278055087901661de83c100b21bb2891c3631b61448615a8591088a16e288fc0bf0381447604e8286a23708a46375119841e365288bc62d0b85179e2a685e6a22b150c2a9511384aa443a888c93f129a0abc4a1510b873a442a6f0c3170616241253bc63b0c6e29da625cde118952dee2b38b7a9cb7165472d510f8a763f2a7e8c5ef1fa138ee2f58e3a9fe7152c7f94e838be63a0a783c3611e0d11961cc84648dcb14243724ed59dba3b52361c4530d8544362de9060a217151c29b4e0b8412382a884c00d002a01f2347c0ff0515096e12d868f0d69441e007801700f9441652f897309ba2972881c2a7056a284a38dc71b0af143de0688102a1eb152411e4fd594560c3c48b4de1a1ee0a9c15a8a1c98ff18ec6f085b6989743d44e44c2391ca236c15788d48e531ca48774b918c763f5c28b4b7b8a923f525b8cb7b1896308c5b84b7b9722308c1248b7a97232e441258c7e9847095c1288c22a1db38ac394c72921d93d660468f58a203268c4e282af13b52dce12b8b72a1ff152411f50fd895a) (ReplayFast.packedGroup 6 0x1d748d3880f089a163c064839b017e43844f884210ff220842b8836d0bca05fc31a8819041a14241ce83a11e52136c85781710e0a0d0c37b867f189a12fc25290d886530aec2ce881d0eba18b48d3880f019214241ce83a109ae20641068db30e0a1c4437b83290f3213d427d90e1102a20443fc836d02fe1cac7cc867c86530aec2ce881d0eba135c40c8db30e0e19c41068329104213cc27c858d102a20440bc8417013a04ec0cf44179e0636f41a18ba686531d7426b82bb0b3a207440c8db30e0e1bfc338863b041a469c1cd839f06520d5c30e88151df215c422f841c8653105c2068e6485770ca42d5875d234e203c064828d07360e7c40c820d08963eec2c58421013a02fc3cc82bb104218dc27487b685770e7c1d085fb057613748d442bb8896083406485130e16199475280f300da349c15d85790d3a1c5a3dbc7b71929349e1cd839d1a6a0f1c69351b3a33e20527ddc3290eba3eec3dbc06d0aa21eda7ddc32910321d7410691a7101e112c69687090da219ac2a88819234e203c3ae844b0f6e469c407839d0742385c4098e410fca3eec3be4fcd827640b25c8c14109450ca640e875d2366469c4078591089a206410683290f3246d47e6882109d239b438386711cca15c45c84e6589d20e6c1cf83a11cca10727e6c81d0c76469c407844d07360e7c2c68419083a135c27984f9013a205440881791f9946d68d3845ea3533dc440a4f99829a4362732c09d03461fe472b881506ae3e6230ec39f0742395c27787f9102205dc30e877c9c9f083440e91a7101e11341cf83a10ae21634205882109d20d5c73281710bbe46a2194c20d103a1edc8d3880f089a03241cd839f017e46d419484d7233e108440a858d09b62082194c0bf0c76469c407859107360e7c28b87050e0e1bfc194842109fa13d441088150bc237241a1834d174f0a1c13387f886531a9405f91a7101e14242b8858d081620848cf88150bc205c41a18ba71c9e0a8c15087f9045e09841b6817f1e720ca43f282f70c9d46d640e80bf0c760834226839b073e107420d85710b1a135c27a88210a2e205438385e1216146ce3ae806d103a469c407844d0192206415b91b1841a03e48d7c6650e1639628b0c39f074217ac8b051ad89ea467a8d3c5a7234d46ae3fc85e11cae20528d4c4cd1029469e1ce839f01ba10fa8d2c019002201e20dec1e703be06f28d1c5330bb535061cd83a11a82348c2458c12a343166c21b519f830e3b728cec457086d357606e8d5ca3373dfc6a281250289173e18081df071d11ee2e7847aa333352c76d44818c66132424051978412083c48c513b8ac201fa240d13b090146567ad84209c0f0d747035193a3222792740ce811cb542760c6909ca2bf080c26e8dfe8ac3158422c8fdc9ea315ac19982768ac3445402a839d094e170c2a18fdd1ea2034c8b7856122bd129e2cd84a6a2bf40ec8839053021244f425981e30b9e457a3d5c7c10f560abc3d949ad86260c244d64ed589de3b528c8c87d056226928c7c55d0abe18ca06fc7b30e9e0ab43d5408f811e037a8c6c8d50562213a8c1d183056e0ad442b518b8b96176a8c4c5850a6d2aae2728aaaa30b409c09d88d0a2f746144724d819316298454c901b153921b643682ad12c104a60948d708db3360436c810c945b28b4184917aa30f314c632848b17d1461642f82b31231460e42788db057223928c0c5cb090145fe2ea8536a2fb11547fd517b860a2462522c357148928b6483831314593ade1c980311d6d35366a68850a207440c4ff82ab14c145e68bc82a9054e22828bcc9ff05662222354c52f0d511c3e387917905520a9c4545179911e0acc503517798f60a3c6484e8781563a1a885c28b01260a0a488d10b122116262c48282a2eb35146be517181a20a8a8b7c0d30b36116c376516d8192386c3708e588d2b113c80987090da2113c1e942658d2a09928b5c26f0bea0d02354c26b0e690be61a682bf1dda1aa417c5169885a3faa8b3c2411bae015c1505165885a0efa8b1c22f0545068e0bb834f0345069e27181a6a19f433c6be4e638a5e176a002c53b048e0a3c2d7800492cf25bc8668966961b02fc0df4ae986ea0ddc5748f3f16192ba657481f103ea078c0f582d7163516de35c86af089a16440648e630192113435c86b70cce1c4c07b85b7013a15c420f515f8a1a18ca578c0d1042202d45785131813a3c8a832c46f20c9046e08d814681f73c1c19e85f10bb503d607a81c901f5365615a8d949c5b0dbc0a7867c958b18e40bc84e315891a9e1a38e2d02ee1a9a885c92b226224b479288590b1635a448e844b221544c64958f2510b21154885c38b1b46232c1b28359125e3fec48650fd86ca0e2a819c5290bb5198606385930e46198407c4c6d8492092c5c04b7396e631b26dcc2b10b2618ec72c84551b714026293852f05a24152756c16f040e3ab27d3c54f0a6d3e7611082889f2b106c89884229ecf33b467f848b17fd0a9611082a49d9f0ddc0aa900906013b362168fdc9d8f03a404f4eaf805e028605086869ce3006c00581409cbb081c105885c9c6f1654738421d843a021c3204d4d8612220a68fc50d0a1e140258fc62f0b852b2612e8f94955718dc7574521831604aa28dc5210a3a146c115c22b04c5148611288410d06148436582629083347c112483d91ca)))) (q (q (ReplayFast.packedGroup 6 0x1962003c1530f9e1d7406381b910420dc41cd839d073e0e8434e8587083213f42798799102a20640ff81790a0a0a4c003841d08ae203c25d8d2c800f1d740dc882108320bc440885870b5602742068749101e06e44108819052613cc40a850509fa1e640bc81ff09ae1a740a987cf018e0dc43a2839107360e7469687050e0e1c2c36e864f0ce219942158429033e03cc1d983d9022204e403180070e3615da20cc2f1102206e441085870d3a054c3e7875d018e0dc41cd839d073e0e84252912b0832205440c844108ae141410684d9101e02fc3cc851302f212ee38286dd0c9e10ac0a683b121b10bc60dc88210b0e1d741cd839f09f212948958419102a027440c8441041a02fc3cc817909ba408c1a186170bda0d2c3fc41b985e206e440c85e50f32135c26d91b285e317f42b8881907360e7c22082930eba1cac20e429388821154225881d0e92203a0dcc5fd0ae217943cc874d0bca1e6405f88190c6e06e43ae820d0a2e1c2433587110e0a0a4c36e88190eba08340a987cf018e17f42b886370a0617943cc871706e200641cd852b00220e741cf83a10d3a13d420e867f102a115c407842920be204c72082430fca1df403c8e9b1c5a01ac17884bb16ed0a4e40c86370e2e06e43ae820d0a2e1c1c37f860106861c1434b81530f9e17f42b8881d0526098414441b98eb220442fe8571103218dc28185e50f321c5c0a987cf06e20e6c1ce839f07421cac3b0881d0b2619ec27a841d102a116440785111c461c24382873b0dde1b746e48e1b1c720d0c40984b10efa05340f382090c9e06e425d812d091d1d8639585fd0ae2429a3acc5e50f3213ec2fe85710bca1e643a6c0bf22551cae2f280b50f3117f640c86370bca1e6438b872b0e9a467c40a84db1cd617f23a6c8190c6e1c5c26b85fd09ae1cac40c86371cd51cae395881d103211048388749873a0e7c8d0472b8b560e7c3a488190e9a135c395839d2122054c3e7859310851d2640c874d09ae1cac3a481530f9e164c31b85e50f321c5c1cd80b508b2102c4078e230e7617f23a6c8190bca1e648cf881509b61cac3a485e50f3220648cf881509b6084431b87171ba21fe4288834d1b811d261ce839f08821124848880e8e57054c3e785930b561d743a9820d08aa31fa38bc39f0742178c8d5469d82a61f3c1ce839f0b1e164c2ca881d233a203a2f2c67b103218dc2f288152082204c0a987cf06e2419c0a8877c8cf7054c3e7839d073e031c065875d101e116484845e58bca20641ce839f0742395c27784cd1dba18b40f4843f101e1fe41a784e9032617ec1ce839f06d23fec68784271a25179640c82030c6e0e7c1d088110bca395c3fc861d82ee0d3c2f18fcc8bcb204440c84e90406064c2fd8021073600441ce83a1102a13fc2f288131c821f943be8143029e04cc6048c05078a0f1c82645e589d2080c31b8e151d561452169c0b70501054e0a98f25234e203c40c844302a60b4c2f28f250f320e841cf861d1cae20540bc8821103218dc1ab820309c637fc098877c8c3b054c16985e51e4a1fe44108799234e203c1cd839f10323fec2208449103a162c87145e582a63e841698799103217948d3880f040615c42218587103a16440e245e585a61e6440c820302a60e6c1cf90dd0ff2438c05b84210882135c69684f90e0e20443388dbc85a7054c16981710b1a0b4e0a991231c8e11048d3880f10420b4c40e85910c6a46b440a85e50ae2206426d8fd70a2117960a99123016644ac26b91ad102a2084169881d0c6a034473e87f9042243dc0318e4708820e741d084fb1032204428887090e0a19ac37b872b10263904258877d0fca0534184812685a72bc40a9417187360e7c05a84fd0841054e0b8861d02a60b4c6d1869d0bca1e943d0863b0f423ad43b745e585da17946d185510f19179600c852b048a09040a5836d83c20e3a194c20500d2370a169c15302e214cc0108ea305a2173c6d1879282a705c430e869d09ae469c2998021073a0e840ff87171d46054c16982d1065217943f487e10a1203241a6813106da05dc0d0866f0c9e05340a884b10fd50ca62e787f485a7054c751869d234e008429982ed05a6064c33d882b0652202a33dc1ff09ae1d243fe850901920d5c184867b02f2200427788051c1a1ffa33dc14f06de19ec77d474983fe135c85441538d3a469c0a980c90efd054e751869d02a61ddc2f2c53300420b442e74153a34e1794751815302ee1de22f2c5090efd054e751836f03fe1e243bc815303b61aac2f241538a6614c4295839d074205340a984b10f011c5e87e81708d3b1d946d1874d0d3a1da438b90fd0ed91c5e38b8ea31ff61d6238bc4411add1a766d1874d0406469c3b084d70c76112428b87070ce23a8c3ac874902ee0e2c1a18efa8c3b05c46d181710c3a43f48d1461d80420e6c00883a11721179615f8f0e894b0e7c1d08f70882f164470c43298a120afc3d4802100221e240a0814f02620c248288bec85770aec27584e910690aee3ce84e50f4105c615d862d065205c43cc875d0b3a20641d0839f099a20540bc81ff103a469c407844d0c76137428b87070ce2105c04e84a51ba6430441044a5903a18ec26e81ff234e203c22681790a2e1c1c33883571e45105e1cd839f0842393c20d417187420e7c15d862d0652133440a859d103a) (q (ReplayFast.packedGroup 6 0xbae05f90d280331f6c37987d7045a1f2c3ef83530a6a176c111821f0e2e1e3c00c87c70bc61c6c35a86b30d3e1a8437f8dc909ae136c3e980bf05d60bfc3e242eb845a1f2c3b9831305d6404409687d11f7219ca38dc22d0f963c543b94019844608841ae80188e2f08b43e587df228a1d4438b87c70bca1f4c2278f348e2f02dc0c9822d06360da486946f38fb61c5c3c786c706be18443e38177045a1f2c379863d0ee61c6c04e907c8e3708b43e582010262067433886b31e251c5e1b386c68de708b43e5822304420d0c6fc83450f8d16261b282210b1108b611687df06ca1b1e11086c58b1a0a0a116c22d1b461e3a1adcec90f8a0c243b9422d8ee607f476487c5045a1f1c1ad90a885a7088416946c3840a01a40b4435b89d21f5a116c22304420d6c3c7822d0d3b04c43b9422d844608841ad83591bf21f7c3c783570bca1f4c11687d68bcb06442f246278762189a33fc00f002e01e233dc54504ba379a32bc20f089216442984651807a01ea327c0070be217d489e464b8b16170a2fec4e109d6139c55345e5844608842fb83408aef1c3c7b4453382ca2e12298c63d1ef114ae8c1917a8a2301ac71444bb840e19b43c144b98c7e4462254c58b0505129612e855288db31b45b944198c6e14521efc3df0de620ea1efc46309510f66098900e876708247f243a1842202cc87b435b86b600621cfc1510f050e7606891628737165482f42f1854e37ca177c4431c2d0a4e15b86c2849342c4383422d89ba080c31b902e837318e471441b585160a141ac8276833f18f415785b882870d5477d8ea71e2902960f68632804300dc29e864b1ec5007600e8253049a307a00ecc2b049231ca00cc185067100466bd8c7a800f050c052801d000e00446bf8cfa80230e748504007803a311c0528031003a001c00c8011073e01e403e80e1048a04e40508cf8803b02940a18007003200441ce807900fa0384122819f003a316429e803702721a1c32e86c500423dbc5ec402187420e7469780210752121424581b5180d00760038011003201f412e8245014a0f140dc801d19822f6c6438c61009a14fc29e803710820a3c64d8279045a34520dcc0a5078a067c0038011003201f412e807901c200c414980891982321c630809f16ae2c220cfc0190022001c03c839f197e067c1a181b8803b001c00c801100f203fc03e825d048a029400e853117822ed45dc853d006e04e4026853f0d062104345828d1776044413b82ef178a0cac1168bce8527001c008801900fa0974122807901c202940a183a10062022404f86550cbe197434586c70d0e04e46328c1f05262cc40888be905da0bbc6698c36833f02940a1839f18be344429e803704a6089434386c507521214178819e86c3141c282846c814b0e6c0a180a51806314c1728cec814b14cc0108011093e02942ed4143800e0064008814300f10aee29e8b1282870ecc003839b073a0e7c1d080e10286314c62f8c6518b237a41e28c6101fe2ed40188089013e195432f86c90d8e0d847d7414381c20ecc003802100320e6c008839f074201f412281431a36348425c83d90576128c0a0819301662f5476580010a3a19543648ae0857720b4252919f057620e21ecc3a1073634840108011090a12240a38c02837336c40dc4143800e004400c807d048a0384010839d074214f401b82250d0e1b141d48485090e12346978c11078a050c69e819301fe3b2c5ef43b3800e00841cd8011073a0e7c6348d231a6234ec29e8037078a34fc1d980e101fe2f84044809f0cbe1b1c1d48485028e35021d9d1a5000d0e4667682d719b10df631b906686c3147404483df15c2109c634829318c10bc601080111ed50a4e29c840b18d5067e1cf83a11a72122c6054171805205c20bac55702e314ec56f8224800f0e6c0ba8ced073605d46298171004200441168d0b000e2f546c3839b02ea0b946014007873605d45cb80290432067c122839d1a32012c1d08d21073e346c0b8853300420e4400880e90112027c32a86570c82194408b811500e23364601831305a22b941ad8006833f0e6c0ba8b9702e2067c12a8c52833f0e6c1ce81751a3214ac5cc855308ae41040cf422d86860df41c5800683730df4003419f8f760ec43dc417587360e7462a853d02ea05c41cf81b9078e09546948cf305ca0b5c1708c0719b634347c3832b0636067c64b41b987360e7462a853d02ea05c41cf8b9b171e094c17282d705c22d945c58b931f0e0cac18d8b7f033f2abc112417f893e10820bac02b006e2dba0b8c39b073a43ea0a9cc51048e391209cc53d0449044629f822c81e70f1c5eb400782a60e741d087cf06e206e441080071032044409c8799040619ec34e845922c203cc22e880f102a207426e863b20be3e6439f413983722084003858d02e1044640c839d000e0e7c848880f0886054c3e780cb0b2a140c0dc882106e20e848b080f3022220543cc84dd040612ec2894111a2c200741cd84fd016a3e52079c1b91042458440a800702ea05e40bf87990ff213f41b08f32800f20640dc88210222129440a80f3013a054c003881d0f9e1d7478084dd017e1e62088c0f3013a001c40e875d02a61f3c26b8f01103103ce40c80f30eba0a4c10681530f9e001c40e85930ea644ac2b88e1881e71d74003881d02a61f3c2c9875309ae) (ReplayFast.packedGroup 6 0x2b1a3c6c00722b9063e003818e8f13001c89640af800e02ba3c1c0071d39179e00385e68f03001c72f477f800e45023bec0072279160600385808ef3001c7fc4777800e3a7a3b9c0071f3d060600381808edf001c7da4233800e08ca3b6c0071e191da60038dca8ecb001c75840a9800e02a23b0c0071bed1cd600387348ebf001c6d6475d800e36923acc0071ac11d4e0038d4e8ea3001c6a8474d800e351a011c007004514de00385368e930d347764745800e18cc2b588308e830a64142473f87623a0239ec4e50c011c6e18383150ee90a7e14f841c814b07ac0524717857236da1adc63906b500862438020833f164c0cf422984521eaa23bc52908ed1b9601b8b088127024c64245358a6a4212363c5350e8104e601b81388d8b18fc861469d841e397233fc18b226518ae31f8a7688eb13bc23a460581062b322f2c083160516de0418ab08ac3020c5a344f781062ce2254c08316810f8e0418b4286df001c14680191c090d1e1a790de8677080c6ff4321841a325218fc4e3205d0c76101902885ef14a4821416d862605b217ac3571e5d0bce0fe8ffc85e318dc6da42eb8b224062169c4511c850a961a290cc853f108c27a83f084a311b460b8c2704a22d9a148c0d30dd90a2627b8f3281e301a4078422980320a9c155881a84033b243f140c18d8e03020edc4e31df5030606090d3043e097c05b867e834f020c59140c18716069c10081db103e1fdc1a690d307161ecc1eb8019002e087c06082ab0552206c3ad916f101a08a460d825516ea15841f18c81084e320a114c01904420a3c1238c248183434c1c587b3016e03020edc2d303b6069c00c82a70716434c06080bf1f8d076e0d3838b00320dc41468223043e08843e187af045218e416980df0e9e31bc57f8c89193e031c105835b05220c7c35c86b103b63ce40a682f705fa1eb2125d0f1102e08243bd42298f860d243d7420184020e2c11482eb0f2d08a6100822905d61e9a114c38b040208a40d390d3017e027400c87950f3e02dc3a580c708a23a42114c019051a0a9c06f90d301661e2a100c1a7071600640c98fc7045208040bb87f70f5e200c27482f084030e2c0d381931f8e08a412586b90e7608043fb88170bc618dc2748600840300641108639040239fc15390d305061ebc3df809d0ae21cf2125c6750716069c0c98fc704520884125881721b63c8a125c67504420a7c73f86b30dfe092c40184e91e46027414485710c09092e33a829f1cfe1acc37f824a853f006415390d322621efa125c5e30c72092c2ff42298716069c0c98fc7101208a43e180190716207c1538221050632d42008cb0845305dc1c5881f04021f0c00c82a70446087c11487f32056212426e8845054a0bcc4148443053d0bce26b80170a5a0f941e08ec2854b1104730429f8032032c2ca83710446087c372814d05f908a61c5881f0f860064153821f2235069e0d387c3053e1fcc1118221067206143d3801904520e2c40f82a7043e0d4463741a78446088419c81850716069c15283530f2d0a961ab81a6849708847ab41a78716006412582a50452069a125c22304420ce40c2833b0bbe0a7c2f280190fc61fb43d68791054e0804271824a854b087c1c581a7060e31da0d3c22304420ce40c285e50f661ef43c586390402069a125cac5049639da14fc223043e088480a8338849715c488e40dd8a5a154a060c017043e003c6148c6f00ee092c5c140198032087c1108fd900320374060871708bd030600c82f5018240e4254836f08961c5c3b340c185ea00640608223043e088481c829f053a18b40f481e11dfe0d041c7875b0eaa0a941828fe0854b0d0c1758346818300640608eff0442087c14e81e1054a0e3c3f142a580320bd40608221043e35ac152881b0c763ad43bd42a58442087c1b6829c81830bd410680e10a06006406e821f044218fc15285b705720c7434e8e2506420a7c14e858f01823bfc17987e6863b006417a82a50b6e0ae4111822119420c7464545b784421c5c2db834306921b1442545b79dfe1fc47f0830d0f0d0a9600c82f5054a088c10f8221053e35ac14e862d20d6201a1b7c0dd043e08846b58826854b18fc10680dd04460ae41528e211c4a0c843fd85e51046137426d879b1e0e20a2190c4d7057216da152c0dd04420d0c15287fb21a60a0c04e85711b210bd600c80dd104a1c5c42385910a12088c10f822120720a7c14e8763095218b406081e903c23bfc1a087ef10060bcc1c7881685e70dbc111821f04420ae431e820b1942322c638831f06420bcc17a862a8e2f087c1108d6a8953006406e871709521d8a38bc01901ba115422688248de730cc62182d917cd0d1e3ad8757068e1d2a34ece551c4212a6224875e87bf13a471043858f46211a152c22304420ce419d81e90c5a0a921adc349070908b618b913481bb03742d382a4828717741ef4019844200640a184a8834f088414182810ae202740d341438032162c83e81430fbe027438b878f0de61f1c0bb8343045a1f2c100835b0d7219d434e819c86b70d6c1a1822d0f961af43eb41438e2e17ec3ef878f045a0da40a185e50fa51c5e3eb80190e2e02fc2c58f9c8e2f08b43e5863f0e2e1d441b387df0e361cae35c870d1e4d1c5e00c80b321a91bce111822106be37e20a1c22d0f9605e427181430ee5))) (q (ReplayFast.packedGroup 6 0x12d44018f1f009e005c1d68331030216ec83f80b71f92014c0a580511fba018c1d1849307a2312c1b5854d0b1636741428df1083d0f462ec83d090070cc403f8c0d1e3e005c1d68331100306040fb414b82961ffe83082a28ffb060403f47fb8b160a1420f8f5b1e623e0a3fccff118960a9c15a844314191fde3b282ce86d70dac28489ce888b11144c047f59fe2378418b844f1fed1fce2b483f08fdf1e342694331866201fa327c3750c9e18ca3f6cc2b0fd72fcc16f8ca286633c7c00b803d00a6005422e90610f2e154c293840708120404009868f050a09dc1ba83310eb51fa63f482e505ae2fda3f4cbfd05be33323f3cbad189206645f247e385be0b9466747d3816e414a03dc679007a1f4c1f98459087e036c03d46798b364182249c447075a110400b818100a601441d1806301061f8c249841309de12c408481fb042a0f444e7836b088a052c4f243d18886270c4e988dd128a406c1868303135d0dae4a589c9134a238c4e789df13c20dac0a880cb076205e41e886d10cf1111e43c844708a2273a3f2cd8b0afd1f8e27c83ac8fc30094763445b88b6359a3efc44f0d891f6e22884b88faf035c066845e8fa7456489247d18fa2113c222887d22b2273a3e8c9e510fe110c8ac89d088ef0ef423b8f8284e737c42b1841c831b09cc0c68e7a8f9f170488a47cb865635123e3c05b00ae07e23e1c09703f11efe24d918a8f370dcc2e787710eca1e6a3dbd0bd16dd1e7662484131879076e0ed879c8a8f076c2a347a583b61e923a2c1db0e89023e0ed808e8f5f076c8c7448183b6120208dc1db02351eb60ed8ece8f57076c7d4478b83b6357a3bac1db16b11dc60ed913e8ed7076c7d5476783b63f0a3b2c1db1e6d1d8e0ed8f108247076c091475f83b61d923adc1db1b310a6e0ed829a8e4b076c392475983b6378a3abc1db0ebd1d560ed87588c67076c31941f983b607e20c0c211030106a60ed81a91ac91d1e0ed87ab077d18be2d7850a8aff014c12e8e3e8a4b0d5470f450d9b0a360a23ec5290aa511ae29f8524878705e48af41e58afe170a0edc1db03c907de0048ed083e7214c182885683b70f0c57682e103e607dc18081db16a211ac3098b2488d717340ed8b510bb6127c56a43c385ca2bb217cc6c90d0211aa13ac28b050a09bc1b441db83b607cc18181e503ef2bb43aa8cd305ae2c420f6c309145507960f681f703e6079458d41db83b6089c13a825d08fa176417c8af884eb1514113821f1a3e076c2a985ab0bb21d1c3c985810aaa1d5c22e82751bde0be41e1450b84aa05c21e1cb1507862cdc56e825702e10be60f281db09ae07b4285850d094210240dd88cd03ee07cc0f281ed05f1143655b83c7165d09d60ed84d70c5e07dc0f9850d0a16002400683ab048208fc2418301054209d47c347578a8a154c10f87470b022c7a3aac2e515a911f6113847d15f11d1e2eb81da8a1f00ec0a044898a8a154a23ecab707922d1217ccb1b156e059456a41db85f2142c0ed81e5071e44140fb81f303da2c6c18982f903b63df2225c74714f50be617c848908963cec56a444b9f120be66f281db05f22cac246808115a10be66f282f91e762b4217ccde515e9076e0ed84d703ca07b405f81ba83b71d5c1b3847d0eae0be40ed84df08961d541b18b1914ea0c4c49d41db88961d5c1a184d703ca07b428580bf06c60d9c0dd8a6d0a162a9c31c812d0a16143454f8935040e076a225c2f90eae142c27284d908960d9c1b18a7088971d5c1b382f909b213943ab83430a16112c7f08313126d112e0fb84411b9e112a17cc7570686135c0f281ed0a160be405f836303762974096850b152618fc107850d1516076c49442f98eae0d0c26b81e503da0be4287875b017e0d8c0dd8a630ec60c4c497476394c61434548812d0d7a1ad4335839f125d1d6e1b387568a1f0d9c54d42f98eae135c28681e509b62a346e883631492297c3ad82f9146e1434546850f14f607cc181822707622a123adc31312551d5e26b81e503da2c323aac50d0a162a8c55384631535112e287875509b2136c53f844b11711d56285850f0eaa112c53c47559166139445f474f82a20eca3a5c4eb0c011d1e225844d15311c6e2a08e03077e11c4556420186120c4c10045898caa3d1a236c77b060a1dd20edc1511f25037e0bc81da80ef006403b80df08da0ac415487b70f8111b600c876705561edc3a740df81be01dc23680c100321edc3a782a70eb63b241b183590b121d543a3874b0eae1dac0fe908281bf01dc23680c10032083415487b701be3b241b183590b121eb43b8878b0f5e420c3e1446d80321d8c15487b70f7d01de3db846d0e9e005c0078ec90f5a01dc3b8830900d62e02236c017043e003c03d8ec908da1c6c61340f7841a03da3e2c63b0b711ef615790ea8f77164c70c47b98e1a39623dbc017043e003c03c825e8f670d0c87540df80320a3415480de8a230c4c28847a389ea061c3d147ab80ba3ec23d4c63b1c5d1e9e0c885f71e6211fc19e47a58eca06ea3c1c78303751e8e1088da68f43036c011479f8c26172c8038dde814303a401480a122251e762a2821f0c66357c3cdc56b0a6d12962a284a48a8f151c3194007800e45fa3ccc00723111e5e0038ede8d53001c3544795800e3e9a3c9c0071061131600384c48f23001c8b9478f800e) (q (ReplayFast.packedGroup 6 0x2902422c979068a25aa421c18901511de64f388e313b2272482d894a812f1de404b483b953629241a48a5e9073279c1ab894a906b34ac0099072854b0a94522412380ea1d343a881230961025e04b82769063117483d42498c6e092428b482d845e3802415cfeb0a8640141de457f88ba041c829857f060520a608080fd03f1209e19782cc87a3209c656401d803a0f42052c1870149209e5c78255188d208e57486328bf318b430b40a583d602940c285f8904334545c983c91a19207e2e68760903b0f24627475995661d6240ccfb9027e20522ffc6390bfe39d478a481583ce026c3a9481386ee1d4c01181f9024a0bf23cec9cd061e28ba3b5c76b0f39204647189c9061a26ca407c9c5061a26c2406c4e709ca253a010cca5194e32bc64e8cab0042309a405c37503f1136626c8992900b42b4630476586ee14dc3b290549007330465b83c519751ff6102886a8ff7393448447f98eea097a3fbc75b20751fd609b813b118d1f9e4668d3e82e736840b947758a8a1dd23e9c5cb02b51f4614c825e8f3b03343b645f18be217d43ca4129825235f23cbc54309691e262f88340815f314c1e28c58814f029c057473782421fda397c5f71fe917e63d785f88dfb35f475d41f587d21bb20f1c1e303ea040a369d027230a24b234ad1751ae1093612c824d16f11a3610881ba8cb73d841674645861a26da0f6c1ed122d157e2af85f10a6d16ee1048aaa876718dc1d945b38412215a164c2c9068217d429b44f9915a112445a416582ca2e92269c4f90841063e3c6818f09a515ee2b486328a43382c34944938ac614da236c897061a22a20b2c1651829119676d845e8733005c89d807a86d704740114331809e408217cc2f9026e04ec42642f990b204c443442479efe0b340aa8302822b1e343f9410f831e1342019c1e303ea042200bcf75021e00cc564803d022a013c00b80b7100e01fa10dc26f0add04463c684cc802f04440878441002e2b241d6841f050a124c7c185411e620a8c7ad41158882045403e846d00f1045602887d300f1044624e83ac821f00cc1b5810f0812091a087c017159200f4142828b20fa043c1fd8f8301321e04088832b1ded044600b8285021e3e0c1fd907d15920dac09683ad007a125c2498f310a823d6c151879703de1482087c01705160a140198ac906d60eb47ee849d083e0cc41228f75075a12741d6848505ca0b640888c671766315c60e8c5d186a06640168395009a086c044832b0b9a028c1688655021e1902088cbb518be00b408a839901120be462d8c211872013410d832b0b9a1914166868d05da04421eac30300a201e200bc01707a90f762e6879487ab101c019836b048f0b9463040178b1622bc00b8415080e00cc564880283030abc2d940178822162c1fe840700662b247ee83ad00c63c7c00b804f00a20c0c25a8247115e06042dd857b20fe3fc43fa8de106161a542218a32848f0eb478f80510b1600cc5648303080e00f400a8013221a1e2402780170ae2018c1d1807f030216ec1ea907f0da61b443858721145a16d48098c4a82eb1fe43e8414b9c62011e1b48f6c806700cc1228047022702dc03f40479fba00cc1228f1f00a212d4023833115920dac096814b08220ff41238c19187e309c5d68c430fce310410d8395005a03b400084270112195432086c9022a044c23283dc829700cc1228ac91e3e013c0a5801500260cc41b583ad007a196c16f8497093a107c0ba85270a520fc439b8f31059e3d6c6668c8f193a33440028c748cb70eb432d849d1891196e01982450662310c6138bad01da2b2478f804f0296005c009836b075a121426b81990e5e107c32d81750dfa149c1f884b70ffa125c3fd898309d915ee07080b7083e162c88687d088cb12dc6228da9185d00ce56483ad00660ffc1fe84650a9e0a14249c2210ada1e4a232c3ad092e0fec1fe83ff15923c7c009804f029605d429383f11e62384a0bacf1f002e004c1fd83fd07e60ffc1d685530b863edc3b08d9d1f9201fa019c36b075a12147ee8175093a125c67d8409080e33e46238bcd011200cc2328d031a12045417cc19905f24112232c0890066086429d8557221e1a0c34386c90cba451c051819919ea31f4680804d0a7e11920bac3ad093a32b467c836b075a12147ee8175092e124c61f8cf119ea2f240198115011203b404f82f90ca9124e2138bcd1012311a0bac36b1fba0e8c20a857b02ea3dd424941758f3a05d4684457b987e33dc0bac0330b5e05d2249c42719fe341c7c285af0d92311c29d87151b050dae1d6836b09422ffa1b5c3ad0942124c1b5825d048a3f744028409080a101c1f98be918162eac2bd853b182915ee044802f044a1a0c34386850d161b2432e87191002028c60a85571b06451c2bd82b109c630246498bea9013202c28e8808900b30341b58805100d202e076802f1a662002404c0ed01122b6c40048078aa222ba402cc0d016e0dac12e8803a0a611b62a88f25060628b44018ff08403080423648038626427a400c02f1edd124e1d684a117e50dae1b5807e83cb165c0f24247848e32b21e8ccad188e091e1238c7a86d73c7c00b83ad0662200c0278053029616ec1b583d10ff2162c2e185d70ec10f461988f1f002e0eb40c081f717e50dae78f8331075a0dac5f9801710010dae78f8fdd00a2) (ReplayFast.packedGroup 6 0x38fc00a9008882f1d5c3c585da87e322fc5b743778b26402a1b9c773086d0cde2fe84e509b10bc62c989fc85bf338460982df18d10b26798880e8227044c1e042a798d6305416f8ce28453053c51a41f18892105a089cdbf0a8d01ee089807a8313062416441758f1a134203ec37700fa3bca052cc23066e23e4153891880fb0484424407b80fa0dcc03d817500fe441c78c910902021d7c0f8850e80fb01ec01d81751eee01f4028864d014a08a403f80fd02023c6423e91090a1e1d8c1518f6d03562ba43af407ba27601ec1784337856a43e2178c2f102ea01fc07e864d066e19ec23e91071e32176c2a982a309e22ba42f68766866f0bc4326847d2212176c25290610ee20bfc2f68f7e85e305d403f810101fa029489d84410c9a018c792822907e2175c2ec867b20c23c6488482a318960cdc1ba8e071b1e19143d685710e6e0bc422ec45d09951eb614289af0d1d1cde31584410ae20bc42058483096a05347338c23127a0ad448d431b8636238a303c8d7060a236a278c9d104ee16341424337808e0cdc2a98ac11b7e1d9a1f8c64d00fe05d408080fd06ee1eb4252855320c20bfc3b383f11efd131e098864487e30cbc43c4337830e0cda18dc31b11890cde278868c866b0d8c0e0431b91b23fec473430b862a26b20a5c28514ee0a2a052cf19029600ec03e80552212051c287910700fe05d4326807b13a2175c2ec879320c22ba407e810100a21d8c3ad80a5098d07c60d5838c82970e6403f817508b207c40a5864d20c2154c29485db104618242f587f3084107c60a5807f02ea442420581f121263c941858cb717e61234663430b8616274a0f8c14b06ee4434319878b0c0e176a0a5c48500fe05d432691072212052c4e885d90f26129488a906122e211640f8831b20c60cdc142431b8ee20bfc6b98dbf06360cd20f8c4b503e20fc20a5d10900fe05d4326910d0f9e12942a991710bb23c941fb840b0e6e120c3d1814a8e6f1e5c77287370fd9049684985cd024a048440582cc87e312bc78e8495084215ec1f8480f9f7e0da2183c31506220c1c47e4175873219340ba807f20a644ec88485530a5215140578303059d05d667d839902e91de68c688e48e4b1634142828b06be3d6a15bc5cd0bb505d63bc864d00fe05d489d906122b10a7e3c9800709fd05d632681751fe20c4c221417580fe203c0ba8f191482193421184d71fe227441f88725053e13cc2228351056d05d689d80e10c9a05d2407c07f20a619346568803101e3fac18149d3984e2fbc16f8c9c8af715942bd469193b6113c4ec4335866a1a42163c2c705f9110e84f8925088624e20b7c13102dd00d64e9803500622ea21b6c36d087105d688685530a8a45c40ba4a798422381a407cff10622203a53bc26706d129061cc841d00fe3c9403f8a4122764244070864d14ee44348b88175190e34746308bdb1a6e3abc3724a778c9a1222522c58d06d1290689d8802901f28b44078449102128be21c84371e1607840f7909a945722b416846c38cd61b0a506c8ad1efd26c618883151221260e4b88e8d12a920a60f0843e8f3b46647854645930626c415a9110899719143ce44c78c6620a46df84cb098e1082139c52704e5274629385528ef33c9403f42b79b2e1de415a82b71b0126be31991711ea1266e8819100866f09dc1ba8633066e20a24c1c9d112f5230e2b68420901f23744d7830d13850c3e27488ca8617203c1858a27061e2442222c983088a2652114c93704510ade53989951272416c55442ab8562266a154c2a905560adc44842a991860aa451049f18ee610f2151c7690545274e5df802d17e1274688882a712c126c688882ab12a91936048807e821b04343268f4e88ef14a423b499389d640d23a5c3570e950f3e2ca83ce8e7b18dc39e494584123f8a39bc1f10e6d1e7e24a879e904f18f48904233926e08ca39ac9370e6917462e88826831b080c6c6407b80f6005a06ac0d5031924ee2268e1c88e7055c239467f8bde19fa49bd03900ed1d6611387588c6307f4318492986ae3f3207dc18501f524161038f9290f70ae487646d98a721b62429c485230920c61a68b1c85670acc25c42399afa08e481f482da2f220b2139c52f04e51a466648cb7191a1a445e0482d938a21ec15689a28e4b10741f8857f89de108a22dc1771df50246418854d08b60ddc04887250afe441c00347f7905a0d4c42947e58126245c18a89c888bb0c4418a891a8123162c22e809081270c4c18888e28123116c2bf83770122079c0ef810b0fee414a048c45b120a15346c585c3222e3c9417e89290fca07741088107012602441414929920a15fc707845a8ea73b243a9490588ba088c22d858b0b861d8416285971b1615fc05b8107050a3c6413b48bf84a62e12459cb8d04aa310a456c28506560a2a43cd10905020cd43d5485386ae25e2416c99706a229d23c0cec90f0115fe05b845b105a15fa425cced171e0f1c67941ed83da0c4c1828904909304940fc445b816e116c418480f901e237a253cf6f1d26360a22dc45d0b162124253907d0a9a116c0f28fdd0a6e1734057c0af18c20b5c66f40af815e0b5c66d83c519b10c2e18b830b1201129e2c584a71093116c00b44a78b160a1433d8e01214a3d6c22e907d0c9e129c851479d8f3a246a322c64511cd211642283510696))))) (q (q (q (ReplayFast.packedGroup 6 0x3c940f64037803e116403d825d003e03fc12280e11fba00dc6238cf30a9e0914676809101c204e434186870d1619745e68ae918f6324c4008645051a367c67c4037988e324401b851d0a7a2f1c63c8ce9194a021c0264037a0022ef45e38bb7179200dc29f880a80670bac2c989ec8047402c17582f0803f01ec12e80b70066007c7ee854f0212008c20b90a3015e1734123876f1159042603d825d016e00cc2a780230f2615ec3d7841c8047414c1818f250021007e05b80d300f63f2482980330212084400f8022808f10742c684fe803f007c02382910f1615ec3ca4047803e1eb43b9402380f601cc03a860f00460884142807b00ea01cc307802301a6042410881fb04ba414c1818f250ae2011c1f28377012206041008787061a1fc21bbc019102e1dec1bb8818840303041a1818110360e146cb4011803208841008010830303041a180190b260602023c07b00ea01cc30780230182088c11080d30212084412e8fc91db63c9420d82910c2a18b41a080468c1f414c7e283e9086a107420d860f0965248665282bb184d247e67682bb188d22fe62482bb19dd013629f804c8f1b339468246338b7e18ca3b5c54322c913f60f488be851f033c7e982110ed63f3a136c285012222b4136826722d616a44d7422b8f1a29d2026c28f009a08aa0dfc4fd037d242e29d8e35221d240e2fb8ec11e6123fe7a28b988fd33d1487d46f38fd21bca47ec9a513be26cc71b89ce8d3b02a406745b38d3a16ca458c69d1162081445348bf83de04ac06b46c38d864094471425983fa0962459c9bf133a0ac443a48b18d3a16cc48b447f88fe37740aa8300915708bc76d484783f606ec83f45b3841a16ca41bc7e917ce0b6461947b78a06141c2848a8084a7094c45946f19b8e0da204dc09b096908f63ac824281df08f487a8dbf0c6503ae3db80ef01d51aa63548b948963051c7a184b08d5303a45e8446d9bc23f52153c2a7060507ae236885e835307ac0d445338a661bc202bcd5d00ad0a260c38288854724dc1514189803e0622015c0b314f100a649b86a8804f00a4012802b175e018c79e802686d7088c1b544938442124a40dc0770122211a40cc0770122206a3f8c07701221fc23c3c07701221e1a3e0c077012220da326c07701221f02123c5cd048d17fe0f7881889f3088c1ee41a983ba06a211cc2392009112e1a985fe866f263419b864c80bf017c12f413f9b5e04fc27c4143924e247449088ff123e050c485409b83ce07bc04d413f88aa112a09ec13f027a008a077c0ef01da2d7a258c119096114d629a824284a3082412848798ed20a82437c2b111311b0e8128250845b18f41c3822d0d6a07543614651857242da029c0530ca1015e21b843900ae41ca075cb8701d62f0a410c2a5104116ee2dd88c090931cd414e81e90f1121060d781ab0eb5207e7ec8464903b00345d0480b809a202a0fac02301ae07d240acb8b101f33641e38cda90170a3c42047f38ec63d52154c2a9135227a415888808fa742d455e47cf81d640023e1cf5b145d0dbe1b7829c8c0f181c1a590c885570aac4da47b799862f740748b9e8f5b172c2e685d7212d1eae85c84468f4328fc1a589728f1b425455447639b9a3fac39a907505390b1e39a829d03de0b1c1b742a592ce25bc152475f88a2113c43f40d781ae1e823a8c5930b2226823a2c00b15e5026e04d875088f717ac23d4737a252298c1a28a4c8db3297c4c4835515351b060c384ce8c9b265c26f89908c0f265c1a6896a89ab1e3426a45bd86aa38822c0ce83116214da04ac0950f8514ce299881d16d114ce1e283cb16d5047608e87aa8a1f35e45e6450b93660c24471450193920d4c4f344f180d608346d5869282e32ba42a68551012201dc0b885bd0f161602250cb87197a0f1c65c444990ee3f8443e444790de22ac433430b80621b02153c1ef102909660ff885c84a30834101884c81730c1448140ab817202ac3c0424f85fe0c1a0dac26f0a6d05c612c824f15d209440b8809100ee1534153859d0b2e1d843c985cd1aaa44bc17f800b036a0c2a153c09100ee15342e18533034b1024142417182e216fc2cd84a11c062e620b8cae9012201dc2a68533082e193c6b5879302e20bfc1818121201105c6127825106160e3c0ef8da30716024403b864f15d21e2c166854d082e1e4c2aa86330f1a14cc3ab85ab050a05c42d58d690a02069487d8c5505ae142c5c54171890a11cc2598d89092a143c84c82a7172e05c469242a78d820a9a127c24f04b3096404880770a9a362c2e18dd7103e415212cc5bf044e2acc04880770a9a076c3c584170c9e1d5c278877d089237540f081ef071e0c047bf8ef12175093e048807715d22e3c12c824f0b7e10243038284849f32b45c78c7b049e024467d8d67088d09666568d070a9a33b432685bf15d2024403b85ab0f1609643be464d99da0f2c67d44a1812201dc2a685c31ace1f4c3b0425995d219142bd8c9122ee1b6467c4251849a0942129c25304b22db2183c307061505fe250817e8c8b088429946078a9a14ce3a2841687e33b840a943d1995a14cc5f9425787a20fc41e8825904ad054e0a982508a8f2d6c86b8ca88a1f1edc4668c6889e315148b344d9a0aa375a265c5670ad618ca252c20721dd0c2e185860684af2e1412b8c2a8127024c18a89168893) (q (ReplayFast.packedGroup 6 0xc76035831c8b0304c41a88f911f1e3f840e6806308821d0c801421d843a16222adce491cf114fe1f2843e854711f41518576884f1094404402f884e00ba28ec04315c90b5617082d505c62f8a19fc26705420a74118862d1d1e210c19f4339840a19b477e427184ce0ce40f4827084971034125450d84620dba270c34b113104562a88091022913662a284d880f3004403c400186ae000225ec0d7087111ae04888e4845305441144395872a11aa258c04315c506a657481a8828708840a144ab8a72360a04cc207013103f627080fc84fb139413e4367853220d2144c5b311610966101825884830d9c14441e38122078a11dc2410a52087c43c823a845b0ad411643d580220f52053c211014d1176110879a80b3150c02c4093848a024a14ac5e109b612f20a6c7050d2e1c441b8867d052a053474c43c389d218ec0bc85e1078616bc33b42eb81220bac145441990563b92175c1e3050106fe10880b305d60d9c0df42eb8eee3f4a13ec209083109263b382ea846f1f7429b8237059d078e008858d04f636c42b182210ae209f408380cf1fa6078c2208459080e102c79982490c8a154c3e88754849341fc3b385410a9e151413687970bbe45c418188fd04922034183891e84933414124845c892715742d4447981a208ca238ce7106d5107607c86690f890f762d18e3c805f3d646b6802e870f36743c74385848a01ea1c0cbcb03322ff21bfc6370e9d0bf60ac82fc86f3431454c4377996e121c66242ab855621ca1bac5f90ead0bde4bd865110cd0bc67f782ba85df004412f42b3916a388445042a781220a9c46d402f805e3d72153c9cb1392270c10481f084e33a8438e425b80de081c31e825b013109b62a281528497102c143420182ba1fca0fdc0110ab507d629d850d0dc90726887853b0aae0224084868312161b2478b41ad84ba01ea0d4c1f7009e00240d481ad0eb5071e3e38ee0838702246b18e931d1506068028ff3219d050e3b48d2a824f00447ed41238baa1e5208ac07f02e1043e4158e40821300bc7a48fca8203091488640ff83863cc477b40fd82f237ea00fc069003d02e618b82b28137053c184894481330ad418b8386812f01ec5c2404da27238a201bc313097100ce1ae8e4a80473b2417f85cd0a6d007e18a8126802301ec12e801f002e116405b9053060601ec7928075003e005c22c80d3075a097403990530022008c21a85d713e1008e23984710ee607d200fc0b9013600cc0268023006e007c07e80ff088201ec2a7828520fa1a3c22c809907ea0404133909d04de025c3ca4101850a0984792810112120c24511410189ae0d0c0488a2d22861c143528e4d020213cc5148309122904061b484fb09ea29744188a70817301ec011825d05fe3b2400f80fd00e601d4080881301fe0a1413883dc813700cc01b801f020203f403d8f2504ba205c04d80b91fb1026e792845914ae11040318a0502121cfc5334033809a008c01b801f020203f407f844100f609740488033021e1e1449c82850d1e02e41a1809b11ed043e189803681733c94039807504d2204c0f6409b855e439c0cf40338066013401b801f020203f403d825d00e601d405c8ec910260c4c31f844100c6043c04d81151ce60ec422c8122822b0454479412391de04561348fd8821f110404882a6817300cc0268037003e1104031809108b202e40878907124a24cc2ee8f72821f18fc1868a331fd228ea05cc01f00f6097401b804d0066116431f802301fe11042a780630136006480987090da20a1404c83f5021e45c43b485a104d2099c3a6867f0bae001c739831301720ec40a1410f821e0c4c17788f2821f23bc18689ec812f14bc00f807b00461a3c07f82850a9e097404b827706ea09b204cc07300ea108404c8df11f061d3408a8479021d026e220819f0e4e1c343624033803e116403d825d200a008c01b801f01fe11047928fdd03da0c4c142907d0d1e026c1a180330f7a0c14474409b820203f41bc82690245013601b801f088201ec792825d0122072422c809b009a081c1bf83811272248c0c085b90e4e1abc70d81091261013604d801f1e4a1164220806314ae01340fd8a66809b071c0e4804c83f700dc03d8f2501360974084d00503d9026e00f807b1e4a1164125907f004603fc220854f04ba018c0489197041e082431d8181121e026c2c089151c461aac142868f06ba09841a187fa8137071c0e48913009b189c3678e168047007c07f844100f63c942a7825d00ea018c04885710046092c83f877708b2102c1fb8fdd108e01348cb820f041218ec0c085b1121e1c8436882ef122612c417b84930135008e2b88037003e110403d825d009a042401181fb04010bae2c1800684033c94019c0911459008e08480371e4a0244516804d0ae201ec12e8023201a45c2011c01f1e4a15c402684590046007c01b8571009a042422c8441061a00cc0e24109809a15c401b801f00f63c9412e8063200a0c0c0a6810906263c942b8900506060534084863f0882024410082a788b23fdc73942018ae211040fdc1c50303163c2c9859122e211644774109888206040e281090b1e164c8b888ec830311040488a6908b2296425583b10c3639ca084c441202e163c8b8845900450136026807b04ba0bfc764801f01fe153c03a83f7054e1734249404d806e) (ReplayFast.packedGroup 6 0x115c22c80830c5214142818aa5117a21ec19a8a6c83430f8c0c981a107ea0efe55d808d00620d8459e434f823e2aec046803106c22b2a0d0c3e302fe047c04683a31f72108421684b50b7905fe0bf85050a06142454187b7023e0f8c04683a307ea068423784a28343140c28485051506061c08f817f07c60fd40dd821314ae248c0e0834303ae187c48285030a1229ec09b892282ff141428185091506061c3db8e3b09ea133c237918a823f047c3df817e823f05fc2e583bf023e02341d185eb09e610842558583018219dc29b417f823e0efc0bf81a11ee213342e485da83430efc08f8e571576023401881a106c2047c59e41a1877e13cc26b812d07c618940e981cb0c3e140c1a781a10cde19d4352873b0c022944193826108160a121a7c3bf09ea13cc281860682ff0efc08f83e3010618a42838503093e126c7188f71099e1b040ee81e70ce61edc4c78aa3149e116422b817f069e22ec550857110f63dea1dfc5050a06141c54f8ded023e2aec6b88b3d1692334c1df44819b4602021dfcb0f229e356c08b411f897613dc28485050a06158454185c71eca02041df8fb3030e40cc0a2811f0901171e28185610a12141454183ed0b7a02342848503104a2ccc81b83c700762ad22b0c56107ca37b22b0c3e3085a12bc2de44bb87c6126c2de84bb085a12ba25dc49b0b7a12bc1f1849b0ac204b42de85090a062a1c6b88a3122d243cc22f84bb1e4a295a25dc5090a06248c18684bb055e45c450544bb83ae12ea2b0c5610b7b45548ab4561812201dc24d84f707c61424282850308ae2a0c3c88543095d13de1fa83e2872f00441cb44ab8936172c36f44a58a0a140c59f8acb0dce2cea23cc4791595069e57784ab15cd0236596808d07e60f8a046cb2d1576069c0468f3d15962b9c1728b16811b3cf40468605080e11e62de8ad8811b1424252840508f2121424b84ab169a452c37586d71d5202345aa827b15f911e61d684070b7a2ae423c8b06894b179427b83ad094913de242849d095615820d3cb2d1e7a2aec32b860509ee171c0d34657965a101c14545c7805a065c1b045bd95d6142475486c90e2a1b6c344865f0c52072c0ec861f0a76443c40082931b050d868a78d6d1e99045e2e3811706c116de36a91508ab7142428187b708de29ea270c68902722baa1dac5090a0e0ed2255c0890a1214148a485050a064532252c5b708f302248a78d6d0fc10c3e8a88d570955095612a8224860b01ac2d9866302d50bae180830684b7021c0448c988347082c89340b39ece461c049c2d70fc62fe203fc4e110cd01ce03f8073111202640d18da3012602ca0d1c07300fe43f404cc82d0aa2332a03fc8f100fe026418989fe813343f46d180990167256450a8a1111e213a47368707071619c41ac845b13e90266039888901271144508407f80e622245088451142201cc44488f100d6024c72c8a130aa201fc5c2409380d60814384870b0cd6199476b407d89d2068a039c09100e60dec0598305012623c4509899b062e01f4252409381320344059807b1fb60c140398091016e366c7e9845916960c440a982270126096c496891d056a195a12dc2270126096c53e896d1fbd024e1bd8a991256024c12dc2b504b506fe49581311311026606880b300f63f6c182807301220bac18782b5013224bc46581bf089e16f204cc63f02060262187c37b125a0c5c6c042eb85d60dec0488a9912561b6415a8e2b0d6e1c4c18b82b504b6209c1138edb14f50c16059807313462764068807b1fb60c1446f80910d224162182c351128d0bae10782071255049e1898305120102ce0598127002202cc187807306f6034411984790c1e02dc7e986f105d50c3e05980d122e2156c14e41bf861e24ba03ec6b90e1a01f2081c6b90e1a1f7a059c0730122284c31e88f1062602cc50885811e122562059c8f100e6285478a86b90e1a0244509807d8fbe2842039cf2500e501d608d803b007e040a039c01913fe03440488a611222297c31d875b08821a4c38386ff00fa25cc0598fdb042239f403d807300ea28fc0df811b0f06298c39b84d70bc6372203ec9110122298431d86930e1219ac7f38a2702de2714117807c82df01bc18a816e88b70d2c22d475b812229840688dcf01023e8c52f844f18191d5e29d8e3504491d563ac823d0a6e1da42b7474f82ee0c923a3cd93064a05dc4c3424995d209223a1cae920390dd657483748e7f2ba4420409595d202520e3cae9038d0a3e574828e8c672ba4319471d95d21fe2077cae901dd0476574811c82272ba4089441795d2105a322cae90c89132e57484ca814f2ba4053457b95d215ea372cae90ee91b3e57487c68d5f2ba43a341db95d2076a347cae90f49023e574808e8cff2ba43d7448195d2120208dcae9023519f6574878a8cef2ba43b3466d95d21d5a334cae90eb9189e574875483f32ba40fc461b857211548754615866e13fc846460f95d20a640ed4337866e3c842fe8a9709d22a4a2eec34b180116ce1028e6e8afb1d7c43e845313c9049e068812684e30d74138407d8afa01f22adc0110fa1068e38386710e0a1a942ad81a28b533d9c48f44798baa11e219fc0d1126e0cfa03ec0d1126e3af4117807d04d245c43a687d08b4742cc14045899e7e1bca292c4e90a4905ce09884e906ae413c0c680ed02e5))) (q (ReplayFast.packedGroup 6 0x1ec06982150291094e1c5825306b2091403d81531bae38fc2e780151efd094e129854d071e07842ce86451ba9094e122807b1e4a0bf4457825285fb3c9422f42cd86060c1a161c46d10210ad60a8901e853708d417e42938e46089c845428f87fa33e213ac1e31c4d09b629485c90536090a125c25f060d07165bd8284834b376c3e240d183da0714516407580ea0044048862d030641740d280d1049602d605a828e8497069403a80d10bb2157479280b704e903462ae856501a202dc210414d9fda43ea068ce630ace184c125407580220244316818320ba15043c985370b96034403a814d07ea10347ed8fd304b7135414f40758102084403a40d18122034c0688626829b0244008862d030641742a081a5016e14dc2e580070f2618b47e980cf0d1a1344259814d0c2906962a0801101224184204905d08b2101c0d2825b0c4d06962b384070349096e3e88284847f0ec47a583cc844712bc2e58fac8397088c04880770082355420483ff0ec2125c02c84b30a9a072a111c67d0b96166c879405d812201dc3b0859b1bb2017438d421785160a141ae81b72329084e45683688397079c0ef81ef03961aba0ecc343223e111a0a0c03b1dea1cfc0a041d787d604420e9cb5d17362dbc5d281c91745072e22b915a834f174c3cf41a18ca242fa00dc01b058609da047c08f0c1618440d0408f816e1844047860b034306843b882850287173419586e30036050a0d0c35f1e7d06566238d051a0e2f340e48cf883170e0467e408f86be023a0c1c6770aa505fe3ac823e811f3c242e682d106ca0b340aa8015065a088c04187730032085c047414d885e0ef20a2c09100ee1d8200cc28d00321da2099c00b0305047e61682e1195d000e001814c822f000c0ca40e78006039a04fc0031d89020e3058822806319f429b4003813e0f8c01880830006150c1f181170aa6091401883f9167a454427086da822f0f8c2d580910b7e01dc411867d0efa15a41878b3c8007000c599410d8dfa1fca04fc03107c61024596408d89363822041c40f16a5000e0018b2d00620f8c1fc808d01061b3436b8b5322a22cf2046c031081e0f8a001c003006244bc20484970951000e018800308120f8a001cb2d0062000c24383e3081a2d3a001c0030d7e190c04140038a0a141c046846908ce000c28f83a8811b1ba43238083876a0f1c55a81ad15ed00c608f83e3011a2aec28485050a0605fc04f899100620e942428083021a102c7c084ff0bf6045c0cb8acb1ab22b6208bc50916523564590410d8106140c282809f02fe26441f18509150602340188459117a115c552811f0746084c21083ef0b1a09ec2fe8b0515fa2cfc158810c8107027c2828503006205fc4c88083026624d2041c031013e141428183e307ea047c0bf850915060f9c22c88bd03960764314861f08ae2a9414989e1090a20fc56b8123066d00c62828503013e05fc4c885091506047c1f1808d157618a40e581d90c3e116422b88bd154a0a4c15d80310106066455f4031811a027c282850307c614245418459117a072c0ec86290c3e115c55282930576047c0188abe81070f8c1fa8b4e80631414281817f013e264455d819703320f8c312861f010615c42058031164e1c7c30886ff0c062a9a041c5050a0605fc04f89911576065c0cc8a93011a0e8c312861f09a600c45538e110e3d00c62828503013e142454183e31576023401880830c52072c0ec861f08b2115c45e8aa5052616c415d85b715cd027e1f18abb0c4a14240e9861f0a06027c26b83f5081613bc27981171cae062c0d08a7b15360514524845908ae065c45a8a990c021ccc39c86a50e260c9c1308dcd1db201ca0d0c11f15a604ec0c5c117013e13bc1f183f502fe2aec04680310a0626241a7836109162cea08bc09f07c60fd41df809f09e613bc1f1840b07ea135c55d808d0062020c31486250396076430f8503022e156c54d845908ae22d454c8293057605140cb86010e721c4c57385b70b61051608f8abb011a00c456585b715b1045e04f83e308160fd408f8abb027611e204fc09f0b5605fc08f83e3011a2aec28485050a0e140c22b89810b1606840a2811707260c2c35f85230d02119c56781991699045e0a285090a0605fc04f83e308ae26042c581a1042616ac08f808d0c4a074c0e5861f022e2a2481684eb09162d3208bcf310bf615e48cd871502762b0c3408117159d051604683a3013e0f8c2c58421099218ca04fc1a701c205fc1f18abb011a00c41d1850903ae187c281845913022a1c4918213013e0684210853907da096c54485591f42295c0a2855b026624120a2c5090a0605fc4c088250c4a3cc40a28a4703161a9c15a8fd30e9a273a12dc5090a0605fc4c08213023e02341d1862503a6187c318855b094629ea04fc5090a0605fc1f184591302084c49180e1023e2aec04680310c4a074c30f83f703c6163412d8a89013e18c432a855b0d92453c25241a787c6117c03b808d07460f94210858d066a121423a81a70f32091403d826c866b176c8c585c90999069e08f808d15760aec0d38abe8427047c55d819703362b5a0d0c11f15762b640cc8b5482ff047c1f18abb011a00c4281819302fe116422b81a107ee102c0e0827b066a061c0dd82131b9a0d844608b00866b068408f83e3081607041a1857102fe) (q (ReplayFast.packedGroup 6 0x61424d84b281cf098411d814f04a60bd443e80e71379094e4e080e7110108ee4d989b70d5a26aa10fc31b0a160c244db89ab0d5a250210bc481038d07e600481c7025a00ec1f890fd07163c941c7827b03c208ec0b8829d0afa0aa415587792326053c18483b2830b252c4a4837f129d057e22c8f82827b00ec01f8da3027a057c7e983a104221c740e3413d843e07e4007800b001200ec021803f001a097c2a2822f042e04f41408f6d0ac606142af8237067904f66d1800f0016002409e8ccb1e121f4c021803f042e15c442883430b75087e0fc800f0016002409e803b007e041c100c075039507e6007800b001204f478490330779057e0af81c7860e00020afc043007e057c0fc81b7038e108a0fcc00f0016002409e803b007e07e20afc00f0016002409e803b007e057c0fcc28104321f440e5415f808600fc0e3821702be11920e3c27b0401057e0d781ab0dca080414b81f9035e06ac3728f0906ba07bc1b481af035607e4006815f038d08662bb825f0a8a090a100c0090076097c2a282430ec6373402181f588be2e620f5c38b0b9e1dc4197811c83c70e1c24141d987ce10fa023c0470835072e2a7841680c30184181419b8bae1dcc41141998e1a3ca20cac5e3057e0d34192416182ee3baa09cc8af198104261b984390b96173427e40ed98022fec17282d91861034622f83e9087d021e2e6808f0bb5017e01286410caa3e2c040405d80ba2bec22881ea80bb114c2278895114e0c3442e4059945a07b422780d080a702047d18bfe809307340b08f96805f0c24513400586623ef2000c001171e00446238001171e00bc0028407081e0e141fb840b19da247c5e68cf91a0a1e3429e8109091a0122017c00500022e3c02e825d188e014c6768001171e0e1409c86850e321a0c364891f1a0e00bc6798ecd1fba33e421285571ac63aa41ed8bcd09be0162017c05d18f6311c0298ced00022e3c656838502721a0c3458d070a7601dc10c8c9322ee00bc67c8557072a1714129402f80022e3c1c28c4700a633b409c86830d1600bc48f848507f20fd4392918b0f190176000807b171d014e0008b8f000a06541228053003901662068d048093066c5ff84ab19cd001667d8001171e004403b800519da0eb41cc8017007a09146568c4700920ff41ff83fb1a0e2f34682853b01da3b2c0cc8f3d17fd01261b083dd0b3e1e4a002ccad00022e3c0028d0719f601ec12283a3002201dc1e28cf30a861e640008b8f0b960e5c2d4402f98f600045c7828d1db6324c7ee8cf2800b00045c781ad19f616bc1d18001171e31ec62390a3000a07d42a18fdd1922017c67c4001988e00bc67680491a0e0f2c67d800100c6095c09c86850e321a0c364891f07f2103402c83c719f2341412f8cf30aae358c7f584df084a0f6a024c0010092103c67d4049869e00be6568001081233ec1ff841519f2341c2ab862f188d000602e8c47179a018c2878257000232440178cfb080e3a54676402f80c60174024858b0aa6097c12b8cad188e2f341e58ced005e33cc1fe8feb084e33e2017c0011922311c5e683cb19da0174031850f005e0a3a024cbcd00023244043806304ae32b462380250a8615140248c7b22ee146a000c0630002153c02c400180ba09ec1c581e319ce158c11080630a1e311c000853d19da3cf4208800703b10006031805d0b16078c2a9825f04f60e2c67382210a1e32b46238bcd004a0954343865d0c8a0a645bd877f00021f4a02ecc47179a00940318d070a76017402c8245221e065467d87cf1ea60f246488cf919e608842b685430a6e11dc02fc4330c8901766838cad19da311c5e6806301420f2c1e38cf900b233ec679805f0ed501665c781cb00b233ec1e48cf3222a017432540598396101c68383f319f22e3c10f8059179a32b40508c4683972e3c6768171040101665c7805919da04541004059971e102467d83c900b233cc0e588ae843f087c05b8bcc843f03845c7809d004a041c203840507e6341c6828cf901123dbc2ab86550d920f8457084b719fe125c59a918084030f1c88a8cf2825704ac33d8291109504ae02d80151dc21514121800d043e35542eb860f092e1e4c1da867f0af61da40f4856f025617c479f412584023aea02dc1ef03be016c17d812480b7016c1ef90c717fd0f7e1df825d023212c4425405b80b615147a284ad1ae20a42119c2f91f460ae4369415f80b607bc117823302be0a442e584ae877f15141dec1150aa50ed630785d700320a821d4d027074b020460043939aa616ca1c0cdbf0ced0a467aa860f0fe50186030815582aa1a7206bcf0b0f85016689783ff0082102433c835505221bb402c807701ad0d8621b86ed00b2035e23980d686bf3aec12f43558cf210da0c6c0410812005c198807880fb21f4431888110ea01f40c6434f879633b20cac409080a0fcc0ca433591ba23544708e3711ad0c3e106841c86170d541ef425389961e520f2d03f0601052631f858081df094c122807b029201dc185838f03c20c3c19a854d08ae35a42c381e51a921d9432780ef02a50cd6122807b0912054a196c5430cee14fc6df430f8616094c122832d08ae0c3a196cedb0a8a373422e879c861f091412984891db50c2e12985a70b36091403d847d0716054c1ac90ff09b2005416842158af600c20a4c253048a) (ReplayFast.packedGroup 6 0x242c5855280472e743f3402180224172004c5710aa216342a7867f09f2002413d80c100ee1e543c980310b92172c2c780d7075a0974011804707ee102c088881f00ba368c14480eb1996016401040eb80b21e3202ec33701020b7a023c25d075a154413d854f048a0174023838f03be078404084b3053a0b2c249836d21d2100419b80b3015e22fa023c25d075a09fc2a8827b0a9e0da4424818906821cbc2498f1b03ce011c7c680ea80bb09ec6d1825d075a1544122814101f612bc3b186f30166332c02e892081f715440758edb115e1bca075c2cb100602cc04c40d78aa216342a7867f018201dc3ca85cb0b92002413d84f904be043407d80eb0212079c0d580d6821315442c680090182153c33f80770f26097c27c827b021a1e542e580fb0b9203ac084827f0226077c0d780d786021bcc457805707fa035a089c1bb0d9e04cc09e81470d8e0464136410988222e62075c0770f2609fc13d810906d20e3c0ee80eb0802096a075c08109a20cdc075410980ee1cbc14f8337010203ae07582f9182503ee33f84f9001209ec12f810d080e035e62a884b05ae2052060c551001209fc33f854f002241ec0c2905d08b2189a004c67f0a9e030401880090022004e03a907a8013154433f84f90012117c45782da801315442c6867f09f2056c165854f018200c43c9838b0b4e042414080091aee09dc26180fb01020a7c19b828f0f56047a004c5510b1a153c33f80c10062169c27c815b05961e542e487930716097c009833d098603ec0f38081053e0cdc180823d0012355414787ab0941004e12f85510b1a03042a7867f0f2613e40ad82cb02120a0401885a70f2a172c1c581131eda035c1b380130e8a102c18087e9037a1eac1474109881e02fc20180bd01020422165c43506bd056e06087950b9617242a78031095e056c6be84b30772169c14881e704be0cf486885a2851f30041198cb2822719fc060879307fa101c79e84111aaa044488f80090226208213ec43d07f210fa137c28f04de276c47289e504fa1c4435d8f1513960ad44df835905960d5c1c4894c85972394147826f13b609f438886bb1e2a272c15a89bf06b20e241d442b58bc60d34774428f93d209bc78488e513b6253414789cb1bea2792147d0fd13d109be15a89cb04de368c4a6426f856a272c2ec89e913ca09bc43f819309d20a3c73687070e1619c433282cb1ff626fc1ac8ea3134e239441e80c707b20bcc60089e3013a37ac27786a90b650b2e2ec835713d10ad64f285d913d218dc137887f041a0d4c15a872b0e050ad618988e4855716842d28792851f15f4137c26f1e4a272a137c28f04de276a147c9e508d60c4c2358df50706253478489e884df11ac4f2863f0626193403d8581016a25320d0c1a105ed06a60d48ef483430684436425596c227e4156889c84a714bc16282768487101c660423b8476114422989388477217c227885c846f17bc2f98794828320740a0418d87fe0632116c091098e029210fcdb100f602c2104c2090a2a368422d421b83aa36aa10bc7f500e5084e230899281fb03f431082b48407182427f41f9850606cc14241f7885a1082069c31701a505861a5816083eb17d410d40df86ae037a0d3c495034d01e6004850c807b00f403c415784060f0a082c1911205034e103822c814f1d0c0698157014e084434781048333066435541b986a643aa0a7c45300d606e40ea8338827307dc007847081cf0b941708c0080870ddc663403f912a113c44b403b9db600ce22f8138801f00ec073825f0a8a00fc09e82850516003c00580430ace1f44019814e83d7076c142417f8dfa0bfa073c03b008618b40b88182808700fc09e828501ce00ec02190fb0a86191209ec043007604f4073858b029b445487d413d8076003c12f85450b0a1e4c007803b04be039c02190e50a8a053420b40e7827a07d4073803f00120e3c0ef81eb0c5a4434181874102fd04f601d817103f200ec01f813d020e07d42bb81f508fa3d0413384890e6907e601d813d01ce010c0048d7d11fd04f60fa80e7007600fc0fc8217027a02042ec828b0296084c2bb80cf0601085e01d817083f307d4073803b001e17042449115060601840f782a283eb07d42c2803f0012002c006800f01ce00ec12f81f5042e1e540fc8f7f01ce00ec12f81f50aa20024005800d001e00fc10b879503f20a0409e85cf148907e6117800f001a002411b81f90f11085e117827b0ac63db42f88237067a07e60f3830083eb154409e803f050a0a2c01d825f0a8a039c00781f50ace09bc22e866d06d107d601d825f0a8a003c0a7c793010103ce54c82b914bd039e073803b0aa2002412f85450486010c01f80f31d72099c7f58285030a07d2079c03b01ce1544004825f0a8a090c01f80f30882041c457860f1b9903ce00682cb01ce00ec2a8800904be15141218245008600fc0a78261050a37343b1818508be07e42a38bb1042e03a4079421785ae2e220fcc45f0a6607e45c482d7171907e60fc80f381e62f4a0fcd0010a7a33ac16b8cd6829f00ec07385510012097c2a28243008600fc0a782851b9a1d8c0c2845f16f90616083807504e9053e073803b0012097c2a2860f0485039e01d803f001204b40e38da307e243f40fc828b050a0d0c1ac826102e2085c792838f03be15f418d821f01ce)))) (q (q (ReplayFast.packedGroup 6 0x45402e8021002602343b1829d01b207bc25a90b311fd0236000825f007220741ea810c80bb036c12f40218042063412f4021808204540009115073200741378307049e02ac7648061058e14743f2857707a203a2009c1150042102404680dd01520e2c17e8da321fa0d641c7824703ba078405e83f9015a1034009807b1aea20742a790370fde078c02e401384be4184009827c8153008405440dd80423c94054402180ee008406e40a9815202dc0798001011a00e440e836f021b424c6a687ec81e7092c00040a985fe0c0c80285cd024207bc0ac8f450152117c3b9827c811b02340798f3d0002044c83e8285099604347928011019e01d433e81db0f2a0b32089c0090061043603b808d01e6132c08688230cee060c3c9800905160504004828b01e6003c12f81c5010210c40d7811a821b132c03b808d01e63cf4000862d0b9219143ca854300f600c414583331f0e205416b8c5481e702442c5863300ee1724142856b0ef9023608a808d0a9e036c82e80f30c8a208c08985f11f0e043412f40f381b601d412f905d08be18b42a7800f033603cc3b98e871eca14d2089d05d0a9e00243228823042a19b42f881f905060da41c7882905f9036e00881a8811b418403d8489002602fc03d800f1e7a023425780b707f202b43c0845f1aba10fc0f080db071e08643f4411185ae2fe2084c54f0442132c3c940f38a9e37342d3864481d7164c0638455061d03a646a8db9109d038e09b906c808f107c004858b008d004e2a181710aa5001e00085d901c63c2400890fd000e417400981ca800f004404880dd13a208b42ec8081000e150c82540e38bb243f404285770a9e1c3c78481a100ee17ec665813b1a9a02043368c031e5a0e9c2c681230baa1dfc7d98c150aaa3b943ab847f230d035e1398284810b161c042809100ee170c2cb8599000d028e02d8300810b16fc02fc09100ee179c411401f803e3c24071401f9256028c0018a5f003e20ec54d80e30326292445a80f3014e114c096835b0d621a94417883301a6276402f81cf018e03240ca807314f622ac51b405f86b61ac435286b90cce178c1058e5301f2009403280d70582017c10e8085064d035e795832302f60872051c00314be22d4079801f14922a6c41d80e3014e02fc074813506260d6c35986ff0d621a9435c86670d6a1a7c2f181930c7a082c22586010aea15cc26b8fb901d63cac1918d9305d205f427686fb0e021b2c32f868904c6028c06b822481d70af415f8301146d03a61898bfe81c7000c52f898912560204189813117fd01a63bf8082803f029c0018a5f116a03cc00f8073018e114c31e85111255007e45a800301e63ae4019400381d60dec4888da30182029c001810900d226140a88e590e1219ac00f89471cb21c1434b863b06f624440718eb512c901a66d1837b12220304075800302120204098806881c740f48458073044e164c158872280d3029c08884550c760dec4888e590e121c1c385866b0ce21994034832913aa05440b580e301d22fca071c2f321fa2772034c1cf03aa05ac03480e3033a1cc41a1834b09ae13744dd87a713ad04461bd8911022601cc1c5903d0452396438487070cd619c40b58bf3068603a40ce81771d460442089c45506f6244415880c70f721a6c08982290609044e15885930e46089c18182ff03be021c1c6410981020dec48880a7131204c45ff89b10612276451b903d00e60de42c9829313120dec48881310d3219ac54681510df1000e6d1808101d60dec48880c1014e000c4c4813117fe26c418489d9146e401481e822700e60de403584530cc1000e1c580eb06f624446d180c106b2029c22a863b01020dec488800300d63c9c75a870912ca1b4486783af07a5000e1a180a706f624440898109219e35f441582bd1cb21c14352811902ee1d3c2ef86231046169c03982b1018e000a084c0a706f62444089810882330d94526410982120d9451c410986f60424488411388aa0c72088ca25021304c41848bfe81d70dec4888da3014e22d4434863b21fa22e4274808105f203ac60083590412226a075c35710d1029e0758a610212029c4c590fd07162a7454c83591ff6292a075c0eb01e2029e49680a71b46298445b8f09153a18e478a86b90e1a3c9c54c41099532029c22888b681f70834228869304361482078c0810da62ffa053cf25125a29840538a9501e22a7454c863f1e12262c26e816c81e303c40538a9514c224b41a98f150d7219d406f898b1ffe29f47ef8a9881e32984075c3131259029e053898b14c224b418981491531029e05b8a61125a1f0410887a3030e13d41208f3306ba04b454e873702663d941898f150d6a19ac54c839f01d63f845478a7d0882029a075cfdf1259035e06380f0819b186431185b8808f011c45740c184b209443fe4059819a4202018c0c1006201ec88a8489049a212a018c3f7081e00c4060858501ae11642bb8d5d00b23b6a06bc44108be01ec067826f0ae244548868489096a09d4181833518961d4480b40c180f60532023d11506a900c6018838b1e4a183403b82488063011c01840599fe6352c75d82391ae1011e294852d0012011c3b9838b071e0d640f0832c808f00c42c582fd043e00cc4578da30a5a14a42b8838b071e09ec077876f06b20784150826f063646443a8900a8063) (q (ReplayFast.packedGroup 6 0x2c43440d98016228206ac00b1151033e005887c817b002c42e40bb8016220205bc00b112502d600588668163002c42640a5801621aa048c00b111d022e005885680fb002c45140778016229a03ac00b10b501c600588a480c3002c03b405998c60b9460740218342332c010813b0bb9014e4bc8a5701923a5a017c127005e2442002c58b000901260738000807f061c3398ed503be02ea01acebb0a9604943f981e50965009e01f845108a628f2002c8af07fa11040028027115e01dc1d583fd006a175c3cc83bb076e3d12023c01508e60f0201ac441115e10ec03b843706e612f47e284390202005436381e903c21c742be402787fa110401388af0b0a17341ee84c4804f3cf420386f3004e00240768399016209fc1fe8411008d00ae076802785aa2ffc17382dd185d003628b87070ce21c24335806b009200340b580e5022d004673e827101aa03640078eee801b0c840e78dd28017004405b810700ea002c02c80b709ea13ec013907d00a60244006802b0702072c2a9400d8016016405b8027036e0a2a005c05907ea022c029800d01223c940058061006a02d4078822b0c7241e403e805909ae05b2005c08b1e4a014c0308035016a003405b845900b2135c00880cf08820244078807100163fac4cc8c011c3e0cac12f82ea8017002c008904a81173c9483f844100b2135c029809101ba18ac28b87070ce21c1436e87090cd6003403080b7006a02f427780a5016a116400880cf011629c44be8a5b201e05bc1a189cd067e28241cd8e5b14d60ebc25a408b80b2018401a800b016e009c06e8f2500a602f4277907f0882135c048862b0a2e1c1437b848501c2038c074897708c2178425f829517563054601808b1d6d03a6792907f0882016426b80530122037431585170e0a1b740308035016a02dc22c8011019e038c4b880e912aa03c603a8e5081d30e6c72d906912e9038e02c8061001a00d405b8027014a0374792907f0882135c02980910c56145c3838671017a13bc05a8011019e3f9c06f8a29115a0c0206ec059006a02f42778f2520fe014c0488a6d0fee29cc4bc8a750c6a0c7a05ec05900c200d47928053016a13fc8c58104816b0da41528c00814b3c9483f84d700a6110404890891236232448c8917180218d428b815706d21c2448a86ef09de395c1098910806b003401a80b700a63c94013814b04590226476813112a900d67928053006a02dc0448369004e41f403a81f50bae1e52044c0b7004e0a2a01ac00d016e009c0298f2501223e8c36982af0296085a006c06117e6018400580b7006a009c02c84d70882038465f8bc1199232dc04491370a723adc253800d01c5018602c849f0101016605b8027001610840308027016e00440528fdb07420162052cf25014a01c405a81c7002202dc0678545060502d629480530212176a038c0b700e102960308027016e41f40088fd300a63c9429b85cb02ea057c378828680e3009c1424061804e02dc00588c30509014e0388f251e1241fc22080910bb2175404080a50b1e00640308bff01e2014c116853080c31754052801900e23c94013801101220c1c05a8ec9011e1dfc030828316f60b3205ac30720aa152412740a59e121764013800b0106208c14185e90bd617b410180a503b645c2052cf5f232901c6008905d0bb20802030c15902a9012e07181be804f00240058091006100362c881a4801700040058409080e01d40f582ee8017002c792830680171164008809110563b24005848900c1002e03a839d080e1014122801108b2106441582ed014a10241f9844101c2074c013800b001a02d402580710ca61a8c18c86c50e161c4c0488ff7033e41bc47740b597b234a469881c918b1003622c83a30882024447b892312720034498400b880a10241f98011048a101c22c84191e4a3b2403a80bd1e5a0e74005854f0756063c0e9816302ce110401383a30122037431585190e121b441e68313014a101420483f308b2004407080e9076229ac5008a6506e2032c05a837d12e903a652d8a5509b634ec89b8be081bb116420c8f2500ea0e741d18441012203741898a57140a299c006c5910019037650e8a8715421654006c0cb047d002e6aa800d001601d41ce84071d92153c0088409019e0a140558300815f1eec0f889fc814b01d4052801120ba02bc05ec54f0cd902be2028001014a004482e83f308123f4c2a787ef015e101c6a188cd1e7a0592057cfd3016a3cec34640a580ea02bc0008459088202441378f25091202942da80bd0e4e401438682c30c761a4c3ef88da814b02441379171014902f6057809104de11042da87270e1a1c84368845907460a9c36289cf13be0ec41e640af880e0044048824509122dc2052c7511896402c052401b803628aa056c06b01f502ae12981b505a1003e007836a815324ec3708db28147028c17f408d86a6239a03ec091210d017602e87d31e1206847d288c080bb04dc46084e51825008612a89f310de0954521401d9362237c18989c48027008400e80130002422c1c58f2504be0d648598f3f00aa0634057401d804204540098001003a09bc6d190fd21160e2c792838f0a1609fc1ac86c303c201f414e84551b7203a4660893f02e626a2010c05d004204540098001060e01ec12782cd200a173408581590e6a15dc3f4405d85de) (ReplayFast.packedGroup 6 0x3c240708353014e02147f0816f02123af2008c35d0022021407d808b017a13940258e2081f70d4c0454099890a2c2c059401f803e026207cc8f7061227ba00dc01b050900ce6e6803281df10841f28052809b081c02640eb826a1922071d0e519823cf41e8804a803f045400f400b822a002a034c11500d100ee08a803a8007045400140dd822a09ba013c115004d034608a80d081b304540c140d5822a0712065c115222902de08a818c816b04540c240af822a05b2054c1151459029e08a8156814b0454315409b822a2dea048c11520c1021608a813c81070454091407f822a367a03ec115022d01de08a8a0680e3045447c4067822a0242032c11513f1018608a8a1c80bf04544b0405d822a2882029c1150235012e08a81be806704540194043820e01bc0454025818a03e2010c02500ca192200ec0fb058a0bfa00cc1510349002e02c8f09208e22ac0af811b009d001e2ec801d001600c400385f90c2e06740de85eb0a860164111847b008644bc1454007a1fa02142ea808300320184047800b0bb23c24019811b0246001c0d08f3b225e20dc0c5401f80ba04f2005c5d500421824411800b0c2600742ea85d91e1200640408c0102ea3c242ec90fd01dd002e309838b00be012c78480c1003a04dc2ea801f028a0064093858f0c26135c2ec85fb00ce0d441a58ff100a6144c38487050cd61bd437786dd0dee026c24784610016281c4f989eb13fa02a47cd83d7075e395c7208a0301fa2802005c4610a261c1436e8081018e01c4158800b029229642158e8d075e0f5c7208e5714dd01c606383930a25014e2fd8f09003a135c00f858f0baa049c00c81450096017c0338351140a211452b84f3034e014c0f68071021e299a038c3cf0039014e00c81450276049c7f8805280cf030409b8445034201c44bc895f219626541a283130c7a3ab478287290346019c1324071834204dc28987090e0a1c2c37786dd0cca124403b897112f602bc4c181c31d49017e02585d5003e051400c81270b1e135c00e8f0900be01c405a8445014a068403bc3130e5901c6060813706a201dc06a8ff100fe03a4071863b0a263f9c06587090e0a02dc7e086ef0dba0ebc247842908c20f5c72b8e4100fa01c202fc6130715012e784804b01620d4487e808a8097175400f814500323c2402588cf11a236e4463404b86a2175400f81450c26012c1c589188097135c00f85d5028a049c221801906a207fc87e8917011623b431d805e803f1824411401d803a007c2ec81cb0ee200bc000401f8baa049c018801d0096135c30b85d9039600640a28147027e007c3d985d90baa0514053801f0c76072c00c81471e1203647d180ad1221012e2ec81cb0baa00640a28147014e049c2c7804b027e007c32c819e809717642ea8145014e0064039812703963c2402580dd12e625fc105863d089a262402fcdbb0a2d012e2ec81cb0baa00640a280a700e6049c1a880d914a6113400f8dbb0f5100860a2805e803b17b42ec81cb1e12007407587a0803b1764784860b074a17640e58f0903561a9435885ed0c16012c01086bd1c4a00742a881ba835717640d581cb810a000a0d5c5ed0c16176478481ab0043020401041ab9e1217642f585ed0c16177c07580811802072c0d5874683972434098896883570b6400040eb868a0d444b44079856203aa00ac01500f1069610283048313149c0d540d18fae034207bc455235e03da03ec46300f905d6429845302b1054e22a91b0800b001412140318012162c02c848900f600c4660815302d900c62c58407006105c62d3907282df072c1898309016d0536885800e81df05640258fa3042e0ab487582e30971016608a8059029a03bc1378175034a04c40fe90fd071605c41ac816f0c6a062427485ad068d069608a8059029a03bc1378da3127e0ac408540d7881a2e62034c3f31aba046a02cc115077e01641c781e10ffd01661df8115034a07bc1668000809f1bcc03d80090b9a097400b8155030e049406b82cf00721e0201ec05919f9005e1cc8017075a07ec01e804f0a9e175c07d812703b100867d187a11801002e0058020800b002c002406180c201a201fc061007d00ee005803a8157018405541cb801607ca02ec00b00b9072603082aa8183002c060401f8016007a001c00b000505060058140838f018411b41bf801608ea019c00b006506f603081ca804f002c013419b80c2066a068c00b01a106ee0058232836b018410a41ab80c2075a0d4c0610ea901fe005807e8133002c04c41a580160a8a0d0c00b0341067e00582b2833b01841ba418f80c217c20c6c00b1a99062600588b2830f002c40e418580161f4a0bac00b0ef105c600582a882df002c8c9416d801615f20b5c00b04a1059e0058448827f002c09f416580c217fa0b1c061031d057e0058ed282b7002c403415980160be20abc00b0a5505560308794829b002c2bb41498016220a0a3c00b199504f600588508277002c4604133801642ca093c0610ee504960058d768247002c457412180c21db208fc0610cd1046e005845e8233002c42c41178016217a089c00b1109043600588708217002c4314107801621da082c00b10e90406005885481f7018429b40f38016222a078c00b10c903b6005889081d3002c44340e580162232071c00b113d0386005886081bb))) (q (q (ReplayFast.packedGroup 6 0x136c26e8962805b009401680070096015c01e805d12c6257427280731c66419401f916d12b50176012802d000e012c02b803d228a139c50d80731c66419401f916d142d015e07684e901e1012e0128007007a113c10791430e221aec02580ed1e2a002a025c025007a001c83b8e54805b0094003801c80433cc405f81c109320082012c03d01ca114c016803d01ca0ae402587d90faa23dc012805706ba0d4c659402580d6064c01e82b90416178c1a4835b0d6a1ae4358866b0cce1a942d980f5004a073c0ea80c3064a0c4c16080eb02d100b601e80e50572082c00390771c561adc38986b30dfe012c31e895f08a60174016807280bb017402b800720ee039401e87171416257c15c820b1c561ae433a804b1c66286406f88f680bb257c01e80e50572082c00390771c561ac4352804b0c7a178c0b0817713de027c0ea8f9111ed012e0038a1e807f00f44ab9145141d00f601e800700b900f603080710c72008c033401d8082015c00e8a09068a010400e8a09016a389435c870d0fbe017200ec057003a00f402f8066807b010402b803d00ca45f44aa403d80ae03c42278ffa803b010400e80e90016019c0818f14803b0104052801d008201dc0388023a0ae3c9a00ec057003a01cc272802306923952011c01d00e613946d987070dfe015c2f1804118761cf200ec455041a010402b803d0046396438487050d421a9437b8065017e13ec61d801d007e012c50184db1c9a364c2608261057a0f5c0b2830080973a0c7e88154807f010402b804b13d602dc01f90111401007627d80bf0082015c03287cd0f92396438286a5041a064c2f1803d004623b400e81951e560c9c4f582bd04c23cb404f83010192079c0ef816513fa0fa4090406588aa0d2415c90ea8083015c020800711f601c40058da311ee45f446340418082019487e8a1e80cb0104034806506860e2a034d0fd00b9019602080070c7603b422a8f2700d6368c1c7870712c6077c33883d9026240c450d852100e619cc0a88a168083368c060804107160e3c1a181df00ae257c15a80730182178c000830912a20c0400290ab09ae3b8a020c05700ca18d401e802300820e3c0ee81df0c3a04c4039800101f20c0415e8d451bfa135c2718a191b3a06240aa40419ff61154020406580ce01846d1805f80be11447fd4057800e27ec032811313ee015c4f983530c35015e02b8da312a5015e4fb80570226019422a84e90f521c1c33888eb1df604c40e781cd02e6069202bc34306ae0e244a9404b93d627cc50181990e9101062278066807b091401e80230082012c1b2835906c6000418a8071001623ec463917d11d5012e1c5803c8083008c47b8315000100f6020803d01c90106025803d004601640208f09143e006c47b8317029d012e0208023003600f4229895f11ee04c4069404180c200f600d8023007a019c22880b900e100f6011801b06223652011c9a50046043406e863b08aa016400389a91b4624fc7fd899d06b2235403d82d300d602b40cb8b928047043406e845500b2006c00381b91351007e2e580b2800b007c00b825f00b2032c04880d9000a038c204828b050a0ccc011402780960c24013402380d20344742401f803e3aec7f583bf052205fc6b885cd092e049c2e981c71045007e79e8023080e0efc202800708120a14145810903b6183c043862d0136049c03a83010b9e172c1648fb9003e0cdc6634023877e151479e801700ae008c41181b5038e10dc0418cc1173a0efc11780071e7a02146d1838b0b9e012c4668087093a00f2011c057077e08bc11a800700123cf400b8545100a01bc03f80d50826010405f816302b6008a037c62d000e066c15b80930145015e02b806f00eb18b40b8819b155901be1df80090a8a3cf406a912f0bae056c0e4865b0de5015e1df85451e7a208c0da818f00ae056c2c4406d80da01bc005401180620044211402d819a1d2a00dc01b0059010e05f8954805b016404b4021806215fc27780ee8037006c03680428037272400d80750326037400389cd0c6a236c02c87b10f6a041c05684f105a600b406280c3025e192200ec1cf02f605f407b802102a5006e06e8107003626e400389cd128645f44e4401b8036037431a89c9020e0374229801d11b6016405684f1018e267c09888d31285007600e89c680eb041c22980dc803b272406e81071cb236e4383899f0ce2099c018801d12860d74744401d91b6037c00dc007139900460fb8052801702f400880b1003601d400580e100963cd2005c0110162007404583510102012c70f8e2102de002c042401d803a02f400d80750232001c07085e100fa18d400880b102f205ac4944081803601d400880b109ba02f200ec01d00530d641c5401d817a040400880b10bb203840258ffa8037012c05e80110162001c0708357003a02047fd810103220d6475985f7067a00a408c803109d213bc8248e311a2e03fc1fc801a81030044058808b010a0c2a014c485000e038400880b102b202041ab8ffb18020d64080401d803a001c070401d817a012c00880b1003a0c2c07d808a803b004405880fb0116029c292816f1ff608bc080854f0052007207dc01101623a8c7fd81008023368c008804b017a022c78481b901c1004602580bd1e1203846d180fb02320044418810081f702f46d1808b0096) (ReplayFast.packedGroup 5 0x183c00640238ec60032010cedb0019007e1468d2a803b40f400640038006315200dcebd00190066118800c802f0a5c006401584d60032007c2690019002e117800c8007000c00c400980da002a001c0170006097c1228009002a003c0d982f1000a006a007c005001e000c00e82d700362e2c002800f178a328c67180a107963374407916919bd0076002800f0006016c42583010521006e0078390802f003c00082e105ae335200ac00f0fc60444000400f800a006400780150006097c1178cd32126039c09540158032003c001803104be15142e6865b1e5a0534024400f802a003c773835d002d003e00c8015002e06bc001803104be3cb417d800f012a07e200bc139002b17340478003002e006412f80150a8a176c1ac8f7f2156011c06b40198006006200ac5cd011e00c4001825f0bb60554084857b002a3af411885d10351005604785cd0bb6121412282bb000600540428bf105ca329200bc003002e006612b800a802f00c404785cd0bb604241424015a11e2e5a001c00301b60052001c00300910056018828b0007005c00c8141030e0e14001813300a2015400084b505ae0b9404c82bb17e9000e0a08019002a00c41c2800b050a132c0848155003e000a00ac14100321fac1c2800b003604cc13c8015053602dc000401b828200640188285070a002c003801b0212176c00085cb016600ba00dc25d05fd00660c39093024a006401c8753035a0c0a00cc18700622832005c059000e037400589e70c76008a005c0dd0c6a008c005802100d6000400e894b003601ec00388390a1604c45c98359003200ec01985cf16c60a6408e4019801600744a581310002142c057800d0302031c00c89de8047008403d800b015a04b41e84021803602bc00e80070176033c0858ffb0052041200ecda300370164003801d0a02006c00580af006d007605780dd0036002c31e801d02ce01ac026401d80160c4c00d400b803a037400588e308aa001c4738021118a39b47fd88d91d4636ec00640219b46007600d88e300160374003808d0c3500360128021004603a403b84550c760834016834311da001c504801d06ba255404484e90676073c0e681d11cd20034278402d87160094016803d004223b401080e900ee115404e82f3008500f6018828a805b00841c58007141100960108a05004700a40204021807a0094107844f007e00848a187110d760d4c78a8e5500150086012803f09ca01cc26d84d7005a3c2400e835d004600840794023807e0d4c01284db005a3c2400e803d0c7a008c38b88f51b8a23ba01fc02d004a0dec78480ed016a23ec18987da805b0094003804b005a)) (q (ReplayFast.packedGroup 3 0xc412f8125000e004c1424007803e1912002c005000e00c4141801502aa0a2c01285cd04be036c0154007800a00c4141910b005e153c12f80030596454c0bf812900590016019800b000e02a40b784530062001400681ad0032000c01182cb04f2005c0078029002206c40db8045023d0036010825f00a60504027400b8016006c006814305fd00ce017825f000600cc8a94003800a000a019c2cb02fe057401987cb096500ce0bf802f04be08d46ec82cb010e00d434a85f5033500be2a78063030e049412e802f02de02a403c81ec805f00c41ea82ff007200b4142400d9d7e0032016c28d015500a60a5800c804b) (ReplayFast.packedGroup 1 0x100b2002404b400180020014003801d004e0e2c00681ad0522000a003c00507160d6400381ad00060b2c34a9152800f00142a7838b06b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23307 : (runProg 6 (evenMask 217) (s23307,get4 s23307 0) p23307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h26 h36 h44 h76 h82 h86 h88 h90 h100 h102 h112 h116 h122 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u116 (R u113 Z2569 113) 116) 122)
  have u52 := (R u116 Z2647 116)
  have u58 := (R u122 Z2965 122)
  have u60 := (R u124 Z3071 124)
  have u123 := (R u124 (R u122 (R u116 Z3099 116) 122) 124)
  have u128 := (R u124 (R u122 (R u116 Z3108 116) 122) 124)
  have u108 := (R u124 (R u122 (R u116 Z3111 116) 122) 124)
  have u92 := (R u124 (R u122 (R u116 Z3112 116) 122) 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23307 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4496,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z5458,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1958 102),(R (R Z7123 u44 44) u108 108),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R Z3200 u58 58)⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4783,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5824 u112 112),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2134,Z7344,Z2134,Z2134⟩,Z3467⟩,⟨⟨Z397,(R Z4984 u76 76),Z397,Z397⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z6371 u88 88),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2401,(R Z7674 u92 92),Z2401,Z2401⟩,Z3749⟩,⟨⟨(R u79 Z645 79),(R Z5168 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1625,(R (R Z6794 u88 88) u92 92),Z1625,Z1625⟩,(R u86 Z2783 86),(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4552,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5507,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1975 102),(R Z7184 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4852,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R Z5857 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u122 Z2182 122),(R Z7494 u88 88),(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3575⟩,⟨⟨(R u65 Z446 65),(R Z5031 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1465,Z6503,Z1465,Z1465⟩,⟨(R u49 Z2514 49),(R (R Z7754 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3828⟩,⟨⟨Z694,Z5214,Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6867,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2847 127),(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4696 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z967,(R Z5659 u112 112),Z967,Z967⟩,⟨Z2030,(R (R Z7230 u82 82) u92 92),Z2030,Z2030⟩,Z3317⟩,⟨⟨Z300,(R Z4898 u112 112),Z300,Z300⟩,⟨(R u26 Z1241 26),Z6118,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2319,(R (R (R Z7547 u44 44) u88 88) u108 108),Z2319,Z2319⟩,Z3635⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5060,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1499,Z6631,Z1499,Z1499⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z7833 u44 44) u108 108),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3881⟩,⟨⟨Z722,Z5257,Z722,Z722⟩,⟨(R Z1815 u100 100),(R (R (R Z6954 u44 44) u88 88) u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u116 Z2897 116),Z4242⟩⟩,⟨⟨⟨Z139,(R Z4750 u76 76),Z139,Z139⟩,⟨Z1023,Z5735,Z1023,Z1023⟩,⟨Z2083,(R (R (R Z7273 u44 44) u82 82) u108 108),Z2083,Z2083⟩,Z3392⟩,⟨⟨Z353,(R Z4931 u76 76),Z353,Z353⟩,⟨(R u26 Z1299 26),(R (R Z6186 u82 82) u92 92),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2355,(R (R Z7623 u44 44) u108 108),Z2355,Z2355⟩,Z3684⟩,⟨⟨Z568,Z5099,Z568,Z568⟩,⟨Z1536,(R Z6731 u82 82),Z1536,Z1536⟩,(R u113 Z2732 113),Z4020⟩,⟨⟨(R u79 Z744 79),(R Z5303 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),(R (R Z7027 u44 44) u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3127 63),Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z5463,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1963 102),Z7141,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u122 Z3209 122)⟩,⟨⟨(R u1 Z201 1),Z4806,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5834 u112 112),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2143,(R Z7400 u88 88),Z2143,Z2143⟩,Z3496⟩,⟨⟨(R Z403 u88 88),(R Z4991 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1397 26),(R Z6402 u92 92),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7683 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3760⟩,⟨⟨(R u79 Z656 79),(R Z5174 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z6811,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,(R u86 Z2794 86),(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4646,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,Z5603,Z922,Z922⟩,⟨Z2001,(R (R Z7204 u82 82) u88 88),Z2001,Z2001⟩,(R u63 Z3244 63)⟩,⟨⟨(R u86 Z276 86),Z4856,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1188,(R Z5870 u112 112),Z1188,Z1188⟩,⟨(R Z2212 u44 44),(R (R Z7505 u88 88) u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3593⟩,⟨⟨(R u65 Z452 65),(R Z5037 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1473,Z6527,Z1473,Z1473⟩,⟨(R u113 Z2531 113),(R (R Z7771 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3832⟩,⟨⟨Z702,Z5221,Z702,Z702⟩,⟨(R Z1737 u38 38),(R Z6887 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2855,Z4188⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4718 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z972,(R Z5689 u112 112),Z972,Z972⟩,⟨Z2038,(R (R Z7234 u82 82) u92 92),Z2038,Z2038⟩,Z3321⟩,⟨⟨(R u15 Z309 15),(R Z4910 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,Z6127,Z1280,Z1280⟩,⟨Z2338,(R (R (R Z7559 u44 44) u88 88) u108 108),Z2338,Z2338⟩,Z3642⟩,⟨⟨(R Z510 u90 90),Z5067,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1504,(R (R Z6655 u44 44) u108 108),Z1504,Z1504⟩,(R u113 Z2633 113),(R Z3976 u76 76)⟩,⟨⟨(R u15 Z728 15),(R Z5264 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1825 36),(R Z6973 u92 92),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u122 (R u113 Z2943 113) 122),Z4325⟩⟩,⟨⟨⟨Z158,Z4761,Z158,Z158⟩,⟨(R u86 Z1052 86),Z5740,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2105,(R (R (R Z7283 u44 44) u82 82) u108 108),Z2105,Z2105⟩,Z3399⟩,⟨⟨Z365,(R Z4953 u76 76),Z365,Z365⟩,⟨(R (R u26 Z1310 26) u58 58),(R (R (R Z6214 u44 44) u82 82) u108 108),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2364,(R Z7643 u92 92),Z2364,Z2364⟩,Z3699⟩,⟨⟨Z586,Z5131,Z586,Z586⟩,⟨(R Z1549 u90 90),(R Z6754 u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u113 Z2743 113),Z4040⟩,⟨⟨(R u79 Z748 79),Z5311,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1901 102),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3152 127),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4528,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R Z5490 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1967 102),(R (R Z7158 u44 44) u108 108),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u122 Z3221 122)⟩,⟨⟨(R u65 Z225 65),Z4812,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1142,Z5842,Z1142,Z1142⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R (R Z7429 u44 44) u92 92) u108 108),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,Z3517⟩,⟨⟨(R u1 Z408 1),(R Z5005 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1405 26),(R (R Z6432 u44 44) u108 108),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R Z2475 u44 44),(R (R Z7707 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3764⟩,⟨⟨(R u79 Z660 79),(R Z5183 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,(R Z6827 u92 92),Z1659,Z1659⟩,(R u63 Z2814 63),Z4138⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4658 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z949,(R Z5628 u112 112),Z949,Z949⟩,⟨Z2013,(R Z7216 u82 82),Z2013,Z2013⟩,(R u127 Z3261 127)⟩,⟨⟨(R u86 Z285 86),Z4880,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1192,Z6003,Z1192,Z1192⟩,⟨(R Z2237 u108 108),(R Z7514 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3614⟩,⟨⟨(R u26 Z471 26),(R (R Z5043 u76 76) u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1481,(R (R Z6582 u44 44) u108 108),Z1481,Z1481⟩,⟨(R u113 Z2535 113),(R (R Z7787 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3868⟩,⟨⟨Z713,Z5240,Z713,Z713⟩,⟨(R u36 Z1770 36),(R Z6910 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R Z2880 u52 52),Z4209⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4736 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z978,(R Z5704 u112 112),Z978,Z978⟩,⟨(R u36 Z2048 36),(R Z7250 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3352⟩,⟨⟨(R u79 Z334 79),(R Z4918 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),Z6148,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2344,(R Z7576 u92 92),Z2344,Z2344⟩,Z3654⟩,⟨⟨(R u15 Z519 15),Z5089,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1512 26),(R (R Z6676 u44 44) u108 108),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u124 (R u116 Z2691 116) 124),Z3990⟩,⟨⟨(R u15 Z733 15),Z5289,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6988,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,(R u113 Z2956 113),Z4346⟩⟩,⟨⟨⟨Z162,Z4769,Z162,Z162⟩,⟨(R u86 Z1059 86),Z5746,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2112,(R Z7313 u88 88),Z2112,Z2112⟩,Z3452⟩,⟨⟨Z374,(R Z4959 u76 76),Z374,Z374⟩,⟨Z1350,Z6242,Z1350,Z1350⟩,⟨Z2381,(R Z7654 u92 92),Z2381,Z2381⟩,Z3716⟩,⟨⟨(R Z590 u44 44),Z5140,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6762 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2753,(R Z4054 u76 76)⟩,⟨⟨(R u79 Z752 79),Z5440,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,(R Z7085 u88 88),Z1923,Z1923⟩,(R u127 Z3163 127),Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4540 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5499 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1971 102),(R (R Z7176 u82 82) u92 92),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z239 65),Z4838,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,(R Z5847 u112 112),Z1168,Z1168⟩,⟨Z2171,(R (R Z7463 u44 44) u108 108),Z2171,Z2171⟩,Z3539⟩,⟨⟨(R u65 Z434 65),(R Z5009 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1419 u60 60),(R Z6472 u92 92),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R Z2479 u44 44),(R (R Z7736 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3813⟩,⟨⟨Z689,Z5191,Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6851 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2837 127),Z4148⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,Z5637,Z961,Z961⟩,⟨Z2025,(R Z7223 u82 82),Z2025,Z2025⟩,(R u63 Z3268 63)⟩,⟨⟨(R u86 Z290 86),Z4888,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1202,Z6023,Z1202,Z1202⟩,⟨Z2300,(R Z7527 u88 88),Z2300,Z2300⟩,Z3618⟩,⟨⟨Z477,(R (R Z5051 u76 76) u112 112),Z477,Z477⟩,⟨Z1494,Z6603,Z1494,Z1494⟩,⟨(R u49 Z2547 49),(R (R Z7803 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3877⟩,⟨⟨Z718,Z5247,Z718,Z718⟩,⟨Z1809,(R (R Z6927 u44 44) u108 108),Z1809,Z1809⟩,(R Z2884 u52 52),Z4224⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4744 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z987,Z5729,Z987,Z987⟩,⟨(R u102 Z2060 102),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3375⟩,⟨⟨(R u79 Z343 79),(R Z4925 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1291 26),Z6163,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2349,(R (R Z7592 u44 44) u108 108),Z2349,Z2349⟩,Z3668⟩,⟨⟨(R u79 Z555 79),Z5095,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1528 86),(R Z6714 u82 82),(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u49 Z2707 49),Z4004⟩,⟨⟨(R u15 Z739 15),(R Z5294 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1886,(R (R Z7004 u44 44) u108 108),Z1886,Z1886⟩,(R u124 (R u122 Z3003 122) 124),(R Z4355 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4776,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1110 86),Z5818,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2128,(R Z7333 u92 92),Z2128,Z2128⟩,Z3460⟩,⟨⟨Z378,(R Z4963 u76 76),Z378,Z378⟩,⟨Z1364,(R (R Z6276 u44 44) u108 108),Z1364,Z1364⟩,⟨(R u102 Z2391 102),(R (R (R Z7662 u44 44) u92 92) u108 108),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3735⟩,⟨⟨(R u15 Z622 15),(R Z5144 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6774 u44 44) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2777 u22 22) u38 38),(R Z4076 u76 76)⟩,⟨⟨(R u79 Z757 79),Z5451,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1954 102),(R (R Z7102 u44 44) u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3175,Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4498 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z5459,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1960 102),(R (R Z7132 u44 44) u108 108),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3201⟩,⟨⟨Z194,Z4800,Z194,Z194⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5828 u112 112),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2135,Z7346,Z2135,Z2135⟩,Z3488⟩,⟨⟨(R Z400 u88 88),(R Z4985 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z6375 u88 88),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7676 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3756⟩,⟨⟨(R u79 Z646 79),Z5169,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,(R Z6795 u88 88),Z1629,Z1629⟩,(R u102 Z2787 102),(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4630,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5587,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1976 102),(R Z7186 u82 82),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4853,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R Z5859 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2184 u108 108),(R (R (R Z7496 u44 44) u88 88) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3585⟩,⟨⟨(R u65 Z447 65),(R (R Z5032 u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1469,Z6507,Z1469,Z1469⟩,⟨(R u49 Z2518 49),(R (R Z7759 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3829⟩,⟨⟨Z695,Z5215,Z695,Z695⟩,⟨Z1712,(R (R Z6874 u44 44) u108 108),Z1712,Z1712⟩,(R u127 Z2849 127),Z4178⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4698,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,Z5660,Z969,Z969⟩,⟨(R u36 Z2035 36),(R (R Z7231 u82 82) u92 92),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3318⟩,⟨⟨(R u15 Z302 15),Z4902,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1273,Z6119,Z1273,Z1273⟩,⟨Z2327,(R Z7548 u88 88),Z2327,Z2327⟩,Z3637⟩,⟨⟨(R Z507 u76 76),Z5062,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1500,(R (R Z6635 u44 44) u108 108),Z1500,Z1500⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z7844 u44 44) u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3885⟩,⟨⟨Z723,Z5260,Z723,Z723⟩,⟨Z1817,(R Z6955 u88 88),Z1817,Z1817⟩,(R (R Z2909 u88 88) u128 128),Z4250⟩⟩,⟨⟨⟨Z141,Z4751,Z141,Z141⟩,⟨(R Z1046 u22 22),Z5737,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2084,(R Z7274 u82 82),Z2084,Z2084⟩,Z3394⟩,⟨⟨Z354,(R (R Z4933 u76 76) u112 112),Z354,Z354⟩,⟨(R u26 Z1300 26),(R Z6194 u82 82),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2358,(R (R Z7625 u44 44) u108 108),Z2358,Z2358⟩,Z3686⟩,⟨⟨Z573,Z5101,Z573,Z573⟩,⟨(R u86 Z1540 86),(R Z6734 u88 88),(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u113 Z2733 113),(R Z4034 u112 112)⟩,⟨⟨(R u79 Z745 79),Z5304,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1897,(R Z7040 u82 82),Z1897,Z1897⟩,(R u63 Z3128 63),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4512,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z766 15),(R Z5484 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1964 102),(R (R Z7147 u44 44) u108 108),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u122 Z3210 122)⟩,⟨⟨(R u1 Z212 1),Z4808,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5838,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2145,(R Z7404 u88 88),Z2145,Z2145⟩,Z3498⟩,⟨⟨(R Z404 u88 88),(R Z4994 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1399,Z6410,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7692 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3761⟩,⟨⟨(R u79 Z657 79),Z5175,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R Z6813 u44 44) u108 108),(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,(R u102 (R u86 Z2795 86) 102),Z4122⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4648,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,(R Z5604 u112 112),Z940,Z940⟩,⟨Z2002,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z2002,Z2002⟩,(R u63 Z3247 63)⟩,⟨⟨(R u86 Z281 86),Z4858,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1189,Z5883,Z1189,Z1189⟩,⟨(R Z2214 u44 44),(R (R Z7506 u88 88) u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3595⟩,⟨⟨Z455,(R (R Z5038 u76 76) u112 112),Z455,Z455⟩,⟨Z1478,Z6548,Z1478,Z1478⟩,⟨(R u113 Z2532 113),(R (R Z7777 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3854⟩,⟨⟨Z703,Z5235,Z703,Z703⟩,⟨(R u102 Z1756 102),(R (R Z6896 u44 44) u108 108),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2859,Z4194⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4726,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z973,Z5690,Z973,Z973⟩,⟨Z2039,(R (R Z7236 u82 82) u92 92),Z2039,Z2039⟩,Z3324⟩,⟨⟨(R u15 Z320 15),(R Z4914 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),Z6139,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2341,(R Z7567 u92 92),Z2341,Z2341⟩,Z3644⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5069 u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1506 26),(R (R Z6656 u44 44) u108 108),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2636 113),Z3978⟩,⟨⟨(R u15 Z730 15),Z5265,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1831 36),(R Z6975 u92 92),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u122 (R u113 Z2946 113) 122),Z4326⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4764 u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u86 Z1053 86),Z5742,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2108,(R (R (R Z7285 u44 44) u82 82) u108 108),Z2108,Z2108⟩,Z3434⟩,⟨⟨Z366,(R Z4954 u76 76),Z366,Z366⟩,⟨(R (R u26 Z1311 26) u58 58),(R (R (R Z6215 u44 44) u82 82) u108 108),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2367,(R Z7645 u92 92),Z2367,Z2367⟩,Z3701⟩,⟨⟨(R Z587 u44 44),(R Z5134 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6755 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2744 113),Z4046⟩,⟨⟨(R u79 Z749 79),Z5432,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1905 102),Z7064,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3153 127),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4532,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z5491,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1968 102),(R (R Z7163 u44 44) u108 108),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u122 Z3222 122)⟩,⟨⟨(R u65 Z226 65),Z4827,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1153,(R Z5843 u112 112),Z1153,Z1153⟩,⟨Z2167,Z7446,Z2167,Z2167⟩,Z3519⟩,⟨⟨(R u1 Z414 1),(R Z5006 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1406 26),(R Z6454 u92 92),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2476 u44 44),Z7708,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3765⟩,⟨⟨Z671,Z5186,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6834 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z2815 63),Z4140⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4659 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z950,Z5629,Z950,Z950⟩,⟨Z2015,(R Z7220 u82 82),Z2015,Z2015⟩,(R (R u127 (R Z3263 u123 123) 127) u128 128)⟩,⟨⟨(R u86 Z287 86),Z4884,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1199,(R (R Z6010 u44 44) u108 108),Z1199,Z1199⟩,⟨(R (R Z2238 u108 108) u123 123),(R (R (R Z7517 u44 44) u88 88) u108 108),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3615⟩,⟨⟨Z472,(R Z5044 u76 76),Z472,Z472⟩,⟨Z1482,(R (R Z6583 u44 44) u108 108),Z1482,Z1482⟩,⟨(R u113 Z2537 113),(R (R Z7789 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3873⟩,⟨⟨Z714,(R Z5243 u112 112),Z714,Z714⟩,⟨(R u36 Z1772 36),(R Z6911 u82 82),(R u36 Z1772 36),(R u36 Z1772 36)⟩,(R Z2881 u52 52),Z4210⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4738 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z981,Z5725,Z981,Z981⟩,⟨(R u36 Z2049 36),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3355⟩,⟨⟨(R u79 Z335 79),(R Z4920 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,(R (R Z6151 u44 44) u108 108),Z1287,Z1287⟩,⟨Z2345,Z7581,Z2345,Z2345⟩,Z3656⟩,⟨⟨(R u15 Z531 15),Z5090,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1513 26),(R (R Z6683 u44 44) u108 108),(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u116 (R (R Z2696 u100 100) u114 114) 116),Z3992⟩,⟨⟨(R u15 Z734 15),Z5291,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6994,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,(R u113 Z2958 113),Z4350⟩⟩,⟨⟨⟨Z173,Z4771,Z173,Z173⟩,⟨Z1063,(R Z5747 u112 112),Z1063,Z1063⟩,⟨Z2113,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2113,Z2113⟩,Z3454⟩,⟨⟨Z375,(R Z4960 u76 76),Z375,Z375⟩,⟨Z1355,(R Z6246 u92 92),Z1355,Z1355⟩,⟨(R u102 Z2382 102),(R (R (R Z7655 u44 44) u92 92) u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3718⟩,⟨⟨(R Z591 u44 44),Z5141,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6765 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2755,(R Z4062 u76 76)⟩,⟨⟨(R u79 Z753 79),Z5443,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1951 102),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u127 Z3164 127),Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4542,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5502,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1972 102),(R Z7177 u82 82),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u63 Z3233 63)⟩,⟨⟨Z244,Z4842,Z244,Z244⟩,⟨Z1174,(R Z5849 u112 112),Z1174,Z1174⟩,⟨(R u122 Z2172 122),(R (R Z7469 u44 44) u108 108),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3542⟩,⟨⟨(R u65 Z437 65),(R Z5011 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R (R (R Z6474 u44 44) u92 92) u108 108),Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R (R Z7743 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3817⟩,⟨⟨Z691,Z5209,Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6858 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2840 127),Z4158⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4678 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z964,Z5640,Z964,Z964⟩,⟨Z2027,(R (R Z7227 u82 82) u92 92),Z2027,Z2027⟩,(R u63 Z3272 63)⟩,⟨⟨(R u102 Z291 102),(R Z4890 u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1204 u22 22),(R (R Z6083 u44 44) u108 108),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2313,(R (R (R Z7534 u44 44) u88 88) u108 108),Z2313,Z2313⟩,Z3619⟩,⟨⟨(R u26 Z478 26),(R (R Z5053 u76 76) u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1495,Z6607,Z1495,Z1495⟩,⟨(R u49 Z2548 49),(R (R Z7808 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3878⟩,⟨⟨Z719,Z5251,Z719,Z719⟩,⟨Z1810,(R (R Z6941 u44 44) u108 108),Z1810,Z1810⟩,(R Z2885 u52 52),Z4232⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4746 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z995 u52 52),Z5731,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2066,(R Z7261 u82 82),Z2066,Z2066⟩,Z3376⟩,⟨⟨(R u79 Z344 79),(R Z4926 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1293 26),(R Z6170 u82 82),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2351,(R (R Z7600 u44 44) u108 108),Z2351,Z2351⟩,Z3670⟩,⟨⟨(R u79 Z556 79),Z5096,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1529,(R Z6719 u92 92),Z1529,Z1529⟩,(R u49 Z2719 49),Z4006⟩,⟨⟨(R u15 Z741 15),Z5295,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),(R (R Z7017 u44 44) u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u122 (R (R Z3016 u90 90) u114 114) 122),Z4358⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4777,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u86 Z1111 86),(R Z5819 u112 112),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2130,(R (R (R Z7338 u44 44) u92 92) u108 108),Z2130,Z2130⟩,Z3462⟩,⟨⟨Z379,(R Z4965 u76 76),Z379,Z379⟩,⟨Z1381,(R (R Z6331 u44 44) u108 108),Z1381,Z1381⟩,⟨(R u102 Z2392 102),(R (R (R Z7668 u44 44) u92 92) u108 108),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3742⟩,⟨⟨(R u15 Z630 15),Z5145,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1606,Z6777,Z1606,Z1606⟩,(R (R Z2778 u22 22) u38 38),(R Z4078 u76 76)⟩,⟨⟨Z758,Z5453,Z758,Z758⟩,⟨(R u102 Z1955 102),(R Z7107 u92 92),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3177,Z4482⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4500 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z763 15),(R Z5460 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1961 102),Z7133,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R Z3203 u58 58)⟩,⟨⟨(R u1 Z199 1),Z4801,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5831,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2136,(R (R Z7365 u44 44) u108 108),Z2136,Z2136⟩,Z3491⟩,⟨⟨Z401,(R (R Z4987 u76 76) u112 112),Z401,Z401⟩,⟨(R u26 Z1395 26),(R Z6387 u88 88),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7678 u44 44) u92 92) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3758⟩,⟨⟨(R u79 Z647 79),Z5172,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1630,(R (R (R Z6801 u44 44) u88 88) u108 108),Z1630,Z1630⟩,(R u102 (R u86 Z2789 86) 102),(R (R Z4106 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4634 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u22 22),Z5591,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1977,(R Z7191 u82 82),Z1977,Z1977⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4854,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1181,(R Z5863 u112 112),Z1181,Z1181⟩,⟨Z2203,(R (R Z7502 u88 88) u92 92),Z2203,Z2203⟩,Z3589⟩,⟨⟨(R u65 Z449 65),(R Z5033 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,(R (R Z6516 u44 44) u108 108),Z1470,Z1470⟩,⟨(R u49 Z2524 49),(R (R Z7761 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3830⟩,⟨⟨Z696,(R Z5218 u112 112),Z696,Z696⟩,⟨(R u36 Z1726 36),(R (R Z6876 u44 44) u108 108),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u127 Z2850 127),Z4180⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4706,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z970,Z5662,Z970,Z970⟩,⟨(R u36 Z2036 36),(R (R Z7232 u82 82) u92 92),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3319⟩,⟨⟨(R u15 Z305 15),(R Z4904 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1274,(R Z6122 u92 92),Z1274,Z1274⟩,⟨Z2328,(R (R (R Z7552 u44 44) u88 88) u108 108),Z2328,Z2328⟩,Z3639⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5065,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1501 26),(R (R Z6636 u44 44) u108 108),(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u116 (R u113 Z2624 113) 116),Z3930⟩,⟨⟨(R u15 Z726 15),Z5261,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1819 36),(R (R Z6966 u44 44) u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2912,Z4318⟩⟩,⟨⟨⟨Z146,Z4753,Z146,Z146⟩,⟨(R Z1048 u22 22),Z5738,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2102,(R (R (R Z7278 u44 44) u82 82) u108 108),Z2102,Z2102⟩,Z3395⟩,⟨⟨Z356,(R Z4934 u76 76),Z356,Z356⟩,⟨(R u26 Z1302 26),(R Z6200 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2360,(R Z7636 u92 92),Z2360,Z2360⟩,Z3688⟩,⟨⟨Z579,Z5120,Z579,Z579⟩,⟨(R u86 Z1541 86),(R (R Z6743 u44 44) u108 108),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u113 Z2738 113),(R Z4036 u112 112)⟩,⟨⟨(R u79 Z746 79),(R Z5307 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1899 102),(R (R Z7041 u82 82) u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z3140 63),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z5485,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1965 102),(R (R Z7153 u44 44) u108 108),(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z3212⟩,⟨⟨(R u1 Z213 1),(R Z4809 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,(R Z5839 u112 112),Z1129,Z1129⟩,⟨Z2154,(R (R (R Z7406 u44 44) u88 88) u108 108),Z2154,Z2154⟩,Z3500⟩,⟨⟨(R Z405 u88 88),(R Z4995 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1400,(R (R Z6430 u44 44) u108 108),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7700 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3762⟩,⟨⟨(R u79 Z658 79),Z5177,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6822 u92 92),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,(R u102 (R u86 Z2799 86) 102),Z4124⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4656,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,Z5605,Z941,Z941⟩,⟨Z2004,(R (R Z7211 u82 82) u88 88),Z2004,Z2004⟩,(R u127 Z3254 127)⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4876,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1190,Z5968,Z1190,Z1190⟩,⟨Z2230,(R (R (R (R Z7507 u44 44) u88 88) u92 92) u108 108),Z2230,Z2230⟩,Z3596⟩,⟨⟨Z459,(R Z5039 u76 76),Z459,Z459⟩,⟨Z1479,(R (R Z6551 u44 44) u108 108),Z1479,Z1479⟩,⟨(R u113 Z2533 113),Z7780,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3861⟩,⟨⟨Z708,Z5236,Z708,Z708⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z6905 u82 82) u92 92),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2874,Z4202⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4733 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z975,Z5692,Z975,Z975⟩,⟨Z2040,(R Z7241 u82 82),Z2040,Z2040⟩,Z3326⟩,⟨⟨(R u79 Z328 79),(R Z4916 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),Z6143,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2342,(R Z7571 u92 92),Z2342,Z2342⟩,Z3645⟩,⟨⟨Z512,Z5070,Z512,Z512⟩,⟨(R u26 Z1507 26),Z6659,(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u124 (R u116 Z2678 116) 124),Z3980⟩,⟨⟨(R u15 Z731 15),Z5267,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R Z6977 u44 44) u92 92) u108 108),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R u122 (R u113 Z2947 113) 122),Z4327⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4765,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u86 Z1057 86),(R Z5743 u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2109,(R (R Z7308 u88 88) u92 92),Z2109,Z2109⟩,Z3437⟩,⟨⟨Z369,(R Z4955 u76 76),Z369,Z369⟩,⟨Z1341,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1341,Z1341⟩,⟨(R Z2370 u38 38),(R (R (R Z7647 u44 44) u92 92) u108 108),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3703⟩,⟨⟨(R Z588 u44 44),Z5135,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6757 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2745 113),Z4048⟩,⟨⟨(R u79 Z750 79),Z5435,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1906 102),(R Z7082 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3154 127),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4536,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z5493,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1969 102),(R (R Z7165 u44 44) u108 108),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3223⟩,⟨⟨(R u65 Z232 65),(R Z4834 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,Z5844,Z1154,Z1154⟩,⟨(R u122 Z2168 122),Z7454,(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3524⟩,⟨⟨(R u1 Z415 1),(R Z5007 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1408 26),(R Z6460 u92 92),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2477 u44 44),(R (R Z7713 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3810⟩,⟨⟨Z676,(R Z5187 u112 112),Z676,Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6835,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z2826 63),Z4142⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4660 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z951,Z5632,Z951,Z951⟩,⟨Z2022,(R Z7221 u82 82),Z2022,Z2022⟩,(R u63 Z3266 63)⟩,⟨⟨(R u102 Z288 102),(R Z4885 u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1200,(R (R Z6011 u44 44) u108 108),Z1200,Z1200⟩,⟨(R (R Z2240 u108 108) u123 123),(R Z7518 u88 88),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3616⟩,⟨⟨(R u26 Z473 26),(R (R Z5047 u76 76) u112 112),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1491,(R (R Z6584 u44 44) u108 108),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z7792,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3874⟩,⟨⟨Z715,Z5244,Z715,Z715⟩,⟨Z1791,(R (R (R Z6912 u44 44) u82 82) u108 108),Z1791,Z1791⟩,(R Z2882 u52 52),Z4211⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4739 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z982,Z5727,Z982,Z982⟩,⟨Z2050,(R Z7258 u82 82),Z2050,Z2050⟩,Z3372⟩,⟨⟨(R u79 Z340 79),(R Z4922 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1289 26),(R (R Z6152 u44 44) u108 108),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2347,(R (R Z7583 u44 44) u108 108),Z2347,Z2347⟩,Z3661⟩,⟨⟨(R u79 Z550 79),Z5091,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,Z6695,Z1516,Z1516⟩,Z2700,Z3998⟩,⟨⟨(R u15 Z735 15),Z5292,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z6996 u44 44) u108 108),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,(R u124 (R u122 Z2992 122) 124),(R Z4353 u112 112)⟩⟩,⟨⟨⟨Z179,Z4772,Z179,Z179⟩,⟨Z1064,(R Z5749 u112 112),Z1064,Z1064⟩,⟨Z2115,(R Z7320 u92 92),Z2115,Z2115⟩,Z3456⟩,⟨⟨Z376,(R Z4961 u76 76),Z376,Z376⟩,⟨Z1356,(R Z6248 u92 92),Z1356,Z1356⟩,⟨(R u102 Z2383 102),(R Z7656 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3719⟩,⟨⟨Z618,Z5142,Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6768,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2764,(R Z4070 u76 76)⟩,⟨⟨(R u79 Z754 79),Z5447,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1952 102),Z7097,(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u127 Z3165 127),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4544,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5503 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1973 102),(R Z7182 u82 82),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u63 Z3234 63)⟩,⟨⟨Z247,Z4846,Z247,Z247⟩,⟨(R Z1176 u88 88),Z5851,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u122 Z2179 122),(R (R Z7489 u88 88) u92 92),(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3546⟩,⟨⟨(R u65 Z440 65),(R Z5029 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R (R (R Z6476 u44 44) u92 92) u108 108),Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R (R Z7749 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3823⟩,⟨⟨Z692,Z5210,Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6864 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2841 127),Z4164⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4680 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z965,(R Z5647 u112 112),Z965,Z965⟩,⟨Z2028,(R (R Z7228 u82 82) u92 92),Z2028,Z2028⟩,(R u63 Z3273 63)⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4894 u112 112),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1235,(R Z6102 u82 82),Z1235,Z1235⟩,⟨Z2316,(R Z7535 u88 88),Z2316,Z2316⟩,Z3620⟩,⟨⟨Z492,(R Z5055 u76 76),Z492,Z492⟩,⟨Z1496,(R (R Z6611 u44 44) u108 108),Z1496,Z1496⟩,⟨(R u49 Z2551 49),(R (R Z7818 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3879⟩,⟨⟨Z720,(R Z5254 u112 112),Z720,Z720⟩,⟨(R Z1812 u100 100),(R (R Z6947 u88 88) u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u116 Z2886 116),Z4234⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4747 u76 76) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1006 116),Z5733,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u102 Z2072 102),(R Z7266 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3378⟩,⟨⟨(R u79 Z346 79),(R Z4929 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1294 26),(R Z6172 u82 82),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2352,(R (R Z7607 u44 44) u108 108),Z2352,Z2352⟩,Z3680⟩,⟨⟨(R u79 Z557 79),Z5097,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1534 86),(R (R Z6726 u44 44) u108 108),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u113 Z2727 113),Z4008⟩,⟨⟨(R u79 Z742 79),Z5297,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),Z7018,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3037 63),Z4360⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4780 u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1112 86),Z5820,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2131,(R Z7339 u92 92),Z2131,Z2131⟩,Z3463⟩,⟨⟨Z386,(R Z4980 u76 76),Z386,Z386⟩,⟨(R Z1388 u92 92),Z6335,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2394 102),(R Z7669 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3745⟩,⟨⟨(R u15 Z632 15),Z5147,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1617,Z6786,Z1617,Z1617⟩,(R (R Z2779 u22 22) u38 38),(R Z4080 u76 76)⟩,⟨⟨(R u15 Z759 15),Z5456,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1956 102),(R Z7111 u92 92),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z3198 u58 58),Z4484⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4502,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z5461,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1962 102),(R (R Z7140 u44 44) u108 108),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u122 Z3208 122)⟩,⟨⟨(R u1 Z200 1),Z4802,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5832 u112 112),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2141,(R (R Z7378 u44 44) u108 108),Z2141,Z2141⟩,Z3495⟩,⟨⟨(R Z402 u88 88),(R Z4988 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1396 26),(R Z6395 u88 88),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7680 u44 44) u92 92) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3759⟩,⟨⟨(R u79 Z648 79),Z5173,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1631,(R Z6802 u88 88),Z1631,Z1631⟩,(R u102 Z2793 102),(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4638,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z5601,Z917,Z917⟩,⟨Z1978,(R (R (R Z7203 u82 82) u88 88) u92 92),Z1978,Z1978⟩,(R u63 Z3241 63)⟩,⟨⟨Z275,(R Z4855 u112 112),Z275,Z275⟩,⟨Z1187,(R Z5865 u112 112),Z1187,Z1187⟩,⟨(R Z2211 u44 44),(R (R Z7504 u88 88) u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3591⟩,⟨⟨(R u65 Z450 65),(R Z5035 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,Z6519,Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z7764,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3831⟩,⟨⟨Z697,Z5219,Z697,Z697⟩,⟨(R u36 Z1727 36),(R Z6884 u82 82),(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R u127 Z2852 127),Z4186⟩⟩,⟨⟨⟨Z88,(R Z4710 u112 112),Z88,Z88⟩,⟨Z971,(R Z5683 u112 112),Z971,Z971⟩,⟨(R u36 Z2037 36),(R (R (R (R Z7233 u44 44) u82 82) u92 92) u108 108),(R u36 Z2037 36),(R u36 Z2037 36)⟩,Z3320⟩,⟨⟨(R u15 Z308 15),(R Z4906 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1277,(R Z6123 u92 92),Z1277,Z1277⟩,⟨Z2331,(R (R (R Z7557 u44 44) u88 88) u108 108),Z2331,Z2331⟩,Z3641⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5066,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1503,Z6639,Z1503,Z1503⟩,(R u113 Z2632 113),(R Z3974 u76 76)⟩,⟨⟨(R u15 Z727 15),Z5263,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1822 36),(R Z6972 u92 92),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u49 Z2932 49),Z4322⟩⟩,⟨⟨⟨Z152,Z4757,Z152,Z152⟩,⟨(R u86 Z1051 86),(R Z5739 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2104,(R Z7279 u82 82),Z2104,Z2104⟩,Z3397⟩,⟨⟨Z359,(R Z4936 u76 76),Z359,Z359⟩,⟨(R u26 Z1305 26),(R Z6203 u82 82),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2361,(R (R (R Z7638 u44 44) u92 92) u108 108),Z2361,Z2361⟩,Z3697⟩,⟨⟨Z582,Z5127,Z582,Z582⟩,⟨(R u86 Z1546 86),(R (R Z6750 u82 82) u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u113 Z2739 113),Z4038⟩,⟨⟨(R u79 Z747 79),(R Z5309 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1900 102),(R Z7046 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3151 127),Z4438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z768 15),Z5487,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1966 102),Z7154,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u122 Z3220 122)⟩,⟨⟨(R u65 Z221 65),Z4810,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,Z5840,Z1130,Z1130⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z7411 u92 92),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,Z3510⟩,⟨⟨Z406,(R Z5004 u76 76),Z406,Z406⟩,⟨Z1402,(R (R Z6431 u44 44) u108 108),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7701,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3763⟩,⟨⟨(R u79 Z659 79),(R Z5179 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z6824 u44 44) u92 92) u108 108),(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,Z2806,Z4130⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4657 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z948,Z5607,Z948,Z948⟩,⟨Z2009,(R (R Z7215 u82 82) u92 92),Z2009,Z2009⟩,(R u127 Z3260 127)⟩,⟨⟨Z284,(R Z4879 u112 112),Z284,Z284⟩,⟨Z1191,Z5996,Z1191,Z1191⟩,⟨(R (R Z2236 u108 108) u123 123),(R (R Z7508 u88 88) u92 92),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3613⟩,⟨⟨(R u26 Z462 26),(R Z5041 u76 76),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1480,(R (R Z6552 u44 44) u108 108),Z1480,Z1480⟩,⟨(R u113 Z2534 113),(R (R Z7782 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3866⟩,⟨⟨Z709,Z5239,Z709,Z709⟩,⟨Z1765,(R Z6907 u82 82),Z1765,Z1765⟩,Z2875,Z4206⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4734 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z976,(R Z5694 u112 112),Z976,Z976⟩,⟨(R u36 Z2047 36),(R Z7248 u82 82),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3327⟩,⟨⟨(R u79 Z331 79),(R (R Z4917 u76 76) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),Z6147,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2343,(R (R (R Z7573 u44 44) u92 92) u108 108),Z2343,Z2343⟩,Z3652⟩,⟨⟨(R u15 Z518 15),Z5072,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1510,(R (R Z6675 u44 44) u108 108),Z1510,Z1510⟩,(R u124 (R u116 Z2682 116) 124),Z3982⟩,⟨⟨(R u15 Z732 15),(R Z5288 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u36 Z1840 36) u44 44),(R (R Z6987 u44 44) u108 108),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,(R u113 Z2955 113),Z4328⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4767,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u86 Z1058 86),Z5744,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2110,(R Z7309 u88 88),Z2110,Z2110⟩,Z3451⟩,⟨⟨Z372,(R Z4958 u76 76),Z372,Z372⟩,⟨Z1343,(R Z6219 u82 82),Z1343,Z1343⟩,⟨(R u102 Z2379 102),(R Z7648 u92 92),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3710⟩,⟨⟨(R Z589 u44 44),Z5137,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2750,(R Z4052 u76 76)⟩,⟨⟨(R u79 Z751 79),(R Z5439 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R (R Z7083 u88 88) u92 92),Z1911,Z1911⟩,(R u127 Z3162 127),(R Z4454 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4538 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z5498,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1970 102),(R (R Z7174 u82 82) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R Z3227 u128 128)⟩,⟨⟨(R u65 Z237 65),Z4835,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,Z5846,Z1167,Z1167⟩,⟨(R u122 Z2170 122),(R (R Z7456 u44 44) u108 108),(R u122 Z2170 122),(R u122 Z2170 122)⟩,Z3536⟩,⟨⟨(R u1 Z426 1),(R (R Z5008 u76 76) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1411,(R Z6463 u92 92),Z1411,Z1411⟩,⟨Z2478,Z7714,Z2478,Z2478⟩,Z3811⟩,⟨⟨Z688,(R Z5189 u112 112),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6843 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2834 127),Z4146⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4662,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z952,(R Z5634 u112 112),Z952,Z952⟩,⟨Z2024,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2024,Z2024⟩,(R u63 Z3267 63)⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4886,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1201,(R (R Z6012 u44 44) u108 108),Z1201,Z1201⟩,⟨Z2295,(R (R (R Z7526 u44 44) u88 88) u108 108),Z2295,Z2295⟩,Z3617⟩,⟨⟨(R u26 Z475 26),(R Z5050 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1493,Z6596,Z1493,Z1493⟩,⟨(R (R u113 Z2540 113) u114 114),(R (R Z7798 u44 44) u108 108),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3875⟩,⟨⟨Z716,Z5246,Z716,Z716⟩,⟨Z1808,(R Z6920 u92 92),Z1808,Z1808⟩,Z2883,Z4212⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4740 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z984,(R Z5728 u112 112),Z984,Z984⟩,⟨(R u102 Z2059 102),(R Z7259 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3373⟩,⟨⟨(R u79 Z341 79),(R Z4924 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1290 26),Z6155,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2348,Z7590,Z2348,Z2348⟩,Z3665⟩,⟨⟨(R u79 Z551 79),Z5094,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1519 26),Z6713,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u49 Z2706 49),Z4002⟩,⟨⟨(R u15 Z737 15),Z5293,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,Z7002,Z1871,Z1871⟩,(R u124 (R u122 Z2994 122) 124),(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4773,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1075,Z5751,Z1075,Z1075⟩,⟨Z2121,(R Z7332 u92 92),Z2121,Z2121⟩,Z3458⟩,⟨⟨Z377,(R (R Z4962 u76 76) u112 112),Z377,Z377⟩,⟨Z1357,(R (R Z6275 u44 44) u108 108),Z1357,Z1357⟩,⟨Z2384,(R Z7658 u92 92),Z2384,Z2384⟩,Z3733⟩,⟨⟨(R u15 Z621 15),Z5143,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6773,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2776 u22 22) u38 38),(R Z4072 u76 76)⟩,⟨⟨(R u79 Z755 79),(R Z5450 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1953 102),Z7100,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u127 Z3166 127),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5505 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1974 102),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u63 Z3235 63)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4851,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R Z5853 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u122 Z2181 122),(R Z7490 u88 88),(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3566⟩,⟨⟨(R u65 Z441 65),(R Z5030 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,Z6495,Z1464,Z1464⟩,⟨(R u49 Z2511 49),Z7752,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3827⟩,⟨⟨Z693,Z5211,Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6865,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2846 127),(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4694 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z966,Z5656,Z966,Z966⟩,⟨Z2029,(R (R Z7229 u82 82) u92 92),Z2029,Z2029⟩,(R u63 Z3274 63)⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4897,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1236 26),(R Z6103 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2318,(R (R (R Z7541 u44 44) u88 88) u108 108),Z2318,Z2318⟩,Z3632⟩,⟨⟨Z503,Z5058,Z503,Z503⟩,⟨Z1497,Z6615,Z1497,Z1497⟩,⟨(R u49 Z2610 49),(R (R Z7823 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3880⟩,⟨⟨Z721,Z5255,Z721,Z721⟩,⟨(R Z1814 u100 100),(R Z6949 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u116 Z2891 116),(R Z4238 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4748 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z5734 u112 112),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R (R Z7267 u44 44) u82 82) u108 108),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3380⟩,⟨⟨Z349,(R Z4930 u76 76),Z349,Z349⟩,⟨(R u26 Z1296 26),(R Z6182 u82 82),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2354,(R (R Z7613 u44 44) u108 108),Z2354,Z2354⟩,Z3683⟩,⟨⟨(R Z562 u76 76),(R Z5098 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u86 Z1535 86),Z6727,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u113 Z2731 113),Z4018⟩,⟨⟨(R u79 Z743 79),(R Z5299 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),(R (R Z7022 u44 44) u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3124,Z4366⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4781,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1122 86),Z5822,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2133,(R Z7341 u92 92),Z2133,Z2133⟩,Z3465⟩,⟨⟨Z392,(R Z4983 u76 76),Z392,Z392⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z6359 u88 88),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R Z2397 u112 112),(R (R (R Z7673 u44 44) u92 92) u108 108),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3746⟩,⟨⟨(R u15 Z634 15),Z5165,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1623,(R (R Z6788 u44 44) u108 108),Z1623,Z1623⟩,(R u102 Z2782 102),(R Z4092 u76 76)⟩,⟨⟨(R u15 Z760 15),Z5457,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1957 102),(R (R (R Z7113 u44 44) u92 92) u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z3199 u58 58),Z4488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23307 ok23307)
