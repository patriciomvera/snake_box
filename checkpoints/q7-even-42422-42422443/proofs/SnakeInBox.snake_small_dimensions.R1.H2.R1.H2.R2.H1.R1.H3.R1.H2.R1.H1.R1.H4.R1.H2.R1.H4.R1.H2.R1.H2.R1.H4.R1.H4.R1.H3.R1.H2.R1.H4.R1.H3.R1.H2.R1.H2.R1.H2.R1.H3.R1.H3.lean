import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s23641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752848519196) (lf 57349) (lf 57349)) (node (lf 12550758539) (lf 9150422815860589019164) (lf 12550758539) (lf 12550758539)) (node (lf 104576584825608357357961242) (lf 1062972121162809418) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139104664527037)) (node (node (lf 11476885643) (lf 107215269396544) (lf 11476885643) (lf 11476885643)) (node (lf 135801968418983) (lf 119858847760462) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876069) (lf 1062924286098440200) (lf 1876069) (lf 1876069)) (lf 3522833)) (node (node (lf 12147925125) (lf 95663954444304) (lf 12147925125) (lf 12147925125)) (node (lf 16980123837) (lf 136347495694414) (lf 16980123837) (lf 16980123837)) (node (lf 16980484325) (lf 8707709970787567370278) (lf 16980484325) (lf 16980484325)) (lf 3342661)) (node (node (lf 270351) (lf 117659824472088) (lf 270351) (lf 270351)) (node (lf 1810635) (lf 1004413778718703654) (lf 1810635) (lf 1810635)) (node (lf 113038991888536552793096246) (lf 103359999148092) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 3187075))) (node (node (node (lf 1204363) (lf 864786796906020910) (lf 1204363) (lf 1204363)) (node (lf 11745452175) (lf 1116978477548699676) (lf 11745452175) (lf 11745452175)) (node (lf 68725718605853) (lf 1099008066416705644) (lf 68725718605853) (lf 68725718605853)) (lf 909375)) (node (node (lf 1171471) (lf 117658683703382) (lf 1171471) (lf 1171471)) (node (lf 66524816023577) (lf 1135043457619820664) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274567) (lf 8117315066942334484492) (lf 7047274567) (lf 7047274567)) (lf 3359007)) (node (node (lf 48932092846101) (lf 100063074762768) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806208975238779568160) (lf 122606687084582) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1657395039200723052) (lf 828755794488393770) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3195219)) (node (node (lf 1826959) (lf 963872580610506776) (lf 1826959) (lf 1826959)) (node (lf 12470512453668972421186) (lf 1004403883919212594) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926621024345) (lf 1044950569250865220) (lf 70926621024345) (lf 70926621024345)) (lf 89620666875920))) (node (node (node (lf 9463472261) (lf 119858848358490) (lf 9463472261) (lf 9463472261)) (node (lf 133603213615283) (lf 819750797209681966) (lf 133603213615283) (lf 133603213615283)) (node (lf 778331) (lf 9002758780282980319240) (lf 778331) (lf 778331)) (lf 8658067577)) (node (node (lf 1224996691971784716) (lf 138551552344160) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 94905178124558541550600218) (lf 864793389479493690) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908841) (lf 9003074034455920082956) (lf 1908841) (lf 1908841)) (lf 3309867)) (node (node (lf 12550627475) (lf 119853210615824) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1044940126038065160) (lf 1663171) (lf 1663171)) (node (lf 16846315731) (lf 97862441009202) (lf 16846315731) (lf 16846315731)) (lf 3490145)) (node (node (lf 1400995) (lf 981902372551442456) (lf 1400995) (lf 1400995)) (node (lf 134155184259220) (lf 1044957721445335096) (lf 134155184259220) (lf 134155184259220)) (lf 1153058410315284664) (lf 10939662352))) (node (node (node (lf 13355835527) (lf 1116999922186387510) (lf 13355835527) (lf 13355835527)) (node (lf 134702859460757) (lf 100067638509622) (lf 134702859460757) (lf 134702859460757)) (node (lf 13060808272824844976194) (lf 7748461248061741924360) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3219847)) (node (node (lf 12013756563) (lf 138546786795536) (lf 12013756563) (lf 12013756563)) (node (lf 1423205656265465914) (lf 963875880890449984) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15906726059) (lf 6789203551122010554406) (lf 15906726059) (lf 15906726059)) (lf 3522875)) (node (node (lf 85837127663781805736280084) (lf 85768349646872) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1908935) (lf 122605479165972) (lf 1908935) (lf 1908935)) (node (lf 16980582645) (lf 891813885987291192) (lf 16980582645) (lf 16980582645)) (lf 3482023)) (node (node (lf 3825524745) (lf 6715398554930970476572) (lf 3825524745) (lf 3825524745)) (node (lf 1108007568553853078) (lf 14965997636) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846250171) (lf 13086867480)))) (node (node (node (node (lf 155655) (lf 107212853329948) (lf 155655) (lf 155655)) (node (lf 1400973) (lf 8043645193033766928412) (lf 1400973) (lf 1400973)) (node (lf 138003542139035) (lf 1044957723190165586) (lf 138003542139035) (lf 138003542139035)) (lf 9445872513900345000124)) (node (node (lf 1155085) (lf 1116999922857476160) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 117659824554070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 860261) (lf 990866690986934280) (lf 860261) (lf 860261)) (lf 3277077)) (node (node (lf 5838675991) (lf 100067638165520) (lf 5838675991) (lf 5838675991)) (node (lf 139100905971869) (lf 9150566962934502342742) (lf 139100905971869) (lf 139100905971869)) (node (lf 7584211051) (lf 91265371242534) (lf 7584211051) (lf 7584211051)) (lf 3260743)) (node (node (lf 516111) (lf 136351522422808) (lf 516111) (lf 516111)) (node (lf 1941725) (lf 1044957720237375526) (lf 1941725) (lf 1941725)) (node (lf 16712130743) (lf 9002902924058358759484) (lf 16712130743) (lf 16712130743)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 981880387217866798) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452239) (lf 9298275991627431346204) (lf 16040452239) (lf 16040452239)) (node (lf 1810651) (lf 630578719186059272) (lf 1810651) (lf 1810651)) (lf 2105583)) (node (node (lf 5301739535) (lf 1117010368419266646) (lf 5301739535) (lf 5301739535)) (node (lf 136902151184567) (lf 864791191529979958) (lf 136902151184567) (lf 136902151184567)) (node (lf 6912794663) (lf 8560090967907697573900) (lf 6912794663) (lf 6912794663)) (lf 3490079)) (node (node (lf 84628054252200188107210772) (lf 105558351282192) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705568800) (lf 1004393985495842824) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852679251) (lf 891806189405896746) (lf 7852679251) (lf 7852679251)) (lf 3211609)) (node (node (lf 2214830097) (lf 105558351282200) (lf 2214830097) (lf 2214830097)) (node (lf 14698602707) (lf 1004418177570586674) (lf 14698602707) (lf 14698602707)) (node (lf 113643491687329514818043960) (lf 129749620555844) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 100066497314832))) (node (node (node (lf 1105927) (lf 12080930928) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 95663954706478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827031) (lf 7453250292487068925960) (lf 1827031) (lf 1827031)) (lf 8658034801)) (node (node (lf 1543675923) (lf 1135043458626453624) (lf 1543675923) (lf 1543675923)) (node (lf 138001260109979) (lf 1135009369001033786) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282196226605860044900) (lf 6936804515414115024916) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440943)) (node (node (lf 14698373275) (lf 136347495694352) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259480481796) (lf 1004384090159480844) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2007157) (lf 1098976173398458418) (lf 2007157) (lf 2007157)) (lf 3309923)) (node (node (lf 3691372583) (lf 1135024762163740696) (lf 3691372583) (lf 3691372583)) (node (lf 48934106587207) (lf 891816085010505788) (lf 48934106587207) (lf 48934106587207)) (lf 2056315) (lf 89620666875928))) (node (node (node (lf 1122313) (lf 963877535123947578) (lf 1122313) (lf 1122313)) (node (lf 1098981675319574676) (lf 102266661765178) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1876163) (lf 8707691939896383438856) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 1220629) (lf 864776894657298448) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 981890279399964736) (lf 12953559227) (lf 12953559227)) (node (lf 16846250155) (lf 8117369124431514189862) (lf 16846250155) (lf 16846250155)) (lf 3375425)) (node (node (lf 121508719730843) (lf 98967723819032) (lf 121508719730843) (lf 121508719730843)) (node (lf 15570878600) (lf 122605479329812) (lf 15570878600) (lf 15570878600)) (node (lf 16712114357) (lf 990893079265837112) (lf 16712114357) (lf 16712114357)) (lf 3195253)) (node (node (lf 860217) (lf 864790094971142172) (lf 860217) (lf 860217)) (node (lf 66526426882073) (lf 129757338239044) (lf 66526426882073) (lf 66526426882073)) (lf 68727732084797) (lf 119859854393368)))) (node (node (node (node (lf 1138821) (lf 107212853477404) (lf 1138821) (lf 1138821)) (node (lf 1941645) (lf 9298023790048298139676) (lf 1941645) (lf 1941645)) (node (lf 9224371956933029675210) (lf 122610311200856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056891)) (node (node (lf 1206980094170578948) (lf 10939531342) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362543159) (lf 119858847809626) (lf 4362543159) (lf 4362543159)) (node (lf 7852564549) (lf 8707908112678497615880) (lf 7852564549) (lf 7852564549)) (lf 3424537)) (node (node (lf 12282159239) (lf 117659824472080) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 1117010363386036310) (lf 516155) (lf 516155)) (node (lf 7449927727) (lf 1098969576328691750) (lf 7449927727) (lf 7449927727)) (lf 3260747)) (node (node (lf 1319055) (lf 100060793061400) (lf 1319055) (lf 1319055)) (node (lf 61028197556295) (lf 122606955561002) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781943) (lf 909835981346619460) (lf 16577781943) (lf 16577781943)) (lf 3383707))) (node (node (node (lf 73733) (lf 107214061568046) (lf 73733) (lf 73733)) (node (lf 1573038) (lf 963869287981432878) (lf 1573038) (lf 1573038)) (node (lf 14832853149) (lf 6272640657369000624136) (lf 14832853149) (lf 14832853149)) (lf 2056431)) (node (node (lf 5301723143) (lf 119857707090010) (lf 5301723143) (lf 5301723143)) (node (lf 136351858475188) (lf 981884781841825846) (lf 136351858475188) (lf 136351858475188)) (node (lf 15638257863) (lf 8560136003903971360780) (lf 15638257863) (lf 15638257863)) (lf 3227941)) (node (node (lf 3959660571) (lf 105560632983568) (lf 3959660571) (lf 3959660571)) (node (lf 17248559289) (lf 1004403881100640264) (lf 17248559289) (lf 17248559289)) (node (lf 8255332403) (lf 6936804531906789441586) (lf 8255332403) (lf 8255332403)) (lf 3391835)) (node (node (lf 4362346521) (lf 105560632983576) (lf 4362346521) (lf 4362346521)) (node (lf 133605092909203) (lf 1062972119552196658) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775554745) (lf 1099008059235991620) (lf 136905775554745) (lf 136905775554745)) (lf 107215269134352))) (node (node (node (lf 4764852231) (lf 837769597188259894) (lf 4764852231) (lf 4764852231)) (node (lf 101716973740181) (lf 9150566940944269787182) (lf 101716973740181) (lf 101716973740181)) (node (lf 106390194929471084095537184) (lf 801715505026449416) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8657969217)) (node (node (lf 5570453523) (lf 100059182202896) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 963875879145553984) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925227) (lf 846758099712180244) (lf 1925227) (lf 1925227)) (lf 3227955)) (node (node (lf 33537051025421) (lf 783712100156669976) (lf 33537051025421) (lf 33537051025421)) (node (lf 56630687948871) (lf 1004418175020449804) (lf 56630687948871) (lf 56630687948871)) (node (lf 1675405039932162148) (lf 7305757431078695960632) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3178861)) (node (node (lf 127005875298439) (lf 1135026961187029016) (lf 127005875298439) (lf 127005875298439)) (node (lf 48934106488855) (lf 1044957721713770556) (lf 48934106488855) (lf 48934106488855)) (lf 8255135803) (lf 12080930840))) (node (node (node (lf 1677860873) (lf 1116994973108994106) (lf 1677860873) (lf 1677860873)) (node (lf 93696104730989123407855638) (lf 105565196501056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892547) (lf 8117414143935113560072) (lf 1892547) (lf 1892547)) (lf 3260685)) (node (node (lf 1243008891927830546) (lf 1116978477548142608) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 139100906021045) (lf 1116998268757999680) (lf 139100906021045) (lf 139100906021045)) (node (lf 68727060930667) (lf 828753596807315494) (lf 68727060930667) (lf 68727060930667)) (lf 3506497)) (node (node (lf 103914386137229) (lf 95663954444312) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175256455500754599946) (lf 1099000914557960212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9298276040563618513076) (lf 1044936275599753272) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3252619)) (node (node (lf 32438747488267) (lf 98966516400156) (lf 32438747488267) (lf 32438747488267)) (node (lf 1549304248486510616) (lf 1004423676470984774) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 68726792364093) (lf 7516741656)))) (node (node (node (node (lf 1138823) (lf 1135014318951071772) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852390) (lf 8043744272225569259548) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9224371956382669815962) (lf 1044957723861254236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056831)) (node (node (lf 10537246853) (lf 136352529055822) (lf 10537246853) (lf 10537246853)) (node (lf 8120639543) (lf 136351522422880) (lf 8120639543) (lf 8120639543)) (node (lf 16443580645) (lf 6789149493632830849036) (lf 16443580645) (lf 16443580645)) (lf 3375389)) (node (node (lf 48929945346069) (lf 136351522422800) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564859) (lf 138546787516512) (lf 1564859) (lf 1564859)) (node (lf 131407344877742) (lf 9003074048749571244070) (lf 131407344877742) (lf 131407344877742)) (lf 3457359)) (node (node (lf 1564827) (lf 100063074762776) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339913230) (lf 122606955724842) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528440393785) (lf 945866977925742660) (lf 66528440393785) (lf 66528440393785)) (lf 10939531331))) (node (node (node (lf 4630618117) (lf 100067639058486) (lf 4630618117) (lf 4630618117)) (node (lf 1378164161762451474) (lf 1116991675312308270) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 16980353181) (lf 747672310840082440) (lf 16980353181) (lf 16980353181)) (lf 2023647)) (node (node (lf 95667109314694) (lf 13087146080) (lf 95667109314694) (lf 95667109314694)) (node (lf 33539064487979) (lf 1116992771199991862) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781959) (lf 76971720081420) (lf 16577781959) (lf 16577781959)) (lf 3424553)) (node (node (lf 10537361555) (lf 136347495546896) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 1004413776705437704) (lf 581699) (lf 581699)) (node (lf 16443662547) (lf 846774591044419634) (lf 16443662547) (lf 16443662547)) (lf 3375457)) (node (node (lf 6510092321) (lf 6443089944) (lf 6510092321) (lf 6510092321)) (node (lf 16443400341) (lf 1004413779926663224) (lf 16443400341) (lf 16443400341)) (node (lf 136905641238713) (lf 9003074085033454960744) (lf 136905641238713) (lf 136905641238713)) (lf 117660831105040))) (node (node (node (lf 10134560903) (lf 107214598307894) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573461) (lf 9298276001523035996206) (lf 134702322573461) (lf 134702322573461)) (node (lf 942181) (lf 6936804508817045258248) (lf 942181) (lf 942181)) (lf 17249018049)) (node (node (lf 12013707411) (lf 119852807421968) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026781) (lf 1116998268757852224) (lf 35738222026781) (lf 35738222026781)) (node (lf 8255266891) (lf 1044916484390289428) (lf 8255266891) (lf 8255266891)) (lf 3506487)) (node (node (lf 51131384569877) (lf 864776894657298456) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504384708614) (lf 1004396185324437524) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712114419) (lf 8117414170323392626744) (lf 16712114419) (lf 16712114419)) (lf 3285391)) (node (node (lf 1035927981061849222) (lf 136347495825432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118211661586583) (lf 122609103093828) (lf 118211661586583) (lf 118211661586583)) (lf 16980598971) (lf 102265520603160))) (node (node (node (lf 2885787659) (lf 107215269249088) (lf 2885787659) (lf 2885787659)) (node (lf 101717107859607) (lf 105565196779584) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925283) (lf 945830694041976840) (lf 1925283) (lf 1925283)) (lf 3408145)) (node (node (lf 10537312403) (lf 837765192095219728) (lf 10537312403) (lf 10537312403)) (node (lf 12953559221) (lf 9298276011418640646208) (lf 12953559221) (lf 12953559221)) (node (lf 1639378441399517284) (lf 9002839861568947552294) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195205)) (node (node (lf 8117414157133615939732) (lf 100067638165528) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15772377291) (lf 1004403883113906214) (lf 15772377291) (lf 15772377291)) (node (lf 7986896983) (lf 9003074058645175894072) (lf 7986896983) (lf 7986896983)) (lf 3424633)) (node (node (lf 10994736881380318601226) (lf 819740901605031964) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 67626206978131) (lf 1004418179181199434) (lf 67626206978131) (lf 67626206978131)) (lf 139105067245805) (lf 138549404860440))))) (node (node (node (node (node (lf 90117) (lf 837759151358033948) (lf 90117) (lf 90117)) (node (lf 15772115115) (lf 9297996768450533867548) (lf 15772115115) (lf 15772115115)) (node (lf 104576584825608357357895706) (lf 1099000918181838922) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139104664395965)) (node (node (lf 13624369291) (lf 105564055928896) (lf 13624369291) (lf 13624369291)) (node (lf 135801968320663) (lf 12080382030) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315726437) (lf 1098953083654275080) (lf 7315726437) (lf 7315726437)) (lf 3391763)) (node (node (lf 810733704834072708) (lf 95665028186128) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 139101174472861) (lf 138546787385422) (lf 139101174472861) (lf 139101174472861)) (node (lf 1941733) (lf 9002857875967457067046) (lf 1941733) (lf 1941733)) (lf 3162439)) (node (node (lf 221207) (lf 119858847760408) (lf 221207) (lf 221207)) (node (lf 1941707) (lf 1004418176765280294) (lf 1941707) (lf 1941707)) (node (lf 16712130803) (lf 990895278289092668) (lf 16712130803) (lf 16712130803)) (lf 3219847))) (node (node (node (lf 1335435) (lf 107214061289518) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 1134992876326617116) (lf 16040452267) (lf 16040452267)) (node (lf 68725987057693) (lf 5460866824533992112136) (lf 68725987057693) (lf 68725987057693)) (lf 115457138689183988937637950)) (node (node (lf 1140973579) (lf 117660831187030) (lf 1140973579) (lf 1140973579)) (node (lf 8120639513) (lf 9150422830154240180278) (lf 8120639513) (lf 8120639513)) (node (lf 7047274535) (lf 8560036924712169029644) (lf 7047274535) (lf 7047274535)) (lf 3408159)) (node (node (lf 48932092846089) (lf 1116992771199516688) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705601592) (lf 127558314950719) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1657395039200723048) (lf 8117396148228301717546) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277139)) (node (node (lf 8191210140627507527822) (lf 102262098051096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12470404365078690807826) (lf 122607492431922) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66527500640313) (lf 1098993765584617540) (lf 66527500640313) (lf 66527500640313)) (lf 95668450738192))) (node (node (node (lf 10000343173) (lf 119859855130714) (lf 10000343173) (lf 10000343173)) (node (lf 102816619585683) (lf 9297978763947629002798) (lf 102816619585683) (lf 102816619585683)) (node (lf 778327) (lf 6789167505832317108232) (lf 778327) (lf 778327)) (lf 8658067569)) (node (node (lf 1224996691971784712) (lf 136350381572208) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 103916399648939) (lf 864793390553235514) (lf 103916399648939) (lf 103916399648939)) (node (lf 7584161895) (lf 747678906567671828) (lf 7584161895) (lf 7584161895)) (lf 3326251)) (node (node (lf 14698111123) (lf 1117012562409111568) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 1044957718224109576) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 990889780730953778) (lf 16846315699) (lf 16846315699)) (lf 3514795)) (node (node (lf 1466531) (lf 117654187327512) (lf 1466531) (lf 1466531)) (node (lf 16376283284) (lf 1062972119954849848) (lf 16376283284) (lf 16376283284)) (lf 1121531563521933496) (lf 13087146000))) (node (node (node (lf 11208417415) (lf 1135007172595253302) (lf 11208417415) (lf 11208417415)) (node (lf 846777897163571348) (lf 100067638640694) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1892581) (lf 828737104132898824) (lf 1892581) (lf 1892581)) (lf 3227907)) (node (node (lf 14161240211) (lf 783712100156669968) (lf 14161240211) (lf 14161240211)) (node (lf 1423205656064114716) (lf 9150548936441364922432) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16040943819) (lf 6936777503711955402790) (lf 16040943819) (lf 16040943819)) (lf 3244349)) (node (node (lf 85837127663781805736280076) (lf 85769423388696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630345) (lf 1004411578487455764) (lf 1630345) (lf 1630345)) (node (lf 139104933028021) (lf 909828284765208632) (lf 139104933028021) (lf 139104933028021)) (lf 3506545)) (node (node (lf 7046897703) (lf 9150368772665060474908) (lf 7046897703) (lf 7046897703)) (node (lf 9076798001593970114710) (lf 122610311200836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846119099) (lf 117658683621400)))) (node (node (node (node (lf 155659) (lf 963877533110681628) (lf 155659) (lf 155659)) (node (lf 1941675) (lf 864776896805077020) (lf 1941675) (lf 1941675)) (node (lf 138003407855819) (lf 1062972121699680338) (lf 138003407855819) (lf 138003407855819)) (lf 9445872513899808129212)) (node (node (lf 15944059559941) (lf 1135014321366990912) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651826838) (lf 117659824685142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852630117) (lf 1044909887320686600) (lf 7852630117) (lf 7852630117)) (lf 3293461)) (node (node (lf 5838921751) (lf 102266661453840) (lf 5838921751) (lf 5838921751)) (node (lf 16980091037) (lf 9298140915524447191126) (lf 16980091037) (lf 16980091037)) (node (lf 7584211047) (lf 990883183661187110) (lf 7584211047) (lf 7584211047)) (lf 3342663)) (node (node (lf 86441664369572614215221262) (lf 138550545711128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1810573) (lf 1062972118746890278) (lf 1810573) (lf 1810573)) (node (lf 16577880279) (lf 7748542341442337062972) (lf 16577880279) (lf 16577880279)) (lf 3441021))) (node (node (node (lf 1089541) (lf 95668451147822) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 819754099905314862) (lf 96218744414351) (lf 96218744414351)) (node (lf 16980353243) (lf 8559919828922833928200) (lf 16980353243) (lf 16980353243)) (lf 2105567)) (node (node (lf 3154239499) (lf 1135024764781297750) (lf 3154239499) (lf 3154239499)) (node (lf 136902151184565) (lf 9150449851752004452406) (lf 136902151184565) (lf 136902151184565)) (node (lf 108203214782563847118569510) (lf 6936804511016068513804) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3522847)) (node (node (lf 84628054252200188107210760) (lf 963875879145439248) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953559225) (lf 1004396184519131144) (lf 12953559225) (lf 12953559225)) (node (lf 7852679219) (lf 909820588183814186) (lf 7852679219) (lf 7852679219)) (lf 3277145)) (node (node (lf 4362346525) (lf 963875879145439256) (lf 4362346525) (lf 4362346525)) (node (lf 16309215443) (lf 122607492595762) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445145505848) (lf 1044956066809086020) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 102265520603152))) (node (node (node (lf 1543577607) (lf 13087703152) (lf 1543577607) (lf 1543577607)) (node (lf 8929061900174174208146) (lf 1116988373153202222) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 70925010313305) (lf 8560054936911655288840) (lf 70925010313305) (lf 70925010313305)) (lf 8658034785)) (node (node (lf 3422724115) (lf 85763786211344) (lf 3422724115) (lf 3422724115)) (node (lf 138001260044443) (lf 1116994970223247418) (lf 138001260044443) (lf 138001260044443)) (node (lf 16712016103) (lf 828743699860488212) (lf 16712016103) (lf 16712016103)) (lf 3506479)) (node (node (lf 8043618171440365453450) (lf 138546787385360) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459221259480481796) (lf 1004393985764278284) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13724936103172250681444) (lf 8560181060790966075442) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3342691)) (node (node (lf 100617059360903) (lf 119853210615832) (lf 100617059360903) (lf 100617059360903)) (node (lf 65426915254355) (lf 1004413780195098684) (lf 65426915254355) (lf 65426915254355)) (lf 8389615707) (lf 107212852920344))) (node (node (node (lf 1140924423) (lf 102265520914490) (lf 1140924423) (lf 1140924423)) (node (lf 1098981675520925844) (lf 102266661896250) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1876131) (lf 9002839845076273135624) (lf 1876131) (lf 1876131)) (lf 3326211)) (node (node (lf 15944596496403) (lf 981870486713761808) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115557187741) (lf 9150566950839874437184) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772246187) (lf 6936804525309719674918) (lf 15772246187) (lf 15772246187)) (lf 3408193)) (node (node (lf 103914654638229) (lf 95662746484760) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663051) (lf 1004423673115541524) (lf 1663051) (lf 1663051)) (node (lf 16980549861) (lf 1044936275599589432) (lf 16980549861) (lf 16980549861)) (lf 3277173)) (node (node (lf 860169) (lf 98966516121628) (lf 860169) (lf 860169)) (node (lf 66526963769369) (lf 134155384815684) (lf 66526963769369) (lf 66526963769369)) (lf 68727329366109) (lf 10939531288)))) (node (node (node (node (lf 1204357) (lf 89620667564060) (lf 1204357) (lf 1204357)) (node (lf 129754989936780) (lf 85768350056476) (lf 129754989936780) (lf 129754989936780)) (node (lf 8191345281055680184474) (lf 127558314950744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056887)) (node (node (lf 1206980094371930116) (lf 13087014990) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35737953558553) (lf 119858847940698) (lf 35737953558553) (lf 35737953558553)) (node (lf 958565) (lf 9003074032256896827400) (lf 958565) (lf 958565)) (lf 3473689)) (node (node (lf 14429642887) (lf 119858847760400) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 9298276023513268551766) (lf 516151) (lf 516151)) (node (lf 7449731119) (lf 1044926379995103270) (lf 7449731119) (lf 7449731119)) (lf 3293515)) (node (node (lf 1826977) (lf 963870381587218456) (lf 1826977) (lf 1826977)) (node (lf 43435743043599) (lf 1004411579963850794) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577650871) (lf 945864778902454340) (lf 16577650871) (lf 16577650871)) (lf 3408255))) (node (node (node (lf 4630585349) (lf 1116988376039227438) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 981883686490947630) (lf 1466419) (lf 1466419)) (node (lf 139103053766813) (lf 6789149491433807593480) (lf 139103053766813) (lf 139103053766813)) (lf 2056415)) (node (node (lf 5301985295) (lf 1117012567442522202) (lf 5301985295) (lf 5301985295)) (node (lf 136352328261814) (lf 100063075106870) (lf 136352328261814) (lf 136352328261814)) (node (lf 15638257831) (lf 891789696731480076) (lf 15638257831) (lf 15638257831)) (lf 3260709)) (node (node (lf 6107144219) (lf 1116998268757737488) (lf 6107144219) (lf 6107144219)) (node (lf 9445602264933595545760) (lf 105012487815176) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7718199347) (lf 828760192534904882) (lf 7718199347) (lf 7718199347)) (lf 3490139)) (node (node (lf 6509830169) (lf 1116998268757737496) (lf 6509830169) (lf 6509830169)) (node (lf 8929206034056095482002) (lf 1099000916571226162) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 909835982286176326) (lf 136905775456441) (lf 136905775456441)) (lf 10939383824))) (node (node (node (lf 4764917767) (lf 878307492667850806) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025331) (lf 95665028595758) (lf 134702591025331) (lf 134702591025331)) (node (lf 12987084341976450695200) (lf 7305712368694143107080) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8657838145)) (node (node (lf 82814444134824463330082835) (lf 102258473893904) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9224227824150619963546) (lf 981890277923471424) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315742795) (lf 891794094777991188) (lf 7315742795) (lf 7315742795)) (lf 3309875)) (node (node (lf 18143888187405) (lf 98966515712024) (lf 18143888187405) (lf 18143888187405)) (node (lf 47834057990151) (lf 122604942458892) (lf 47834057990151) (lf 47834057990151)) (node (lf 1675407238955417700) (lf 7453331383668640809016) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3244397)) (node (node (lf 819750800901554310) (lf 7516979224) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 103367511432038939215151126) (lf 1062972120223285308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980599027) (lf 13087703064))) (node (node (node (lf 9195012228) (lf 1116999922454822970) (lf 9195012228) (lf 9195012228)) (node (lf 93696104730989123407757334) (lf 963875885453852736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892515) (lf 8560136001704948105224) (lf 1892515) (lf 1892515)) (lf 3293453)) (node (node (lf 1243006692703223812) (lf 1134992876326060048) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12685107357) (lf 1135012667535917120) (lf 12685107357) (lf 12685107357)) (node (lf 68727060930661) (lf 8117396146029278461990) (lf 68727060930661) (lf 68727060930661)) (lf 3522881)) (node (node (lf 121508719730837) (lf 95665028186136) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328513094792527882) (lf 1004396186532397094) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023543) (lf 8560280143281303289912) (lf 2023543) (lf 2023543)) (lf 3277175)) (node (node (lf 58827831894059) (lf 1116991674104348700) (lf 58827831894059) (lf 58827831894059)) (node (lf 1549304248956297240) (lf 1044957722384859206) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 114852675792889672658419772) (lf 13087146008)))) (node (node (node (node (lf 1204359) (lf 98967724777518) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852366) (lf 9298122869240100470812) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810525) (lf 1099000919389798492) (lf 1810525) (lf 1810525)) (lf 1007727)) (node (node (lf 10537246853) (lf 138549404860494) (lf 10537246853) (lf 10537246853)) (node (lf 66524279136281) (lf 138550545711200) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443613413) (lf 6936723446222775697420) (lf 16443613413) (lf 16443613413)) (lf 3391773)) (node (node (lf 48930482233365) (lf 138550545711120) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564855) (lf 1135043453861691488) (lf 1564855) (lf 1564855)) (node (lf 70926084186217) (lf 801734196724121642) (lf 70926084186217) (lf 70926084186217)) (lf 3490127)) (node (node (lf 1826971) (lf 1116992771199516696) (lf 1826971) (lf 1826971)) (node (lf 1728595) (lf 1004423674591936554) (lf 1728595) (lf 1728595)) (node (lf 66528306077785) (lf 111056580591684) (lf 66528306077785) (lf 66528306077785)) (lf 136350381572163))) (node (node (node (lf 172037) (lf 102266662314042) (lf 172037) (lf 172037)) (node (lf 1378164162030886930) (lf 1135006073821823022) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 16980353181) (lf 8117315064743311228936) (lf 16980353181) (lf 16980353181)) (lf 2023615)) (node (node (lf 9346855575561) (lf 136350381572192) (lf 9346855575561) (lf 9346855575561)) (node (lf 33539064422427) (lf 1135007169977909302) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577781927) (lf 990868890010025996) (lf 16577781927) (lf 16577781927)) (lf 3162411)) (node (node (lf 10537361547) (lf 117654187327504) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 1004418174752014344) (lf 614467) (lf 614467)) (node (lf 16443662515) (lf 891810587452407858) (lf 16443662515) (lf 16443662515)) (lf 3408225)) (node (node (lf 12953329821) (lf 7516831768) (lf 12953329821) (lf 12953329821)) (node (lf 16443482261) (lf 1004418177973239864) (lf 16443482261) (lf 16443482261)) (lf 141303956185273) (lf 119857706909712))) (node (node (node (lf 11208302727) (lf 100066497790006) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447573) (lf 864791196093382710) (lf 103916265447573) (lf 103916265447573)) (node (lf 876647) (lf 828737102790721544) (lf 876647) (lf 876647)) (lf 141304157634752)) (node (node (lf 14161191059) (lf 6442647568) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311931) (lf 1135012667535769664) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181262891) (lf 6789167522324991524902) (lf 7181262891) (lf 7181262891)) (lf 3359035)) (node (node (lf 51131384569869) (lf 85767141687320) (lf 51131384569869) (lf 51131384569869)) (node (lf 15503909063) (lf 1004400583371014164) (lf 15503909063) (lf 15503909063)) (node (lf 16980549875) (lf 8560136028093227171896) (lf 16980549875) (lf 16980549875)) (lf 3375473)) (node (node (lf 466983) (lf 138546787516440) (lf 466983) (lf 466983)) (node (lf 1108007568553951430) (lf 115454224400447) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846315739) (lf 105564055535640))) (node (node (node (lf 5033271307) (lf 963875884313002048) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669479) (lf 1116998272784728128) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990851) (lf 74772696825864) (lf 1990851) (lf 1990851)) (lf 3440913)) (node (node (lf 12147925139) (lf 95662746484752) (lf 12147925139) (lf 12147925139)) (node (lf 106115557138589) (lf 117654187327566) (lf 106115557138589) (lf 106115557138589)) (node (lf 16980484331) (lf 846767993974652966) (lf 16980484331) (lf 16980484331)) (lf 3227973)) (node (node (lf 8117414157133615939724) (lf 102266661453848) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14698504331) (lf 105014501081126) (lf 14698504331) (lf 14698504331)) (node (lf 7986896951) (lf 891816085010546748) (lf 7986896951) (lf 7986896951)) (lf 3449251)) (node (node (lf 12550791339) (lf 9150404801462079504412) (lf 12550791339) (lf 12550791339)) (node (lf 51133398278171) (lf 122609103208522) (lf 51133398278171) (lf 51133398278171)) (lf 139105067245789) (lf 138551552344088))))) (node (node (node (node (node (lf 155653) (lf 878307490923020316) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 864776895597117468) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510733439179) (lf 122609640079442) (lf 121510733439179) (lf 121510733439179)) (lf 9445872513900345131228)) (node (node (lf 13624500363) (lf 107215269527616) (lf 13624500363) (lf 13624500363)) (node (lf 7010591510958326464662) (lf 136351522422862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852597349) (lf 909801897425715208) (lf 7852597349) (lf 7852597349)) (lf 3178773)) (node (node (lf 1237015) (lf 1116988373152940048) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 136347495825486) (lf 12685058205) (lf 12685058205)) (node (lf 2072813) (lf 909818389160558630) (lf 2072813) (lf 2072813)) (lf 3211591)) (node (node (lf 221199) (lf 12080381976) (lf 221199) (lf 221199)) (node (lf 1663117) (lf 122606687289382) (lf 1663117) (lf 1663117)) (node (lf 16712130791) (lf 1044938474622844988) (lf 16712130791) (lf 16712130791)) (lf 3375485))) (node (node (node (lf 1335443) (lf 963865988708352046) (lf 1335443) (lf 1335443)) (node (lf 11745419407) (lf 1116978477548830748) (lf 11745419407) (lf 11745419407)) (node (lf 1567305453124927516) (lf 6124949611188743929864) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 2105595)) (node (node (lf 1140973575) (lf 117660831318102) (lf 1140973575) (lf 1140973575)) (node (lf 106115288719541) (lf 864791189248278582) (lf 106115288719541) (lf 106115288719541)) (node (lf 7449927751) (lf 765688907030675468) (lf 7449927751) (lf 7449927751)) (lf 3440927)) (node (node (lf 84626873552489231146975240) (lf 864793387331960848) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 96718788228421268288241696) (lf 1004379691844468744) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1657395039200706664) (lf 846770192997908522) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3424599)) (node (node (lf 1318945) (lf 1116994970222805016) (lf 1318945) (lf 1318945)) (node (lf 12470512451469747699730) (lf 1004411580500721714) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950943288) (lf 120952453791812) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 12080930832))) (node (node (node (lf 10000375941) (lf 12080930912) (lf 10000375941) (lf 10000375941)) (node (lf 6863008549520194945170) (lf 864786791201767470) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778319) (lf 6936741458422261956616) (lf 778319) (lf 778319)) (lf 8658067553)) (node (node (lf 1224996691971768328) (lf 136352529055856) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138001394393267) (lf 9150449853951027707962) (lf 138001394393267) (lf 138001394393267)) (node (lf 7584161893) (lf 801722102096216084) (lf 7584161893) (lf 7584161893)) (lf 3359023)) (node (node (lf 12550627467) (lf 1135026961187029008) (lf 12550627467) (lf 12550627467)) (node (lf 178127595151426) (lf 1062972116733624328) (lf 178127595151426) (lf 178127595151426)) (node (lf 16309182643) (lf 1044932977064706098) (lf 16309182643) (lf 16309182643)) (lf 3539297)) (node (node (lf 19596607492) (lf 117655261069336) (lf 19596607492) (lf 19596607492)) (node (lf 16376365204) (lf 1099000916973879352) (lf 16376365204) (lf 16376365204)) (lf 1153058410315186360) (lf 136350381572112))) (node (node (node (lf 13356032135) (lf 864793393975787578) (lf 13356032135) (lf 13356032135)) (node (lf 1098981675520925874) (lf 1135007173736103990) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1925349) (lf 8117396129536604045320) (lf 1925349) (lf 1925349)) (lf 3285391)) (node (node (lf 14161436819) (lf 98966515712016) (lf 14161436819) (lf 14161436819)) (node (lf 1423205656265465884) (lf 9298122889031309770816) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16040943787) (lf 801731997700866086) (lf 16040943787) (lf 16040943787)) (lf 3277117)) (node (node (lf 103914386186389) (lf 1116978477548142616) (lf 103914386186389) (lf 103914386186389)) (node (lf 15637995657) (lf 1004413777510744084) (lf 15637995657) (lf 15637995657)) (node (lf 16712114405) (lf 945857082321043512) (lf 16712114405) (lf 16712114405)) (lf 3539313)) (node (node (lf 7046750217) (lf 819754098697355292) (lf 7046750217) (lf 7046750217)) (node (lf 66526963769431) (lf 127556167467076) (lf 66526963769431) (lf 66526963769431)) (lf 9298289549712696230074) (lf 117660831105048)))) (node (node (node (node (lf 9518817189505810874372) (lf 981891931620196380) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1548429) (lf 864776897878818844) (lf 1548429) (lf 1548429)) (node (lf 120410684874907) (lf 1098993765584617535) (lf 120410684874907) (lf 120410684874907)) (lf 9335178535360133824700)) (node (node (lf 1206973497100812292) (lf 117660831105102) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653868811560468630) (lf 1117010367412633686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 1098953083654438920) (lf 7315693637) (lf 7315693637)) (lf 3326229)) (node (node (lf 12282159251) (lf 105565196386320) (lf 12282159251) (lf 12282159251)) (node (lf 9298023808194401697948) (lf 117655261151318) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7584211023) (lf 1044926379994939430) (lf 7584211023) (lf 7584211023)) (lf 3162443)) (node (node (lf 1319067) (lf 837769590141796376) (lf 1319067) (lf 1319067)) (node (lf 1941645) (lf 1099000915765919782) (lf 1941645) (lf 1941645)) (node (lf 16577880247) (lf 8707809062073997606972) (lf 16577880247) (lf 16577880247)) (lf 3539325))) (node (node (node (lf 872488965) (lf 107214061436974) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 837768498414829614) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853149) (lf 6936642379230459625480) (lf 14832853149) (lf 14832853149)) (lf 2105535)) (node (node (lf 5301723147) (lf 1135024766928781398) (lf 5301723147) (lf 5301723147)) (node (lf 105565532897460) (lf 9298023804341949300790) (lf 105565532897460) (lf 105565532897460)) (node (lf 16040927463) (lf 828739301813977100) (lf 16040927463) (lf 16040927463)) (lf 3178789)) (node (node (lf 84628054252200188107194376) (lf 981890277923356688) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 141300197728441) (lf 1004400582565707784) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986896979) (lf 93464394498090) (lf 7986896979) (lf 7986896979)) (lf 3293529)) (node (node (lf 6509830173) (lf 981890277923356696) (lf 6509830173) (lf 6509830173)) (node (lf 14430134419) (lf 1004423675128807474) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955257345633878072) (lf 1062977062656868420) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 105564055535632))) (node (node (node (lf 2617319431) (lf 138550546030716) (lf 2617319431) (lf 2617319431)) (node (lf 8929061901273685835922) (lf 963865984212058158) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555800609) (lf 8707628889501600137224) (lf 53332555800609) (lf 53332555800609)) (lf 8658034753)) (node (node (lf 5570207763) (lf 95660598820880) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 1135009369001164858) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16712016101) (lf 846758098370002964) (lf 16712016101) (lf 16712016101)) (lf 3522863)) (node (node (lf 1286173) (lf 136347495825424) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 1004403881369075724) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13724936103172250681444) (lf 8560235103986494619698) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539303)) (node (node (lf 127005875364007) (lf 119854284357656) (lf 127005875364007) (lf 127005875364007)) (node (lf 48934106587159) (lf 1004418178241675324) (lf 48934106587159) (lf 48934106587159)) (lf 8389615675) (lf 95668450738200))) (node (node (node (lf 1140924421) (lf 107214866743354) (lf 1140924421) (lf 1140924421)) (node (lf 1499191) (lf 1116994974249844794) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 846751501300236296) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 10182728842672787832836) (lf 85768349646864) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 139101174472891) (lf 9298140903429819285568) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224444023324234301610) (lf 828753595465138214) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440961)) (node (node (lf 121506840682645) (lf 963865983540641816) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979639883) (lf 1044957719029415956) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980549813) (lf 1062950674377506872) (lf 16980549813) (lf 16980549813)) (lf 3309941)) (node (node (lf 1333122668064718856) (lf 981883685282988060) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1549304248956297302) (lf 1004413780866187334) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 68727329366077) (lf 13087014936)))) (node (node (node (node (lf 1335429) (lf 1116982328255512604) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 85769423798300) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 129757338239064) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056879)) (node (node (lf 10537246859) (lf 10939662414) (lf 10537246859) (lf 10537246859)) (node (lf 66524816023607) (lf 1117012566435889242) (lf 66524816023607) (lf 66524816023607)) (node (lf 827461) (lf 666609715228344332) (lf 827461) (lf 827461)) (lf 3490073)) (node (node (lf 14429905047) (lf 12080381968) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 1117012562409160794) (lf 516143) (lf 516143)) (node (lf 16040943791) (lf 8560280133385698639910) (lf 16040943791) (lf 16040943791)) (lf 3342667)) (node (node (lf 1269911) (lf 981884780365135896) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339946054) (lf 1004413778987139114) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9150697582724241866934) (lf 108857557303364) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3473791))) (node (node (node (lf 1409392645) (lf 1116999921649516590) (lf 1409392645) (lf 1409392645)) (node (lf 32439284424723) (lf 98967724228654) (lf 32439284424723) (lf 32439284424723)) (node (lf 2072797) (lf 6936723444023752441864) (lf 2072797) (lf 2072797)) (lf 2056383)) (node (node (lf 11745222795) (lf 1135026965952036954) (lf 11745222795) (lf 11745222795)) (node (lf 136352328261812) (lf 1116992771199860790) (lf 136352328261812) (lf 136352328261812)) (node (lf 16040911047) (lf 909804095509397516) (lf 16040911047) (lf 16040911047)) (lf 3309861)) (node (node (lf 6107127827) (lf 1135012667535654928) (lf 6107127827) (lf 6107127827)) (node (lf 1597507) (lf 122604673859592) (lf 1597507) (lf 1597507)) (node (lf 16577896691) (lf 7305739413381651562546) (lf 16577896691) (lf 16577896691)) (lf 3277149)) (node (node (lf 4362346513) (lf 1135012667535654936) (lf 4362346513) (lf 4362346513)) (node (lf 16443482323) (lf 122607895085112) (lf 16443482323) (lf 16443482323)) (node (lf 141303956283625) (lf 990900775847395398) (lf 141303956283625) (lf 141303956283625)) (lf 13086867472))) (node (node (node (lf 4765048839) (lf 981884785264377910) (lf 4765048839) (lf 4765048839)) (node (lf 103915996995733) (lf 1116988373153349678) (lf 103915996995733) (lf 103915996995733)) (node (lf 12987084341976450662432) (lf 7748434226463977652232) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 17249050873)) (node (node (lf 10134659219) (lf 105557411430416) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 105559559356480) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742763) (lf 945837291111743508) (lf 7315742763) (lf 7315742763)) (lf 3359031)) (node (node (lf 33537050976269) (lf 819740897712504856) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 1044957718492545036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1675407239156768868) (lf 7748479288848530505784) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3309933)) (node (node (lf 1035927981531652258) (lf 136347495694360) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 103367511432038939215052822) (lf 1099000917242314812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16980599019) (lf 100066497314840))) (node (node (node (lf 1138699) (lf 105564055650368) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 981890283963367488) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990891) (lf 9002857859474782650376) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 1243008891726479364) (lf 98967723819024) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16980091067) (lf 1116998268758130752) (lf 16980091067) (lf 16980091067)) (node (lf 13429788193594314408036) (lf 8560118003799113007142) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 1116988373152940056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328519691862294538) (lf 801731999512805414) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147479) (lf 8707854095871248138296) (lf 8121147479) (lf 8121147479)) (lf 3375481)) (node (node (lf 1342130966160039946) (lf 1135006072613863452) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1794139) (lf 1062972120894373958) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700) (lf 136350381572120)))) (node (node (node (node (lf 1335431) (lf 819750800632234030) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594819598) (lf 9150566931048665137180) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725987057755) (lf 1062977070374420584) (lf 68725987057755) (lf 68725987057755)) (lf 1007679)) (node (node (lf 1155205) (lf 138551552344142) (lf 1155205) (lf 1155205)) (node (lf 4362543129) (lf 136351522422896) (lf 4362543129) (lf 4362543129)) (node (lf 134156258181349) (lf 747674508521160716) (lf 134156258181349) (lf 134156258181349)) (lf 3490077)) (node (node (lf 31337759285257) (lf 864791188308672528) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 1135043453861691504) (lf 1564847) (lf 1564847)) (node (lf 13577380161132323242088) (lf 8560090984400371990570) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539279)) (node (node (lf 1237135) (lf 1135007169977434136) (lf 1237135) (lf 1237135)) (node (lf 50033618214931) (lf 1062972119015325738) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306077753) (lf 1044946171204288580) (lf 66528306077753) (lf 66528306077753)) (lf 10938941456))) (node (node (node (lf 4630683653) (lf 105565197197376) (lf 4630683653) (lf 4630683653)) (node (lf 102816619602099) (lf 6863008546213539004462) (lf 102816619602099) (lf 102816619602099)) (node (lf 1826911) (lf 8560036922513145774088) (lf 1826911) (lf 1826911)) (lf 9445859000902036996286)) (node (node (lf 10035172900632860393480) (lf 136352529055840) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 67624059232299) (lf 9298276005921082507318) (lf 67624059232299) (lf 67624059232299)) (node (lf 15503777959) (lf 1044912086343778316) (lf 15503777959) (lf 15503777959)) (lf 3244331)) (node (node (lf 12550643867) (lf 117655261069328) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 122604674023432) (lf 680003) (lf 680003)) (node (lf 16577880275) (lf 909824986230325298) (lf 16577880275) (lf 16577880275)) (lf 3440993)) (node (node (lf 12886220956) (lf 136347495546904) (lf 12886220956) (lf 12886220956)) (node (lf 16376365266) (lf 105015709204536) (lf 16376365266) (lf 16376365266)) (lf 1153058410315284712) (lf 10939531280))) (node (node (node (lf 13355786375) (lf 107214598438966) (lf 13355786375) (lf 13355786375)) (node (lf 134702859493557) (lf 963870387895713846) (lf 134702859493557) (lf 134702859493557)) (node (lf 942183) (lf 7305739390291907379208) (lf 942183) (lf 942183)) (lf 3162371)) (node (node (lf 12013723795) (lf 7516389392) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 8043744292016778559552) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040960235) (lf 765703200681836582) (lf 16040960235) (lf 16040960235)) (lf 3391803)) (node (node (lf 85835946946058649289785356) (lf 963856087935844376) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14430036103) (lf 1004403881905946644) (lf 14430036103) (lf 14430036103)) (node (lf 139104664576181) (lf 8707709980683172020280) (lf 139104664576181) (lf 139104664576181)) (lf 3441009)) (node (node (lf 319497) (lf 1135043453861691416) (lf 319497) (lf 319497)) (node (lf 999917328870719638) (lf 122609640030276) (lf 999917328870719638) (lf 999917328870719638)) (lf 16846315707) (lf 107215269134360))) (node (node (node (lf 5033517067) (lf 981891934036115520) (lf 5033517067) (lf 5033517067)) (node (lf 135802102669463) (lf 1135012671294242880) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990819) (lf 990866690986770440) (lf 1990819) (lf 1990819)) (lf 3457297)) (node (node (lf 10537312389) (lf 963865983540641808) (lf 10537312389) (lf 10537312389)) (node (lf 139101174472885) (lf 1117010363385823310) (lf 139101174472885) (lf 139101174472885)) (node (lf 16980484331) (lf 8117414160427787976742) (lf 16980484331) (lf 16980484331)) (lf 3260741)) (node (node (lf 8117414155484147122316) (lf 105565196386328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129207314768011) (lf 122606687125542) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986798647) (lf 909830483788464188) (lf 7986798647) (lf 7986798647)) (lf 3506553)) (node (node (lf 11745452171) (lf 837755299040804892) (lf 11745452171) (lf 11745452171)) (node (lf 50033349713947) (lf 1004423676739420234) (lf 50033349713947) (lf 50033349713947)) (lf 139105067245757) (lf 783715955829489692))))) (node (node (node (node (node (lf 90119) (lf 89620667285532) (lf 90119) (lf 90119)) (node (lf 1548459) (lf 7896071240443822080028) (lf 1548459) (lf 1548459)) (node (lf 138003542139091) (lf 1004423677276291154) (lf 138003542139091) (lf 138003542139091)) (lf 9445872513900345131196)) (node (node (lf 7453250302387237781643) (lf 1116998271643877440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925158) (lf 138550545711182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258181) (lf 945830694444744712) (lf 7047258181) (lf 7047258181)) (lf 3195157)) (node (node (lf 3691192343) (lf 1135002771930857488) (lf 3691192343) (lf 3691192343)) (node (lf 16980091061) (lf 981902374027870294) (lf 16980091061) (lf 16980091061)) (node (lf 1957999) (lf 945847186716393510) (lf 1957999) (lf 1957999)) (lf 3227975)) (node (node (lf 188431) (lf 12080513048) (lf 188431) (lf 188431)) (node (lf 15906463885) (lf 1004423674323501094) (lf 15906463885) (lf 15906463885)) (node (lf 16712130775) (lf 7453376421863937851452) (lf 16712130775) (lf 16712130775)) (lf 3391869))) (node (node (node (lf 1597587) (lf 963877534318641198) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 1134992876326748188) (lf 16040452263) (lf 16040452263)) (node (lf 1567320846489067548) (lf 6789032397843495747592) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 2105591)) (node (node (lf 3154255887) (lf 1117010366271782998) (lf 3154255887) (lf 3154255887)) (node (lf 136901614297269) (lf 864791190456238134) (lf 136901614297269) (lf 136901614297269)) (node (lf 7986798663) (lf 801717704049704972) (lf 7986798663) (lf 7986798663)) (lf 3473695)) (node (node (lf 84628054144109948558278664) (lf 1135009369000722448) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11806492703664705601568) (lf 1004384089891045384) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990771) (lf 7453331375972059414570) (lf 1990771) (lf 1990771)) (lf 3178841)) (node (node (lf 2214830105) (lf 1135009369000722456) (lf 2214830105) (lf 2214830105)) (node (lf 12470512453668770955282) (lf 1004413779524010034) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950812216) (lf 127550328864836) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 12080144400))) (node (node (node (lf 81373256810629) (lf 13087703136) (lf 81373256810629) (lf 81373256810629)) (node (lf 8929061901273753084066) (lf 9150449847353957941294) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1827035) (lf 765686708007419912) (lf 1827035) (lf 1827035)) (lf 8658067521)) (node (node (lf 1204243) (lf 138549404860528) (lf 1204243) (lf 1204243)) (node (lf 138001260109995) (lf 9298140900131284402234) (lf 138001260109995) (lf 138001260109995)) (node (lf 8121098345) (lf 7305712375291212873748) (lf 8121098345) (lf 8121098345)) (lf 3408175)) (node (node (lf 14698111115) (lf 7516979216) (lf 14698111115) (lf 14698111115)) (node (lf 178125514752004) (lf 1099000913752653832) (lf 178125514752004) (lf 178125514752004)) (node (lf 9224480056519836713138) (lf 1062947375842623538) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3162467)) (node (node (lf 1368103) (lf 1117010363385823256) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 122608163520572) (lf 1761367) (lf 1761367)) (lf 1153058410180968632) (lf 138549404860432))) (node (node (node (lf 7305658333200028598407) (lf 102265520767034) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098979476296319124) (lf 864793395116638266) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1990885) (lf 8560117987306438590472) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 837755296490422288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557187765) (lf 981890278326222912) (lf 106115557187765) (lf 106115557187765)) (node (lf 16846250187) (lf 7453286337776762372134) (lf 16846250187) (lf 16846250187)) (lf 3350935)) (node (node (lf 121506572230805) (lf 1134992876326060056) (lf 121506572230805) (lf 121506572230805)) (node (lf 1908873) (lf 1004418175557320724) (lf 1908873) (lf 1908873)) (node (lf 136905641205941) (lf 101160975892536) (lf 136905641205941) (lf 136905641205941)) (lf 3178869)) (node (node (lf 466953) (lf 837768497206870044) (lf 466953) (lf 466953)) (node (lf 53332287348761) (lf 127558314950724) (lf 53332287348761) (lf 53332287348761)) (lf 2072701) (lf 119857706909720)))) (node (node (node (node (lf 1106053) (lf 89620667432988) (lf 1106053) (lf 1106053)) (node (lf 1941693) (lf 9150449837458353291292) (lf 1941693) (lf 1941693)) (node (lf 138003407855771) (lf 1099000918718709842) (lf 138003407855771) (lf 138003407855771)) (lf 9445872510601273245884)) (node (node (lf 1206980094371930122) (lf 119859854393422) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1515577) (lf 1135024765922148438) (lf 1515577) (lf 1515577)) (node (lf 893029) (lf 8560280116893024223240) (lf 893029) (lf 893029)) (lf 3375385)) (node (node (lf 14429642899) (lf 12080234512) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 1135024762163822678) (lf 532543) (lf 532543)) (node (lf 7584210991) (lf 1062940778772856870) (lf 7584210991) (lf 7584210991)) (lf 3244363)) (node (node (lf 1319063) (lf 864791188308672536) (lf 1319063) (lf 1319063)) (node (lf 129757137682572) (lf 1004403883382341674) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577781975) (lf 9003056046445689634876) (lf 16577781975) (lf 16577781975)) (lf 3359103))) (node (node (node (lf 1409359877) (lf 95668451278894) (lf 1409359877) (lf 1409359877)) (node (lf 1581231) (lf 98967724081198) (lf 1581231) (lf 1581231)) (node (lf 16980353243) (lf 666607516205088776) (lf 16980353243) (lf 16980353243)) (lf 2056439)) (node (node (lf 3154239495) (lf 119859854442586) (lf 3154239495) (lf 3154239495)) (node (lf 1116998273120780468) (lf 1116992771199713334) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16577798375) (lf 846753700323491852) (lf 16577798375) (lf 16577798375)) (lf 3195173)) (node (node (lf 1269787) (lf 105559559241744) (lf 1269787) (lf 1269787)) (node (lf 12953526433) (lf 828737102455177224) (lf 12953526433) (lf 12953526433)) (node (lf 8255332435) (lf 1044928579018194986) (lf 8255332435) (lf 8255332435)) (lf 3359067)) (node (node (lf 2214797329) (lf 105559559241752) (lf 2214797329) (lf 2214797329)) (node (lf 16309248211) (lf 1044957721042681906) (lf 16309248211) (lf 16309248211)) (node (lf 136905775554793) (lf 1099005860212703300) (lf 136905775554793) (lf 136905775554793)) (lf 105557613084688))) (node (node (node (lf 4764803079) (lf 138551552802940) (lf 4764803079) (lf 4764803079)) (node (lf 103916265447603) (lf 9150548926545760272430) (lf 103916265447603) (lf 103916265447603)) (node (lf 12987084341976450695256) (lf 6789203534629336137736) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 8657969249)) (node (node (lf 5570256915) (lf 12079792144) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029098) (lf 9298276008120105762874) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136355080093924) (lf 7305757411287486660628) (lf 136355080093924) (lf 136355080093924)) (lf 3162419)) (node (node (lf 15944730714125) (lf 138546787516432) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 122604942295052) (lf 1630279) (lf 1630279)) (node (lf 1675407239156768882) (lf 846777889579302968) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3211625)) (node (node (lf 127005338427527) (lf 1117012562409111576) (lf 127005338427527) (lf 127005338427527)) (node (lf 65426915254343) (lf 122608163684412) (lf 65426915254343) (lf 65426915254343)) (lf 8255332443) (lf 107214061027352))) (node (node (node (lf 1677795333) (lf 102265521045562) (lf 1677795333) (lf 1677795333)) (node (lf 31339772796967) (lf 1135009372759359546) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 846751502642413576) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 10182728842672787832836) (lf 85769423388688) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685107381) (lf 105560633245760) (lf 12685107381) (lf 12685107381)) (node (lf 1941613) (lf 7305739406784581795878) (lf 1941613) (lf 1941613)) (lf 3473729)) (node (node (lf 121508719763613) (lf 981880382318559256) (lf 121508719763613) (lf 121508719763613)) (node (lf 50033081278475) (lf 1062972117538930708) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443547829) (lf 1098979471933341752) (lf 16443547829) (lf 16443547829)) (lf 3342709)) (node (node (lf 1400875) (lf 98966516269084) (lf 1400875) (lf 1400875)) (node (lf 1549291054346977304) (lf 122608834773062) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 68727329235005) (lf 10939662360)))) (node (node (node (node (lf 1597573) (lf 1116999920441557020) (lf 1597573) (lf 1597573)) (node (lf 25841409253391) (lf 1116978477548552220) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956933029609626) (lf 134155384815704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056863)) (node (node (lf 1155211) (lf 136350381572174) (lf 1155211) (lf 1155211)) (node (lf 3825655833) (lf 12080513120) (lf 3825655833) (lf 3825655833)) (node (lf 15906709733) (lf 6567788564747913576460) (lf 15906709733) (lf 15906709733)) (lf 3522841)) (node (node (lf 963870385950048390) (lf 12080513040) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581247) (lf 136347495825504) (lf 1581247) (lf 1581247)) (node (lf 16040911023) (lf 8707908129171172032550) (lf 16040911023) (lf 16040911023)) (lf 3359055)) (node (node (lf 1269903) (lf 100062001020952) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339945998) (lf 1004418177033715754) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2039929) (lf 1098987168514752580) (lf 2039929) (lf 2039929)) (lf 3506559))) (node (node (node (lf 106501) (lf 1135002774548742190) (lf 106501) (lf 106501)) (node (lf 63225878470707) (lf 98967724359726) (lf 63225878470707) (lf 63225878470707)) (node (lf 1810589) (lf 747672309497905160) (lf 1810589) (lf 1810589)) (lf 2023663)) (node (node (lf 11745222791) (lf 10939662432) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 1135007169977778230) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 945832893065232396) (lf 16040911015) (lf 16040911015)) (lf 3326245)) (node (node (lf 6107389979) (lf 6443089936) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 1004411577682149384) (lf 565315) (lf 565315)) (node (lf 16846332147) (lf 8117396152626348228658) (lf 16846332147) (lf 16846332147)) (lf 3318163)) (node (node (lf 6509830161) (lf 117653516173336) (lf 6509830161) (lf 6509830161)) (node (lf 14832787605) (lf 1004411580903374904) (lf 14832787605) (lf 14832787605)) (node (lf 141303956283577) (lf 1062958370959065158) (lf 141303956283577) (lf 141303956283577)) (lf 117658683621392))) (node (node (node (lf 9597689991) (lf 100066497658934) (lf 9597689991) (lf 9597689991)) (node (lf 134702859460787) (lf 1116988373153480750) (lf 134702859460787) (lf 134702859460787)) (node (lf 876645) (lf 8560090965708674318344) (lf 876645) (lf 876645)) (lf 17249050817)) (node (node (lf 10403094675) (lf 117653515730960) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 105560633098304) (lf 1548349) (lf 1548349)) (node (lf 7449960523) (lf 990873288056537108) (lf 7449960523) (lf 7449960523)) (lf 3424567)) (node (node (lf 51129237020685) (lf 837755296490422296) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 1004393986301149204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104933028083) (lf 846777890921480248) (lf 139104933028083) (lf 139104933028083)) (lf 3342701)) (node (node (lf 1035923583015338118) (lf 138546787385368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804116164807) (lf 122608834625604) (lf 135804116164807) (lf 135804116164807)) (lf 16980599003) (lf 107214597963800))) (node (node (node (lf 1812045835) (lf 105558351306816) (lf 1812045835) (lf 1812045835)) (node (lf 135802102669491) (lf 105565196648512) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925315) (lf 909801896486141960) (lf 1925315) (lf 1925315)) (lf 3375377)) (node (node (lf 1243008891927830532) (lf 819750793317302288) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 139100906021021) (lf 1135012667536048192) (lf 139100906021021) (lf 139100906021021)) (node (lf 1639371844329750628) (lf 8707691956389057855526) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3178821)) (node (node (lf 8117288054694580748428) (lf 1135002771930857496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291233317385788735498) (lf 1004400584578973734) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 9003002001051137835064) (lf 8121147447) (lf 8121147447)) (lf 3408249)) (node (node (lf 1342130966965346314) (lf 819740900531290140) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 51133398278219) (lf 1099000917913403462) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672121417788) (lf 136352529055768)))) (node (node (node (node (lf 1597575) (lf 837765199141748782) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 85769423945756) (lf 11745452199) (lf 11745452199)) (node (lf 53332555816989) (lf 1099005867393450088) (lf 53332555816989) (lf 53332555816989)) (lf 974959)) (node (node (lf 1286285) (lf 981902379597906006) (lf 1286285) (lf 1286285)) (node (lf 8120705081) (lf 138550545711216) (lf 8120705081) (lf 8120705081)) (node (lf 1892455) (lf 747674509863337996) (lf 1892455) (lf 1892455)) (lf 3522845)) (node (node (lf 48929945329673) (lf 100062001020944) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 122605479125012) (lf 1581121) (lf 1581121)) (node (lf 1657386792662171752) (lf 6936804527508742930474) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162451)) (node (node (lf 1826967) (lf 864793387331960856) (lf 1826967) (lf 1826967)) (node (lf 63227757748243) (lf 1099000916034355242) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528305946681) (lf 115454627168324) (lf 66528305946681) (lf 66528305946681)) (lf 13086425104))) (node (node (node (lf 565253) (lf 117660831875158) (lf 565253) (lf 565253)) (node (lf 133602945179827) (lf 819750796135940142) (lf 133602945179827) (lf 133602945179827)) (node (lf 794719) (lf 8707610875103090622472) (lf 794719) (lf 794719)) (lf 2105473)) (node (node (lf 1224988445433233416) (lf 138549404860512) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 94905178124558541550665754) (lf 864793388271534138) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870068535266164902) (lf 891789697939456012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260715)) (node (node (lf 14698127515) (lf 1117010363385823248) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 1004423672310235144) (lf 1630403) (lf 1630403)) (node (lf 16577880243) (lf 945853783786160178) (lf 16577880243) (lf 16577880243)) (lf 3473761)) (node (node (lf 1368227) (lf 138546787237912) (lf 1368227) (lf 1368227)) (node (lf 14765670548) (lf 122607895248952) (lf 14765670548) (lf 14765670548)) (lf 9445854497302812360888) (lf 13087014928))) (node (node (node (lf 11208351879) (lf 1116992774085738550) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025301) (lf 981884786405228598) (lf 134702591025301) (lf 134702591025301)) (node (lf 942187) (lf 7453313342881852227592) (lf 942187) (lf 942187)) (lf 3187075)) (node (node (lf 14161207443) (lf 136347495104528) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311901) (lf 963875879816708160) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846266603) (lf 8560054953404329705510) (lf 16846266603) (lf 16846266603)) (lf 3506491)) (node (node (lf 85837127537679366701088780) (lf 981870486713761816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035945575395639430) (lf 1004406080929234964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443662517) (lf 9002857885863061717048) (lf 16443662517) (lf 16443662517)) (lf 3457393)) (node (node (lf 860199) (lf 810743600907665436) (lf 860199) (lf 860199)) (node (lf 1108007568553951382) (lf 5906137151) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846250203) (lf 10939383832))) (node (node (node (lf 11476787339) (lf 105564055797824) (lf 11476787339) (lf 11476787339)) (node (lf 100617327796375) (lf 117659824472142) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929278100447367282850) (lf 1044909887320522760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490065)) (node (node (lf 12147990677) (lf 981880382318559248) (lf 12147990677) (lf 12147990677)) (node (lf 12953559197) (lf 119853210615886) (lf 12953559197) (lf 12953559197)) (node (lf 1941739) (lf 8560136018197622521894) (lf 1941739) (lf 1941739)) (lf 3293509)) (node (node (lf 8117414157133615890572) (lf 12080234520) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1053962173196812426) (lf 1004411579695415334) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986667575) (lf 945859281344299068) (lf 7986667575) (lf 7986667575)) (lf 3539321)) (node (node (lf 15772016811) (lf 837755300114546716) (lf 15772016811) (lf 15772016811)) (node (lf 104575551798932480008470554) (lf 1044957722653294666) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 141304224719069) (lf 98966986522652))))))
set_option maxRecDepth 524288 in
private def p23641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b522c0c7590b011d2e3ac876a8e6b1d6439a472b8eb21caa372c7590dc91c3e3b8870e8dc71dc4371466f8ee219ba394c7830e5111863c084608cbb1e0432e471f8f021c7a311c7950c451d263c986228e8f1e5c31146ab8f1e188a2c0c7730b0112ae3a684aa88c31d1c23046a98e961182353c74908c1062e354818a8d4b1a9c0c546a18d56062a341c6a5031519ae350818a81a71a0c069400d8cd60032333c6670019198e331800c8cbb19740064ebf8916071215fc311057d0b0618882c08803110420043d388860f4a1eac44307a90e562228394873311141cc437186760dc21bac33b06e90e9e19e83a688a310fc228444f887e113a74cc3191d3137a62238de89cf70c5c73d4e83837e3a0a73ec3191cf938e625e8e389d7b06dc7274e198ca6386272fc4db1cbd38ee2a28e3a9c47123c7034df9838637e270ac3111c29171e19c85c69b97111c71144338866372a116c31d04591046223841086ff0d041bf4dc583863712143c31b050d0a2e18d828a851b0c6c14642d586320b52167c319059d0b3618c82cc83b306fc0ec41d5837e0752122c1c3048909260e1824887670d0c1d941d3837e074a1f1c44907c50f8622483e087bf11241ef428586360a12144c31b051109360e1824c848f070c123424b8386092a102c1c104090d7e19f835e87b711241ed43dd88920f72199c317066510662238418882b111c20a4413888e104a20bc447082d02de19f80b69beb11246fa417f838605fa6f3c1bf1bcd3aee0218e8502053ae639e86918ef61a4275bcdc703b212cc1b446a38d46062a75ac03d1c013ace72c8e009d6303341a54eaf8932133c756c46f0ae11ae63bd86b88daf1dec36b4eab83f60b32754c5511c021bfc3b64ea781960d2a752c68b0ed93a8e02d806506d102de03284bd06bd02d605b80b50051007e238801f03ad3a8614e829112a93a7e0d582d91d3b04c40b04e9b835a1d140b0869f8dea1a7a74cc5d9059d115621f84549d2f1cf43bcc77b0ef1263e1518299053e263a74ac05b1d27010c0394e898c4e18bc302434b866e00f40798e5906952aae5558e889d230d0c1e14e8f8892163c1ad83e09d1b12cc26742d186320b42745c05b00e51b0e37386c295570a7414b8aaa9d13266c14889b29d0f005c00f80729d0b006c0394e8380b60762740c4bb096e18f273fc1fb059d39f62ec82d09cf7195c1994e798fc20a7443c4e77837e12cc0ea4de1814e0c4c287864f1c4a148c362cde10d8939d6053821c85a70c641694e73863217641694e71827a05ea737c5170a2a11fa736c3c907e139ae03c81f69cd30d7c1b44e678c5e18942e24e658c8617d2731c0390699398618c85370a760b3a72fc07d03ed397629c83be869b12341a6465f891a135419b80790072197a37fc7370dfd37c66f880f28d171cdc3454e5b893618042b84e598e021a36373868c9caf11b423785e49b8f12f46e34e558cae182a729c50f062a029c10d4e518c8e0c92727c43f0c9e114a704c48b1c11393624784d500f2381c0fa8e4b9bba1ab2724c52b019603cc11c86cf0d09391e2e986550c79391619f844906bd390e2d985bb0c79390603e81f48d9f1e043674e3f83ce07746764e3d8926123c6d84e3b81ca0eca138c31304e138661878e18869300cc1a44061867e01841af4e3984ea371a71bc6e91c6b1e443624e338e761a6e3c4869a8eeb0fac3ba4e178aee385a718c64f087e14341cc8e2f8a46378438b45d38baa174c23f4e2d89c614620ebc1bf03ad371e0df8dc69c5712642b084ce9c5312642dc84ce9c4f143c2914e258a1e072410e4e238bb60ebc20a4e218616183270fc43f037238642298e1d8de21d063a187409c370c4c1488e1983720ca270bc3130392143c10e818704e538562e88137057d384e22383190bc618f2708c5610c1105fe2a280e5049105f60be818d02fd383e06580f48b8f12a402a83588b87171c31385c29c1b1d4c3584e0b8bd613e21a2c337068938262f684f89c0f00dc0e24e059c0219a637f86690d6a380e01f81c49c030cdc1a64dff869213e46fec6fb0ea71dc43a94dfb83be33c2240cdfd1ace00fc24046bb9bf61aea6fec6b50cd21bfc6b3803f1bf91996332876b0aa5197e0fb86bb0cbe1bdc1a64481890207126fec33709020d32386c70d1bf71e0437b4df98a86178c1254df7892607126fac593022a0f7a6f9c1c501ea37c635986898eb21a226f7c70d0f0219b26f6c5af0b6a18f26f5c15701251df60848575025616ac34a87430ef91dd618981070aee09cc2d586d50f221dd26f4c5d70829379e259827900c607626f2c0d70205183e26984f881af035c06a81a28c1b1834312860e9b87070c12c8dc29bab375435d4de38c46148c3c78de18f221d6a6efc7810e191c0e32f87029bbb1e0435d4ddb86560ad26ebc4d51bad376626a81f49a5713542698d2a8e471994391474f89420d5a330c6610e9d1c1633087049baf1d4427c46d18da21b026eac7810ea11c4e32185228da319a438946bd8da21dc435e4dd3818a374639f867d8ec219f26e7c10f022600a26e6c111021a00a26e5c5d7027e10526e4c0a70185371e03281d8864f0c3c1934dc584a203641244dc381b214ec1244dc1831e06540bd4dbf8322065c0bd4dbd84ea0aba1a3c337068d308e018803b006e308a6ddc1b90649) (q (ReplayFast.packedGroup 6 0x4c47a4471d8d421c7236fced701851b7634e86de8d8f385436e86c69e931a443414f4786221b6c33582bf020a08cc1444f458d161b027a1c3a91be93d060468f3f8cea1c0231ac6350c153cf62f0820305a53cde18c8f368d4f010c35380289e5b010c78bc6a700e533f663881dd19f93c3637381330b96062c1e684009e1310d472a4efb8e621cea75ccef51c3139460d78df980e2030a550c69d0de12a7605480c0858304c41604a998a1e38943628520827304e409d802885830b741604a7b827e05ea51cc67d0d4927ce78b80c2923304e407c8178825b115475c812c8f072a6454e8783154228e41178a7b0c9e24640db89f31df6027c282843b042607f40ff8f0906521bc438d8df9027e175c7864df986fe0e3a51cca3904612a56313862f0c152a3633a8756947328e43c18aa115322a743278919036e27cc77d81bb0cae3c9475e841b0bab027c2828e7102f6182c09d85d514db0814109478395322a743278919036e27cc77d809f1ca208bc53d8f2d02fa2a3416d8a6d027a1e0c0fd80d905a626246fc829d152a10743c34f2d845e29ec20d8f2c9ca32a7448c8a390462193c0db81bb1ca23c9475e4f3b8b1618f279cc513072d3cde2ee82d10a7f14fc31e4f358a26086a799c1bb1ce11abe33086ae951b3aac7798a8d1e631bc4797c74108a93cae27482049e0717841694a8d9df6106c6e08e51083a063454a898907ce2a34739c3a9082a18bc1ef4e519df6106c20e8e5102f5386e053850f1c35384616f8f028ea30b743a84a85814e03024f9c9f312322a647958aa11df62a743278e1114f608c454282d914da07ec7398149152a107c796cf090f0d3ade31b822c9c232a7448c8f2b1542195c70885051d6d384632781a908a63c947084f2b835219147948a9d1e163c947088a7a9e53108c793c64508a53c9639f87590cfa1ce471a80a70a1e389c3c081e501853c2e16f8f0a9d6f3bec20d841f0c16175c54a4a8592322a7454c865303523aac77c841b0de21bbc38d8759150a022475b42c18b9a0b022fbc3270bee3c8e3a686ea9d6f3adc3c64f2183723aaa78fcee10a412a1648c8a9d1532193c542850d01520e5c2908f1d86d613bc1c74f1b88aa3ae4095409b813603f40bb4f1986d60e5a78bc6910cf53c566e884549e2738d433b4f119b9a0a2a787c0b307313c2e0d58f0a8f2f178c20c43d58afe042c1ea47518b9a04c418884230c8a06b421f87390e761b6c34d874d05820afc0b081630bee17d43cb807909aa14ac06584f70ea23774367846103ea08e42be85110d553c3620b8a8506d63ba62868ee88f1b0c9c77a80c08d3f1a7c3c64f0b88463aaa784c29d13113c1e02d81d69d8f3b1c2294f058966075a781c647064d3bfe28683969dfb04cc21084038b96100a77dcefd06162a7416b89f31dfe29ec0d586511df61bc4377867f0eb224645428f018152143406181eb0a453bfe1808efd953a0b5c55086431dfa2a647808a7b03720c9c378871b1d56106c48c8643013e3bfc54284ef0152143477783969e030bfc77e4eff92322a140db80a90a1a14843b1867f018601c44c44efd953a2a8432182d713e62a6421181ad08a63aac39c873f14f638d43ac822f123228e42878e2703be1e0230ac1490bc6105a292c63707c1147e29286150a3d3bee0d58ef98ca20c9a77bc0c31deb19fc3784ef38ca60c9a778c0891ddf0dac1c74eed9c66058a775c64f1db6389a755c6531d553ba605483969dcf19f40614ee58eb2148a76fc6531dbd3b8e37987649dc33b6422a46958d2a1bc276fc29d0e653b7628685229db7114c76cc7410ec53b5e38b86769dab144c10e4ed389663a0a768c0c31d9f1a042914ecd8e461bf2765c5cb08013b2607a800b01213b1e2fb8ec58e9a1cea761cebd1d8337440614eb781522a1273fce7f06493aae1938e7f8de21d042294e758d861aa2728c13f15291a9e02b80590345199e33386a69c83125c2674dd39ba63af270fc18b0e8d386e06085210d031a043b24e17803201ca708c22f1471382e2488ea89bff125c7464deb88360f126e4c0a9018536ee21184508dc31b843a24aab81ca263e2a2824a8f2f17d424585f68f2b0cdc6ff4793837e3ada3c8c2991c2d1df61f4877c8f1f00d46f547898916382a3c3c30f1c3d1dd614d87748f070c647554781862a39d23bdc31d1cfd1dce4c78aaa8ee30c3c728434d866e0d321a4c33706911dae26d8e408e9f0ce43a74761807637da3afc6531c351d0e32a8e1086530c3c194421b862a086a1bbc33b06ed1cde0da8dc888a710fc229435586720d521acc33906b109ce1898272843b0c5410e437386760dca10cc31504311cce1878dba864b0c3c1924323861e0c8a190c30f06411bd601e8346874b0cf41d2435786720d5a1d0c33d07410e8e19e83a287ff11041ff44038882100a1cbc445072d1a8637a86a08de71bd437946e18dea1b82366c6f50d991a5e37a86968d031bd4340418b8e86062a34ec7430d391c6e3a1871a8dcf1d0c399467f8e8619fa34ac7430d290036373800c8d6f1b9c35b46758dce19d2333c7370ccd1cb639b872c8ce71cdc33947598ec21d7a38cc7610e311c963bd872481a71e24069474d8f121e1a398c7890e611b763c486dc8d571e44355466b8f2219aa397c7910e5d1c5e3c887168db71e4436d46d58f22) (ReplayFast.packedGroup 6 0xbc4319862b06121664311c56d0c1116662f3824f0c02096c5d78c1f16da032c2958493007603cc7528552861318cc315860b04ba1812178cc190c6618ac31c8447178226542df878d0c12260c18482fd13120bc44e7841f12c90bc660c8bc10c5618e44ca85bf0f1a18cc30289830c120c2417e898905e2307c59184470c961664311829f1359188e277843d083e256c4ab85d10c46258a4c4c9d5053e26ba4c1c9950c6618ac3c686090c0a18e42df8c1f1782306459189890b32261432584ef087a111c4c1897f083e254c17b897b130e1744311c50d0c451e3660c84471f4a30643158639132a16fc60f8bc120461e3480b89d48f1b111c4af8193033610747b289bf0c9603fc0bb817901120b5c17d88e1136a06dc054878ca047111c3158639132a16fc60f8bc1139e405e2cf8c12932b30642239017132a15b44afc95f2046272c21189d0a047107c21089d6932b405c5e08c190326066c4ca80ff02f126560cf8639088e0c2412b82fb0512408c4ca89ad052a15a44e75023888e408c4d78997052a15a44ea5023883a26d44ce82950ad23d9280bcc191382111c4c28983083a262c2b0898907ca304a4e0c449088e27044e190171832107c20e895d1392408c2b68980a04718cc31584490c120c244c0501797ce112480b8bc10c5618e460985c5138e167c60f83bb076a2db46048f75807a033479ac6f51eea1c02585c0b31e69286650c8449088e2c2a810c1ad203f19bc2294b0b9616107c50d4a198892111c20e84231431407639486f88ccf03342948666a037194428681b51dcb3b941944f098a0a3c2280cc64f1d7a19be76c85228cc719bc33143238ca20c8a80bc449138a11244e1864f136e143422389c1051e064c0cd85230ec61d943a0867f0de638644d5832b11ae3af454e841b083e02240bd895c9dcb3b943774f239e4617d25a4cb4916aa077c0f58b4b1d2a2c92702c0db07652d265a48b55007a121c702501587d22a22809c2890ee540461a18e3a855f0cac157500f8bc60524169500d85be0b744cf45f78c8e172c2fb500b89a63b362468ecc9ee714c42e6823a92bf257c7b98960a01324ec49f5007843e075a5bdc07b16f519c63448670a00b0e9400483589be705546f950038b361322800c07b01193ffe03d84d306e53ff613a81d89ff717643034f758d1a03ca6f8cdf11c451b8e2c98f7485c7071417186e30d613fe601b803118513fde100814505993fd6068823b1fc607127f9c45903893fae32984529c0712547014fe38d9e1ab27eac0d10a660e9a563c00b04751dfe379877e94072b1c564841f14053e5e32683289d9b38046fe84f697cb3b341d2460f8ea6183a3c4c4d50f112dee1fb83749683055c7da460f86ea0244210860e96672dec5998fe303d62d02599cb33168212240e28b4109121ad437f8e0096672dec7cb8031007e2cca5a0cb7b1f2e2d047ea8fea96833f545a08031038a3f5435a86ff06922f927f8c07b06e53eee15c8fba951b2a343074fef8be2383235dc6bb1c013fb66ee81f69fd7122424a8be48d071b5c3414fe981b209327c9cf930d8a1e027f3c31906360c740e9801b049a11bc0ea4fe580f202327f1cf9716653f86275808504093f7e26a84609fab3f545bd4f2f9e5e1b627e2c4851f893f76391870892770fa41f5893a927f24fc46f83e712913f5e316831b0c760c5c7eb4fdb888a02cc0c54fd991a20a5446a4fd785660ab42b485bc9f8b14ac7e24fd586360c7473b4e0d891e0714706860e96f72dec7e9c03f1f9d3f460188fcf892a38127e6c4891f9700fc7024fc980fa136c1ba4fc780f602427e2c59b0aa13f0e359874b0a993f062cb82b29f7f03942a2824c9f7b19943594fbb800600140fb86bd04753ee618e831704612aa657a829b15513ede29d824694df0b645374fb580f202427d9c2b91f63135473549f58cde1ac24f3c9e913ce0b6c4fa4faf89423eb602783589f5700fc1a34fa98a6603441d24fa7824203ca7d2c9851f47260c20e898a9f4315447cfc74b0d653e7629585509f37124c295876f8aa21dbc7ccc6b703893e5e18d831d1f2b016c0e94f938a1e14827c8c3110b9a1aaa7c7c1b50f193e361d883e28a7f150c29f4f3981663ce27acc1b701523d6422a4f8b836604a4348873d08a93e2632a85610b813b163228ec49deb3bd41944f878262173415f4f858b220a327c1c645083a114a54ec1b715393e060db8454821715fc08582729eff08cc2a482688c4714743ac86229efb1cf439f87790eb216ac30f851c96270fac1f38b129ef715dc14d85a49ddb3bb42284f7185363dc27bcc29b020e15dc1394edd898e3b727bbc50d0d553dd608a83e29e3706cc78d4f73883a259a7b8c1071ed5037e07180df03453dbe1f2895c9edb0ea41ed4f6b8c9606cc1f58f1a9ed30c6409e81a29ecf04fc1bc84169ecb277420e89ce9de706e47794e7d827a39f2794c0a903523ca46e8cdd101813d8e0fd82d29ec328e40604119836e10fc06186770cfa19ac39f811908a93d7e1d483de9ebb126c2b84f5b835a3ca236ec6dd02c13d661cb8f578e321cfa7aac09f05e639c27a9c0d904893d4608a83e09d8b114476285f49e9f02a40538a4a9d8f19147634f4b9e960ea431784149e9b0d0c1a084129e970ea420983df06f6373a7a4c73908a53b5e00d81029c2b))) (q (ReplayFast.packedGroup 6 0x18e412d832b0b7a0ad22cec0b103d22ee2024c0b1009201360f58b448093300402180491d26006c21b8102809301ec19d83b7181602c42ce8251176200dc30780d10d5a1974024804d1d262d12026c449009e01345fa80b7171516761db8c0b0162067c31c8bc30b3a098412c8bd305122ec424480370c1e03442998ff50d5a197415c86cf00922e7411c826f0df62e2a2cecbc3076e302c0588c21090a14a42ce8fa10c1d128e0068425076e00dc05884890946380438086b70c1d128e058848909462f645ee89bf17460cec299860f0d5a118426d8a3984162e42251c0b113120eec1058489006e183c35686b50dfe38045ec8beb17ba26fc5c8833b0a52136c2304425801a2d942128b61007202c42438e010dee0cec251838916de134c5918b5b13122d9c01c80b1090e380437b8ddf00f62dbc269837507fa128c38086751ffe0cec58f808d161200e405884871c021bdc6ef8fff07261c0433a870300f610f41ac804f00a602440d48a3901852c8e23085330a562d9c1da8b70884b02c45b18449016e2d5c1b181e5164d003600684250789128e22484a309422d5c05b8b628e3b1c742ce859b177d1c7660b85a317890e5e38e839688b7117c22d900496130e7457ec3530cb9273e05481b713973c5406149bf8892128c250871596fa02dc5eb46fb843e074a212c425001a02c431586390b7a1bec5ec871503be2df238acbeb17c2166c242833b089202dc5eb84a10e2a0fdc5ee8735137e149c23087670aa11c56224844716122c541f389ce8df7003421280b10e2a1bec2cd81df08922e1405b8b428df72bf437d471581621c5425184a113a11c560588c170072121c70086f71bbe300c38a8703066e1bec591834f08c2272c5c68b439d2a0da24e5c4470b8e01541f283e906da272a591c0b113a22fdc1b181e5168d2bf6243845d094612844e880391d5127462248b8d016e2fda37dc039090e0cdc37d8c031c021bdc6ef871508c2134c26d8c2104162e7a4dfc44906da260e580817995fa0f9c0bc47358892111c70247158892111c22f852716f6381460746fb8072121c70086fd0e961bec1de471181b2092a37dc4870892111c06d83b30a4e1542212c00d016211242238c1b090a10945f186fb180e0d0c71d8bad182214ac2cd8ea88df700341cd83bc884b00e45f1400d816200345b58b6500f610945b78b61090e00e470087010cea02440ad820f16bd183e2448e06884b01ec058848309a62d8401c8e010dee1c0437d8ddf0cea183a006c73501620ee44c189bf00f210946088c0717fa2f8c19e84db090e00e470086f70e02377438f89d114322eb40688533074a003423083c90092127c7228bf0884b02c41dc8983137e01e40cd86330c5618e43888bf917f62f6424380391c021bdc380871f0e2a117c5918ba70a76096450c82d31cb6171414781df08492c8e1dc8bf9067a2fec22480d1074a00341e48bed016e2e04026836316711c5638f8ddd067a01e44e88a19174e034429983a5001a11841e48049093e39145f6471189b6109c5ee83f716f61c5438886c30e463f545d189d11431109e2438039084e380250cc53b01b2096412549d1856e39aa4dfc44917222e545cb8b991736121c01c83f71c021bdc6ef871f16f6117c1d083c9172602dc0ef8b7293070224105838e8e6b02241c7466982b60242213c4890cd110965c08bb9174e09d46e140b197ce02c45aa80391f9d0e1e3808675012103b67da8f3f069902c660980b107163062058c0ed088e2c8c37b871f137e02c44e883b9008a30241e48b4317e6260c08140b1816226fc1f38b230dfa1cd4380868d08362f9c2248447029a1094213838716da0efc01e83431c76383c5d7438781da0ee40b88c0917a20fdc2f88bff070e30724dfcb230dee1c7c6ef80ed13a20ee40228c09137e2d0c081817114320e1c5ff83f707460e84005845f06e92d0e076819f0c56064c31c826104b2097c2b48bc10666404a4dfc0ed0772302406380d9137d286660e841b0c6618ac2248bd10c1617c4587809f14312c8e7d58be693a3111c20d83bf089203b429c83b3003602c45b6811f16862706020807280ab01542548356937f2ebc29983a48ccb0fac57e40ed81da2f9a275c2a30ef9113633286fc87f711d41d943f9888e0f3604284eb06fd0c2629d824a816302c460942f187260e4470f40b197ce02c4076cc1f09223f2a058cbe701da27041dd83b516da30241e48bf30dea1bdc07680b107022ffa058c449016e2e240668be7007a0cdc0588b5500f619740268363168502c61c580ec815b02b4058865c82f326e41f289bc81db0bc40bc83091832275c22389d1137e03b44e08b23087a0ee46098c09079a0f2c226844b07f60fe44ed88e10a1a02a470f42f186123064223895f0326066c04f817682f33064184817905e203b412e899482f33064223830912be064c0cd8bd102f617c41088c1c81db3064184899501da2db460c8447061203fc4af40ed983e3064223830912be05341788193033603a40bc8ea5049e0bec5d780cb0a5600ec24980ed0d0a1a2c367876d047215441368fc09d4b30641848995888e3e924c4c449088e40424c1c021003603647228baf08da3f541bf83f717fd0c2617883090f1a18cc31589830a0a18124c1c3010ac20ad23c6c6330c561666282860a8613) (q (ReplayFast.packedGroup 6 0x75a049c06301252ec61f588dc975f10a41d483bc974f15dc0838e1e973f016c02c828c8e67192c0d983eb08a9024e13c81d8811f06e43298f310e65000e0498003011d2e763bc875c8a3b1cfc3ac851c80a3032c0284b9b8a663fd2096c1b302592e66271837e8f2b12343ca4b098b162c22395c1b50e552e5e2878f92972b12341a24787895a1e1a343c1b70d0d0d5620f8354971300e47004b87862a3f6a04dc43701352a160da8a84970306dc7554b73862a38923bac64b0ee92db601f8ff896cf162c7c64b5185ba3e1a5a5c4311ecd2d060d58e1096470cdc73147338ca61cca219c447086500060008b88964301e46ec4b0988fa11ec6e7802906ba0f82583c5931ea12bf625684af0c792a262599006882b10b420a49498aee09c24a1c2f3114f07ec80747e588a63d5c1cc4415875204fc20a47e3832a063c0bb478789ba125c23f472b864238dc3c047298a7e092a391c7e30fca11fa390c1ab036a06c446546f9914e0f9c45d46c794aa029c4a44687814e374475e461d8ca61e1a2fbc0a90a1a0e622d0c6550b79121e0dd833288b715a42e1443d8a1a40621aac13306a90ffe0d68160874706dc7c14355835a058a123c2950526275208dcc0307f22e7a028c52b0471001e260800716122c8c000834f168500361e4853301a22f92004c3c91f51001e0048007001a121c0288ea717550146003800d090e26247588c048013001c000868700b601a40068b23090e00f470086fd0e561c0434686f70e0600241e4805107e6165c2d1811b048e17dc7538ba882372eec039801306a90146006803d1646121c70087010d1a001c1e480f707a20f940068b23090e00f470086f90cc226fc264864f000e1a1c37b87030002111c0d6811b030a01443a7839301520e8c211841f128a15844a143a388a60e8c39c872f07fd046e0d68069087a046c22987390e7e1cbc33e80c3074604cc1f7c4010c3a19aa1d1c44711b1046e074841b077e046c1aa4009964626fc224844706b20fc41f7800900a2168407781ad0746107c2638b0687471124229873f0cfa030c46b43558892111c0fac5390765001e00086870892111c00385390766046e0098e8a800f1a1c0068b23090e00f470086f90cc21bdc38f87031bba00044df811b180a0334391872106aa0d641d183a508b6143400380510a662d645a98df3179e081c5cc81f503ee1b1c10e4723937e13242cb82a3177e2d642e78b531be62f3a390c11b180a033407483bf0d0e00345918487007a380437b8ddf00020ce45ac8b5307020e245fd8c151ffe01ec57e411b8d0e00345918487007a380438086b700021c8408d83c9180e2d645a883891c46302a08dc7210d0e00345918487007a380437e872b0892046c1f684c71619046e243803d1c021be4330806902361bdc38189bf06b201441f584c90c9e114c39f867d0186112449f856912211c86074841b077d1a1e5918601869e13041b445f7888e112429c83b3018e0d2a006cb23069e13041b48449088e00345ee85390766004c390400d801a03a45f08b2308920e6c1e480cd091200ec3918df3178e17dc090811b176a097454483bf08363aac1958a728bef1224066803b1be62f1c2248df101e62fa40f486850d0e18045da871f0e520cac12e83a307de29cc54781b9083a17da391cb6d0e433a2c000400d964600041a784c1001a2d3c5ac83688e0b14ec2b8424784a6091a2e7c25d1bb5091e319819b0a7609d46de8249048e0cac00d8b66800300045c2451b80263a12000c447000211241a18e3b16ee2c8c5be8487098200fc70086fd0e963f145c685390766006c1a78369002601ca000cb7d090e2c8c4df8b830792146c39087230e0a1bf41ac80011c01146e5918b8307922df424384c116822e0459089bf087a2dcc5a5800d006a01ec70080e9019a1bdc38086f9077e0e941d187030cea198429685cf07fa0d641aa805300a20e441c48b8b0122054c0c587470b42146c2644b7396460f245be848716822e044df83450dee1c0c6ef835908b6001c1ba83f707162e1a5a0c38109820e145a5800d170e0fe45b98b7d090e00f470083850e022d2c33a8b4096db01045a74b6b8ec2392c3b54b6783a6087c1694b2396ce2c8a38ac4490e292d9e1b184891f962f5a5b2c0cd1f4d2d6602d89c096ab0ecc1e14b2383d62c8a4dfcfcd137d2d2601f8ea89647112459b80b716512c7e4c09015130926061f283eb13010136006821100992c260588fcd16c11e265b3901116b51d560db8dd28df7120c7ef44259842306c2f88bd4809b2d245a7400d816210940068b6f009a077c74a8b8a8c1f0084081400d801a02c45b0803709123804251c7010d6e388a006c4a3006e02c4244800d1f6a19d4380860e801b003421284a309aa0fe401b80b109120224223821307021bec27c8e230d6a1bfc7008be30f1210842118beb04c22a4237dc03709121d5437f860f83d6077c700860e8b3b0b5c10944a3801a0fe45ac83f9016207ac0ef8b2b1d2a2dca212c38300190e1e06c810280930e1c700400d801a1094251859d0df6012426980370162120c1db8b0906761ab435a86ff1c022f745f589bf0a521182584ce2300911bee00683bb0849183e59a8e9516f9167601b8049077602c4601860f0b3a2f2a307c3b717f214a424185ed1f7a3afa2cec59d0c56) (ReplayFast.packedGroup 6 0x10623cbc1490f2d176e2ed85df08fd4196257858b08fd418e01b8df68e4f1c7c39342398a6608e2820c43b20814186269837481e302cc0784c0b8372302a82fc31b0b1218f2275c1af00e213aa82ec58f07c11dbe249876ea0b7150429e863c87c7162c31e854107c5416625981d88a6f14dc29a863ca0af0a7432890509dab03e407e80b4977f02cc76a43ff85be0ffa5decbbf177a068a798c65303723cc2280c5850b0611fa27ec4fd0a01413e32c82ab209d3bd60da8ef4a0ab06d405486510a1a3b42829c5870b7941460da80711deb3bd4061504f85f6121a826c4cb20993e063278f80a09b13342e946058caa1812825c4c70c92029c362ce270d8a2dca824c2a11c31411e2c383e0897312e431e5045837e08b275bceb7051907d61e281f5077d3ce60da832681e3144c79c80f10439410e77a80c0a0830c2c282860ca07f189431785c0a07b10e43064bcb822a2c1c6fa8065179540ee2b6860ca073158c183860ca04315842d040f796163ce4078c71b0d95001e00380b0800b03dc00280f09f9f125c23684df1c86133a7a5c64f20413c3e06680cb1a7d2c3614e8291132d2afe5028abf05ba2b6a513c2db144d27f64fe8b0c9e1b193c3228af695cf282c579842115cd2f962778be49d7f192475f4949853625226f9c58b1be539f62898f0e97e7164c5f94065897a01925b3c10f16cd2d2e2ef8b4a85ef0bdc73e4ea988823c321cbc445072d3a2e7a68f4a95330c5454c45d588761752734cfcf1cd137ee7548c088feb37ec6b846f983d2076c68946b98d721be43fa46b98d721fac1f488a08d730fac1f2872283db07b435c86ec8a333a2c6fa44ad895a146281bcf9f0aa91a5609586950641401e02d9006a06b34540aa8cc29b1f363c0ef8d02a06733ec0ef8d84a06336bc0ef8d109987330c0ef8cd89a2b32740ef8cbc9a17342c0ef8daa987730ec0f581dd1a2912de25b81d4a05f07ec7d0502d954e0a5c4d7502b99d6077462c4e7589b639d43b54adf95be2bc276dc64f1db61482771cee31e5d40a608080468a3b193c28e8452987f40a40f381db187d40a663481dd19ed322e64581df187132468148d1703ba3242814c1eb03be30fa813c4b50a31409677c8ee39dc63f6a61dcc3b03be323a811c1dd194533e60f381dd19f130ae61281df1855402e019900aa03f1d2c37e8faa8d7f1d2c35f501784d609d41345005891236e2633d01518ce07a40ed8c3c98cf4014633501583ce07ac0ee8cf4a027122424784951b59401e25b81d6a00b077c6194ff98a56154a678ccf118e6077c61a4cf183ba07ac67f4c6398c607746784ff58c9e407a66fc1eb03ba337a7efc29513213aae01e8e0a985f00ec6174be5891a38f2511ca2317c93aa6327866e954b0a6c5524be59d563aa2567c1b903621faa123c24717ca0a844cb485390a62b3a1ffc133083e0ffa797c65106512b7e56f83e9135d214e79782a110a53f6e32885209db33b6428f4f319e6238627ecc64f1e3d38760dc865308aa38747794fd5823e33227e7c33f06d1288e75581b1035625824feca2305b60b7c4fe4a2395920b645114fcd81ca0f0a179c1fb027a0bcc16946e18b9604cc210840085833d6c37082c097cb091c55a4acf97ca1fda500cacf05b60b7c5004acf94520b645674fc589361c127e0c8e71269166618586310c5210ec2cc4fbd81fe05f27d3c0ff1c6d36ee32083eb1b75239e47388e905ba24922aec55d04d13e9605480a71491239e16d82df11cd3e8617782d2941310745044f93837211527c6c3010a0a3952280c50108fd3c261808f089f0f1e0c48682a1119d3a9e11e8ea705a124767c38fd905420a6c48e4f879266237c14989229ecf246c16f88e496ab10a45aa4a4f87ce293a526c3eb07d229327b2c0db07793d465558a19077d3cfe0c7828a9e5f214c14a87d697cb22241498860840308040434b0d94162b0416e8af2938b2f9458689c513a52c361f583e9161927161f289c49d7f192c3268aee95d7107c5754c1993320a544d84aa998322aa2758c3ad07bd3aae0dc81ad036625621e0d01107812bb6272820495872bdc50682dd15852846508841f15d916b670385ac9d5326bc0d38a0a9d2f14ec74b4c059db23012753c19505113a961a183bc9d3717441de4e978ba20f0a745c1150ba20a32742c429082139fe14782869cd70f944c948538fba0a6c4294e6388de11d428c4e5b85120a1c08881d69c971cf42284de9832a37a2722c045020538ee11e82d09c6f10dc0be4e25837e070c14345a99d2e16a270fc4ad099d1b765a882dd02621b72708c3af0a8d381e1a1833f07b517460e183430a8a11fa09bc5d1026e1002309c545078516b66e783e08b5316b430985a89be70eac1ed4df1875637d234fc5cb026617d434f81609bb70dac79c46638cc602426ecc64b08a9374e08a828c9b7b18a431b85bc9aef01c47b84c1f9d36114a60ec2a90b7d306615082931571304e0838f1a9293041c4a44c0b8ca639fa601c64b0366300a604c64f08a93016327844e98073de41f58f2e980315bc24e4bff81c2068a5fec5f10bda35da5fdc49919052fe606683a497e704541454bf1806200fc6234bed83561dc616f877097cf1cc43754be5962e27641f38b1097ab10dc1c74bd1854626c25e7c06303b12f2e555828c978310bc302406580ca)))) (q (q (ReplayFast.packedGroup 6 0x1fb44578893086e20440d3813310b22e1c41648599f2e22123ebc33f06861ec437187d710c20fac42c4853851e2172421c5890b811ed61a083431d3e180c4348797113d180e0d5813302c10e762e586470be90c9603d8037092a136c7008fed0ded0b0e21b880a82e70b0c19281730f6a09541ce8fd31a910e761928173073a1ed4301847708e211a423d8723108609541a18fd3194e34fc427c0372135210e1f588a28c070c94161817308361ed412d825501d21ec430188170f960fac40846039fa61ec419f83430dc634cc6a488530b3e0b9c17e87f7119221cc0d386dc873b005c1ce8255070d0fbe397844307920f441f7439d9fa60cfc1a18d3f079234ea192ce9105870b5c20d847b004e11a41a083430a92180c1dd8c550ae2213c5bd824904961e5c16188430b960e7414782a90fa60e8c32381b106490e761a183410f2e210c15b87b1107e314c1e4839d1fa60cfc1a08d61196634a46c88cd3024200dc0798f451cbd314e1a18fd31aca335409087d296f7314c5bd4c5584ba095c5bd4c5388f611a41a1825d0ae21ec42dc883f18a60f246a681eb1d0e3152629c5b9067e352c0f58e8718a52dee1a18b7b190a0f247e98ca7198a34cc01b8f0f16ca1a14344871f0d663fcc1d24c85867e34ec6638d35007e125475a8e5916c92dee1a18fd31a7d29be0cd863c8d7b1624143423b81a20ae411d86bd1cbd21761998852909719b46ef8b7a840329bc100401f9d0e007a418c1eb03ba344a3e1c3c30c060efa3dac027002e040a30cc3bb071d13de286889887fb123427b8dfd0691007e19f836907fa1f0c30c8885074620c483e801f0cb21ed43f980711872072442e82a90b123cfc19947b585f2212a30cc3fd1172194c7c987450de6386414e87f28c2f06c414e8f2e87fb1ed41a083430f7e39e482b86170c3219443218885118220b405387ed1ca201c4858867d190e3214352812f07fa419c45750578f6a1efc85d87bf112602a482b87eca1770cfc1b490b989822214416850f014e148c3b1867f1ca21fb273cc1af0fd91ed632787b51f0211540d9879e8f6b193c19f836909821cfc3ac85230a1a143c3a286f30f6a208c0db8885045e39e479750b790122d0444e506786820d0c8334dd1814e21f60db80c0903306dc6e88452900b201443e88189da31924054850d098e3b4285ac4450fc142ce08483e71e35408e0f59022a1630cfc1a181070212216437188a29e9b13bc2904ea5831a0cca45ac8b5117a193c46248b58c92192c45c488b992230ec2f88cf08fbb11ec2348343077e1f741de430383760c0c73d48899b7e08b2442c22f074521f643e88c09103009c00b8343077e0ef42b4810290fb107c45a487987ce1f2a275c649098e13aa406c50d1fb11d463a88f5a8d3f22bc43682dd0d3d20164028421084622ba402c811083a20323eec0ff0ae11ec62c38e06874721e444287b1100a222c3ee83a3110120163d887dd110a21e428680a9110206dc32780c30cfa19fc39f87631d7a148c20d84c71112158475243a3815206dc061867d0e7e3af41d18f5b083621f47a688048fbb1ec403887dc9e9b04fc7a64a6f85be279a100ca6f13cd05160a282009d8f108c0d68ec6996b00dc01f8cb4a15f020c1bf4e8b88523a2a856c4dd09be18f2855c35b0a33164c28c50a98a0613fc23f50a7860a05f2566c25f05692b0e3128546944f16247c445678ace12724ffcac3144e27fc16f8acc944f0b6451350a594c6261c1498a789d63161c75850898c6e18a42e24ffb8cb242227a0c6571ff537c659180391e812ec619f835b1be211fa4a3cbb1128d0ec619f835b021e0f7c1d8847e958f0ae456381f6a147161c1ef50a183f608b277dc1331df535c60d6841f08a5120624084cf1ae1427e77690529bb306dc6ec4eb39d6600126e9c5931ba50e7e10185e105a90cf6027833d0e0619741cf8faea0f341e405b454d8bda153284ec2151641034e06986a2a13714a43b74683820e1a0c4a44dd589f2375472f509982620b740b14efb835a107c7278efb0801397672e85708cd301ec33450979f6637743568e229e77112479d50958a7e0932849c22503ad2e2617788a683032aa44ec40c5892a2e2205fc0bf03020312350c313020e1a8236fc0a90dbe17da848c58d05160a3411f82b48b5707840f285aaa11f176472a4ed99db23af2835c65920d542360e480a70a1e1e0478980c2a1170a945f95089855216242e2466f8a1e193c3378f80a10f11b423a824b1cb5421612882b48473034411c50838382084a840c495091235aa5e8c29f17a141fe2368465099d41f62388469099d41ee239846b099d41160e09044a0f337d46e35077960e01945f94bff863604345ff90758b120a22839c03502aa0242838c319063609441224c1b836206d446d4be389aa13e259fc0790cb919c633880f2881f2f8c2078fd1167d103e01f8367081d304639a83bc980f3d041a44bad896638a2207c0b103be001c60d840f0ede166c608440f8a5614a45d68989180d10262078409077d3b1621181ad1d893d860538f60a0df161c1ed4eed8aca156423f4147835a3bb20a1c147028541b62f18414a0d70aa42434f238292178c16843259e460c92834c77f0b49050e0a1802886fb0ea46f98f6d07ba18bc2c781951b9e11fc1be84189d0b0de474250678bae) (q (ReplayFast.packedGroup 6 0xdd6211861c86e3081c16a43538ffe211420f884086870b7453e4341835a06ac0d4892e867f070c0e085e305a90cd63288ee4861f02a44e542c38cb20bfc24342958c623e82130c62f0c1108ee14a8e1882c315e47d7415185461e0a09ac1b71d81033e1958cf0815b0b7474e4053826a3b2a013c2cd059e06343128332803f027c8534017803e009c00b833f06820d0c02980ad0dc6381c1ee87b10c4e18bc0c78411077a0efc06781030ada098412f880510a6034e7e98d68819f0d0c02983bf01fe02b43d88783019e0fac3e940cf8686014c1de80cf118215b442340cf80a60d0c056833f07ba381c3f687b1117a0ef437183bf1b8603a42a483410c5e10440ca847b08d2179c32087dd100a15c44088261034e0b4434f40ad819e228c02980d3110202b2069c0ad02c2211a067c05306860ef406983e7019e15a43e940d380a60d0c1de847b08d211dc238872307d622a42b4883e819f0f9406740538716014a068c5330475033e1f387f6818b39b41e480d10a661c9c1d240b387e640741a340ad82a222f2029c0d3016602b419f8369071201a43df88930586014c06280a90352033c4428ef71681033e0d486430152033c221882d018619dc33e8e350e2e1bbc10d8e7d168207bc1e783a304263e44174886c815b014c20d833f06d201a405681b71d7a1cfc3a2867d0de6030c05480a7104610d421b90b71109034e02988b907ce1fca059c4c10166034c4168389066a1d6c3b28e350de60c3c3df86511ca63ce40f7859c861f02cc18790b90f7d0cd60678523061f190c161c4351181034e05987bf110a224c260901b20aa048c3f640cf8a1a224a059c4c100a6106c056843d016610dc40440b388363d2c0598429111d02ce287841b086a2274411839d110902b61f3879e80a7014c3d880ad01661f2c1f580c5886e2042059c437102d02b619f8e0706820d0c1ee81950c5e10643eb83130ae61ec421a80c5116a02cc45e88b31192231427b843f0b9602b43a340b3834e0c4c1f5829b115e224c45c88c1088204cc28685cb174e1aac05986e910b220b2062c7ed0fee1fa43f090b50ff6192c2e58d710fe63ddc39c405388f611a423b847100a6033c45440539146014c16b841b08f611a423b8471068603141d1883f0ad205841e1880b01d21ed4391869b0dd63b7a062c2f9107d014e06280d31016014c20d82c307460c3c21a88ac861f08cc41f82df068615a41e1826501d20a3c3da8aa117d90b0e32c82c3031a0ccc155883e8587034c4058435115a11dc238846908f61c8c02982330f720b0c0f782cd10d23a1c16e807105e33f4c63642c391461ee418f8885104e202c7ad87391c6a394c45240d3818a058441f40c5914611ec234847708e20312029c6d900a6034c16140c5818a22a2069c053086e034a0b9c1af00e242320b0c0ff0ad23a42069c8791021014e02980d307ca05461f487ec81a7014c36c847b08d211dc23880cf914603161f58722815b1d046b840538db2106c1a0834300a602b4451889f035a1e5c2158869115a17345a8864505ba1b7436d80e90f0a3a442a485f4815b014c0b980c5015a0d0c06783c91fa632da067c33f1fa632ca056c33f06820d0c05680cf1fa636641e48d90819f055419f80cf0792034c1dd8fd319a5034e1e4833f01a6213c6cb40d380f600e41a386f71bbe0dd422b8fca819f0cfc1a180cf0776034c7e98d9281a705540a881ad08860f3c1e880d30c8a3f4c03d834317b6368c01b85e91bee1dbc356845f1bbe0bc41bb40d38686034c6d18037092640dc6fb40d380f6110c19a834300720d1c37b86fd1bbe1d2c1ba837108ae117c1a983930a96197460680d2819f05541a18fd319a902b619f8343106a01ec0568039068e1bdc37e8ddf0e3e1d2c1ba906108ae117c26b84d9019e0e246c640cf835a110c20d83c907960e9c5e480cd019e0584667869907761aac6c486450a9502b619f83430159031621488ae815b35fc1e48d7a80a7014c44986d900a622341f387e080a704cc22086d902e6106c23d846908ee11c421a80ad035a0314442830f115a209c2e586451f060c5428980b30e461ce43a287e50e5e19ac35586a10802014c253852d0b021c241ac430f87ce06b4099879f01521fec3e786450a260c3c3f240c5818a22b41cec2df0ca606b40998c1f08a603a439d8e910e9a15241ce40c587ce0314790430f87de3d22062c2df0ff502b60998335067e228c46085cb0d460c3c0d582df106a1a9434e86e71d5205840b18401072600d40668d7b015a1bdc06246a58de22d02351c5cb02661104442882d062a02cc3f68109034e1a8c35287310e3210041e48e7c906b0cfc1a083431b0e0f246c546d982e60cfc1a083430dc6381c1ee87b10ae6189c3178105032a063c20c88530fae09c436c86d50dd221743fb88b31132218440b81a702662e1c41a888517da10d446448618f620cfc1a183dd0682381c0ca862f083222cc3fb8573020a1f5c13886d90e8222f40d984391f06232242ec173067e0d0c37187b11c0e189c1ee818f10a621741f588610f9710dc3e5486187d60cfc1a183dd0682381c3f081950c5e10643f48573020a1f5c13886d50dd21b640d68133170e21643e7485d82e6381c2b9833f06861b8c3d8862707ba063c42981050fae09c436a86e90db20d040ca862f0832) (ReplayFast.packedGroup 6 0x6dc2358473083a0e8c267869988e221221d1c645037e319c424828f08e20a9446187ef10b60fac1d18e4a85ef13dc0948023037e0bdc34c8c670f4a0a9423887a90f8a1e740e484c70ee91a662358473099e11c43d24521813e1a3a17bc0230a1e19140df80a7036e3c9475e8f5b1f06106c29080891c360304277867f11161d8c17b45218046029c28781c1042613bc29087630cfe39443f387c90d1f06ec53d457989de0224109443b85521af21e7c1af21190bf60e181c105f904a63de87eb00e222fc422847111761ef400e8015116e190c03987eb035e41ec0df8c67051e008c0e184c70efa30f445081c91ba6215a011c12900460f3c117887e879f0f3c01188910f7a06d445b86511df21bc4377867f0d1d0f3e011812905ae15e443583cf10fe0b6c16c88bf0876203a2d0c6f90fe9008e094822f0b42008c34c86531f261d1437981c3037e38643af828f053a1af43ea469980461eb443a81b71106193c7c0873f0cfa1a3e3ac8f008b43008c1e785a120f6008c0df81b90ca611543a286f30df23862300c473099d16863d68875110e192c6ec873f0eb23b7444144a7898e148a067c1bf019e319a187c1b700e20c3a011c3cf004511f621a903a88e3070c155868e8047008c3f784710ca6008c3e08895015211ea23cc47d038611ac23c81bf08e6374c25382a70d71129e0e181bf1ba611f4235847908e61af435c44719106008e01184710f5a180443a4471825206e416b8579038606fc0e084710b42027c21d821309de0e242538dc11b7e0a741488eb70fa911c616b85790b3a1eac21d82db0f8d008e0118471079e21d444186018a1a193c054801d002a01cc3ed8e510cee19fc38b87630bee180429146978c9e14347678a9c88e3008c1e787ac882b370408143cf845e04a2011c6531de63c8437886ef083619fc3ac869700460224106809f079e1ecc3d0850d0846107c29187c70f76131c2eb87430f890f3e09481bf1f1e02fc0508069208a33c428382f78982148a011c69702523bcc37787590de21c6c790841b0dd2194c0dc84710142411431b85070c62148c81284c109de0bdc05484c7112e0074011847908e60054810838f11360dfc7858807082a01cc73442f7a106130431885070c6e106c329831f087e008c23c87b305ee131c3d587c51b7a422412e9021071e1f1c186836b06fe3e441ca8415079e1eda238c6971de61bbc3ac86f10e363c8420d86990f663bfc78e84708d333bcc37787590de219fc32981b908f63c043ef46978ca622543e080a908f61fba17bc12903860bda2ccc41f1e410bde19f85790f760b5c790841f083a1e8417b87c6887706fc0e0843b0b32027c444468f8ad209922f9c87f0fb60f9c43d45e981523bd22d3c80f05b221aa2d0c64f0b420b6440380a908f61f222d0c64f10ce02a423d87d88b3b1eb43d582d90f41129e2ce85a110ea143476d84a708363ef22d0cee305b6143444d459d90ce21942868ee28b0b06d47974581853e131c19a45798386070416682cf032e18c4822454ba04630aa27bc01d002a01ca26ccc9903ba309a26bc19d0459129e41e884d05b620ea23dc29d20a111c62868fda88d310dc07f83c487ff077c65842fb8a0a084a094c23107fe04a441b830105f6206c23484a687ff04a441b856d103504a640d82fb08e21ff417f882f0c8604a41ff881f0b9a11ec2f9878b0f9a1e8c0d784d909ae2074827883307460fac415447b838213bc04f821288e30ffc40f85cd09b20bec094847b0e9a20bc2388e6489b3135c40e82970f9911ee3bb84d7103a1f3417d8129003a06fc00a847b10360aac17c88330c823dec03984c119e111ee3e682fb003a00543d1807300e211ec62c44d785f6135c15484d902520a94235847d0ae20cac23581bf08e6133c6c744d98f9a070c0df8dd3104a135c154883307d20bec00e801506021e8c039807118dd135e0e181bf050e0a14313818f066611ee17c881a85f7206c17d87cd055620cc1ff881f038600740e080150f4601cc417907b00e2131c17ecc4b0572315a17dc2d707fe207c0e1881b04ca098c2b6883705ba0bf2094c1c30a9204a416b82fb04ca206a17dc28f02520b5c2a481c3103609a415582a501d20bec40e42fd81fe1ff217dc7cd020e20cc1ff881f003a11ac23981c1002a1e8c039807105f61a3c36a89491ef20ae40ef84cf18950bee0d78071024904a640d81290ffa15240e182fb01fe09a2094c129106e11ec40d82fd094f007423581bf08e6005403984cf19e111ee09488370a9211a440d44778bae3e32234c1c305560bf41324129829a15240e18025002a04a423b8103055611a223bc54908ee0aac40d44778386099c40d41298a92206c09487cc88e3108c415446985f20992094c83305f20a8c0e1826504d204a441543ff8386070440d82e7059a0634167862506661f340df81950c5e0a3440e82ab10661e8c6bb882a87e7340c0ee8c74867f052419f4129884606b407481c104b604a43a283f310421dc4378869d015a0ffc40f900f10510fce0d682ab106636ec3e64129835a1bcc34b8bed10420a94155881d10661f3408383eb02510fbe28a822c874f131c1c943a58c5e189c1738ea505a10e8e2bb81070d221b5c3bc81291292169c0748f7e873b005c2b0862f209a16821c9c1b90a1a0cd21bbc585097d))) (q (ReplayFast.packedGroup 6 0x1702366c64f0a4517ce21085f28d8b0ea41ee46b99f92377c6eb46a7833e068403346a5899a132c1d346a38292178c1778e3a8d430ebc1de46998e8a1bcc8244695886a1832341c099012a101a300c3a91ebe10ac6f445f382663b2c5f38bec8bb706dc761458b87b62c1c2c5824888e711cc25984b100ce00a22eac5d70c0d174e185817c803b12cc0df801c897312d425c4017802e42a227ec01709f9169e00b909e8b3b005c776457d802e176a1bec01706f915e600b90648287005c0a14511802e3b5209cc0170271140600b904c89ef005c28044f5802e3c42255c0170f0d11fe00b8e6e88f3005c3534477802e391a238c0170ba511ae00b8dcc880f005c6e74029802e00a21d3c01708fd0e8e21b8f5486a72c7c3c142378a82101c1d9401d802e37b42748eec802b02bc00a832b0d310056057820f003a06fc1d1801506a633dc24781c119b613541068c990386338401182151c461ab46ee8fb1046e0e9c118907b05f233d42638848874f02bc16b80230f061f143cd82f908c212ac4434353815e0a64148878305f2221a00ac01506a50e8e1d181bf03861af41a9c0af004608541a98838874702bc106820f003a06fc0e083a3074e336c64c8cf7006e3f941fec6730d6a388a1d3c3a3052202bc3d282f90f590e8e1d183a7015e083c00e81bf03ce0ff461f84a3164630da1fec1e9074e02bc107801d037e0d9c68b84a3164634321d3c0af041a00740df81e703d230941b38ca2874702bc106820f003a070c0df81c119c2336c64c8cf707460d9c1b18cf519de33b4250833916461bdc6ee86fb046e3ec21d1c0af041e00740df8cf70382336c26a820d193200dc01180a7186607ac676879507fa190c362401d803a008c10a80af06a70be4118401d815e007419583a3037e070c1a98dd310fe1eb40db8023014e21ec14787db0be601c408489f302550e8e057801d06560d4c0df81c31ba60a3c05782d700461a8419086f10cfe0e8c3ce81dd0e6d0e8e01183a300e21cda1d1c0af05ae1ef43db83e71c390d4e0578353003b008c0e48839002b070c0df8015003a01cc633846b0d7a18020d8c1b10d290d4e19582ac85fb0664537412988ce04a217dc29f074d080618f8200857b175c5e042bb8372306a11dc6531e1908d606c9070816b005c10a8023016907ce5aa83c483e306b460f412988de3a5a067c30b0ba902f603880bc815f008c057821502521a640dd86570ba902be0e181c102523a640118315037e0bf405780cf03e607c4435880f0f7a0aec15c81a90392029c4228b7508e222ec34187ea83e308d40f8843f03e6033c05782fd038607040948e9900460c5443787c105760ae4053884908e2230c34187ee846b07cc0e080230a1e13d41098089046a1a1c3d08f4b098e1e9423887c4846b07cc094841b1f1a18342eb856d06a507ce11a80af038607040948e99107a21fc44180230a0a084c044859d03e61a1a11ac1c102520bec0e181c102523a6405785a7019e008c044823505b221bc41d850f0b3a08442bc86870476106c81c8870846b02bc0e181c102523a643ff80231026143c2d38089019e167410885790d0e08ec20d90391029033e11a80cf10ae21fc15e8844846b033c11a885b1106212415ec2a509ed08d634c864f03e2008c11a87a910723c942388f8110be0fac3ea4235838600740df80151ba60e8c039907b003a11cc73440cf815e0bf40e181c102523a640118315037e169c21f81f10ca6033c401880110260af428787ff08f2302439c87450d561bcc2b98e7f1c31033e0e181c102523a6405785a70ca607c401182d910a221bc41d850f08f2033c2778f1e819f070c0e081291d3202bc16c883b0b4e084c06781f3883640ea067c089004621bc18f86870b3902be06780af03e61a64094880103e2008c3d4885b0c9e3c942298d71083611dc42a41f3815e07c40e181c102523a6401181f30f5621bc84681eb1bc107ce11a82fd004607cc0948505037e04a42f38d01091e13e43ab86b71c0633ea27ac505025108d60e4802283e306dc0d687a0815f033c42b82fd0046070c0e081291d3221ac0f886a30d4a07cc3cc85e7003a06fc00a82110392338c6808237046a02bc0398c348957144439540af891e008c0e481eb0062071435686b10cba11843a980af009e14442be84f516e61b3425546a5804606fc0e48c9a8d4704a40e0808905f5033e34c801d002a0e8c039907b019d13de09481c30d450bf634c81c1003a005417e88b7108a11c403986a5117641ec2638c4a85fb1a640e181c102523a6401182fd10de1eac287864f1ca638d43ad8f4d09ed0bf600e801500e6008c23581bf08e607043528c31188a07240ef81db05fa310c26782a908e220e2352c46b037e11cc0e08cdf099e11c43d280710fa113de0e08213025206fc239838b070a183427b86a51c56337a352c1290bce07046268c4917e23832351c56d04c915e637787590de219fc01181c11fb615e454246a1959e21fc0d987da8d3f136c6ea412982521a660118533842a08c221dc5331f762e6a1d1c1c3037e10ea19fc62705ef063c19941298046070c0df812905ee1f1c46381b70c9e3c947c087f900e20f9c84688ab1ba6218a17bc4f7025206fc17b87c1036e1a7c458833f10de1a6483d80cf074617c416e841b1922204c108868e8d3f) (q (ReplayFast.packedGroup 6 0x16c026407580120684000819f0c72064a026c1e7166d00360048bd7001a03cc0d0804d0002106c0cf84490c72111c1378ba5038640441de8dc3143214ec14582b71f5612cc37b81e7074e37740eb8b371512134410a8043172601d40fc426f80120684000819f0c7208cc0c9400d81e600240d08001033e18e400d80d9001a064e14481db03ce2dfc7698b3681e700240d0841b0892111c0fa80c7003600345eb8b6303262fba006c44906bd00260d080010836067c2248639088e00244c48289001a07d400d80f306b22d845d18121064a09bc82c8b7c86b303cc224841b088e00340fa80c7001226240d0835903262d6a1acc0f30892106c223800d03ea006c0638001033e18e40048989051206840c9905916ae09bc192812306ce2c9a192c44912f2265c2128e6b1335064e090803d1e6903ce224841b088e00340fa801b018e004c0008be116d200f41a387010d1a03cc03983c0801b00241dc873508de18e4000845c801300245f08fab0e021adc7018be08013013420d83bf077a06840ed8001001a06fc259819f0c720024144853b074e286415b825906ce064c1fc83850706079c59a8b451656197c5924193856e106c0c9819b088e0d6404d8045071e138427d895f02462cd459c8b2b064a2c921acc19f000218e414480d90836064c7aa81028013106c1df83bd0342076c0068dc31da600240f38b3a801300240f38b3480133eac37b871f0012079c596400d8002067c31c828b17062df46e18fab001a2dda0d0c0010342067c0c9819b177a154c1ac8ba107422de4254844d177512a600084a907721cd4237863908bb18ac2e0804d099d0e8600083591742067c31c82890aa612a45da819b0342064c5de804d0c563b4c5988033068e1bdc38f800917760ee42e08e8c86b3154c2548001176a066c0d0819f03262ef420d8449088e40441de8bbb14320f2415b8fab0dee1c0c38f83671662013c1ac845d07420fdc5dc83f9070a0e0c5c78b4d0cbe2f0a2a9c00106c22eda1afc4b106bd12a60008bb516ba1bd4380868d0836112422381f5018e00f41b38001033606840cf8193177a1ddc079444d87921bf47ee8fa8884b000431586390ad217021e0c1a1033e064c0cd877c809b12641e04001800201340e38bad000d01362248001016e106c1e2875f0a4e119c5a1804d1d1a165c25441718086040a026c001089202dc20d83c516861d7c233804d0c6618ac22681710c1226541c68e8d084a165c54d8a8f07ce154a226c41b078a0ef406d804d1c890dc61b8830c8783106c233875e809b0f042268001038e106c02683c5000e15bc746404d883603a412f825b0ebe10942378e41009911361e0841b0b2e15a41e2875f04b6149c212838d09510f0620d83c104ba096c1e243c18002071c22680e90782001c2b785691d19113622686239fa62d82226c7750836188c00086330336111c12f80ff04a2257c1688a030ebe11bc23387990f1a305c5f08bab203e11323ccc449016e0aac1528e831d1a0da23c6c44913fa0f9c50d82d915c91dd67e98bc68783106c2248447078209a2353ca8d0cd1109620d8775084910ee4df900287f70ae421d411b87f60dfa03ac0750051000608d80008d1300f47594685845a08c2157c5b90b9d046e31c819f08361a9c1df8989051a046c2dc8685055e046c2dc841b0d4e12643c68e5c8d0b112420d844703ea031c1df8989023609747e98b61178e2e8c01d815901ea1a143448ddd0d9e1acc0e2845708b2123c5638a3917d11bf61e485c68df3027c72246a782360ee42dc849906c20d9c3538b7f03ba2cda353c6a70df20f245c181dd16751be65c281dd16791a9e3538b7d03ba2cd2353cfab0dee1c0c26785c7093e3eb4594455388361d7c2938c1709222f82254cfd317d62d3c01b876e823737ac254834f0002046c24b841b002a0d9c353821107060ef43af898901b611bc26785970342066c1058087005200ac7e98beb1f362e8a254c4a91fa62f5a254c3610001046e000811b09520d845fb44a982360004254836117ad12a608d8001095217ac1b08bf48953124c1a286fd0e96046c000841b089a0ef44c48361174911362498ff882371e6408d833908361d7c293844d09522e2c5be803f0df11136249844d068a2fa42a9876708c2134c26a8bd907f22e42226c4930899046e19c841b171a30845f584a917ca0d1437b875f0a4e046a3ccc7990f3e1e745b8479f8f3217ac5b7879d8672106c3af85270f3a2f942f58b8d17d612a41a286f70237118426984d502351e7620d875f0a4e11246108be9182a17bc01f8bd31c16096c58f479b9fa62faa3ccc0e91bd51d5e7cc875680031e5c000445f8aa6117c704479783be02c23c5c8f311d61074476478781962eca3c2c20704591df65de8b3d023a2da23bbc11f02422cc2248c49116911dd62f585ef17a5188e319862b0c451dc60848f8a8ebf30441e247438dba2a6a39bc5290a561cc65ee898917451cae21a85611d110e96806895705b6256217bc2a5074a3a9c144862505ed1c9e32c82f720e91c8e0088e168e33010478b46658cca26f41f289b68ccb0f9c33244db89b6212c33446fb8a56122c2f684d50aa61d9c6ee86cf158d1be624885eb089a0d32375c24d0492095c807458b8b16043c1ee46e3893216e438246dd93de108454846d98b0e) (ReplayFast.packedGroup 6 0x6fc14247c388320edc29444f59c4a13d2123c2f515561f0a091c24702450386070804c8fc30a741d287e08483090416747bd8f7a26d23f0c29d0fc2269a1a1c34314cd1f9e20383de8bab17540a543b181020812012c02507611f8e1df80df03e908de11b83c48fc30b643d047198e3202c21bfc37f074d1f7e7e98d80827b04fc09e47dd80ca319a3edc5d701611f6614e8f308faf18c430547679062322a0ccc05b06ed04f60cc82fd027a1d9a3eac1e703b630d23e9c7d103d2079c63947d19ab607ac62c47c58f8a07a40ed8cfe8f9f076c61b47cd98f208e462847cb9c7e316a3e4c671097d1f1e0f381db1871070e59981c28f8b33ac0ef8d5a8f830654043846a85930b24070824c8f7f0c6c2358029009a03841464117822e01323dec29715591eee63281eb1ae51ee64b881c9132d1ede0e48bbe87c70f8c82e83a68f631ec43c147b5874e1c262c787088f6733b40ef8d6a8f630a8c14f897c8f5b33740ef8d2e8f57158430247a984ae1c121ffc3ff19351e96151829d141d1e8e1ae8028846f08dc1e147a1874a259a3cfc3c106a209a23cec1af11d91e6e33882888f3314a44af479796120ec45b3478d8bc21774352478986b238a235bc971149a2952320c64b0c822c6216ac2d50bba1ada2b8c499078215c23c3c3c107f20f0a3bec6370c5217023bbc4b120b91dd607d80288ed318bc3b4476f89ee16f23b6c42314111da627686708ecf111c2f2475f897e0e9a39bc3c11eb9045e00c811688f3196423c47358922074a398c65506d91ca60e181d88e3b09ec058458b837a0acc13c804c82ff05fc2c547158e2a2bca38ccf3b0b1e0e9a38ac9b507ce2b92384c35b097d048e553812315e11b760d988d48d6f17841d34699863a112403046718b2216341d34075a01201d2330c577132518f610a80230a2e14542ce8dbc89cf139c05846398b6216dc05841178042045a14dc3511b89048e14d89ae823b18e4091811c8b7f13dc2df4639985a0484637411d823a3342319cc591faa355a303c6550c0d18ae31786250b7d188e0e780288c1313dc0cf44ab9cc612aa073c197033a039a2bcc57d0a55154e01a868b0ce63b220c0caa918320602149cad905262aba2a8c59d00190dfe6e5837e8a7f0d4412445378c5a18ec2e0452b89ce0dfa0f6c1ed065114a62be841685970b2c10244fb9556185480844e1806a19c48004141828200a225cc6990e650bde2bc85ac85cf08f417382f689530ea474244a3816a08b2248c06300be0132242c40701fa1f8a23cc589183904e60268139032511de2c385c48003000478b445d80021c6200ec0010039112600084b8888f0004856443b80024252212c00117fd0f8e00083e2881f000439443f98002416a1e0c0010a6d0e860008fce86db000482f435980022bf21a8c0010a7d0d2e0008f6881bf000406f4325800211e2137c0011e5907e60008f368387000474041a38002390a0cfc00108ed066e0008dec832700046f240d78002035a058c0010c79013600081a2801b13dc2e0400788de14f4783828c80033f4c5f0804d000e2fac39b800d0c56112431c800115062bec4dc83e9160217042de82a706ca3b4c5eb8b7d00aa1c243a584930aa10006026800717d61cdc0068001081e18ac31c844706ce0d8c05885bd17ae12142cd8193162a0db41c08bd883270ce42a887670eda1184396835107d90136003800d0c5618e402683670b7905e64bf83e714fd01360068367000e2fac39b8449016212142cd85510ed2198421d8179000e2fac058859b089224fc0068069000202a42ed4007801a0d9c003400d809a079c0068b3d006200042078be1092a0e2c1c48e0116a6128c60a400d801a01367e98b34801b070c0fc800d064a01341ac81f90892066c0c989c68337066c0c9c11f0c4501360e1800d03f20c9402683e90326066e000840f06960ed40ee8fd3033d064e000840f076e097c60783c9032501360fc8325089201344e1811f06b2188a026c3eb03f20c941ac8001081e18cc224819b06960ed42b6825d04a601344e482d1134207741d082db04de26aa1d0cbc7179a3dd45af434b97d62dc41e18495069626243c3435984be1e6a192c44906a500360e181f9089200341a9419f97ba0f2438a400d8386013400681f904b609440ee819f04df0a941378fd316f909be1178e76833f0004207819f0c720acc14684b31c820e2c11880c7843e084a006c35904de1524000840f076e262413481dd03f2031c000840f076e11240068325023e2d84705807112750c9600681f90c46392413681a186560aca063c001081e11241db89890736111c1928b770e62124c08f81a1069602c406384b307660d7e23384ce84df112422384590a4e14ac294826f064a047c1af83b3018e0d2c39b435f84de0d662a483c2864b1124223878884df000420783b704a22ea20fcc597009a16e4018879b1fa61cdc3b741c39fa62ed20d0cba31756166c7554193968e07744e8407591b6235c1f288de8013003c76b400180020024003400180020024058871d083601d45e28bb50ebe149c24840f394ea29dc20e8a7c800f1e5c0034075801207a4058404d83d602c2017c6dd084610744f6400d801a00f40198b26801b2d840178b3480130d8407980090342000420d819f089218e4223800d00ea40441de8dc30516))))) (q (q (q (ReplayFast.packedGroup 6 0x108c47441f983f2080c0fc83dc81bb036420740b9803602e406e47c797fa35e42f78d748b9f0b1c2e747c1833a40a43e047bd9ece24320c8c19d0f8105de0c8851102ed1e860d488da8f0f06dc0d688ca8ef727244eb83e513b91dd66b581eb18b51dc62ad856b074d080e10183a68ebf09947f4826a8e6327f41d283eb00a10e961d287a1136a0b644d346cf99b60774621405194020142357c01b0921178640b87bc8b9f13a42f2424981ba09222dbcfd31ad516c67e98d668b230d641d345798f8e318a2b7c6710515159e5f9819d00c2164414543dd9e060e9a19fc3db067e0f722aec0b108921652248c019029612422aac6970cc9153e338828689f3126426744c98d4a1394274819a893f2c1c1904487832e08b2237c071035e3b421f4cb1b07d22c3a202c55508b2153a1f6c1010ee90f8620e8f830bb61ce40c2872f1d950dde1bb897d052225e21bbc29d052e296a1b6cf050036421a192c3e714b90c866e38bcf208d0c4e2108940849737d46e383db07ba12ec5e74221a0ee074c03281d5022641720f9c50f1fb106c606e824a83331964243416d84f6401c78380b108da118c2ec85f914d9049681a9032816b0f0c20283c480e71e341674051905e2b1416e8af8805700ac18e8230805700ac15a80510ade157c12985cf159a0acc1b1801506ce08c43ff822108fe13fc00b855d0f91014601586af00560acc15a83c506c62c1c136851b06ce13240f98613086a0e2c11882690cb6085410387871fa60142015c3630e4600541b382310c7a00ac2b485590ac215942d882ad00e60ddc02085250b3a20742bc85e104260e3c21b830c80570d9c118863d0a360a3c312802b055a1624398836d0c7e02d474981710b6e2e7c179898f077902d603483c50786106c2148437073620e42f9402b86ce1894118863d06c6146c3918015051e0a9c23481bd0056010c128825b106a0c943bd820b03fe052c2b384f71c220662015c46914460d9c31282310c7a08542cb83630a361c8c00a8069078a0f0c402841b086a0e2c1c090130ace02d41e385871be60f842d69053020a06540ce802b0c7e40bc7df826905ae081c409883b074e127c0d88fd31a561e7c0b686ad0d6a1ac4367872d0ea60fb41f884f908a61cf439d86910e9a04941898d3d1a362dac6a4431381963dcc7cd8e648363288c19081b1154e26bc56a892f1582282c189812b088a02a470a40b5842a07cc309846f04d23a0c103822d016a00ac40846af856a0acc1b382310ee21abc105849c8443084c110821f0ebd20fe7e98552864308ec7988f1b11aa273c4d441b185763cc419081b10de226e446d867f1b9120f668481df1b4d20d628d83670086097c74a80b51b7a08b2418cfd31b5518e67e9879f13ea3454661907300f636740ef8d048abb07342ae407380e6016c28d80b50b72005423f8639045a13a40cc4787844e3a543c347ff96b208c428d8723002a0104104846b016a424423f822c80a3404c3cf88350d5a1b3c66181df206201446a2477184620acc00a8e950ee21abc0ff86708ebf11fc11681ff0ce21d7a23ec30708f91abe28d8723002a010c74a825108d602d475b44c9841e08c400a850309fe19c43ff8269202e08fc23f84bf002d05b67e9883109121324357879e82cf010c0b68167000116f62de83f90d4920ee2368e8307dd20e641d88390c3a02a453845f393de2a4453b85f3153520ee41c8ef514ee176c53c4839921a187448a483783be343a408cfd31022077c41acd0f19ba393464e48339a82367c6cd80d11a5908e669c82391afd20c66d78d9d1a5e2dac66c482d905a32ec0ac8c94905f2804507482d82b6055466b45539afa33346c18d25195e1dac0ab85530d811e7e40a81c48abb06fc107855d0cb61e7c00b455d8aba13f2393c9ab07ca26ca0b7c1950e4d05a60b78169009911f6282847c88d315a423447698c6e1da2231c4631d59206e40d878281c3092c731840e81bb0374070481d903a167240dc2a3103520ae17f817c9053245446783e71221209e54b898707ce2a2a1bbc1cd06ed14ae2fd85d70a560e3a003c007076520960e680168fb7195c3ed44e79cc60f02271c4e309cd1a3e17f868e8bfb17f4312472986da1ca2411c9a907ce2b42410c0db02e1207e06c8fcc903b13a4272863890370a644bc45b78a3610dc0b845b19fae18e2292c5b70b610f8e29283e2902b00fc40a4817853a0a444ce46138c2607ca40ac03700763252409cfd31b623e6c6a348119a8a3e6c6d746258c5e18942de480b90163f82407c1550aa5202e79183cc86bf11bc1af4237846e068a0ccc01500e606641d346a188521a8400b48099fa63692403cb091d1e005a402c3890789200e33884f4900326043c147ff9d2a1dc23fecfd31b4d1b463b586d11f9116c62d884470b391dc6391804300e613d48428b9e8e4f063c0ba46eb87ce1dc2003c545000d19062478be28bbb14ec37540ed807203b2094c475025109062ee82408bbf192432044a98bbe12a2371c2a90e4d150e12986e28593150c164410f821e3ac20e1c1c703851fee25d80b0806700cc60347f98c923df23fbc6491db91fd68558b068b270cec73a44dd8b262f2a1d0c4dd07411fce10185d08fdf3efc1e147bf973e1efa3f6ca9b14ee0b7c4f747eb94ee0a744c247e985123894235479b8f36) (q (ReplayFast.packedGroup 6 0xb64479406180c202dc116413b8a1a143c4b5402f805e2a3a043c13b010d074e11581d289f7207c309441590420ef218cc319048900963cb83df004a025c20a43a383760e8a196c32d0cb5139e1de84ab0765137e48a88cf0dd6244226dc4371055026635b84db013225d226dc6b7149a293a168c78d05a112ae7b283c4893725844768a1f08de284a22cc1b7142e203451243f3822a04f46fa43d986d20ef41d080b6879f143449b43a187b204f21becfd318f902661f283eb12d9025604a809900510d0e4be86eb14e508060388970828b10e42e9413d9d1e0eac00b406f9cc23d72003c1450b2e1414003820f015e082c277828f027a15a415582010982132c1b084690712005c3508a23077a0f141188527048237cc2a080e9063a068c283822700de27f44ff83a5047614743758ee30eda2b92037c63912be0bc41f9807100de382c3df4201828a04f415382ab0ad2001c10583691b7a371c1c483bd078a08c406d81010945056e100834313cd04f60a2820f015e116418b8331045e04f42dc83a10d4a0e241de84ab07f104f60a2820f08b20aa41178331065e0c5c1be8505000e02bc10883690a0613fc1c484f7204e1dbc27385250e1204f41178cf10a961d9c61d815b10520f3c038895288b30df40a28505000e083c057820b042213bc1c482310a0613fc1c1831d08b216e42dd84cb0d4a0d841de86a11be60e6c2a283f90a0e08a4156828f1d6e370451185f30d82209c76d8ee301e5116631e822d0142065c0ce8dbf055a02bc27b828f0fea0a3427d83bf082603a467887ed0f7a08ec2a58c3b02b6257c375847b140d0df60a2837d045e0aa41ffc1d31cee3a8a1bec1c716660514003820f015e08c4113850309fe0e2427b837d06d216e42dd85bd07790df66e38bb1016d09f64ee842312c905162828007041e02bc105821109de09f426084971bfe3904257836107120e0c1be8eaf0a86097c7de804707fe0acc18b8331045e05121ffc7c105190df62828e41095e125c70f8dff0982001c10780af0416084427783bd078a036c1ff8fbd0202128c118831706620a940a2c6d3028a115c1eb414586fa3a3c2d68e57033a051222bc9c500ea115c28f8fa50eba1d8c3ad86d70cfe38d472884da88af0d1c33289c500ea10f4054851f0ec619fc728877b0846255454c895087ff37fc83f8497000e0ac43fa835307af3f4c22c43478bbe19143278b1c84fb0e24003820f06d209f4117806519e20cc418b8505015e082c108834707ae18c439b825304be0e0c22b43d7862e11241eb8535002d0d1e003836904fa08bc032820f04220c7c1a343d7888e409c058427d871208c4282865b000e0da410780af0416084413e849b07ae3d74129825f0a32137c1d38383097a0ffa28cc231063a001c1b4820f015e112400b43d78abe0ad213ec231000e0da410583bd078a036c13e863107ae128c08082b487af150410780af097a005a13ec231063a141432d800706d2082c28c86370a7a0f5c2ae869904ee09ec13e8eb68a33001c1b48231063a141432d8449088e02c411385030ba21464159482f9f3e10120e8c2ab046104e6057817d1b8236fc07e8f8503a204e2130c62704c120b63ef8fd31065139e18b822f09cd146628c828d022239a2390c7211dc5207662881dd19c9205e61b81df18fd203e4fd8abd05ba2a8a203c087080d019e1b080668f7f1efc473880585e2077467d47f983ba311a3dfc4931f86071238cc9b313ba0b7c4b246d386b23902360c8091e6203ca235c46b051908e60e28fe3047119a675187928637189c18d463998e23f446c1458d92f6262c16d897c8aa7131c7134487815e0904166847f090d13f626387f882db3f9c0b644db92e21b1c3c889968913320c0ee8d1088b331ec0ee8d08863718bc31b8718827b04f40bd42c9898e19ba0b6c1d50e6a0b240e14091862a3d82003c00701221f2418d820f015e0844015851b0e460cbc198822f055205b40b3804302e23a4c1dd846b1ce2015c1848f850f7e18dc2c684fd0e6d059e24d850507123972003c0910f920c6c10780af0056146c391832f045e0d8c5838805008605c4137846b02ce04fc00383bc87ff08547e984570aa50246015822f1f2a02441b3820b041e08441ff825304be0e0c7e9903308af3f4c66186391a2a203c22b845909121b043698d45158e34ba1ffc02b045e3e5418f8367041e08441c483479fa6342c81890331a2a418c2f7815b0d661b9417240d1855600aa048c20f042200ac158851b062e0cbc198822f1f2a0d8c1b3881702e205340b38e711ea6083c057820b0422140c27f83830ede0ee40488fd3068e0ffc01b8cb5196e034465243ff9fa634547e983ff1062367469784db1b410ffe0ef8d0b19ba341426d8d0681230ffc01f809087ff360467d8d7b1a7211346bf40919f561c0433a83ff1f6a024403d8d26868f0d1c01b803f194d0d1e1a38ca71a7a34fc6a184db1a350d1e1a387010cea19a40ef8ca91f6a3472334cce919ce19a464b481786ce00ac1178f9500d2083c108838902fa0f3c4098fd32065204e7e9882c879f254c4f889df13ca0f3c47248119476246c54f8a9b1bc229923ffca9b13de0b74534463b8c5e18dc31d87188f930a9401546c7956a29543638b72883327c454f82dd14d5103e14f896487bb15f420c4203926a) (ReplayFast.packedGroup 6 0x1f1c6af8d590bd63572239c1e90f65118e11184ac88bb1fe466e427784222b9a0eac1d5053a0a8c56241d5934a0a7c4cf41c38c5e189c0e181d4839b189c13b81cc88af1964154884286370c6c1ed443383221da414543fb823e1a22185c5cd05ba3b1a0bec09f20821414185843902fa0ee42198303871e0f34109416f87be02bc341816e859f1ccc1f585a884df030443e822c83eb16b40fa87a281f3027c07c426184121a120a2c0af07f503e618580f9092e126481e40f9861610e407c8561207a09840038f8881f3051418584391f7a03e407e8dc11b7e133c746835f002e12bc109903d059e09bc181823103fa0d9c239426f959a0ac40dd826e875717fc2fd83c10b210d2e32685a4862f251c4a6426f86960eaa0bac19503760c5c1f9826f08ba05d2137c19503760c5c13744438e7e061c7734417855241da20ac64f1dc21fda206ce25050e14ec1d343fb8a02181a1f9c32b005507de26a81f6809300e4024427b8c521f5a0eac27b03a90f666e38735032a411a1d8c62715850eb625a8e2c875706c4146435186a2173c05842fd879a0b32165c1e903ce31fa040c08105fa13a4165434380f6418219fc4951c790c7615b8a18810f021c3dd431987b21752187c2270e390b3e31686348593158434a42bb88520dec1c7423783b6343208dc72b1f11038e2dc82368107038c041840d02350a8653c861d152d0a5626a83fa84932bac50741cf8576073a116c2bb045a06bc49741a7834e1e82120ce1304ee3c8a116c2bb039e26ba115c64508a908a6496892f083a24d2108c76d1421082e2ba866083eb00841d687e682ff2c1c0bf41cf836e1b720e6c3190a7d05c654783e71535059e19b83391b2105067ef89a8805f00bc3c1413d887e110c2228afa802f083c00b4117859a3fdc0a040fb92c23dbc4b240e583aa12dc72b87fa80ff08141d8807f022d00be48a83e51221005e0038016804f0e94038822a804b01c44c24017845203ec117801504160094108850509fe140c0b8855f002e009c131802f0ee63e9c2d884ef07120e0c1df839b01ca17740fa82c90be601a41b385b702ce288c2e986b707d6131c4b140fb804a082c10882290a0a13fc2818171002a157c00b802704c60e241c183bf01ca03ec6ff83670be60b2426b85dd076503ee012820b042208a428284ff0a0605c400a855f002e009c1318389077e039407d8fbf0bba0ecc110813d0d82065414a40fb804a082c10882290a0a13fc2818171002a157c00b802704c60e241df80e507063e9c27783f30766150c1b180fb138a07340e3851d0c92193c3218b1a839b19c42b784bf032a18c420b40fb8fbe204c18740278abe3e9c00a810101f609641dc802708fe128c74a81cd039e1e4a013c4070462009c277801507061a644168099138a01d422b80a70982131c2a180691d2a1f144078a99211a18fc0d283328453009410580150ad2116c26684cb04d609943be853701fe040407d84ff002e01bc3508241047e19640de82310946124482c41d7961a40b20b3c8130c25021e0f381e9191d00be28184ff093608fc4124025810e05c40b38505010e05c4757802f045e3d747e284630a6a14e4105850309fe0eec1c18015045a075c19f80fd0049021e017850309fe005432c806f89ee17142658550805f1414108820b005e05c43d880871c6e01bc292408782e23d7429c8fc51d5e08c418e83830cb61cdc11382290f8a01bc07c80fd010e2c24116c3531059039e11680e7094500be01780150a0613fc27b82310a0a084410583890ab21674352847f1cce0a8471b81bd049208b425f856706ee1462124ce37063a085411281cd04920b3c1c1815b107d0a8600a838305423aec1b484bd045a065c2b382d306ee056c3e842a181f203f46df80870c46128a017c0150a0613fc27b85050422082c27785c3207e170426084cb0d4a18fc3508389078a0ef41d58545059e0a8420a815b0c721f7c4af874307ce00ba150c0e91b821e6c1bb85b109be209c28f87650de616141a1406f80de056a149c2a10525116604f84da83a7017c0e944078b1e141a175c2eb1e650f8e18b87da87b30bb47a043a18afa1f0a123c307048d05c61058211071205c41de800704ca15141e281010a0613fc00a83830592404430a875f09ae37fc74a83d88593101c09e4171874208bc1c484ab000e0f141f1817105920d4c83b822110363f4c3e543e3874208bc0038389078a082c00a80fd09fa0b221d0c3890416005411880070f6216c418e83bd078a140c27f85050cb613f41a9800f00860fcc1d083ab07c61e4c22c42c98f0616c40a882c88d830eac3da4415882a0f1235bca1d144228a447883e11449174e5058a1f0ba6284a27ec38d07060f1425581031b7e3704043880706a5135e0c8856e893708fc338828b08b311fc26b42a185422a92187c459093615743258455061e258c406895a861f192c15184fd11de0c3c50a4459944211644784407832a067420346998ce2177a31dc09f1f4d183e008860e8c2733246ac815719550b264c388cf130a0b244b445f3813a011a2efc1910511174e286872086870d0c53b455d83661e1a2a5c6270c75075e0048ebb03ae319a2a1c7dd06d1150603283688a7b07ec38845259fa6353a28ec099138a2e5c03a45199fa61eca283c35b07b508ae7e088e7124e))) (q (ReplayFast.packedGroup 6 0x18c121453d8b06151a007c00f0032072c27a45398a1a193c7ac4427884e2d6468c836703be36e2213c3671b7233042138db08a6f123c802411d823a18ca0b2c165001113a6118821f046913962c385690cb20aac2e044b5813e39c214fc29f098e1604194861f20d11206198802a88e310d41ce87aa880317b417243a98e9a0ea20dcc1b9036e24ca17ed0af05f904662638118857b19242a94279832a09e2049c65101250a162b082bc848f091c3d4403f807e0a12009c02100250c6632b831887c341ec25a43ab836e0f82137c499075501be137806e87bb09f44ea43c1860a18ea067c1bb0cae08bc06743b1860a3ef21cfc22d09b90e5e23684e107b901de03b83968637139427481a285ab395c1e042838ab2070208dc505023509fe068845a84c703443e4859483b3079c1784193845e081411a4115891e071204ac48f1ad9018e6f380950966018c0ec8115032609fc1338f05045e2a240ca81bf099a0f1451382d5086e0ec208acde700c612cc0ec811504fe064c04a826709820d4c240409580c641640318401093202542da8e8c812b098c14180b1096606fc18d84e909c204340c98063012a14dc0c84263850602c425981bf063613a4270853903220a0c05884b3037e0c6c0ca827f073e126423881931bce3a3410686e304c60ec229cc499037e12cc14180b108e20c6c0ca827f073e064c0318de71e0a08bc1d88263041a14de1b3804687630c340ad8524832712cc0318f05044e03540ce818f037e005c1d884f90b6a11fc30c8045012a15a40c943b180c63c140df818f033a379c06a84b303b209fc1d88017042a2a2429acfd31a4235b47268cac8763011404a820d04ca064a0b5c3b7076105960b2816b009914ae72b8240857b195415e400582420012049c64d0c8e2c72043cc3b0126021a032c0651875147601d8fee878309041e0836889d7275c58784eb1635138e49788d507d624ca21dc4e303b105de0cb817681cb10ec09f80e489cf0d841ed420b8416266c2bf89c687ef06dc1fb44bf9fa6332a139c1c90f02187c139447f8b5e138418d44459e2637221d0cc050d990d461de835109cd0a160188c2e83071e2c1428945083e252a096c3a11c0904660db864b00e20fac1518dfb1ed604b431081870306046217ac5b90569091e17a8a19048d0d6600d835888830854011847e827b2b7c39383e707d62b8a019c13d0065024609e8090887f04f46f14413827a3d1a208c13d0cd50ea609e8748870704f43a3435d827a1aaa187c30f05650c6e24c82c7074d04f6220843f06ba10a409e83a9077d04f61c1831b097e0eec1dc8411082618bc0ca8f5f02790e0e2228441087e2bfa1aec44515fd0c6e1c184bf077204f42228441087e2bfc44884a90a3a0d7418d451d897e126428e435d887e111409e844115fe0dec448835d07da2a0a28ec445087e300454145199bde3f1a25fc445088210fc25f8afe87530ea409e45078a963db225fcbaf02790f561a783d4836b06d48214473952a12fc02542bf82620afa11bc7b308e608da281cd4503be339213ccfb904f1012e7dc804a80033ee400043ab9f720eaa18dcfb906350f667dc83d8861f3ee418740e39f72038a072cfb901c901fe7dc807e82733ee409c44ff9f721e220d8cfb90361138e7dc86ae82d33ee40b444e19f72138a26acfb90e5113267dc85bc895b3ee43f144a79f7215c2224cfb90b1510ee7dc873487f33ee4304401d9f7200721e0cfb908910d667dc843a86a33ee41fc42c79f720f02120cfb906b1037e7dc80de83473ee40d1419f9f72067a0cdcfb90335064e7dc819281af3ee406b40b19f7202c2026cfb9009908d600b821283833ee40e084c8839b108c0d68f5b1c664262070cfb91cc60fe205ccfb901c2008405c40dd840e0b1c1768fb90b7609440d180dd0bb23ee412880d9039a08d406e824106a10b1e7dc825101b2073426a84a706be41fc38882c7095a02c226ac25106620d7c29e8230894f3ee40fd822301b9122e35f8f9c88c7161c7af4243a0ea4162009c01304861fa2005c15700150b8e01d82e288bf3f4c6664421891a1aec3b54401844e3c12156c98b05be254a0b1c4210b9604cc0d586f10d3a1b9c30181630806100406684e080cf0d9c0334117815e082404e8116852706ec1564141852605044de444792a601c4472400180560cbc00044058ea603d21e6c66f12a10d261e6838e81eb17b4245845e8197032c01a81551f663d1407a433b85721a7a13cc2790e690cde2878a2e843b1ccc39e877907d6192c60185770b563dc20c5ce350daa1e420a7c50f0439032632484a680970e9c23884470c1500ce03c848d066e13540a9814f005a1e5476683490066190c37b80bb1bba2c8428785230ec6062c064804b167d0a562478294853717b42024235846a0a6a176c4e508c5073631b81cc80bf017c849422d85da423a0e7c1cf0459069e0d681a682cf0cec0b341399f7a04e21b6c36d1ced13f671285de83f302bc0fc44f78bf214aa26fc31f0fc10b4605782d080e702bc03944db8862027c347444388863daa26bc7d5205511e62b4847887ef030c34086cc84df159426685c281df06dc78a826e801700d470087010d1a012400580ee86270fdc35c428588460c4a088c111050912d6746907f0a9d126e6ab8d3119d635542268d508923) (q (ReplayFast.packedGroup 6 0x12642b0806f007a12fc75d83b90776002c1cb80d312be01c40c1403d8b6a16bc0258061002a132c03784e10ac216c40198333031a0b0c24c803d083614a44af811f06ce002a01ec00f003a39dc0258061002a0b0c01985b50666063426580170506158403784d10b5e138479e8fb70b2e02cc01e80bd1a6e35d469182b9019610645168687121502f6007801d1cee012c0308015058600cc2da8333031a132c2b0806f0b5e138479e8597016616c40c784c1076a0f7c03ec8271052406421e8336807b03a402585b1098233ac68f8d311aba354c03e80bd1ab20ed46a78d55007a1bd4766844d08421bdc10b8ddf1c620dca05ec04b0932106c294895f06ce0472059cfb7009612643ff8ceb1a6202cc6ac85290e8502ce074804b0b620ed46a78d55007a02cc226811d06ca3542019c03300c2003c17c82e9041e0834180804b0586005400e8e770b5e16d4260806f09c20e3c1b0836708360ed40b383db017a2614073c55d018a258c4ed87511345031609d8ff4817b15e414b83250aa500ce0078207041e083400a801d1cee16d42d7804b099613040778367097e002c61f86cf09b238fc076865f062200ca030c00f0461008e2d7804b1f11007602585af001e132c72d8e250a761a942b482310b5e012c72d853b0b6a0074145818f033a0ccc17481b0803b16bc2da804b06da0ba4199818d1e79003e030801d009616bc007822f09960854011809d013e025c27a802900be06f4212401d80c202f400e80170a760704109401d8096005c2d78287044e007410940bd80c208342da84990b5e085401184cb017a083c062804b001e0e3c1b383bb0be608bc1038191086613f402f822709aa095c16281690619031610a80230b5e16d4025849908fe1384113840c80c30854011804b00c21e34062406186ce0182062c5150335018624c85af042a008c26580bd0b6a08bc0308227003a4164190819b058e006c2be824d076641646e384cb179e017c02585970ad20ddc2d8800b01ce12fc08f858d018a0c340b483be818b35546a880c51a61039e0048165013e08d2030c04b045e12642d782150046132c05e85b50ad20a0c2ce851506ee3edc1f784e10016067409c8061033e039c288815b061a126a073c5f301cd067e2d8801707720ed425f811f0b1a0e3c106902a82730d84823410d8aee019a082c2590e0903be2ce84e10c3102f62ab8441033d024633b867f1c6a1d8c06486cd0d8d019e1a5877f1f2d012e2dc84991d1a012c1b383d6809716e427c82af009641fc5d6809104a6001c24c84c1017a0b342438551032a065c0338116817b3c8c17e856d041207bc1c7841b076a101c03a89c5014207ec04c40a18a1e394c80c8e3509d61d6c38940918b72126474685b920fe012c050809104be0abc05785b9000e1264260855f0ada0e9c05e8075138a01c419882410a5610a41df840b071e0d9c04480bf0cfe1d8c28f803f05e20df47e985f11c1a31da05ec2af015e12642af83a7096212bc2b68f6d066214aa050c091009602f42dc856d0e6200ac025825f055e117c08f82f0812302442dc907e812303bc197833100960a9412f82af015e02f42dc8007093213042af856d074e13fc258852b0b921024214850700ea0efc10589c501f606a4205838f0112024402680a1018219fc3b18555137200e44ea4091811201d40d489c5020a08bc04c83150a1e024421f8131068e190c56440ef8096094c15780af017a16e424c854900560acc6e9855f0ada0e9c1d28a230cb6271409e82d5012610a414f83dd19f9012e17a85b91d5e0abc05780bd0b72001c24c84350ab6195c13d8a951caa08b402583e31ea212c425982b1051a2c1c0c7819d021a12b43078e4509ed02f607780bd0b7210e475740ef855e02f417a85b90932133c0dd80bd0b720ac425a89190612027c09c40bd84be097404f8e368073143401c407b815201de2868e2f1dfd015605480ee809306bc05e40398c92148a005cb2f0a92316c18e8c27007216c4005841b07120e046348c5f00f6134c1b08b230f2a3b3462e86f70e02190c6ef871f0cea3ffc83083910b960eec1da84bf18c241cc1e48bf91cca14b41d4400b8016005c634400b8b62316c632831d184e00e4597849909de12341a6838f0dee1c041b58ddd0e0619d41b08c5d002a0e347468c330dfa01542e38c61078e0f441dc84bf02ae1e3c00589c5009202a40d7850d00ed0e3626585b508fe0bb4716909d18850c7662d838d07160e146348c6518be1234106820918b2310c28e85f106761a7c25f831d189d025624a8094837f164418384970602119c23281bf0d4a0ad224bc591041a16542c882070afe085424b85348b2b164418082308aff1644183830108ce11940df857e8b23125c34a458b854a39da2bfc6a50f6115c60538df88acf041c13940bd814e02f22b2c6110c36148a2a8c2310656084a280c0150a010e7600a839c8a970a3c0cc8659066606942a586430aa2154c21185591d7a3c941178969052e28aa2acc909052e233a2a9c985052e29822a8c953052e27922a5c987052e298a2a3c0170c0e05143154543834e15743ce45058a0a10e42b08e208a7f1964006440f881e256228bc0a90a1a0fda25ac1bb0969145628a877d0a2e16720d5ce33035511c628283010591090e00b8470835706ac20f8fea80c7) (ReplayFast.packedGroup 6 0x29e4538897d14ee0fac29c836b002e067e04f838e833724344be8a71002e29e421c8a770c9e06643c183eb0a723bc402a4199873a1eaa0c8ca7914ee027c4f48089121a29c454e867d12fa1cfc00b864f0e663d6c6b8878314fa0a1453a418f8ac219545e04183840224020c0c017059105fe2138c9282c70b7c0b14117841a045a09ac1351f0105a67e981c51fc61f3207cc27b02d1020601d80f8802b0054040417b802a07d20bbc0150a7d05c600a8242801b0054006416d802a05da0b4c01508e5059e00a846a82cb00541f64145802a1dc20a1c01506fd050600a878c827700542df4139802a0fe2096c0150909048e00a86a4823f00542d3411d802a1672086c0150af9041600a81428053005401440fb885a148207cc7570c81031606282f081df002c0df40a198ce002c67c80a118d503b60bf84fa809b087c0e18231054a0cbc19881d3096e0132073c07101c3110c39940dd820e15ec1ae853104e1032e296852f06b9013e027866c818b07ac060cfd31b0902ce0db8eb91b9102be044881881371e942074081827e118c745818f0135013613c80810099008e48d8915083a244a010c4930a6d00460108011004502860ed8c40813310a430a40958d7a0f8203fc1c9043101f64118ad480a71dec58983e8809f134c25083390906118402783391bbe197419e805320c101be0b8898a80cf09d41ac8ffc80c309d4197833102d900f6195800e80733ba47ab8ebc801f00f411780610dc639dc32c8333031a0b44005800f04d2151c0cc84c10db20f1420d836700710186005806100ce115c7df40678016003c1e14061807a002c26684cb0cb20ccc0c6800f015e1e3416987f3078500f6003803d0426001c155822f0016003c1e2841b028a0aa4260808900c220440338071035e02fc33e873f1e4e2a5c53081731469019e48a891711ea06cc7754061930e26144b48687119d00f600580af06361a94007822f0cb203841e14033807e0712007c00f006610d4005877d08ae19642e08583207e09041b38333031a1b640cc841b098213340fc822f0ebe39dc01cc579102201f42a587ff205500ce007838b0016001c0078457076e02bc197822f04260c6c06e83610d4a41bc29e878d00fd003e00782ab001612ac37c80070b660aa432c838f09c200cc1498521215e05ea019c659001e16cc155800b09561be4003838f09c20ef4057860f09921a941d78b98801f133432c8333031a002c05786d9207e1df42e0800d077a0d44120858306f204b2005c04b0932003c746803d17e6031400b803900660d9c03083b9076a1dcc0058095097e01bc0ee8ced19d605641fd4061801e018401ec0c5007200cc1b3800f09323a340258549098200f4511813d138a01d4050856d013202cc005833503ba187c67580670e3102ce0f38fd30f9d026614e836700960262050c0c5001e0d4a04cc071001500f600b80390066003c21b80f9013e084c1d8865b05da129a01cc0330932003c746804b0982005c01e8bf3007202642d84061880e13e201cc04b0932003c746803d17e6005c01985490982073c04c806100722bbc559810d162d00e60e7803901420f3c19a40a180720cd480d861f00ce2c0201ccad5135e2bc45538ebf00722e747bd40618982003c019801700961264746803d17e6026416b854901663c842718061087a0282059c4c1001e00cc00b804b09323a3401e8bf30132073c2a480b300c20c5c06084b9021a2662060c00f00960d9c005807113b102ce260800f0066005c02584991d1a00f45f98099039e152405984e307260cd430f8067127102ce106844b0836012c1b384c1001e00cc00b84991d1a00f45f980990016073c2a4838f06d601ec05083350c3e019c03889bc814326a41678ad88133048c0c0891d0c9e0504048c43d01521a5c20d8ef100ed01864d8818115ea0b3c577403d801e00cc0308499048e00f2030c2d70066003c0258549098216c409e89c50ca20c8c37686ef0ef21d64291861f0a1a16944c14033802a0d9c24c800f1d1a012c83f80c1014200cc2a78803020a17ca019c00f00960d9c24c8e8d0af20054007907f0932133c25780c11d5e0284065804b00c2005c1178e8d098201d404c80a7138a143c0488e5101ce041407f8033034e02cc044821310161862073c0750132029c4e2850f0122394422c8033034e030c7e98e3e81970d9c1b0849909ce0bdc1dc85f281430304030800f0932133c00b822f0982025c15d80c5042607bc1a4841b076a101c4e28099014201d2062c00f00960d9c24c8e8d0af103060078499099e12bc00b907f1c3e08bc00a8e8d0096195c180826f07c6090473d81a5031e1ddc2b780c1012e0c0a060c00f06ce1264746804b098213dc04485790167271404c80750a1e029c04880c080df07746794061801e0be4757403381f600ca01ec00f009612641f08772806702cc4b0402383fa128a00ec3050425003e260800f003a00f401980230f72236c4e989710a1e154c3c085631c6a275c3ad86431c4d00ce0378023807a0184019801d004615a414b854b14c902f628780a707ed02ce46583cd12c501be02580150b6a01bc2da8061009600cc199818d034a003c16185af0932130423684e11e7a3e2400a80b308361e62059c0c50fe2039a01ec569009616d403080330666063416180150b5e)))) (q (q (ReplayFast.packedGroup 6 0x29942608659055201ba050c087014a00940db80f90c9e005c23887831e4a04648258ebd1f0225e420d839f1001021e02f80a501f2009451d84710141017e052802501f2017c04380a18f0604644b44087804a017c052808713be3d6c39f867d036e25a40388dc9145d021e32c80a500be009407c864f05fe0b0c4b4800f051e03ec03890b314660eac518841d0736161c82990a302de101c0ba83bb010d017e0508025036e03e405285e70c9e3c9475e8f811f0602cc3c1805f1002412c26d84dd14bd02ce01280f9036e193c7928ebd05fe41ac07d8a5f02e63e8a050c0b3014e03e428780250c9e028436587630f022dcc064852303ca078c4f287830552004a059c025036e03e43278f251eb5028607c80250e8219fc38d8ebd1eb6374420d80890141029611780a48143005c1c7836b0141029607980a50836005c09680b30332009407c8f0b0c9e2a1c054847b131502ce09680a5083601e407980f9014a00940598153083a04fc2c286f1016a2a1a0a9c0a501e603e4012813f0b0a1bc405a8a80827f0a747d140b381e604fc0128953088e0a7405989ea827f250c079812d002a054c09f829d0b1904fe079812d002a03e401281b71c3a04fc77c415381f200942c28f31027f1bc438d80a5083603e40128017033e0dac7748178825b009407980f90f0612e417d897e814b03e40128ebd0e8a1bcc11780f30b0a1ec401280f9045e03cc5c08ebd0e8a1bcc0528585051e04b409e82f30c2e0ab209ece67001640fa096c0f301f2185c2c640a5804a03e475e87450de608bc0798b810b0a0b5c0c087b080d701ac052411b845e03ca07cc02502361e0c48b80f9130d046e08d80f3122e04b4053822f146d04b6012811b01e611c454f8987122e06dc6fc867d0e7e08ac7c18f5b104e04b45494107820e066a090c5d708563e3208dc987004a046c41387d8823704843c1831f004a005c08d82851e862a7c8528375025b00544f8411b8242046c3c141218972009208dca93063e009409089f11e16107c54f82a1051e046a090ca93063e00942828a9f083a0a7415040f9836e054407340af8152193c057406f804a262c03783eb08ee1e0a05ac0250c9e06dc00b87410cfe1c6c2298a9d1dd2106c77840a191ca27c477489ea80bf1e0c01283eb100241b47d14025804a1fac4c28025051e154c0a886590b12017c174800f0b89017e4c2802502a211c454d85530b12245407c89ef016a0a3c53487ff0b9a04c405080a700bd02860508e5081f3009414782c302a2261205ac915035e2612050c4130ced009654b8915004a02d44c2822f014102d648a8a9701e619444c280710bd22a0a050ca35014e05cc7288a610cfe0aa43b182bd0f05009607c81a9004a245202fc22f146901460ce805f051500e601d8af912662bd457880a1141e3d6c32781b900723c94523403980762be457a8af10142283c7ad873b0e9a1ce436d84230c9e08542148039158a0144160830b0b9a073415f8b2109e6122c2fa403980762be457880a1141e108c4998af50c2a2b641b58038803f03a400f40a195b210c400b819f15ea10c409f893315e20dac1bd8539013e04f40968e72807711f4079402181f2008401d859f0b463f4c6d7402181f2008401dc1e90ff9008601080f903d20282010c0f9002e048401d85c30f06099c1358021038a3f4c35686b51bbe1a2c3968b6507e20f1c0f48dad1b4240441fa80b5041a36741a18cbc82072c8417c853281f301a4009cfd30025035655c829713b1034e2f885ef02fd02e60ff83ee8013083404e843501f2005c0c0860d152a40ec00482b5056208bc32b822d065e034c05c809702cd034e15a822f00161502050cfd319b1002604b818101f2005c54a903b0c1a002c0be80a10012035406987b1045a3d4206ac7e91036034e0d484bf088e034c0ac87d280130e1c081800901aa0a243c940a1802e18342a480a081f3005c34a800b13822d6402e80570d2a10d42b5855b04f603e432b826081a303442e140a5814a030a046cfd31ad902164c58071123501e62b0819080b71bc4374871b1c6a39f42e38bbe803b08c410f809f003900de2f680528027004c1b381a8802706a484080171ada004c02d8cad010a12fc0aa8d4f040e34840ab8d6902a600dc1c08d63046e071c71180790d5a1ad46ee8ddf0ce62c847ff808d0a2611143c04085838206a202dc209041a34846a783850716358c6b4851d0be212fc189833b0d3e1ae46b28d33056e0fd406d8fbf0a8a2d645f983b2802706a40098cad16b208da009c1a9002e35b48408037037e35a40e182071a9e17c400986a71ac5004e0429081046e016c10f8f071f2a3f8425d82b700260b8c0148043097d070e01b80171ada34841fe8fb483833a5411b41bf806e005c6b683811ac60ff47e341a99fa6316a0d2c1eb1a19066e33d86770dae38d41394191802e060430285010bf903ce0c8841b121a03cc4f481a914e229e40548a770c9e114c39f867d1ca225f20c8c017032229dc5388017033629f40cc878314f224341b5853907d625f2057c03906d602bc1c7419b94ee03cc4f48a71002e243453c842300720dac0c8c191071d03ce0d28a77086e066c486897d14e2005c53c81bf01e6005453983e7036214e20dfca77086e2434538801714f200e40d8c36b033d069621b8783121a) (q (ReplayFast.packedGroup 6 0x8a4227804f8e721c5c397809f009e0dac5ea404f8806061477f8928805b00b400f80b315b63e0439f867d015239444da402d803e000c059802d083a013a016c01f0166000c016804f809e02a4569404f9f021cfc33e80359ca226b2016c01f016608ec05981b71f021cfc33e806b0e721cbc0a6802d030a061c05180a91d9621dc4d48f810e7a1a440db8071024e1d5401a80cd0cc500b67c0873f0cfa1ce43978717036e053409a88191ca201b44d48539101a10f42fb836f009e3f1a00fc003016624c457b8ae9036e3e0c39f867d003b2b5c0548df91361005626284f30a3d000e00e80b30072000c00f802d11d2073c4988069013e24a42868dfb0982079400a8c9f016e0da2016c01d00e202cc001823b00aa26a200fc01d003e24d403889b4803f08c40598003003e3ca4211814d047603bc40c8185028d007e0a6801e800708c40018a23042a00741fa80b30476115439c8717003e01c405d8959136a26c44d48eff06d61b441608099133d007e00e80b3126223a410189290a1a07ac7a54003803a0fd4059823b029a007c0e787af126224d44a189250622173400189290cda1154286880d0e06377c39c8dfb06ba13cc27883430e2e130c23081610729007e0a6802d07ea08ec03889b1135206dc2868f59101a14641a1401d816608ec00e89cf15ae02cc045801d01ce08ec4e781b71f0204d439e81870d2210c44d48127003e008a073c23b139e281200ec08b126a23a41188931016610c45a581cf125214344068dfb0982027c01c801d191217ac2f88c8d05e218f40b6811d06d212f43c2401d802e00ac2d0801d0045022e059808b029a080c2148808811702cc11d89cf15b60d04059823b08aa1cfc33e80c3014e273c522823b139e21dc21184550e7e19f405f808b0186028c0c3818500d61d6439e8725029a2b5c07781f101ce37ec76c85650c3e142428584f31d8a199c1e98ad10a922eba073c42308aa1cfc33e80c3030a07c44e78ad710ee02fc04580a300d613140738e010dee197407589a881df0b5c4538abe81cf108c2148da4816700e4059817115e502ce0118aef0c8600e4059892f15aa02a42868341135e01c472886df0cfe0d3c3b18523098203962b480d106d102ce5778a0b125e26bc0d78071002e2b546e486770e2e3ba421b81b081230c1401140398166005c01c84c71d7e0394073802f012226a2073c0b3007203940e783eb0232105449440e5925e26bc2378ad48073073c059801715e224cc4d9807115b224cc01c80a91b92176c33b841b04921c5c0d88ee881bb10f42fb8dc9098203261a7806906d102d60778e8c81672bd45778931036e2f4407389b0815b428411840ab8462087c10a80a59c9a34ba050c50d0e25023e3868ff0810f0994011407f84ce008a037c00f08b5017e1358022805f008c02f802f08fa2382017c8d5004a00bc46c88cb02c62d0202fc05f00fe238403788da80ff1764784406f91ba017c11788cd0a1e0c54174802f11b2172c01288dd0c9e232c6b88efb0e720e6c1ae857300de237c00786590b8a01d6155802280df15dc2ba88d11bea235a02fc0251196069c46980251196017c47088dd010a236a017c8db004600bc03788e100ea237401288cb0aba021446982e90bc6052416981ef1eb61ce471a86a311a22374466850f00fd02167ad873b0e9a1a6c39c86db0846173416e8b51015a3994011823301d2152417c826880eb00944658f0b11a901be46d80170bae10bc0c78f8d11aa11f47c38f3100ea18042548baf0b1e0512017c02f11c2017e23e8022805f236c01288cb1e1608bc46a40258782008e037808f00be00bc47280f9004a1414043891b11ea021401184db002a03cc4148e1d0be207ca042c085011f017c01281b3119d021601280f91c9e1ce4397808500be00bc472808711ea143c282891b000619b476d84f109e63fd418a87a70c9e130c11884610746136c065890b026e244a017c05f01f2009404780f3045e23d4287802f08e2246c2118f5b1e961ce42608e351ff624243db890e805f03e402f808f01e608bc47a850f004a06b43c182bd098e1d6c6fd8ff5031600bc20f89091e86244a047c05f004a028402f80251e16246c00b8181050a0b5c2cc8912810b017c0128085011e02863c184b9119d0216047878300be0214472802501f2193c07980a5123604844898d710e7e1d6408d80a0814b023c3c1802500be021447280f91eb61cfc3ac822f01430af447a408f804a017c04288e5035a1e9c07c864f011e246c2118f5b039a1cf439c873f12161b5c71a8759119e0284079822f05d223d400783150a1e389c76d8483098613c47fd89090ab203740e48b730d52086405586c303ed02867858024811f017c04288e5004a005c2388181050a03cc16b891303560d52042c06f010e02141d18230810b017c037808711ea1414485808501e606ec17f865920d6039407d89090046072421b809f1941021602f85051236009416d8f21010a3872043c05f0a0a08bc07988cf011e021c485408f80be00944a18023053a1872043c29d00be009411780f30a0a246c16d808f181602164148015004501be3c1805f004a233c037822f0f06017c07c802511ea233c399873f0eb20af2037c4b901e5017e05282310142017c4c58087014e03e40128085023205cc05e81350f06) (ReplayFast.packedGroup 6 0x8c4238803d12ee0a5c521807d004500f603f896b046201fc4b88083009e00f44b9864300ca143405487e50192176a03dc07b046101fe03f823100d600f4038807a80ff00f40d7823100d6005c32c8065051e0a5c161802305f20ccc0c6807d1482278451f8085147a3cf42b4849d027501f6118806b00ca11e203dc075002501ae0358a5500d625d401e823100f6296406789e300fa106c20f8f8d0bae294203ec07100d601f452b407b807a01ac52b897500e201ec03ecf4f0bb501ee0358231084610744f184db14a1019601e806b0982019452b897500e2295428b8a4a80cb01ec118405585f2008a01ec06b0462240c4828901009e11c44838055007a003c16182e911c6021447c4055805e08c403589051202015403f806b120a240c11889010c9e019447e90b3051e116c011406592062404327865908ee3fec1478c1311ed0156034823100d62414480804f005e11c4031807d11fe136c02a823100d62414480842300f60da4214806480fb08c4035890500d2240403e807f87ce23f4272802280fb08c403589051202107403d89030c9e1964228873d0e4a01f447e84771ff60cbc1ec876680fb3fec1b483d511ed01ee01e800c80d701ec0c1807b046201f4031806b00e201fc041c423083a254426d896e80ff01ec03f806b80f6013c041806a80fb01ec027806b00fa020e01783eb010501f603d8231019e0154038808b0836107c03e408b80f601fe0358071098e10f44b5407d9f1a175c4b7407b80f6131c03e804f00fe0fac08c8083882a23ea03fc02f0a2e25aa03ec971120211bc524407b920625cc52981b705460382035c90300e225ca031c90700e225da02ac8e300e22542027c1b7036600ba01dc50f0982265c80c8dd10836022401cc38f1bb6264201ac0ff0045003600680910021003600880350016132c2668017027a1df41038361009e08c40069047093e06743c2400d802e13340058035002204f4103804f039e000c106877d05ae132c01c8123001a18fc19386f10dde1b9c3ac803b071e05ac028c255004500ee005800d0c7e1df409c82310006081c09e82d709820dac1c083bd01b6020c2e883710202050c1d784a30032018c028803b1e41014602880550142284c77e8afe80ab0a744e940519606252c03d8b188073005c01c404f8efa19640bb86d9007311d427683791c0a0e041de4011801e08c4008821f0996133400b80390022003c274403b853a257a01cc13d00161df41c2838b010e13b474d4011801e04f4005877d008e0d9c0088181007200ea023c231015a065c7b1403b807606a401384d68077000c0eb85e11e163a8201cc36700161df4008800f0462060426584cd0b12014404a80b9015a048c11f815b09ad004601c8035001e08c4005813d0efa0bcc008808701b200ec122858901fa13d201cc00f0462005c01c403b81fe00d201cc09f018d00d601a800b00be01fc177836109f641bc5838fbe806b002c03f836101d900460088230805b035415182991331007e5fd81e71add00761658774802b00bc1f3893c800700740598015036e00ec001801f0e2a00b44d689b1083a3af439c873f0e2e19f401a402d8076000c38a8015016601c41f38add15c210742ed80a900f9007e0598015036e00ec11d801f0836114c39c873f0e2e19f401689b1006b03744d4402d816600540db803b0476114c39f867d003a00e40388dc901862b4c56d8ad7014e0eac522839b0046428c125906f0ad2044c1b08dbd078600440b2401f803a005401d80b30072005c00f81b70476114c39c873f0e5e19f401680711b92030c05f8ad315b606140448eef080500b64d880af1351007e13b84690045007601180150076000c05980390ad22ebc38a8823085215a41de83af002e0f141e0801d01ca13040918379071e022479486971419007605b83610ad2116c068825b1115005600180b3002a24ac1f3802e802b00e400a892d0b0e3db41ad8baf0952047200ac01511d200ec49a80b3083a24c400b81cf009e3e0a00ac0b3007624d41a08f830e721c5c2e5823b12623bec1cd8741083a000c01c89290a1a3d2c26082310c7a0054495810f2146092c0ce8113002200a41308023020209fc023401587920f2c1cc81890705000e01c8171000600545698003002a00b4059823b003e288c10884510e7e19f40548034802b02cc11d801f1446000c10884510e7e19f4016801d005a02cc11d801f1446000c10884510e7e19f439c871701ba022c02a80b30476007c51180030422114439f867d005a01ac04787070e061c3c37b80b30476007c51180030422114439f8759002a02641a28da48133005c1c58381068a366c6d48fff172a32e2047c3570e9e12941d0408b80aa007c51180b30476000c1088451005a1ce438b80170bee022c6da8db7071613c41c08d95197e36cc0478b94811702cc00f8a23005a08ec001821108a21ce438b85f700aa1cbc50286e1073641e41b183610ecd0156059801f005a08ec51180030422114439f867d136a01c46e48ada805b007c47480b30476288c001821108a21ce4397892d126a1b841cd8efd00721cfc3ac8931002a1cec34d89290a1a0dbc4068f4b098608c410a802d1be22f7c0658593058234b40fd8924805b04cc1aa815f0f7a03a42b483c2803f000c059823b002e007c0168935125a))) (q (q (ReplayFast.packedGroup 6 0x3f4c007c00f03ba0692007c001102d00260118009000e094c1288231063e0a940308001067e00cc35986e5003a3f4c2448019004217b400782e08043000464081dd1a1d00660008804801f0adc3f74009804600240128e770071002600e8231005a005c12c82e7005e00940078045000200247e9802105023a34782801f003205ec1c580370b62124402940378002079c0ec8c7b006e3202017c231002e084c017800f20fe064c00c8a8900733f4c010402f802e0cfc0008b6d038a1ad437f8fab002100b600e805f0057002c012cfd300210076028801d04ae008a00ec20d0039008600087cb1c7e1f3a00ec01d049e008a00ecfd30046005c19f879f00271ab46ee8012802b30a46408b21188d004e00981e7195a35b410381031a41004e0008c291902040c1038c468023000400e40059b5a029465e4001804601a40028e951d2600041f982550026018c08882f90ee500067e980051d2a00e400880051d2a005c0008367005d00460028e95002a0d9c68a4001800a3a4c02e805900863a54011851b0e46388c35986e500420044118831f06ce08dc240825f000240c42f682e105ca0adc0a682051e562bb40a5846d08ea02c43628262802300840028e9300ae3a540348223045e000c01580ad002608dc008803503aa0b6404d4021802a08d2002c023002a0084002826b004a00847e9802d00730d9c819402d802a005c01180211fa60014016826b00560c7c1b3833f0f3e1acc3728daf024a1004017402d898240c4819883d198600bc2cd85ed105e1d82002cfd30042005440a8023002e002c0028237024a330c01782530a06002c68a8e230d6a1a2c7074005802e002c8098fd30042005401180690f3e1ad4345802d018233646d68da7197a055401c8005002500e60058253009a351484b8d2e805b0084011801500d207a40098025809a08d2010cfd300d20fcc00981e90046005c00a8021001608dc6d68cbd05f202aa010c367004100567e9802d00d2004c00a800b16b20e2c104820d000e40cc685802f0f5a17c40118007005e404c12f808119850056011802d00d2004c01580410002001c106851b0e46027c18c822f007a04bc5ac820901120aac3e48fd3007203a41288049039200ec00a8025132d01266878cfb19ca344437d8cdc8077248c01d891e802b150c01e80a7009219dc33c81071c6a1a6c0278015017a077c0a7404f93ee2adc0af80d302b900e61c583c4805f20dc6d6402d851e2d641b38fd3046d009601e8015002e00bc01287630eb619fc71a8dd11ca602240354025802a00bc01e804f0c9e3c9475e841b014e143c01d8017004a1b2c33f871b1ba20224016838f1e3226f2016c0150c9e00bc01e804f1e4a3af401286cb0cfe374471380a701860794044871b0d921b5c20d828f0462005c154802d021600e2016c015005e00f43278e270982013c11882a9004a1b2c33f8dd1014e030c044871b002a00bc01e804f0c9e3c9475e841b002e01a4118838f06d63ba41ff802f007a013c3278f251d7a106c00b838f0cb20da41d689b70b0e1c24270811e804b0054017803d014e005c7298b7303de154401d8231002a00bc01e804f0c9e3c9475e802d00120092016c471055226747ad809f12a9009604f827c802b00ec00a89d90462008c1558054802b08c4012803b005a253400a805b00ea16c2016c231007a013c038802d08e2016c00982a900d9016e147802300ab0be4037402d807a08c4012803b009e2c444e2810900aa054401682e71596016c512817d068e3c542b8405b814e0c540278131082219dc2b84055804a271401d8b11021200f4038804f02561a4c33e8570804b00f4027805500ca016c0018653053a1874194841b0de2009433f80790ae2253c1ba88ee80b7019403a805a80db15c433e873f020e2aec7c18f5b1562136c4fc4065807a00ec02a804f129a15c433d86d70cee38d40328717160e0d3c73e8b0480cb253401685671571016e2c3800d0b8a19641184055807a00bc053803b13b20f1c02789bb00aa000c32980650652187477a81b50dd2016c20d806d1c6a1c2c03c8b0b0cea276c7858fb480cb0a3c14890771331015601d89d9137600f40278471082e276c4cc87b70d961d0402a8f831eb6273407d8962807700ec01e804f00ca0a8c1f5821d0e6612e42d8873f000619f42b88921054a008a032c03b0b2e00f400b806500ee271483b8221005a266400981c919ee26ec078900b19d901de032802f007a029c01d804f1bb216c439c873f1c6a19f406181e1177e26ea032c03b137600f401780a70c96019404480091032276c211809f12c5019601e864b002e0194035c1ef0aa10196289802f014e005c027821b01ee1b2c1b5874108a6106c1c7403b8076131c01e850f002e013c15e8dfb1fea16043b1875b07d6106c001867f1c6a00bc1168e531ba207bc04482eb12be0ba4807403b809e00f428784c70c96165c00b82bd1bf63fd42c087630eb60fac1f2841b000619fc38d8e35031600bc05387811ba202f40448065007613741c7836b00ee199201dc1c7005e00f400b803b05624052032c03d005e3744044850f0f02071c0278ff50836005c032898d00760be41d8903b0182255416e899c80cb106c00b908b05f20ec481d895d08462722031c00d08b500f6118806b08e200f4031807b00d6) (ReplayFast.packedGroup 4 0x2c19f80130389001600080231fa600342cb81d1000a084c06381ff16da0064010800f022a123c02581230d661224293874b0a990016011800d03a208541538fd30002081c12d825d067e00cc3568ddd002a00140ee84cb00121e4c1908227003500360118fd300020034109804d16da00840078019022a012c35986b109121d2c202400d80463f4c000820704b6097418282ef060e154461185f3042a0cfc0e286ad1bba00540d0800503ba00240e5835f20fe0894195832d08920c3c08285e48013000422e8d0f16423272003c023001a002400f8007045e0aca003c001004a002c0068007067e094401986b30e96007400485970b76132c7e9802f044e068c0a08066805f000400c84890536008200dc01b01c5007e000802500160034003833f04a200cc35887530d661d2c00e82751fa6006424480f5004100360048001045e0074012800b005e005c006833f0ee606a401881c500721acc3588e8d0e961d4c292808d1fa603d400f402f801208bc00e8025001609ac11e800d006a00bc05a8038805f000c000802f03ce009c292402f85e2137c0d44025804a008a016c00101890016000801503d60012012c02d004a094c00e8009045e0acc3128dbd045e0944129881f078604a47df8b89205e011c1d981951c72411a016c02504ea)) (q (ReplayFast.packedGroup 3 0x1c002820d0016001404f8209041a001c0018023054e07441558fd30002012c26684cb00e6003411381a3021a06f421d4001854e0004334800e80070a3c002809d013e025c104820d000e008c7e980090982012c134833f001a071c05a8011045e000c04982b3144609b40e581ed022e00a4018802701b608e2008c58b04610036003800108ba008440e80190df61222004cfd3000a027404f809704120834016800f001208bc11282b304da072c01481bd20263f4c003800101ae037c01f816903d635146d68d2f052a3682004cfd3001e00042a04005800e0014004800b8056021a004c00116da00140118fd30022) (ReplayFast.packedGroup 0 0x2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23641 : (runProg 6 (evenMask 217) (s23641,get4 s23641 0) p23641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h26 h76 h82 h84 h86 h88 h100 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s23641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4138,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1057 86),Z5136,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2318,Z6624,Z2318,Z2318⟩,Z3221⟩,⟨⟨(R u65 Z237 65),(R Z4540 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1382,(R (R Z5561 u26 26) u103 103),Z1382,Z1382⟩,⟨Z2541,(R Z6846 u98 98),Z2541,Z2541⟩,Z3399⟩,⟨⟨(R u106 Z505 106),(R (R Z4809 u72 72) u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u86 Z1541 86),(R (R Z5833 u103 103) u112 112),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u86 Z2797 86),Z7351,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3641⟩,⟨⟨(R u15 Z728 15),(R (R Z4973 u26 26) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6264,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3042,(R (R Z7692 u98 98) u108 108),Z3042,Z3042⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4326,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),(R Z5188 u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2358,Z6712,Z2358,Z2358⟩,(R u63 Z3245 63)⟩,⟨⟨Z300,(R Z4678 u112 112),Z300,Z300⟩,⟨Z1413,(R Z5586 u26 26),Z1413,Z1413⟩,⟨(R u49 Z2597 49),Z6928,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3460⟩,⟨⟨Z581,(R (R Z4835 u72 72) u120 120),Z581,Z581⟩,⟨(R Z1627 u24 24),Z5890,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7424 u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3699⟩,⟨⟨(R u79 Z755 79),(R Z4996 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2104 u42 42),Z6404,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3088,(R Z7756 u98 98),Z3088,Z3088⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4402 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1268,(R Z5440 u120 120),Z1268,Z1268⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6778,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4720 u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1471,(R Z5659 u112 112),Z1471,Z1471⟩,⟨Z2647,Z7036,Z2647,Z2647⟩,Z3524⟩,⟨⟨(R u79 Z656 79),(R (R Z4894 u72 72) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6018,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2955 113),(R (R Z7592 u98 98) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5042 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6484,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R Z3120 u108 108),(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4464,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1333,(R (R Z5517 u26 26) u112 112),Z1333,Z1333⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6823,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3320⟩,⟨⟨(R u65 Z449 65),(R (R Z4750 u72 72) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5740 u120 120),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2733 113),Z7320,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3596⟩,⟨⟨Z694,(R (R Z4917 u76 76) u112 112),Z694,Z694⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6132 u98 98),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u106 Z3003 106),(R Z7643 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3830⟩,⟨⟨(R u20 Z978 20),Z5089,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2240 u108 108),(R (R Z6552 u98 98) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3165 127),(R (R Z4092 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4160 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5143,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2331,Z6664,Z2331,Z2331⟩,Z3226⟩,⟨⟨Z247,Z4548,Z247,Z247⟩,⟨Z1390,(R (R Z5573 u26 26) u112 112),Z1390,Z1390⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6874 u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3417⟩,⟨⟨(R u15 Z519 15),(R (R Z4813 u26 26) u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1545,Z5855,Z1545,Z1545⟩,⟨(R u63 Z2808 63),(R (R Z7357 u98 98) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3647⟩,⟨⟨(R u15 Z738 15),(R (R Z4977 u26 26) u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6284,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z3051 127),Z7704,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4350,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1165 88),Z5192,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6721 u98 98),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z309 15),Z4688,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1427,(R Z5605 u120 120),Z1427,Z1427⟩,⟨(R u49 Z2610 49),Z6968,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3465⟩,⟨⟨Z588,(R (R Z4851 u72 72) u103 103),Z588,Z588⟩,⟨(R Z1631 u24 24),Z5968,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2920 49),(R Z7444 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3726⟩,⟨⟨(R u15 Z760 15),(R (R Z5004 u76 76) u103 103),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2110 106),Z6428,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3095,(R (R Z7761 u98 98) u108 108),Z3095,Z3095⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4410 u26 26) u120 120),Z88,Z88⟩,⟨Z1285,(R (R Z5484 u103 103) u112 112),Z1285,Z1285⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6785,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z408 1),Z4732,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1492,(R Z5704 u112 112),Z1492,Z1492⟩,⟨(R Z2668 u36 36),Z7107,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3539⟩,⟨⟨(R u79 Z660 79),(R (R Z4899 u72 72) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6032,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2965,(R Z7596 u98 98),Z2965,Z2965⟩,Z3773⟩,⟨⟨(R u20 Z922 20),(R Z5046 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2191,Z6497,Z2191,Z2191⟩,Z3124,(R Z4050 u76 76)⟩⟩,⟨⟨⟨Z141,Z4492,Z141,Z141⟩,⟨(R Z1339 u82 82),(R (R Z5528 u26 26) u112 112),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u113 Z2528 113),Z6827,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3326⟩,⟨⟨Z459,(R Z4757 u72 72),Z459,Z459⟩,⟨(R u86 Z1528 86),(R Z5744 u120 120),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2744 113),Z7328,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3614⟩,⟨⟨Z707,(R (R Z4952 u26 26) u76 76),Z707,Z707⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6152 u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u106 Z3007 106),(R Z7648 u98 98),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3843⟩,⟨⟨(R u20 (R u18 Z985 18) 20),(R Z5104 u26 26),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z2252,(R Z6564 u98 98),Z2252,Z2252⟩,Z3184,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4176 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5147,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2342,(R Z6676 u108 108),Z2342,Z2342⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4634 u103 103) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u20 Z1399 20),(R (R Z5577 u26 26) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2549 49),Z6881,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3434⟩,⟨⟨(R u79 Z555 79),(R (R Z4820 u26 26) u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5860 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2824 63),(R Z7361 u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3666⟩,⟨⟨(R u79 Z744 79),(R (R Z4983 u76 76) u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1989,(R Z6312 u98 98),Z1989,Z1989⟩,⟨(R u127 Z3062 127),(R Z7733 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4360 u120 120),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R Z5425 u26 26),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨(R u102 Z2383 102),Z6764,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z318 15),(R Z4698 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5644 u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2623 113),Z6989,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3491⟩,⟨⟨(R u15 Z621 15),(R (R Z4856 u72 72) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1650 88),Z5984,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2930 49),Z7567,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3735⟩,⟨⟨(R u15 Z764 15),(R (R Z5009 u76 76) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2125,Z6444,Z2125,Z2125⟩,⟨Z3101,(R Z7768 u98 98),Z3101,Z3101⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4422,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1317,Z5501,Z1317,Z1317⟩,⟨Z2477,(R Z6808 u98 98),Z2477,Z2477⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z4738 u72 72) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,(R Z5726 u103 103),Z1496,Z1496⟩,⟨Z2700,(R Z7123 u108 108),Z2700,Z2700⟩,Z3557⟩,⟨⟨Z679,(R Z4906 u76 76),Z679,Z679⟩,⟨Z1782,Z6080,Z1782,Z1782⟩,⟨(R (R Z2989 u26 26) u42 42),Z7634,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3810⟩,⟨⟨Z963,(R Z5050 u76 76),Z963,Z963⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,(R u63 Z3140 63),(R (R Z4066 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4506,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1364,(R (R Z5534 u26 26) u103 103),Z1364,Z1364⟩,⟨(R u113 Z2532 113),Z6835,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3376⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4766 u72 72),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1533,(R Z5748 u112 112),Z1533,Z1533⟩,⟨Z2755,(R Z7338 u108 108),Z2755,Z2755⟩,Z3618⟩,⟨⟨Z714,(R (R Z4962 u76 76) u112 112),Z714,Z714⟩,⟨(R Z1893 u38 38),Z6168,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3013,(R Z7679 u108 108),Z3013,Z3013⟩,Z3854⟩,⟨⟨Z1037,(R (R Z5112 u26 26) u120 120),Z1037,Z1037⟩,⟨(R (R Z2266 u36 36) u42 42),Z6588,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3197,(R (R Z4111 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4188,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1151 u24 24),Z5178,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2347,Z6692,Z2347,Z2347⟩,(R u63 Z3236 63)⟩,⟨⟨(R u86 Z290 86),(R Z4644 u103 103),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u20 Z1403 20),(R (R Z5582 u26 26) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2569 113),Z6920,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3451⟩,⟨⟨Z569,(R (R Z4824 u26 26) u72 72),Z569,Z569⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5870 u112 112) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7397,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3684⟩,⟨⟨(R u79 Z749 79),(R (R Z4988 u76 76) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2002 u40 40),(R Z6332 u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3075,(R Z7742 u98 98),Z3075,Z3075⟩,(R Z3959 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4370 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z5429 u26 26),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u106 Z2393 106),(R Z6774 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4712 u112 112) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1452,(R Z5650 u120 120),Z1452,Z1452⟩,⟨(R u113 Z2634 113),(R (R Z6996 u98 98) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3510⟩,⟨⟨(R u79 Z645 79),(R (R Z4881 u72 72) u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6000,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2946 113),(R Z7578 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3758⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5032 u76 76) u103 103) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2172 106),Z6464,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3112,Z7852,Z3112,Z3112⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4456 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1324,Z5508,Z1324,Z1324⟩,⟨(R u49 Z2511 49),Z6818,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4746 u72 72) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1503,(R Z5730 u103 103),Z1503,Z1503⟩,⟨(R u49 Z2717 49),(R Z7134 u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3578⟩,⟨⟨Z690,(R Z4910 u76 76),Z690,Z690⟩,⟨(R Z1789 u36 36),Z6112,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u106 Z2994 106),Z7639,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3823⟩,⟨⟨(R Z967 u84 84),(R (R Z5054 u76 76) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2230,(R Z6540 u98 98),Z2230,Z2230⟩,(R u127 Z3154 127),(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4524 u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1375,(R (R Z5539 u26 26) u120 120),Z1375,Z1375⟩,⟨(R u113 Z2536 113),(R Z6842 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3393⟩,⟨⟨(R u106 Z492 106),(R Z4801 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u86 Z1537 86),Z5752,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7342,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3633⟩,⟨⟨Z720,(R (R Z4966 u26 26) u76 76),Z720,Z720⟩,⟨(R u102 Z1905 102),Z6248,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z3030 63),Z7687,(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3860⟩,⟨⟨(R Z1049 u17 17),(R Z5124 u120 120),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2301,Z6608,Z2301,Z2301⟩,Z3208,(R Z4118 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4142,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1058 86),Z5137,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2319,Z6628,Z2319,Z2319⟩,Z3222⟩,⟨⟨(R u65 Z238 65),(R Z4542 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1387,(R (R (R Z5562 u26 26) u103 103) u112 112),Z1387,Z1387⟩,⟨(R u49 Z2542 49),(R Z6847 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3403⟩,⟨⟨(R Z506 u76 76),(R (R Z4810 u72 72) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1542,(R (R Z5834 u103 103) u112 112),Z1542,Z1542⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7352,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3642⟩,⟨⟨(R u15 Z731 15),(R (R Z4974 u26 26) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6272,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z3045 127),(R Z7693 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4340 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1159 88),(R Z5189 u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2364,Z6713,Z2364,Z2364⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z302 15),(R Z4680 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u20 Z1414 20),Z5596,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2598 49),Z6929,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3462⟩,⟨⟨Z585,(R Z4836 u72 72),Z585,Z585⟩,⟨(R Z1628 u24 24),Z5942,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7430,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3703⟩,⟨⟨(R u79 Z757 79),(R (R Z4999 u76 76) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2105 u42 42),(R Z6412 u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3091,(R Z7758 u98 98),Z3091,Z3091⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4404 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1273,Z5442,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6781,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4722 u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1478,(R Z5660 u120 120),Z1478,Z1478⟩,⟨(R u20 Z2654 20),(R Z7058 u98 98),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3525⟩,⟨⟨(R u79 Z657 79),(R Z4896 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6020,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2956 113),(R Z7593 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5043 u76 76) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6488,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,(R Z3121 u108 108),(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4466,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1335 u82 82),(R (R Z5518 u26 26) u120 120),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u113 Z2525 113),(R Z6824 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3321⟩,⟨⟨(R u65 Z450 65),(R Z4753 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5741,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2738 113),Z7321,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3601⟩,⟨⟨Z695,(R (R Z4918 u76 76) u120 120),Z695,Z695⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6136,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z3004,(R Z7644 u98 98),Z3004,Z3004⟩,Z3831⟩,⟨⟨(R u20 Z979 20),Z5100,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2241,(R Z6556 u98 98),Z2241,Z2241⟩,(R u127 Z3166 127),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4168,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5144 u112 112),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2338,Z6668,Z2338,Z2338⟩,Z3227⟩,⟨⟨Z258,Z4552,Z258,Z258⟩,⟨Z1392,(R (R Z5574 u26 26) u120 120),Z1392,Z1392⟩,⟨(R u49 Z2546 49),(R Z6875 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3418⟩,⟨⟨(R u15 Z531 15),(R (R Z4814 u26 26) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1546 86),Z5856,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 Z2811 63),(R Z7358 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3651⟩,⟨⟨(R u15 Z741 15),(R (R Z4978 u26 26) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6288,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z3056 127),Z7706,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3876⟩⟩,⟨⟨⟨Z35,(R Z4354 u112 112),Z35,Z35⟩,⟨Z1167,(R Z5418 u26 26),Z1167,Z1167⟩,⟨(R u106 Z2380 106),Z6728,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z314 15),Z4690,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1433,Z5606,Z1433,Z1433⟩,⟨Z2619,Z6971,Z2619,Z2619⟩,Z3467⟩,⟨⟨Z590,(R Z4853 u72 72),Z590,Z590⟩,⟨(R u88 Z1643 88),Z5972,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2921 49),(R Z7445 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3729⟩,⟨⟨(R u15 Z761 15),(R Z5006 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 Z2112 106),(R Z6432 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3096,(R Z7763 u98 98),Z3096,Z3096⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4412 u26 26) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1286,(R Z5486 u103 103),Z1286,Z1286⟩,⟨Z2466,Z6790,Z2466,Z2466⟩,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z4733 u72 72) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1493,(R Z5705 u120 120),Z1493,Z1493⟩,⟨(R u100 Z2681 100),(R Z7108 u98 98),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3542⟩,⟨⟨Z669,(R (R Z4900 u72 72) u112 112),Z669,Z669⟩,⟨(R (R Z1736 u36 36) u42 42),Z6040,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2986 u42 42),Z7602,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3774⟩,⟨⟨Z960,(R (R Z5047 u76 76) u112 112),Z960,Z960⟩,⟨Z2192,Z6504,Z2192,Z2192⟩,(R u63 Z3127 63),(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4498 u112 112),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z1340 u82 82),(R (R Z5529 u26 26) u120 120),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u113 Z2529 113),Z6828,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3327⟩,⟨⟨Z460,(R Z4763 u72 72),Z460,Z460⟩,⟨Z1529,Z5745,Z1529,Z1529⟩,⟨(R u113 Z2745 113),Z7332,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3615⟩,⟨⟨Z709,(R (R Z4958 u76 76) u103 103),Z709,Z709⟩,⟨Z1871,Z6156,Z1871,Z1871⟩,⟨(R u106 Z3008 106),(R Z7649 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3847⟩,⟨⟨(R u20 (R u18 Z986 18) 20),(R (R Z5107 u26 26) u103 103),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2261,(R Z6568 u98 98),Z2261,Z2261⟩,Z3194,(R (R Z4106 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4178 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5168 u103 103) u112 112),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2343,(R Z6680 u108 108),Z2343,Z2343⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4636 u103 103) u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1400,(R (R Z5578 u26 26) u120 120),Z1400,Z1400⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6883,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3436⟩,⟨⟨(R u79 Z556 79),(R (R Z4821 u26 26) u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5862,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7389 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3668⟩,⟨⟨(R u79 Z746 79),(R Z4985 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1990,Z6316,Z1990,Z1990⟩,⟨(R u127 Z3063 127),(R Z7735 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4362,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,(R Z5426 u26 26),Z1235,Z1235⟩,⟨Z2384,Z6767,Z2384,Z2384⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z320 15),Z4704,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5647 u112 112) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2624 113),(R Z6992 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3493⟩,⟨⟨(R u15 Z622 15),(R Z4857 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1655,(R Z5990 u98 98),Z1655,Z1655⟩,⟨(R u49 Z2932 49),(R Z7568 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3739⟩,⟨⟨(R u15 Z765 15),(R Z5010 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2135,Z6448,Z2135,Z2135⟩,⟨Z3106,(R Z7771 u108 108),Z3106,Z3106⟩,(R (R Z4018 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4428,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1318,(R (R Z5503 u112 112) u120 120),Z1318,Z1318⟩,⟨(R Z2478 u40 40),Z6809,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3274 63)⟩,⟨⟨Z429,(R (R Z4739 u72 72) u76 76),Z429,Z429⟩,⟨Z1497,(R Z5727 u103 103),Z1497,Z1497⟩,⟨(R u49 Z2706 49),(R Z7128 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3560⟩,⟨⟨Z682,(R (R Z4907 u26 26) u76 76),Z682,Z682⟩,⟨Z1783,(R Z6084 u108 108),Z1783,Z1783⟩,⟨(R (R Z2990 u26 26) u42 42),Z7635,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3813⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5051 u76 76) u112 112) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2212,Z6528,Z2212,Z2212⟩,(R u127 Z3151 127),(R (R Z4068 u26 26) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4508,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1366,(R Z5536 u26 26),Z1366,Z1366⟩,⟨(R u113 Z2533 113),Z6836,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3378⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4767 u72 72),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u86 Z1534 86),(R Z5749 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2764,Z7339,Z2764,Z2764⟩,Z3619⟩,⟨⟨Z716,(R (R Z4963 u76 76) u120 120),Z716,Z716⟩,⟨(R Z1894 u38 38),Z6236,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3018,Z7682,Z3018,Z3018⟩,Z3855⟩,⟨⟨Z1038,(R Z5113 u26 26),Z1038,Z1038⟩,⟨(R (R Z2268 u36 36) u42 42),Z6592,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3199,(R (R Z4112 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4314 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),Z5182,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2348,Z6700,Z2348,Z2348⟩,(R u63 Z3238 63)⟩,⟨⟨(R u102 Z291 102),(R Z4646 u103 103),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1404,(R (R Z5583 u26 26) u112 112),Z1404,Z1404⟩,⟨(R u113 Z2572 113),Z6921,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3452⟩,⟨⟨Z578,(R (R Z4825 u26 26) u72 72),Z578,Z578⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5871 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2870,(R Z7413 u98 98),Z2870,Z2870⟩,Z3686⟩,⟨⟨(R u79 Z750 79),(R Z4989 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2083,Z6336,Z2083,Z2083⟩,⟨Z3085,(R (R Z7743 u98 98) u108 108),Z3085,Z3085⟩,Z3967⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4374 u26 26),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z5430 u26 26),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u102 Z2394 102),Z6775,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3259 127)⟩,⟨⟨Z354,(R Z4714 u112 112),Z354,Z354⟩,⟨Z1455,(R Z5651 u120 120),Z1455,Z1455⟩,⟨(R u113 Z2635 113),(R Z6997 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3517⟩,⟨⟨(R u79 Z646 79),(R (R Z4890 u72 72) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6008,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2947 113),(R Z7588 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3759⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2181 106),Z6472,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3115,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4458 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1326,(R Z5510 u26 26),Z1326,Z1326⟩,⟨(R u49 Z2514 49),(R Z6819 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1504,(R Z5731 u103 103),Z1504,Z1504⟩,⟨(R u49 Z2719 49),Z7295,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3589⟩,⟨⟨Z691,(R (R Z4913 u76 76) u103 103),Z691,Z691⟩,⟨(R u100 Z1799 100),Z6120,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u106 Z2997 106),Z7640,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3826⟩,⟨⟨(R u20 (R u18 Z972 18) 20),(R (R Z5055 u76 76) u120 120),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R Z2236 u108 108),(R Z6545 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3162 127),(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4530,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1376,(R Z5540 u26 26),Z1376,Z1376⟩,⟨(R u113 Z2537 113),(R (R Z6843 u98 98) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3394⟩,⟨⟨(R u106 Z495 106),(R (R Z4805 u72 72) u103 103),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1538,(R (R Z5824 u103 103) u112 112),Z1538,Z1538⟩,⟨(R u102 Z2787 102),(R Z7343 u98 98),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3635⟩,⟨⟨Z721,(R (R Z4967 u26 26) u76 76),Z721,Z721⟩,⟨(R u102 Z1906 102),(R Z6254 u98 98),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3031 63),(R Z7688 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3861⟩,⟨⟨(R u86 Z1051 86),Z5125,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2302,(R Z6612 u108 108),Z2302,Z2302⟩,Z3209,(R Z4120 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4148,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1075,(R Z5140 u103 103),Z1075,Z1075⟩,⟨Z2326,(R Z6656 u108 108),Z2326,Z2326⟩,Z3224⟩,⟨⟨(R u65 Z239 65),(R Z4544 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1388,(R (R Z5564 u26 26) u103 103),Z1388,Z1388⟩,⟨(R u49 Z2543 49),(R Z6858 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3412⟩,⟨⟨Z512,(R Z4811 u72 72),Z512,Z512⟩,⟨(R u86 Z1543 86),(R (R Z5835 u103 103) u120 120),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z7354 u98 98),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3644⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4975 u26 26) u76 76) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6276 u108 108),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z3049 127),(R Z7694 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4346,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1161 88),(R Z5190 u120 120),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6715,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z305 15),(R Z4684 u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1421,(R Z5600 u103 103),Z1421,Z1421⟩,⟨(R u49 Z2606 49),(R Z6936 u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3463⟩,⟨⟨Z586,(R Z4838 u72 72),Z586,Z586⟩,⟨Z1629,Z5956,Z1629,Z1629⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7434 u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3719⟩,⟨⟨Z758,(R Z5000 u76 76),Z758,Z758⟩,⟨(R Z2107 u42 42),Z6416,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3093,(R (R Z7759 u98 98) u108 108),Z3093,Z3093⟩,(R (R Z3994 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4406 u26 26) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1282,(R Z5456 u103 103),Z1282,Z1282⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6782,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4724 u120 120),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1480,Z5661,Z1480,Z1480⟩,⟨(R u20 Z2660 20),(R Z7097 u98 98),(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3536⟩,⟨⟨(R u79 Z658 79),(R Z4897 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6024,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2958 113),(R Z7594 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3764⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R Z5044 u76 76) u120 120),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6492,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,(R Z3122 u108 108),(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4470,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1336 u82 82),(R Z5520 u26 26),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u113 Z2526 113),Z6825,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3324⟩,⟨⟨(R u65 Z452 65),(R (R Z4754 u26 26) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5742,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2739 113),(R Z7322 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3602⟩,⟨⟨Z703,(R Z4919 u76 76),Z703,Z703⟩,⟨(R u100 Z1854 100),Z6140,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u106 Z3005 106),(R Z7646 u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3832⟩,⟨⟨(R u20 Z980 20),(R Z5102 u26 26),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2248,(R Z6558 u98 98),Z2248,Z2248⟩,Z3175,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4172,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5145 u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2339,Z6669,Z2339,Z2339⟩,Z3228⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4628 u103 103),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1393,(R Z5575 u26 26),Z1393,Z1393⟩,⟨(R u49 Z2547 49),(R Z6877 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3420⟩,⟨⟨(R u79 Z550 79),(R (R Z4815 u26 26) u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1549,(R (R Z5857 u112 112) u120 120),Z1549,Z1549⟩,⟨(R u63 Z2814 63),(R Z7359 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3661⟩,⟨⟨(R u79 Z742 79),(R Z4979 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6292,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z3057 127),Z7721,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4356 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,(R Z5419 u26 26),Z1181,Z1181⟩,⟨(R u106 Z2381 106),Z6737,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z315 15),Z4692,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5607,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2621 113),(R Z6972 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3488⟩,⟨⟨Z591,(R Z4854 u72 72),Z591,Z591⟩,⟨Z1645,Z5980,Z1645,Z1645⟩,⟨(R u49 Z2926 49),(R (R Z7448 u98 98) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3730⟩,⟨⟨(R u15 Z762 15),(R Z5007 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2113 106),Z6436,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3097,(R Z7766 u98 98),Z3097,Z3097⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4418 u26 26),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1287,(R Z5495 u112 112),Z1287,Z1287⟩,⟨Z2467,Z6791,Z2467,Z2467⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z4736 u72 72) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,(R Z5706 u120 120),Z1494,Z1494⟩,⟨(R u100 Z2687 100),(R Z7118 u98 98),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3543⟩,⟨⟨Z671,(R (R Z4901 u72 72) u120 120),Z671,Z671⟩,⟨(R (R Z1737 u38 38) u42 42),Z6056,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2987 u26 26),Z7620,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3792⟩,⟨⟨Z961,(R (R Z5048 u76 76) u120 120),Z961,Z961⟩,⟨Z2193,Z6512,Z2193,Z2193⟩,(R u63 Z3128 63),(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4500 u112 112),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1341,(R Z5530 u26 26),Z1341,Z1341⟩,⟨(R u113 Z2530 113),(R Z6829 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3372⟩,⟨⟨(R Z480 u26 26),(R (R Z4764 u72 72) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1530,Z5746,Z1530,Z1530⟩,⟨Z2750,(R Z7333 u98 98),Z2750,Z2750⟩,Z3616⟩,⟨⟨Z710,(R Z4960 u76 76),Z710,Z710⟩,⟨Z1885,Z6160,Z1885,Z1885⟩,⟨(R u106 Z3010 106),(R Z7650 u98 98),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3848⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z5110 u26 26),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6572,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3195,(R (R Z4108 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4182,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R (R Z5169 u103 103) u120 120),Z1129,Z1129⟩,⟨Z2344,(R Z6684 u108 108),Z2344,Z2344⟩,(R u63 Z3234 63)⟩,⟨⟨(R u86 Z281 86),(R (R Z4638 u103 103) u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1401,(R Z5579 u26 26),Z1401,Z1401⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6891 u98 98),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3437⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4822 u26 26) u72 72) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5864 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2847 127),Z7392,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3670⟩,⟨⟨(R u79 Z747 79),(R Z4986 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1998 u40 40),Z6320,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3068,(R (R Z7736 u98 98) u108 108),Z3068,Z3068⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4364,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1247,(R (R Z5427 u26 26) u112 112),Z1247,Z1247⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6768,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z340 79),Z4708,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5648 u112 112),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2632 113),(R Z6993 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3495⟩,⟨⟨(R u15 Z631 15),(R Z4858 u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1659,(R Z5992 u98 98),Z1659,Z1659⟩,⟨(R u113 Z2940 113),Z7569,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3746⟩,⟨⟨(R u15 Z766 15),(R Z5011 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2168 106),(R Z6456 u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3108,(R Z7787 u108 108),Z3108,Z3108⟩,(R (R Z4020 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4450,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1320,(R Z5504 u112 112),Z1320,Z1320⟩,⟨(R Z2479 u40 40),Z6812,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z4740 u72 72) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,(R (R Z5728 u103 103) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2707 49),(R Z7131 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3572⟩,⟨⟨Z688,(R Z4908 u76 76),Z688,Z688⟩,⟨(R Z1786 u36 36),Z6092,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7637,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3816⟩,⟨⟨(R Z965 u84 84),(R (R Z5052 u76 76) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2214,Z6532,Z2214,Z2214⟩,(R u127 Z3152 127),(R Z4070 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4522 u103 103),Z194,Z194⟩,⟨Z1369,(R Z5537 u26 26),Z1369,Z1369⟩,⟨(R u113 Z2534 113),Z6838,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4799 u26 26) u72 72),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u86 Z1535 86),(R Z5750 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2775 u22 22),Z7340,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3620⟩,⟨⟨Z718,(R Z4964 u76 76),Z718,Z718⟩,⟨(R Z1896 u38 38),Z6243,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3024 63),Z7683,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3858⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R Z5114 u26 26),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2295,Z6596,Z2295,Z2295⟩,Z3200,(R Z4114 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1154 u24 24),Z5185,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2351,Z6704,Z2351,Z2351⟩,(R u63 Z3240 63)⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4648 u103 103),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u20 Z1411 20),(R (R Z5584 u26 26) u120 120),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z6922 u98 98),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3456⟩,⟨⟨Z579,(R Z4827 u72 72),Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5872 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2880 u40 40),Z7420,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3688⟩,⟨⟨(R u79 Z751 79),(R Z4990 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2096,Z6344,Z2096,Z2096⟩,⟨Z3086,(R Z7745 u98 98),Z3086,Z3086⟩,(R (R Z3974 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4378 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1262,Z5431,Z1262,Z1262⟩,⟨Z2401,Z6776,Z2401,Z2401⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z374 u24 24),(R Z4716 u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1456,Z5652,Z1456,Z1456⟩,⟨(R u113 Z2636 113),(R Z6998 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3521⟩,⟨⟨(R u79 Z647 79),(R (R Z4891 u72 72) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6012 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2952 113),(R Z7589 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3760⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z5034 u76 76) u103 103),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6474 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,(R Z3118 u108 108),(R (R Z4034 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4460 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,(R Z5515 u26 26),Z1327,Z1327⟩,⟨(R u49 Z2515 49),Z6820,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3317⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,Z5738,Z1510,Z1510⟩,⟨(R u113 Z2727 113),(R Z7297 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3591⟩,⟨⟨Z692,(R Z4915 u76 76),Z692,Z692⟩,⟨(R u100 Z1800 100),Z6124,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2998,Z7641,Z2998,Z2998⟩,Z3828⟩,⟨⟨(R u20 (R u18 Z973 18) 20),(R Z5056 u76 76),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R Z2237 u108 108),(R Z6548 u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3163 127),(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4536,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1377,(R Z5541 u26 26),Z1377,Z1377⟩,⟨(R u113 Z2538 113),(R Z6844 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395⟩,⟨⟨(R u106 Z503 106),(R Z4807 u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1539,(R Z5826 u103 103),Z1539,Z1539⟩,⟨(R u86 Z2788 86),Z7349,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3637⟩,⟨⟨Z722,(R (R Z4968 u26 26) u76 76),Z722,Z722⟩,⟨Z1917,(R Z6256 u98 98),Z1917,Z1917⟩,⟨(R u63 Z3036 63),(R Z7689 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3863⟩,⟨⟨(R u86 Z1052 86),(R Z5134 u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2313,Z6616,Z2313,Z2313⟩,Z3210,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4158 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5142,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2327,Z6660,Z2327,Z2327⟩,Z3225⟩,⟨⟨Z244,Z4546,Z244,Z244⟩,⟨Z1389,(R (R Z5565 u26 26) u103 103),Z1389,Z1389⟩,⟨(R u49 Z2544 49),(R Z6869 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3413⟩,⟨⟨(R u15 Z518 15),(R Z4812 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 Z1544 86),(R Z5854 u120 120),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2806,(R Z7356 u98 98),Z2806,Z2806⟩,Z3645⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4976 u26 26) u76 76) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1960 102),Z6280,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z3050 127),Z7697,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4348,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1162 88),(R Z5191 u120 120),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6719,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z308 15),Z4686,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1424,(R Z5604 u112 112),Z1424,Z1424⟩,⟨(R u49 Z2608 49),(R Z6961 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3464⟩,⟨⟨Z587,(R Z4848 u72 72),Z587,Z587⟩,⟨(R Z1630 u24 24),Z5960,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2912,Z7436,Z2912,Z2912⟩,Z3725⟩,⟨⟨(R u15 Z759 15),(R Z5001 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2108 u42 42),Z6420,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3094,(R (R Z7760 u98 98) u108 108),Z3094,Z3094⟩,(R (R Z3995 u26 26) u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R (R Z4408 u26 26) u112 112),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1283,Z5462,Z1283,Z1283⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6783 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨Z406,(R Z4726 u120 120),Z406,Z406⟩,⟨Z1491,Z5701,Z1491,Z1491⟩,⟨(R u20 Z2665 20),Z7098,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3538⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6028,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2961,(R Z7595 u98 98),Z2961,Z2961⟩,Z3765⟩,⟨⟨Z917,(R Z5045 u76 76),Z917,Z917⟩,⟨Z2189,(R Z6496 u98 98),Z2189,Z2189⟩,(R Z3123 u108 108),(R Z4046 u72 72)⟩⟩,⟨⟨⟨Z139,(R Z4482 u103 103),Z139,Z139⟩,⟨(R Z1338 u82 82),(R Z5521 u26 26),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u113 Z2527 113),Z6826,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3325⟩,⟨⟨Z455,(R Z4756 u72 72),Z455,Z455⟩,⟨Z1527,(R Z5743 u112 112),Z1527,Z1527⟩,⟨(R u113 Z2743 113),Z7324,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3613⟩,⟨⟨Z704,(R Z4920 u76 76),Z704,Z704⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6148,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z3006,(R (R Z7647 u98 98) u108 108),Z3006,Z3006⟩,Z3842⟩,⟨⟨(R u20 (R u18 Z984 18) 20),(R Z5103 u26 26),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z2249,(R Z6560 u98 98),Z2249,Z2249⟩,Z3177,(R Z4102 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4174 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5146,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2340,Z6672,Z2340,Z2340⟩,Z3229⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4632 u103 103),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1394,(R Z5576 u26 26),Z1394,Z1394⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6878,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3432⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4818 u26 26) u72 72) u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5859 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2815 63),(R Z7360 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3665⟩,⟨⟨(R u79 Z743 79),(R Z4980 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6304,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z3061 127),Z7731,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4358 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5423 u26 26) u103 103),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u102 Z2382 102),(R Z6738 u98 98),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z317 15),(R Z4696 u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1443 u76 76),(R Z5630 u103 103),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2622 113),(R Z6982 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3489⟩,⟨⟨Z618,(R (R Z4855 u72 72) u112 112),Z618,Z618⟩,⟨(R u88 Z1649 88),Z5981,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2929 49),(R Z7450 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3733⟩,⟨⟨(R u15 Z763 15),(R (R Z5008 u76 76) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2115 106),Z6440,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3099,(R Z7767 u98 98),Z3099,Z3099⟩,(R Z4007 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4420 u26 26),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1315,Z5497,Z1315,Z1315⟩,⟨(R Z2475 u40 40),Z6806,(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4737 u26 26) u72 72) u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1495,Z5707,Z1495,Z1495⟩,⟨(R (R Z2695 u84 84) u120 120),Z7119,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3553⟩,⟨⟨Z676,(R (R Z4902 u72 72) u120 120),Z676,Z676⟩,⟨Z1765,(R Z6064 u98 98),Z1765,Z1765⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z7633 u98 98),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3794⟩,⟨⟨Z962,(R Z5049 u76 76),Z962,Z962⟩,⟨Z2197,(R Z6516 u108 108),Z2197,Z2197⟩,(R u63 Z3136 63),(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4502 u120 120),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1343,(R Z5531 u26 26),Z1343,Z1343⟩,⟨(R u113 Z2531 113),(R Z6834 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3375⟩,⟨⟨(R Z481 u42 42),(R (R Z4765 u72 72) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u86 Z1531 86),(R (R Z5747 u112 112) u120 120),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2753,Z7334,Z2753,Z2753⟩,Z3617⟩,⟨⟨Z713,(R Z4961 u76 76),Z713,Z713⟩,⟨Z1886,Z6164,Z1886,Z1886⟩,⟨(R u106 Z3011 106),(R Z7651 u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3849⟩,⟨⟨Z1023,(R (R Z5111 u26 26) u112 112),Z1023,Z1023⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6584 u108 108),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3196,(R (R Z4110 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4184,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1141,(R Z5170 u103 103),Z1141,Z1141⟩,⟨Z2345,(R Z6688 u108 108),Z2345,Z2345⟩,(R u63 Z3235 63)⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4642 u103 103),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u20 Z1402 20),(R (R (R Z5581 u26 26) u112 112) u120 120),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2568 113),Z6919,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3439⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4823 u26 26) u72 72) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5869 u112 112) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2850 127),Z7395,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3680⟩,⟨⟨(R u79 Z748 79),(R (R Z4987 u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),Z6328,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3071,(R Z7740 u98 98),Z3071,Z3071⟩,Z3885⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4366,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1248,(R (R Z5428 u26 26) u120 120),Z1248,Z1248⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6769 u98 98),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z4710 u112 112) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,(R Z5649 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2633 113),(R Z6995 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3496⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5996,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2943 113),Z7574,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3756⟩,⟨⟨(R u15 Z767 15),(R (R Z5030 u76 76) u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2169 106),Z6460,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3110,(R Z7789 u108 108),Z3110,Z3110⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4454 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,(R Z5506 u120 120),Z1321,Z1321⟩,⟨(R u49 Z2510 49),Z6815,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z4745 u72 72) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,(R (R Z5729 u103 103) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2712 49),(R Z7133 u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3575⟩,⟨⟨Z689,(R Z4909 u76 76),Z689,Z689⟩,⟨(R Z1788 u36 36),Z6108,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2992,(R Z7638 u108 108),Z2992,Z2992⟩,Z3817⟩,⟨⟨(R Z966 u84 84),(R (R Z5053 u76 76) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2229,(R Z6536 u98 98),Z2229,Z2229⟩,(R u127 Z3153 127),(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4523 u103 103),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1371,(R (R Z5538 u26 26) u112 112),Z1371,Z1371⟩,⟨(R u113 Z2535 113),(R Z6840 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3392⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4800 u72 72),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1536,(R Z5751 u120 120),Z1536,Z1536⟩,⟨(R (R Z2776 u22 22) u38 38),Z7341,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3632⟩,⟨⟨Z719,(R Z4965 u76 76),Z719,Z719⟩,⟨Z1897,Z6244,Z1897,Z1897⟩,⟨(R u63 Z3025 63),Z7684,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3859⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z5123 u112 112),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2300,Z6600,Z2300,Z2300⟩,Z3201,(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4322,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1156 88),(R (R Z5187 u112 112) u120 120),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2352,Z6708,Z2352,Z2352⟩,(R u63 Z3241 63)⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4676,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u20 Z1412 20),(R (R Z5585 u26 26) u120 120),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2594,(R Z6927 u108 108),Z2594,Z2594⟩,Z3458⟩,⟨⟨Z580,(R (R Z4834 u72 72) u112 112),Z580,Z580⟩,⟨Z1606,Z5882,Z1606,Z1606⟩,⟨(R (R Z2882 u24 24) u40 40),Z7423,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3697⟩,⟨⟨(R u79 Z753 79),(R Z4991 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2099,Z6348,Z2099,Z2099⟩,⟨Z3087,(R (R Z7754 u98 98) u108 108),Z3087,Z3087⟩,(R (R Z3976 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4400 u26 26),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1265,(R Z5439 u112 112),Z1265,Z1265⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6777,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3264⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4718 u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1470,(R Z5655 u103 103),Z1470,Z1470⟩,⟨Z2645,(R Z7004 u108 108),Z2645,Z2645⟩,Z3522⟩,⟨⟨(R u79 Z648 79),(R Z4892 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6016,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2953 113),(R Z7591 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5035 u76 76) u103 103),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6476 u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,Z3119,(R (R Z4036 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4462,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1330,(R Z5516 u26 26),Z1330,Z1330⟩,⟨(R u49 Z2518 49),Z6821,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3318⟩,⟨⟨(R u65 Z447 65),(R (R Z4749 u72 72) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1516,(R Z5739 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2731 113),Z7304,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3595⟩,⟨⟨Z693,(R Z4916 u76 76),Z693,Z693⟩,⟨(R Z1817 u103 103),Z6128,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u106 Z3001 106),Z7642,(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3829⟩,⟨⟨(R u20 (R u18 Z974 18) 20),(R Z5088 u26 26),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R Z2238 u108 108),(R (R Z6549 u98 98) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3164 127),(R (R Z4090 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4538 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,(R (R Z5560 u26 26) u103 103),Z1381,Z1381⟩,⟨(R u113 Z2540 113),(R Z6845 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3397⟩,⟨⟨(R u106 Z504 106),(R Z4808 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u86 Z1540 86),(R (R Z5828 u103 103) u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7350,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3639⟩,⟨⟨Z723,(R (R (R Z4971 u26 26) u76 76) u103 103),Z723,Z723⟩,⟨(R Z1923 u103 103),Z6260,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z3037 63),(R Z7691 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3864⟩,⟨⟨(R u86 Z1053 86),(R Z5135 u120 120),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2317,Z6620,Z2317,Z2317⟩,Z3215,(R Z4134 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23641 ok23641)
