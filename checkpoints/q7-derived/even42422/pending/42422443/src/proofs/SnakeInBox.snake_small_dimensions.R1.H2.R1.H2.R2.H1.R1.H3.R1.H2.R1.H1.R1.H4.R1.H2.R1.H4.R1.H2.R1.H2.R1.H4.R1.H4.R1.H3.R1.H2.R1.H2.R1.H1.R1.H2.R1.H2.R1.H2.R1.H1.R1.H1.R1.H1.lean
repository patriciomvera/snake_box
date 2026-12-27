import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s29870 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260781) (lf 134153706799174) (lf 90117)) (node (lf 127005875364007) (lf 119860995244116) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 846770192460890120) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 1062947375842476068) (lf 16175177957) (lf 16175177957))) (node (node (lf 7453250302387237781643) (lf 819749701120606252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 860285395295158292) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369429) (lf 1062964968028782600) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880247) (lf 846770192460939306) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 6346436645261274316816) (lf 12013723795) (lf 12013723795)) (node (lf 4094107669) (lf 97862910869554) (lf 4094107669) (lf 4094107669)) (node (lf 990912328639266970) (lf 8560136003903971360780) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105595) (lf 1044942872669356080) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186389) (lf 7600842270470639566876) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107741) (lf 1062968272133914712) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 846758099175309332) (lf 16443580645) (lf 16443580645)) (node (lf 3309867) (lf 7969876246530466807864) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3506553) (lf 1062977062656868432) (lf 1204363)) (node (lf 57727112241161) (lf 8855419057754612645974) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611397) (lf 16374956040) (lf 15906611397) (lf 15906611397)) (node (lf 16175194319) (lf 891820483057057828) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940485) (lf 12483584058) (lf 9731940485) (lf 9731940485)) (node (lf 1062952877763674252) (lf 105015977410596) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 117112149942421) (lf 8117234002149041668108) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615675) (lf 1098981674580410410) (lf 8389615675) (lf 8389615675))) (node (node (lf 116558702747794) (lf 117657408552976) (lf 116558702747794) (lf 116558702747794)) (node (lf 100617327796375) (lf 972882535489667132) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 1098993767195230220) (lf 16980353243) (lf 16980353243)) (node (lf 2105585) (lf 990907372917112880) (lf 2105585) (lf 2105585))) (node (node (lf 8117414155484147122316) (lf 102265856147496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 828739301008310280) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 909808493958610964) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 1098997068682952760) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 89619861536784) (lf 4630814725) (lf 4630814725)) (node (lf 127555698237606) (lf 111057050353672) (lf 127555698237606) (lf 127555698237606)) (node (lf 113813078204559) (lf 101160438923272) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107241) (lf 120952453726244) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745239183) (lf 16107724912) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688749) (lf 105014769352746) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834291348) (lf 6936741460621285212172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14020102025499227553884) (lf 828760191729549360) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 48932092846101) (lf 1134986279257047056) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279021593) (lf 108858027147334) (lf 66524279021593) (lf 66524279021593)) (node (lf 17181671640) (lf 6936741465019331723284) (lf 17181671640) (lf 17181671640)) (node (lf 3440913) (lf 7969840214434912895026) (lf 3440913) (lf 3440913))) (node (node (lf 1269903) (lf 113261241024556) (lf 1269903) (lf 1269903)) (node (lf 5302181895) (lf 882786895388639240) (lf 5302181895) (lf 5302181895)) (node (lf 128108541542568) (lf 1099008061383475220) (lf 128108541542568) (lf 128108541542568)) (node (lf 3293515) (lf 8707773033276978577468) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2751602697) (lf 10939727896) (lf 2751602697) (lf 2751602697)) (node (lf 8633913991695816810658) (lf 860288693293219852) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438002440724053245970) (lf 1044942872669356040) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 828753594659766310) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 1080983764853276707) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 102816619585683) (lf 107764957872176) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120901719) (lf 1044912086343614476) (lf 8120901719) (lf 8120901719)) (node (lf 139104664527069) (lf 1044936275599491120) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 12482723864) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 115455096930384) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 7969795161945964691476) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 1098997068280299570) (lf 3522845) (lf 3522845))) (node (node (lf 417827) (lf 11677925422) (lf 417827) (lf 417827)) (node (lf 5973270537) (lf 108856349065224) (lf 5973270537) (lf 5973270537)) (node (lf 16846250155) (lf 134151827439652) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 909834882237677636) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 90119) (lf 3375473) (lf 1099005865715630150) (lf 90119)) (node (lf 8486322021408760414342) (lf 119861129461846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328519691862294538) (lf 97859890708488) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177901) (lf 891813885987192868) (lf 16175177901) (lf 16175177901))) (node (node (lf 24740957921293) (lf 981879287706239020) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416781) (lf 105013293219860) (lf 59926672416781) (lf 59926672416781)) (node (lf 51133264076869) (lf 134154914824200) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528440295513) (lf 972870983906361386) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1220629) (lf 8855193839290336739344) (lf 1220629) (lf 1220629)) (node (lf 1387141674337452052) (lf 1044932977064927282) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1810525) (lf 8560172032700990390284) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 108857020432432) (lf 2056439) (lf 2056439))) (node (node (lf 88521223348365) (lf 116558702215196) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905906333) (lf 1062970471157170268) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547845) (lf 8560136008302017871892) (lf 16443547845) (lf 16443547845)) (node (lf 3522863) (lf 1098986073566511160) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1098999269451071570) (lf 1597587)) (node (lf 31338833158153) (lf 105012755791880) (lf 31338833158153) (lf 31338833158153)) (node (lf 129757137682628) (lf 891810587452260360) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040911055) (lf 1062957271447273508) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293049477) (lf 963872585778118714) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 12818448420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510599237781) (lf 828739301008506892) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980599003) (lf 1098986072626987050) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 138548129792016) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 909834883244310596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 81367081975828) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 134154914824240) (lf 3285391) (lf 3285391))) (node (node (lf 778273) (lf 119858042454056) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 909804095508938760) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 990873288056635412) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 1099008063799394360) (lf 3178821) (lf 3178821)))) (node (node (node (lf 107762072780933) (lf 837759150552727568) (lf 107762072780933) (lf 107762072780933)) (node (lf 90068884532267570048622626) (lf 118753631862792) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 130855776895118) (lf 134152767078408) (lf 130855776895118) (lf 130855776895118)) (node (lf 132507124990184) (lf 1044950569250865188) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222791) (lf 16913031292) (lf 11745222791) (lf 11745222791)) (node (lf 26941055115281) (lf 891817740988891178) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038939215052822) (lf 7969759128750899150860) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020088513050138345532) (lf 972875381952888880) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 84628054252196339615170568) (lf 774711497837576216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416630952) (lf 1062958376529264710) (lf 12416630952) (lf 12416630952)) (node (lf 17181638816) (lf 846758097833033748) (lf 17181638816) (lf 17181638816)) (node (lf 3293461) (lf 7969876243231931924530) (lf 3293461) (lf 3293461))) (node (node (lf 1564815) (lf 131952938975276) (lf 1564815) (lf 1564815)) (node (lf 963883583311200390) (lf 945837291111350280) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449976939) (lf 91264834125860) (lf 7449976939) (lf 7449976939)) (node (lf 3490127) (lf 1062952873400860732) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2885787659) (lf 10940022812) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 891817738975625228) (lf 1417261) (lf 1417261)) (node (lf 133605092925651) (lf 972886377069330440) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576213) (lf 1098976176753754150) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731948684) (lf 1135039058432458864) (lf 9731948684) (lf 9731948684)) (node (lf 837769598262853778) (lf 6375997488) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973385241) (lf 1098976175008923660) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131228) (lf 891816085010481200) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8043618171440365453450) (lf 16107044888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 127556167467088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 7231952420594004721684) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 1099005864373452850) (lf 3490079) (lf 3490079))) (node (node (lf 88255274378863047984037892) (lf 116560447045686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436383241) (lf 120952453365768) (lf 5436383241) (lf 5436383241)) (node (lf 68727060930605) (lf 107756703318052) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539291) (lf 134153572581444) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 1062964968028782672) (lf 1138821)) (node (lf 31338833174565) (lf 131956025983066) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772377291) (lf 108856349163528) (lf 15772377291) (lf 15772377291)) (node (lf 16980484269) (lf 134152767078436) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997285959254020) (lf 13087653934) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59927477723149) (lf 1062954525352886292) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544200349672429731860) (lf 134155988697096) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13872528070710259417144) (lf 6936804527508742930474) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46731190542357) (lf 95667175669776) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 945860937456959544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718556701) (lf 8707754992490189996044) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 1062958370958917680) (lf 2023615) (lf 2023615))) (node (node (lf 103914386137229) (lf 10469965852) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135011022429847708) (lf 134155989409896) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047274535) (lf 882786896194338836) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 1098987173078155320) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1099005866923589720) (lf 1409359877)) (node (lf 57728186064937) (lf 105014769303560) (lf 57728186064937) (lf 57728186064937)) (node (lf 1062970471896088716) (lf 972875381952888840) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1974385) (lf 1044943972181000228) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 13825761358) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 127556167467044) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206597) (lf 76971182948364) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846250203) (lf 909820588586516522) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 8043735258429244735504) (lf 12282159251) (lf 12282159251)) (node (lf 3825655849) (lf 972885278027612228) (lf 3825655849) (lf 3825655849)) (node (lf 14832803997) (lf 882786895388770324) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 134156257165360) (lf 3293449) (lf 3293449))) (node (node (lf 778263) (lf 8855392010868080934952) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 134149813927944) (lf 1613893) (lf 1613893)) (node (lf 7584161833) (lf 1098993767732101140) (lf 7584161833) (lf 7584161833)) (node (lf 3342661) (lf 8560172059089269456956) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 963859940119330832) (lf 11208351879) (lf 11208351879)) (node (lf 96218878664843) (lf 129749620613128) (lf 96218878664843) (lf 96218878664843)) (node (lf 5436465169) (lf 972880879511109640) (lf 5436465169) (lf 5436465169)) (node (lf 1990771) (lf 134154914824228) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 1135020366734786638) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126824) (lf 990896932791222314) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311441649815) (lf 846753699786522636) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245757) (lf 846777889042399280) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959660571) (lf 92367030124568) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 111057050402890) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106994141370981130044981282) (lf 945837291111579668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473689) (lf 1098986073163857970) (lf 3473689) (lf 3473689))) (node (node (lf 2214830097) (lf 1080958476622889004) (lf 2214830097) (lf 2214830097)) (node (lf 5436399685) (lf 1062930883167813640) (lf 5436399685) (lf 5436399685)) (node (lf 7181262891) (lf 828755793682972708) (lf 7181262891) (lf 7181262891)) (node (lf 3195219) (lf 8707836083671761879100) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9597722763) (lf 981874339434151964) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416811) (lf 972882532268441612) (lf 59926672416811) (lf 59926672416811)) (node (lf 133605092909203) (lf 111056043720712) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908754132) (lf 1098981674311974950) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1204243) (lf 954842291477086224) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 129749620613168) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564376788) (lf 828739302619283468) (lf 14564376788) (lf 14564376788)) (node (lf 9335178535360133824700) (lf 1044938474622779440) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384569877) (lf 116556286296088) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124077) (lf 16376127568) (lf 4094124077) (lf 4094124077)) (node (lf 1876069) (lf 7969822183543728963604) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 846777890384609336) (lf 3227941) (lf 3227941))) (node (node (lf 88859811084653856798556166) (lf 138550679928886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159889) (lf 91262686642184) (lf 7047159889) (lf 7047159889)) (node (lf 13429788193594314407980) (lf 127550328537124) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342685) (lf 1098997069488259140) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1062968266563715152) (lf 1138823)) (node (lf 26940786663433) (lf 8855392031758801862734) (lf 26940786663433) (lf 26940786663433)) (node (lf 13624713357) (lf 118753161773064) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 972880879511109668) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293049483) (lf 927841589735833654) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812884109) (lf 105014769303588) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311307530389) (lf 6789068428839538032652) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872528070709319761976) (lf 846770193803214890) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 117108525670547) (lf 102264245534736) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 882810542942093372) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810651) (lf 990868890010124300) (lf 1810651) (lf 1810651)) (node (lf 8658067569) (lf 120952453726256) (lf 8658067569) (lf 8658067569))) (node (node (lf 6936696433977169445004) (lf 8855211866882985787432) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516143) (lf 76968229961736) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 1098986071150592020) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 134152767275064) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 1099008067020619880) (lf 2483134469)) (node (lf 12349415590) (lf 107758515421192) (lf 12349415590) (lf 12349415590)) (node (lf 100949364644900102929465414) (lf 134152364376072) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722499121) (lf 1044946171204288548) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3154239499) (lf 14631329882) (lf 3154239499) (lf 3154239499)) (node (lf 1071961176664260750) (lf 860285396503117862) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834406084) (lf 134149814124556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072701) (lf 1062942977796210730) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 963849493148254224) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 134153573490756) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 1062930883167944724) (lf 778319) (lf 778319)) (node (lf 3293453) (lf 8560118010396182773810) (lf 3293453) (lf 3293453))) (node (node (lf 1319063) (lf 6862972516317008347180) (lf 1319063) (lf 1319063)) (node (lf 14295801989) (lf 81367081844744) (lf 14295801989) (lf 14295801989)) (node (lf 132506789388457) (lf 8707854076080038838292) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457353) (lf 8560181066288524214332) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13356032135) (lf 1134996725959720976) (lf 13356032135) (lf 13356032135)) (node (lf 102816082649227) (lf 105012755988492) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 891820483057057800) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 134155988697124) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361882121) (lf 1135023665269669972) (lf 44531361882121) (lf 44531361882121)) (node (lf 3959873587) (lf 134153237774378) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270018969750) (lf 76971183046668) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224719069) (lf 101160438923312) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 94566053412888) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648923) (lf 1044946171204460618) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 1062930883168043028) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 1098989371698790450) (lf 3391773) (lf 3391773))) (node (node (lf 1319057) (lf 116559910174766) (lf 1319057) (lf 1319057)) (node (lf 5973352519) (lf 3221520392) (lf 5973352519) (lf 5973352519)) (node (lf 15906726059) (lf 93463857414180) (lf 15906726059) (lf 15906726059)) (node (lf 3391829) (lf 891820483728162884) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13624270987) (lf 837761900606865448) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898317) (lf 134149814607884) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206034056095482002) (lf 120952453726216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 1062940778772955174) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 1134986279256260624) (lf 10134659219) (lf 10134659219)) (node (lf 4094058533) (lf 882810542271004722) (lf 4094058533) (lf 4094058533)) (node (lf 121510733439179) (lf 7231970430594467725324) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 107757508788272) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 92369446043676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 134154513014866) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 1098979474080727060) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 1098981675519934520) (lf 3211559) (lf 3211559))) (node (node (lf 127005338443943) (lf 119860592590926) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532535098593296452) (lf 1044926379994693640) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16175177963) (lf 846774590507466788) (lf 16175177963) (lf 16175177963)) (node (lf 3309923) (lf 1099008064604700740) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 8560262136579375169606) (lf 155653)) (node (lf 6715398561535624495238) (lf 131955623329876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519692063694914) (lf 882798990016725000) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132507057823917) (lf 134152364376100) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155085) (lf 11544059948) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 860288693830090772) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995625029) (lf 134154512121864) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 882798990016774186) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 6715371526736136437776) (lf 12013756563) (lf 12013756563)) (node (lf 3825508373) (lf 972882534818578482) (lf 3825508373) (lf 3825508373)) (node (lf 1126020867820241050) (lf 8707709956493916209164) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105591) (lf 1062957271447273520) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230805) (lf 100066027552796) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570745373) (lf 134154915668056) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241477) (lf 7748479269057321205780) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 8117450199120411656248) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3187075) (lf 134155988697168) (lf 1335435)) (node (lf 31339370061861) (lf 981902374564741206) (lf 31339370061861) (lf 31339370061861)) (node (lf 14832672909) (lf 828760191729549320) (lf 14832672909) (lf 14832672909)) (node (lf 16175194287) (lf 107757508788260) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293082253) (lf 13087752250) (lf 95118293082253) (lf 95118293082253)) (node (lf 129754989961356) (lf 107764957872164) (lf 129754989961356) (lf 129754989961356)) (node (lf 134704470319253) (lf 1098959682334261260) (lf 134704470319253) (lf 134704470319253)) (node (lf 8255135803) (lf 882798990822244394) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558232961156) (lf 119856431841296) (lf 116558232961156) (lf 116558232961156)) (node (lf 135801968418983) (lf 891820491177246788) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 8707836057283482812428) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 134154512121904) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615890572) (lf 113260972589096) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 581699) (lf 846753699786227720) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 8560199058696801173524) (lf 16577781927) (lf 16577781927)) (node (lf 3473723) (lf 1098999267706241080) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 107212047581200) (lf 10000375941) (lf 10000375941)) (node (lf 15570763945) (lf 12818448392) (lf 15570763945) (lf 15570763945)) (node (lf 131405532684431) (lf 972878680487821320) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419347177) (lf 127550328799268) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892722831) (lf 1335416) (lf 13892722831) (lf 13892722831)) (node (lf 26941189333009) (lf 860285396771553322) (lf 26941189333009) (lf 26941189333009)) (node (lf 1761367) (lf 7231889365801174908940) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227553852) (lf 846774590507466800) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 48932092846089) (lf 774704900767711256) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416630952) (lf 972886377539240006) (lf 12416630952) (lf 12416630952)) (node (lf 14765719712) (lf 7231889370199221420052) (lf 14765719712) (lf 14765719712)) (node (lf 3457297) (lf 8560136024794692288562) (lf 3457297) (lf 3457297))) (node (node (lf 1564827) (lf 116559775957036) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 891794094777597960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033582760) (lf 91262686642212) (lf 131957033582760) (lf 131957033582760)) (node (lf 3342667) (lf 972880879511273532) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2751668233) (lf 756694358065217564) (lf 2751668233) (lf 2751668233)) (node (lf 8633859947400709554314) (lf 860290892316508172) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020455122562727954) (lf 1062957271447273480) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 891803990382477350) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072136) (lf 1080983768276009050) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133603213631667) (lf 108864469516336) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973401625) (lf 1062926485121531916) (lf 5973401625) (lf 5973401625)) (node (lf 139104664527037) (lf 1062950674377408560) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111123) (lf 13825064984) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 118760074313808) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 8560090972305744085012) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 8560280139982768406578) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 138550143057966) (lf 1368227) (lf 1368227)) (node (lf 7047012361) (lf 5369004040) (lf 7047012361) (lf 7047012361)) (node (lf 15772246187) (lf 97859890708516) (lf 15772246187) (lf 15772246187)) (node (lf 3539287) (lf 972885277557784644) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 972888576092667978) (lf 155659)) (node (lf 8486322024707295297670) (lf 131955757547606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 101158828245000) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 101160438923300) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887580933094851559428) (lf 1135001675037114412) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538124849165) (lf 81370236452884) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133264076821) (lf 1062970465587003400) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926621024345) (lf 1044928579018031146) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1677893651) (lf 94567664025616) (lf 1677893651) (lf 1677893651)) (node (lf 1387141674337337364) (lf 1062954527366152242) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 68725718605909) (lf 8707745985290935238668) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 972886377069330480) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638229) (lf 117658213859356) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916332482716) (lf 134155184103516) (lf 103916332482716) (lf 103916332482716)) (node (lf 1099008067021611204) (lf 8707709960891962720276) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3211569) (lf 891813886658396216) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 1099005866520936530) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 105013292728328) (lf 57728185999397) (lf 57728185999397)) (node (lf 120959836651660) (lf 909824986230177800) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040911023) (lf 134153572483108) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246853) (lf 981886984287633466) (lf 10537246853) (lf 10537246853)) (node (lf 91277957943850287122137102) (lf 6375997476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704738771141) (lf 846753699786424332) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980598971) (lf 891806190077001770) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 7822347307946563190800) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 107764957970500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2072797) (lf 801722100888141844) (lf 2072797) (lf 2072797)) (node (lf 3318163) (lf 134155183292464) (lf 3318163) (lf 3318163))) (node (node (lf 221207) (lf 131952670539816) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 76971182751752) (lf 1630403) (lf 1630403)) (node (lf 8121032807) (lf 1044916484390387732) (lf 8121032807) (lf 8121032807)) (node (lf 3227973) (lf 7305793462074738245692) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 10939924496) (lf 2617319431) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 120952655151112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130855776862350) (lf 882808885621522440) (lf 130855776862350) (lf 130855776862350)) (node (lf 140753663541484) (lf 134154512121892) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706439) (lf 954876381639639118) (lf 13892706439) (lf 13892706439)) (node (lf 62125695672361) (lf 105014769614890) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 8707628891700623392780) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025498287898684) (lf 1044932977064558640) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 84628054252200188107210760) (lf 11274616856) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416630952) (lf 134153707708486) (lf 12416630952) (lf 12416630952)) (node (lf 843877) (lf 882786895388868628) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 8117450195821876772914) (lf 3375385) (lf 3375385))) (node (node (lf 855771900466610318) (lf 11543707692) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1035941177349128326) (lf 972858889278226440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255283307) (lf 1044926379994693668) (lf 8255283307) (lf 8255283307)) (node (lf 3539279) (lf 134153035710524) (lf 3539279) (lf 3539279)))) (node (node (node (lf 5033271307) (lf 13087506460) (lf 5033271307) (lf 5033271307)) (node (lf 26941055131685) (lf 909832137485139980) (lf 26941055131685) (lf 26941055131685)) (node (lf 118211795902611) (lf 1044943972181000200) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664461525) (lf 828753596270444582) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87970662170764) (lf 702640708586242064) (lf 87970662170764) (lf 87970662170764)) (node (lf 1089973376620322978) (lf 118760074313776) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426865689) (lf 6936804511016068513804) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445872513900345131196) (lf 103359462211632) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286173) (lf 983064) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 127550328922192) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 7305739396888977145876) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 1099008063396741170) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 7047159877) (lf 127550328438792) (lf 7047159877) (lf 7047159877)) (node (lf 13429788193594314408036) (lf 108856349163556) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178845) (lf 1098993770953326660) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 134154512121936) (lf 1204357)) (node (lf 22542605918217) (lf 14630715482) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 111055640854536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9298240007368016167084) (lf 882808885621522468) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652997286160605188) (lf 837769597188259894) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915460059277) (lf 134153237594132) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510599237843) (lf 134156257165320) (lf 121510599237843) (lf 121510599237843)) (node (lf 13872528070710259286072) (lf 828755795293700138) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5704458261) (lf 7895990169053459496976) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407855638) (lf 972882535221231672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567303803656110108) (lf 1098987170125365260) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1958079) (lf 134153706717232) (lf 1958079) (lf 1958079))) (node (node (lf 121506572181645) (lf 138548935098396) (lf 121506572181645) (lf 121506572181645)) (node (lf 138551150084252) (lf 134155988697183) (lf 138551150084252) (lf 138551150084252)) (node (lf 6912794663) (lf 7969876226739257507860) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 972878680488017976) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 8707908158857985982556) (lf 2483101701)) (node (lf 57727649128457) (lf 12818186248) (lf 57727649128457) (lf 57727649128457)) (node (lf 129757137633420) (lf 990889780730806280) (lf 129757137633420) (lf 129757137633420)) (node (lf 62129722695761) (lf 1062958370958917668) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 13826023502) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 129755190755364) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330671253) (lf 972854491231846412) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250171) (lf 972870983906623530) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 8855391997673941401616) (lf 14429642899) (lf 14429642899)) (node (lf 3825655833) (lf 1044942878508122180) (lf 3825655833) (lf 3825655833)) (node (lf 16980353181) (lf 81369229459476) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 6936804531906789441586) (lf 3178765) (lf 3178765))) (node (node (lf 778255) (lf 8855419032465845207080) (lf 778255) (lf 778255)) (node (lf 6778691653) (lf 81366276538376) (lf 6778691653) (lf 6778691653)) (node (lf 8121032745) (lf 8560262109091584475156) (lf 8121032745) (lf 8121032745)) (node (lf 3342663) (lf 8707746011679214305340) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 981874338628845584) (lf 13355835527) (lf 13355835527)) (node (lf 129204361732267) (lf 16376127496) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843434513) (lf 1044938474622779400) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 1044956066809085988) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175854093) (lf 963886879429279828) (lf 26939175854093) (lf 26939175854093)) (node (lf 91882494582086001678942224) (lf 1044940128319766570) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108004270019068102) (lf 882782497342357516) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139105067180221) (lf 882806686598234160) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107144219) (lf 11543085080) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 972888583004946506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 972858889278455828) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 7969885250431186681906) (lf 3490073) (lf 3490073))) (node (node (lf 2214797329) (lf 100067235512366) (lf 2214797329) (lf 2214797329)) (node (lf 5973270597) (lf 134150350864392) (lf 5973270597) (lf 5973270597)) (node (lf 16040960235) (lf 846770192460890148) (lf 16040960235) (lf 16040960235)) (node (lf 3227987) (lf 1098997068951388220) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11476770955) (lf 1134996726765027356) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898341) (lf 1044940126306500620) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056162730178) (lf 1062960569982205960) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 134706416615636) (lf 882796791798988838) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5570207763) (lf 963849490866044944) (lf 5570207763) (lf 5570207763)) (node (lf 4094107699) (lf 16376127536) (lf 4094107699) (lf 4094107699)) (node (lf 1794139) (lf 8117396131735627300876) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 1062952873400696880) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51131384569869) (lf 981902372551442456) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124061) (lf 16375341136) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 8117396136133673811988) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 8117414170323392626744) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120682653817520134) (lf 131953878499386) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352457) (lf 828753594659684360) (lf 5973352457) (lf 5973352457)) (node (lf 13429788191944845590572) (lf 129749620228132) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3318163) (lf 1098999268511547460) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 134154914824272) (lf 1204359)) (node (lf 57727649128487) (lf 9298239990318203011150) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906611403) (lf 120952453464072) (lf 15906611403) (lf 15906611403)) (node (lf 7449731119) (lf 1044938474622779428) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 954863187500105782) (lf 10537246859) (lf 10537246859)) (node (lf 103365704237196) (lf 12818186276) (lf 103365704237196) (lf 103365704237196)) (node (lf 134705007206611) (lf 6936642381429482881036) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056315) (lf 8117414162626811232298) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670533) (lf 8855274904083629555728) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669491) (lf 909832140706365500) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353243) (lf 1044912086343876620) (lf 16980353243) (lf 16980353243)) (node (lf 8658034801) (lf 127550328799280) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 774711502937882664) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 765688905285599240) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 7969885233938512265236) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 8117513249515194957880) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 127555698237606) (lf 108864469516296) (lf 127555698237606) (lf 127555698237606)) (node (lf 100949364644900102929465358) (lf 846777889042399240) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454063665) (lf 1062960569982205988) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301985295) (lf 16107044899) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664227982) (lf 860288695038050342) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117540287063797563540) (lf 6936723446222775697420) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727732019293) (lf 134151827750954) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 963870385950048390) (lf 981863891657768976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825541145) (lf 134153572704324) (lf 3825541145) (lf 3825541145)) (node (lf 17248788697) (lf 134150350995476) (lf 17248788697) (lf 17248788697)) (node (lf 3326221) (lf 1098979476093993010) (lf 3326221) (lf 3326221))) (node (node (lf 1319055) (lf 95669054717996) (lf 1319055) (lf 1319055)) (node (lf 1026937276495052932) (lf 801722100888010760) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957033582820) (lf 1098999265290321940) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490121) (lf 8707755018878469062716) (lf 3490121) (lf 3490121)))) (node (node (node (lf 891803995751956615) (lf 92369915805720) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 129205167055019) (lf 860280996711710732) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618231379) (lf 107757508788232) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 134156257165348) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398541) (lf 981902377450422358) (lf 44533509398541) (lf 44533509398541)) (node (lf 3959840787) (lf 105015306240048) (lf 3959840787) (lf 3959840787)) (node (lf 1108003719927611542) (lf 945832893065068556) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719037) (lf 945857082320945200) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 11677319192) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393267) (lf 134153976143946) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 134150351093780) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 1044932977064804402) (lf 3440925) (lf 3440925))) (node (node (lf 303139) (lf 117659421818926) (lf 303139) (lf 303139)) (node (lf 7047094343) (lf 101158828146696) (lf 7047094343) (lf 7047094343)) (node (lf 16040943819) (lf 972870983906312228) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 7969885260326791331908) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11476885643) (lf 11275624488) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723179) (lf 105013292859412) (lf 59927477723179) (lf 59927477723179)) (node (lf 1744981) (lf 127550328799240) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 134151559315494) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 6420169578360718196752) (lf 10403094675) (lf 10403094675)) (node (lf 4094058517) (lf 882803389875388466) (lf 4094058517) (lf 4094058517)) (node (lf 138003407855819) (lf 7305757406889440149516) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 945863679390810160) (lf 974943) (lf 974943))) (node (node (lf 85837127663780156267462668) (lf 94568469331996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 134154512228434) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 7231970434992514236436) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 7305793459875714990136) (lf 3326247) (lf 3326247))) (node (node (lf 100616656707719) (lf 131955220676686) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101532535097922191368) (lf 1062940778772611080) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16980484331) (lf 97861903990820) (lf 16980484331) (lf 16980484331)) (node (lf 3211625) (lf 972886377069412422) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 1098997069622476870) (lf 286725)) (node (lf 8486322024707362447522) (lf 14228062292) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175256455500754599946) (lf 93463857414152) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 846777889042399268) (lf 16980517101) (lf 16980517101))) (node (node (lf 15944059559941) (lf 13087637548) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538393350157) (lf 860290892853379092) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132995624981) (lf 1044953867785797640) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 891806189405732906) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 6862945479326081286160) (lf 14161436819) (lf 14161436819)) (node (lf 4093943829) (lf 990896933328093234) (lf 4093943829) (lf 4093943829)) (node (lf 1126020867820175514) (lf 7305793435686459179020) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105583) (lf 134153572483120) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186381) (lf 102265050841116) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399599773) (lf 134154914881624) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443613413) (lf 7969840197942238478356) (lf 16443613413) (lf 16443613413)) (node (lf 3457327) (lf 8560172056890246201400) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3219847) (lf 134156257165392) (lf 1597579)) (node (lf 26940786647049) (lf 1080983765390327898) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906414733) (lf 846774590507466760) (lf 15906414733) (lf 15906414733)) (node (lf 16040943823) (lf 972885277557686308) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537279629) (lf 927843788759089210) (lf 10537279629) (lf 10537279629)) (node (lf 1433647) (lf 108864469516324) (lf 1433647) (lf 1433647)) (node (lf 121510599237829) (lf 765688905285795852) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980599027) (lf 7969876238833885413418) (lf 16980599027) (lf 16980599027))) (node (node (lf 954848892909928580) (lf 131951059927056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 891820484734795844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810645) (lf 1098999264753451020) (lf 1810645) (lf 1810645)) (node (lf 3195139) (lf 1044953867785797680) (lf 3195139) (lf 3195139))) (node (node (lf 270363) (lf 116559507521576) (lf 270363) (lf 270363)) (node (lf 614467) (lf 882782497342062600) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 1098989369685524500) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 8707908139066776682552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 756694357259911184) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 6375997448) (lf 1400875) (lf 1400875)) (node (lf 130855776895174) (lf 1044936275599491080) (lf 130855776895174) (lf 130855776895174)) (node (lf 1153054011731837160) (lf 129749620490276) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222795) (lf 1597560) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688745) (lf 882810541734133802) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426780905495) (lf 7305676342096147333132) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020102025499227422780) (lf 882803388063301680) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 84626873552489231146975240) (lf 10469212184) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416630952) (lf 1044943978019749958) (lf 12416630952) (lf 12416630952)) (node (lf 140752254075040) (lf 801722100888240148) (lf 140752254075040) (lf 140752254075040)) (node (lf 3490065) (lf 1098981675117281330) (lf 3490065) (lf 3490065))) (node (node (lf 1237135) (lf 117659287601196) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 909808493555515400) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033566376) (lf 828753594659684388) (lf 131957033566376) (lf 131957033566376)) (node (lf 3359055) (lf 990895278289190972) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79790579942186610048679940) (lf 819744752848519196) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633913990596238000266) (lf 882810539720867852) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020456222074355730) (lf 134153572483080) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 91264834207782) (lf 16309182643) (lf 16309182643))) (node (node (lf 87970662170764) (lf 1080983764853276739) (lf 87970662170764) (lf 87970662170764)) (node (lf 133602945163411) (lf 111063492804656) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526426882073) (lf 7231925394598193938444) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104664395965) (lf 134152767078448) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 14227767320) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 118753631862864) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 1098976175545794580) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 1098999267303587890) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 927837188803641390) (lf 1400995) (lf 1400995)) (node (lf 5973352517) (lf 115454224138248) (lf 5973352517) (lf 5973352517)) (node (lf 9224444023324234301610) (lf 101158828245028) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359067) (lf 1044942872669454404) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 1062960569982255178) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 14362280022) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 103358119936008) (lf 14698537163) (lf 14698537163)) (node (lf 139104127590573) (lf 1044936275599491108) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652990688889487364) (lf 1135014320024813612) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477723173) (lf 972882532805312532) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933972254741) (lf 134155183292424) (lf 48933972254741) (lf 48933972254741)) (node (lf 66527500640313) (lf 1062942977795948586) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 46730922074131) (lf 7600833256674315042832) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 134153237839922) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 1098986070613721100) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 990900775847247920) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682645) (lf 119857237147676) (lf 121506840682645) (lf 121506840682645)) (node (lf 138551150198956) (lf 134155183317084) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892455) (lf 1098981673104015380) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 7969885253729721565240) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3441021) (lf 1098999269853724760) (lf 1089541)) (node (lf 57727112224777) (lf 81370235961352) (lf 57727112224777) (lf 57727112224777)) (node (lf 129755929673868) (lf 97861903990792) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040714415) (lf 108857020432420) (lf 16040714415) (lf 16040714415))) (node (node (lf 11610988677) (lf 1080966176089964602) (lf 11610988677) (lf 11610988677)) (node (lf 91277957943849737030778894) (lf 118760074313764) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311307415701) (lf 882782497342259212) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315739) (lf 8707755008982864412714) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 8855364976076177129488) (lf 5838675991) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 107758515519556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 828743699055018004) (lf 1810589) (lf 1810589)) (node (lf 3350935) (lf 1062977062656868400) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 11275272232) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 1044912086343319560) (lf 1663171) (lf 1663171)) (node (lf 8121032805) (lf 1062930883168305172) (lf 8121032805) (lf 8121032805)) (node (lf 3260741) (lf 882808886426894396) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 13087408144) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 127556167467016) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071970524325265550) (lf 891816085010481160) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140753663541480) (lf 1044953867785797668) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892968591) (lf 963883580894396494) (lf 13892968591) (lf 13892968591)) (node (lf 62125695672337) (lf 93464864358442) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415315) (lf 801717702841729036) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245805) (lf 1062947375842476080) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252200188107194376) (lf 927833887449874456) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515688) (lf 134153706922054) (lf 1515688) (lf 1515688)) (node (lf 876645) (lf 891794094777827348) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 8560172053591711318066) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 138550008840236) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 990873288056143880) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 134151558971428) (lf 7315742795) (lf 7315742795)) (node (lf 3211601) (lf 1098993770416455740) (lf 3211601) (lf 3211601)))) (node (node (node (lf 5033385995) (lf 954852741669879836) (lf 5033385995) (lf 5033385995)) (node (lf 33538393350187) (lf 105012756348940) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605361361107) (lf 1062958370958917640) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135041812513980628) (lf 8560118003799113007142) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10738606222) (lf 774698303697911824) (lf 10738606222) (lf 10738606222)) (node (lf 1089971177395601554) (lf 127556167467056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901657) (lf 7231952416195958210572) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345000124) (lf 972880879511109680) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 33537050976269) (lf 16912449560) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 129755190755408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 7453313349478921994260) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 7231970454783723536440) (lf 3178789) (lf 3178789))) (node (node (lf 56628003266567) (lf 131953610063926) (lf 56628003266567) (lf 56628003266567)) (node (lf 5973254153) (lf 129749620129800) (lf 5973254153) (lf 5973254153)) (node (lf 110016824881924623630630956) (lf 5369102372) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3244381) (lf 8560262135479863541828) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 990910671452045392) (lf 1335429)) (node (lf 57727112241189) (lf 16107110512) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832722117) (lf 5369102344) (lf 14832722117) (lf 14832722117)) (node (lf 1957999) (lf 891816085010481188) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 12215148598) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884139) (lf 134150351478804) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311307530437) (lf 666609713080860684) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496543862660726840) (lf 7231970447087142141994) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5704491029) (lf 100065222246416) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407757334) (lf 1044940129259290680) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846287716380) (lf 909804095912099852) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153058960071049406) (lf 111056043720752) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 121508719730837) (lf 8855392004271011168284) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 134156257165407) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 8560172037099036901396) (lf 16040927463) (lf 16040927463)) (node (lf 3506485) (lf 1044936275599687736) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 1099005867192025180) (lf 4630585349)) (node (lf 57728185999369) (lf 105015708942344) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 1044932977064558600) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 134153706717220) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3154255887) (lf 14228676692) (lf 3154255887) (lf 3154255887)) (node (lf 855780147877691534) (lf 16376127524) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206549) (lf 1044912086343516172) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846119099) (lf 990885382684540970) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 954842293893496848) (lf 12282159239) (lf 12282159239)) (node (lf 8120639543) (lf 1044942872669577284) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 972858889278357524) (lf 778331) (lf 778331)) (node (lf 3195149) (lf 7305739413381651562546) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572614215221262) (lf 1080956277599633448) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 747678904554258440) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 8707836061681529323540) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375433) (lf 1098986073834946620) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208417415) (lf 89619862323216) (lf 11208417415) (lf 11208417415)) (node (lf 102815948431499) (lf 16375341064) (lf 102815948431499) (lf 102815948431499)) (node (lf 7583965201) (lf 1062952873400696840) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 134155183292452) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 981901277938794580) (lf 26939175854089) (lf 26939175854089)) (node (lf 11216124826914660876304) (lf 1044928579018416170) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 972895731106496662) (lf 891789696731316236) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139105067049149) (lf 891813885987192880) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3959644179) (lf 954857684640038936) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 990902981514461258) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 990873288056373268) (lf 1925349) (lf 1925349)) (node (lf 3522841) (lf 1098987172675502130) (lf 3522841) (lf 3522841))) (node (node (lf 10805813393) (lf 102266258800686) (lf 10805813393) (lf 10805813393)) (node (lf 7047012421) (lf 91262015537160) (lf 7047012421) (lf 7047012421)) (node (lf 16846266603) (lf 882798990016725028) (lf 16846266603) (lf 16846266603)) (node (lf 3277139) (lf 8707908141265799938108) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13624254603) (lf 774711505823563816) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 1044912086343999500) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929188018558074372242) (lf 134153975185416) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 7969876236634862157862) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3422773267) (lf 1080943082922508304) (lf 3422773267) (lf 3422773267)) (node (lf 3825623077) (lf 860288695843356722) (lf 3825623077) (lf 3825623077)) (node (lf 51133398278219) (lf 8707691942095406694412) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 134153035546672) (lf 1056887) (lf 1056887))) (node (node (lf 85835946946058649289785356) (lf 117655797940248) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 972892981051457618) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 8560117993903508357140) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 8560136028093227171896) (lf 3326245) (lf 3326245))) (node (node (lf 100617059377319) (lf 138550948364346) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047094281) (lf 909818389160312840) (lf 7047094281) (lf 7047094281)) (node (lf 13429788193594314358828) (lf 16374956068) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3514795) (lf 8707908145663846449220) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1062970465587003472) (lf 1335431)) (node (lf 31338833174537) (lf 963886876543598676) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832722061) (lf 127550328537096) (lf 14832722061) (lf 14832722061)) (node (lf 16175194347) (lf 1062952873400696868) (lf 16175194347) (lf 16175194347))) (node (node (lf 11610988683) (lf 1080963977066709046) (lf 11610988683) (lf 11610988683)) (node (lf 129754989961386) (lf 105015306240036) (lf 129754989961386) (lf 129754989961386)) (node (lf 121510330785941) (lf 7231790286609372577804) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615723) (lf 8560136020396645777450) (lf 8389615723) (lf 8389615723))) (node (node (lf 85771907383428) (lf 113259361976336) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107859607) (lf 105015977574460) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 1062926485121794060) (lf 14832853149) (lf 14832853149)) (node (lf 17249050865) (lf 129749620490288) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414157133615939732) (lf 95668786282536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 76969035268104) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 8560181044298291658772) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 1098993770148020280) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 15570641062) (lf 108858027065352) (lf 15570641062) (lf 15570641062)) (node (lf 100949364644900102929432590) (lf 882806686598234120) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184976) (lf 115454224498724) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731956875) (lf 16107462768) (lf 9731956875) (lf 9731956875)) (node (lf 26941189365801) (lf 91265841102886) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002018649834406036) (lf 765688905688498188) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926889492541) (lf 8707836073776157229098) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 31337759285257) (lf 1080943083460100112) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639529) (lf 909835989198389318) (lf 8120639529) (lf 8120639529)) (node (lf 14832836769) (lf 6936723450620822208532) (lf 14832836769) (lf 14832836769)) (node (lf 3375377) (lf 7231970451485188653106) (lf 3375377) (lf 3375377))) (node (node (lf 1564833) (lf 100067101294636) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 828743699054886920) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 8707908119275567382548) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162443) (lf 1098987173346590780) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541666230281) (lf 1335320) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167022219) (lf 105012756086796) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020456222141603906) (lf 972885277557686280) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 6936741474914936373286) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398537) (lf 1080981569252753494) (lf 44533509398537) (lf 44533509398537)) (node (lf 7718002739) (lf 105015708942384) (lf 7718002739) (lf 7718002739)) (node (lf 1777753) (lf 972854491231944716) (lf 1777753) (lf 1777753)) (node (lf 141304224653501) (lf 972878680487821360) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550643867) (lf 12214255640) (lf 12550643867) (lf 12550643867)) (node (lf 103916399583387) (lf 134153975357514) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 7231925398996240449556) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 134152364621874) (lf 3473693) (lf 3473693))) (node (node (lf 319523) (lf 119858445107246) (lf 319523) (lf 319523)) (node (lf 5436399625) (lf 103358119837704) (lf 5436399625) (lf 5436399625)) (node (lf 16040943787) (lf 1044928579017981988) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 8560181070686570725444) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13624369291) (lf 927833893154439208) (lf 13624369291) (lf 13624369291)) (node (lf 59926403964941) (lf 860280997248581652) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133264076883) (lf 129749620490248) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986667575) (lf 1099005863568146470) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 85771570872336) (lf 12013707411) (lf 12013707411)) (node (lf 3422855189) (lf 891817741525762098) (lf 3422855189) (lf 3422855189)) (node (lf 138003407855771) (lf 7453331359479384997900) (lf 138003407855771) (lf 138003407855771)) (node (lf 909407) (lf 972885277557686320) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736230924) (lf 7822194192156302082076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 990910678095855704) (lf 4094009373) (lf 4094009373)) (node (lf 6778560549) (lf 7305757411287486660628) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 882806687403638840) (lf 3162411) (lf 3162411))) (node (node (lf 127005875314855) (lf 13825409102) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101532535098593296392) (lf 134151558971400) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 15906726061) (lf 972875381952888868) (lf 15906726061) (lf 15906726061)) (node (lf 3178861) (lf 1044943972181082182) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 8707908146763358076998) (lf 548869)) (node (lf 8486285992611741450374) (lf 138552693194836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328513094792527882) (lf 1062942977795899400) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091565) (lf 882806686598234148) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740152582149) (lf 954857689941966892) (lf 24740152582149) (lf 24740152582149)) (node (lf 59927477755949) (lf 882810540257738772) (lf 59927477755949) (lf 59927477755949)) (node (lf 46734814781461) (lf 1062968266563715080) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 93463857463338) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 92368640737296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387141674337452068) (lf 1044940128856637490) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 1126020317460381850) (lf 882782498147827724) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105535) (lf 909835981346619440) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230797) (lf 113260167282716) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021037) (lf 1044956072647655516) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906676933) (lf 8117414150532183326740) (lf 15906676933) (lf 15906676933)) (node (lf 3506479) (lf 8707746009480191049784) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3375485) (lf 1098997070427783250) (lf 1335443)) (node (lf 57727649128485) (lf 105015709261880) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906611341) (lf 882803388063301640) (lf 15906611341) (lf 15906611341)) (node (lf 16040943791) (lf 1044942872669356068) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611021453) (lf 954865386523361338) (lf 11611021453) (lf 11611021453)) (node (lf 26941189349415) (lf 111063492804644) (lf 26941189349415) (lf 26941189349415)) (node (lf 134705007239381) (lf 76969035464716) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980599019) (lf 8707746001783609655338) (lf 16980599019) (lf 16980599019))) (node (node (lf 116558702747780) (lf 9664659472) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653869361651925158) (lf 909834889686761540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353237) (lf 8707908114877520871436) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 1062968266563715120) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 117659019165736) (lf 270359) (lf 270359)) (node (lf 680003) (lf 891789696731021320) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 972858889278717972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 1099005864776106040) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 819744752043212816) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 115455096930312) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813011087502) (lf 1062950674377408520) (lf 113813011087502) (lf 113813011087502)) (node (lf 1153054011731837160) (lf 16375218212) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706443) (lf 16912769148) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688721) (lf 882798991828877354) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215151126) (lf 765688907835981836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672121417788) (lf 97861903990832) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107210772) (lf 981870486713761816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1515702) (lf 1044943972181205062) (lf 1515702) (lf 1515702)) (node (lf 17181671584) (lf 828743699055116308) (lf 17181671584) (lf 17181671584)) (node (lf 3522833) (lf 882803388868755506) (lf 3522833) (lf 3522833))) (node (node (lf 1564823) (lf 119858310889516) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 81369229328392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 846767993437601828) (lf 1925227) (lf 1925227)) (node (lf 3440975) (lf 1044938474622943292) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1138699) (lf 837759151358033948) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 882782499154460684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953392339) (lf 108857020432392) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 1044926379994775590) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87970662170764) (lf 1135026963804553306) (lf 87970662170764) (lf 87970662170764)) (node (lf 133603213598867) (lf 12818448432) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120901717) (lf 801717704855011340) (lf 8120901717) (lf 8120901717)) (node (lf 139104127525053) (lf 882808885621522480) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698373275) (lf 14362001432) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 120952655151184) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 6936804515414115024916) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 8707908135768241799218) (lf 3473695) (lf 3473695))) (node (node (lf 1466531) (lf 113261912113206) (lf 1466531) (lf 1466531)) (node (lf 7047094341) (lf 118753161674760) (lf 7047094341) (lf 7047094341)) (node (lf 1941613) (lf 103358119936036) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 1062957271447371844) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 134153975234634) (lf 1106053)) (node (lf 26940786663461) (lf 138552827412566) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772278987) (lf 107756703318024) (lf 15772278987) (lf 15772278987)) (node (lf 15906676909) (lf 1062950674377408548) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997286160605194) (lf 11678277678) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 59926403915789) (lf 1044940126843371540) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995510293) (lf 1062977062656868360) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259417176) (lf 7231925411090868355114) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1946361877) (lf 7895981161854204739600) (lf 1946361877) (lf 1946361877)) (node (lf 31339772796967) (lf 882810542673657912) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 8560181039900245147660) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 1044943972181000240) (lf 2023663) (lf 2023663))) (node (node (lf 103914654638221) (lf 131951865233436) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150198940) (lf 1062977062656868447) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274567) (lf 7305793440084505690132) (lf 7047274567) (lf 7047274567)) (node (lf 3162419) (lf 8560181064089500958776) (lf 3162419) (lf 3162419)))) (node (node (node (lf 872488965) (lf 3473789) (lf 8707908156658962727000) (lf 872488965)) (node (lf 31339370061833) (lf 12818087944) (lf 31339370061833) (lf 31339370061833)) (node (lf 129757137682572) (lf 945853783786012680) (lf 129757137682572) (lf 129757137682572)) (node (lf 8855513644349823500462) (lf 972886377069330468) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11611119757) (lf 1135009371618508858) (lf 11611119757) (lf 11611119757)) (node (lf 96218744414351) (lf 120959097602084) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771093) (lf 891789696731217932) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846315707) (lf 1098987172138631210) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 9298086833846011674640) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 945863680263340100) (lf 1515577) (lf 1515577)) (node (lf 16980353237) (lf 846758097832935444) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 134155988697136) (lf 3211529) (lf 3211529))) (node (node (lf 188431) (lf 138549740404776) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 1062926485121237000) (lf 1728707) (lf 1728707)) (node (lf 8121098345) (lf 134150351355924) (lf 8121098345) (lf 8121098345)) (node (lf 3293509) (lf 7969876248729490063420) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 954852740864573456) (lf 4765048839) (lf 4765048839)) (node (lf 102816082665643) (lf 127550328922120) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965263) (lf 103359462211592) (lf 7583965263) (lf 7583965263)) (node (lf 140753663525096) (lf 1062968266563715108) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7600842263877932630150) (lf 981897979403911246) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695639569) (lf 972882534281707562) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804250415303) (lf 828739301008605196) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245789) (lf 134152364376112) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269787) (lf 1080956277062172696) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 111063492853834) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 81369229557780) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 8707746006181656166450) (lf 3424537) (lf 3424537))) (node (node (lf 2214830105) (lf 963864886311043116) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 1044916484389896200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 93461709930532) (lf 7315742763) (lf 7315742763)) (node (lf 3162451) (lf 8560262131081817030716) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5033517067) (lf 963859940924637212) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131661) (lf 76972189941772) (lf 26941055131661) (lf 26941055131661)) (node (lf 133605361377491) (lf 134153706717192) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554908754148) (lf 8707709970787567370278) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10738606220) (lf 9663873040) (lf 10738606220) (lf 10738606220)) (node (lf 1089973376418857106) (lf 129755190755376) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14564384981) (lf 7305739392490930634764) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513899808129212) (lf 990895278289027120) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129237020685) (lf 963886874261880856) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 129749620613200) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 828743700665794580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 7305757431078695960632) (lf 3195173) (lf 3195173))) (node (node (lf 88858040197222780681601030) (lf 12214796342) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7046995977) (lf 16374857736) (lf 7046995977) (lf 7046995977)) (node (lf 13429734148749317144620) (lf 118753161773092) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277149) (lf 8707836088069808390212) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1044953867785797712) (lf 1597573)) (node (lf 31339370061863) (lf 138554572243056) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906463941) (lf 115454224236552) (lf 15906463941) (lf 15906463941)) (node (lf 7584211023) (lf 103359462211620) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940491) (lf 13087719478) (lf 9731940491) (lf 9731940491)) (node (lf 130303739125901) (lf 105014500835364) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704738771155) (lf 666609713886167052) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445145505848) (lf 7453331375972059414570) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 83418980732527781374738436) (lf 8855256889685120040976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 134153237889080) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853205) (lf 972854491232206860) (lf 14832853205) (lf 14832853205)) (node (lf 8658067577) (lf 118753162035248) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730829) (lf 94569274638376) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 666609712007053320) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 8707745989688981749780) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 1062950674377605176) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1099008066215313500) (lf 1409392645)) (node (lf 128105521160359) (lf 107764957872136) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523139655) (lf 1062947375842476040) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084186161) (lf 111056043720740) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5301739535) (lf 14362894422) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260774) (lf 16375341092) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 1062926485121433612) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298289549712696230074) (lf 1044928579018293290) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 9298113855443775946768) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136297) (lf 1062957277017636932) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 1044916484390027284) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 828760193340211250) (lf 3244301) (lf 3244301))) (node (node (lf 1319067) (lf 6715398563727063498796) (lf 1319067) (lf 1319067)) (node (lf 15369674949) (lf 765693303332175880) (lf 15369674949) (lf 15369674949)) (node (lf 132506789404841) (lf 1098997066267033620) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424585) (lf 891816085681651772) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355901063) (lf 107212048367632) (lf 13355901063) (lf 13355901063)) (node (lf 129205167038635) (lf 860268902083624972) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513271052884099088) (lf 134153035546632) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846332147) (lf 1062977062656868388) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175837705) (lf 1080980469741125716) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 1062954526829281322) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 909804095509233676) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224719085) (lf 909828284765110320) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107389979) (lf 963864884028997656) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648939) (lf 1044946177043005514) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 1044916484390125588) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 8560199075189475590194) (lf 3375389) (lf 3375389))) (node (node (lf 1319069) (lf 113261375242286) (lf 1319069) (lf 1319069)) (node (lf 4765294601) (lf 93461307228168) (lf 4765294601) (lf 4765294601)) (node (lf 15906726091) (lf 891806189405683748) (lf 15906726091) (lf 15906726091)) (node (lf 3293523) (lf 1099008064067829820) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11476787339) (lf 819747502097350696) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 134153237528588) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206032956583854226) (lf 118753162035208) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 138554908639444) (lf 1098986072358551590) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 5570453523) (lf 79172890460176) (lf 5570453523) (lf 5570453523)) (node (lf 3825623061) (lf 860290894866645042) (lf 3825623061) (lf 3825623061)) (node (lf 104576584825608357357961242) (lf 1098979473543856140) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 891820483057057840) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280084) (lf 1080983764853276696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 1044950569250971730) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258149) (lf 8707691946493453205524) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 8707709980683172020280) (lf 3162407) (lf 3162407))) (node (node (lf 96218610196615) (lf 117661569302606) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047159817) (lf 91264834125832) (lf 7047159817) (lf 7047159817)) (node (lf 139104396091627) (lf 828760191729549348) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162467) (lf 1099005865581412420) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 134155183292496) (lf 1597575)) (node (lf 57728185999399) (lf 8855419056655101018196) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906463885) (lf 129749620228104) (lf 15906463885) (lf 15906463885)) (node (lf 16175194343) (lf 134153035546660) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720901) (lf 1135007172595253302) (lf 86321394720901) (lf 86321394720901)) (node (lf 129753983303820) (lf 105015708942372) (lf 129753983303820) (lf 129753983303820)) (node (lf 134704470319301) (lf 666609716033650700) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389615707) (lf 8707709972986590625834) (lf 8389615707) (lf 8389615707))) (node (node (lf 954848892909928580) (lf 116557896908816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 103360469008444) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 134149814485004) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 16375218224) (lf 2105597) (lf 2105597))) (node (node (lf 8117414157133615939724) (lf 100066832859176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564847) (lf 801717702841434120) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 1098987170662236180) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 8560262128882793775160) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 127555698237606) (lf 111063492804616) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532717255) (lf 891813885987192840) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991730552880) (lf 118753162035236) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9731956871) (lf 16107044931) (lf 9731956871) (lf 9731956871)) (node (lf 26941189365777) (lf 134153237741606) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002017000365523092) (lf 6789167508031340363788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68726792364093) (lf 8707908131370195288106) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48929945329673) (lf 9298239956233342550032) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120639513) (lf 108864469598278) (lf 8120639513) (lf 8120639513)) (node (lf 17248755873) (lf 1098969578475929620) (lf 17248755873) (lf 17248755873)) (node (lf 3408145) (lf 846774591849726002) (lf 3408145) (lf 3408145))) (node (node (lf 1269911) (lf 102266124582956) (lf 1269911) (lf 1269911)) (node (lf 5839118407) (lf 846758097832804360) (lf 5839118407) (lf 5839118407)) (node (lf 1080992019110461608) (lf 1099005862360186900) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244363) (lf 8560199080687033729084) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1677860873) (lf 1597464) (lf 1677860873) (lf 1677860873)) (node (lf 6862972516324592599178) (lf 860285394758287372) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102157552558725185994768402) (lf 990899676335603720) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 765703201487142950) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 1135024764781297750) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 92487031319406406267060242) (lf 105015977410608) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 5973401685) (lf 990868890009862156) (lf 5973401685) (lf 5973401685)) (node (lf 141304224522429) (lf 990893079265738800) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698127515) (lf 981884780365135896) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393259) (lf 115461539381328) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 801722102901522452) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 8560262125584258891826) (lf 3490077) (lf 3490077))) (node (node (lf 352291) (lf 131953073193006) (lf 352291) (lf 352291)) (node (lf 7047159879) (lf 107756703219720) (lf 7047159879) (lf 7047159879)) (node (lf 16846250187) (lf 1062942977795899428) (lf 16846250187) (lf 16846250187)) (node (lf 3408215) (lf 1098987173883461700) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13624500363) (lf 963862690173468712) (lf 13624500363) (lf 13624500363)) (node (lf 33538393350181) (lf 105013292957716) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933972369477) (lf 16375218184) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880279) (lf 828755793683021866) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 7822122127965194256400) (lf 14161191059) (lf 14161191059)) (node (lf 4094107685) (lf 105015306485810) (lf 4094107685) (lf 4094107685)) (node (lf 1126020867820241098) (lf 846753701128798220) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 115457138689183988937637950) (lf 990899676335603760) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 95667980976156) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107757) (lf 1044953867785855064) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 7453331363877431509012) (lf 15906709733) (lf 15906709733)) (node (lf 3195179) (lf 7748515317645549535288) (lf 3195179) (lf 3195179))) (node (node (lf 100617059360903) (lf 138552290541646) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098593280008) (lf 93461709930504) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 139104396091621) (lf 1044932977064558628) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244397) (lf 1062958370958999622) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p29870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13de29a84f6898f14dc26344c98a6e132221cc539087110f629c843c880b0e942024409874a1022201c3a50805118e1d38462a25f0e6c897511f83ca447a888c39b222144761d7911ca1bb160c86e50f18ba243c2866c665219942d60eb90b4a0fb0e7c83e514b8b0641d215bc39f056d097e0f2825e84c70794131426183ca0982209c3ad082519de0f38676864f0e74193432b873a0caa196c39d065911ce1d7847286db0e6c1b6436787360d9a1b2c39b06c908260f18208840b078c102420b83c6082a132c1e504c90ba60f382e885db079c1764479875e11e2101c1e304050f361d583cc864b0e741924329873a0ca2178c1e705e10bae0f382ea85df079c177426783ca099a1e7c3ab079d0f2e1d583ca878f0eac1e343c987560f2223bc3af08ed44f61d5913ca20f079488350b183ce42c2848c39d21210c760f1831ca2931604337514781da0144103474f903a1d3a8a2c0ff0249450e2af866e8f3320743cc51418c46191a89fc5f70bfe15ba89ec0590b4a0f3a89dc0c9018a00aa777cd551dde05b466f513985920b2c4924475875e11d289bc39f018241f289ac15102ed44ce2bf85c08ec31e9c3b0513182ae1a8c22d84f6a25f1aac1b3512d8b361702895c61f0c3a15ba40dc81d103544a62cd85bca24f36647f884811fd544966dd8ff3090e40a2891c7030e121ba223ac66508e9448638e86070dd53f366c68fcd090e3ed223ac10508e9447e1d685e30add0da61cd8368a23b03fc23b511b8b46167c38a5119849e0d9a88bc2c713c144561438291194d444e1d780ff08e944463558368a16f1c7485b510f875e11d2398c7f30e6144361d58599079520260f1859b04091e0e31f88090f050aae05a82aa86d70e6c1b5510b87361aac1b5510982ba067a883c5e300fe0992882c7170d89028e0ea80a301d50aee1cf82baa1fb43f41265103a206332c66082711a05332e81e826d1995440e65e8cd104f6338a880c2b721ff18ac313856e849b077c034824ca1fb1fec39950fba1f6302c06c8ccea1f7036c06e8ba0a1f3351c605813f1db943de38c86c4a1eb0e6c32b865b06d943ce01d90eea1e3077c037824ca1df15e41da47af8fe61eba3a4c7f30e9143b62c286e30cdd43ae37290e9894e19c2873c52d0a8d32366468485190543962ae855f0d6d419e2d29066a1c704540bb50e18186112286fc069214543762bf8e28a1b7316c31c8c0ea1b337a431c8e22a1af076486050d5828604fc6b4478f80de092a077c8230f1d03a607781bb01d1434e1628910a1a338ac2bd8ff8a19f40942bc8fe8a19b041423c4313872e0c4a865c3ab00a603341e742e5805641b41728328a19341bc01581590395431e41b8782a18b06f40e480e68eb320ac3ac50c38d4e1a942b750c1818203b2732cded1cca084c60a50bf8bb618ba103c1e3040d419e0f19066a17b16042de46f3819a1bca85dc6ad08da140a85cc39b0d6642de30e8714a16b14a42a250b387361ad438a50b18cca041417641a38caa19ca0d0c1a1036e068a857c76f0e5f209439750ad8c46192a849d0931f3e16047d050ab8e3a1ba2849d0931f4142a60f485f1214f1ffc3b850a58fba20dc3a550a3805e036404650a18c6a17ba84fc633213b17342f7509b8b9e09f42f75099816205fc0c481caa12f0d740e550958f561ffe40a87fe830b06140e550938b123e041f38f92a1231a1c09c8328a11f1a1c09c84d68f7b1ef44118732a11b05bc049508b825a19e40a590898d2e421e3a987f5104142162578120a1071884325507d8c460aea5d7c397025619ec18a86970f2e20dc40b41278d52140a090c12700260482327c64f05060a045d7464f97320a245f645f580e602c218ec59b046e0c7402a82088be317d42a685f08c931924382864ea0ef17342f9505981f603e40e546f38c5a112215cc39f05711bc637887010de51dee0f39058800f001c000907c8e5b1cb43bd477da0ee1df2404c8371011420641187bca0ff109472247fb90461df2002c0050002173c12547d58162008408e47298e521f52393c7270ff541f62e68406a0f71efc40a87d28f031cac3c050798f7a41de41187fc8ef320943bc47c18b02160c71542b5873e0ad2395c72b0f811dfe3bc88250efd41d625683baa0e732b42c18cb48eef208c3bb43bb87520eea838c0ff093204923a1c80f0e8541be0998137005541b609a8131005541ae0af8502a0d3192c2bf864ca0cf0164104467781fa0bb2338c6770aae19c2198d06713de0cc44d65067866a0cf44cf5065a0ca0cfc19a895ca0cb27bc199896aa0c7418465e828f1d194186141828104d6332a82fcca71be609f46e7505d9c9e37bc1448cb2a0b718ec31c8fa4a0b303f432d82eca0af06e40df819e803f078c00f8561041541560dd81c1033d414e2418f9ca0a30c5c1a3504b87e23ec20f4c1db03d141260f1855f05c6082a822d04920a2412a79fd0451e7e0bcc17f8dfa9e7f3cfc17a8e16a0a3387c17a8f44a093412417982ff1c05413e77282ff1be94136460884d058e2242825cf792093384417c8f3aa08f411c31c86331de1411e779863b1fa9411679b8e0b05f23dc2821c7072083014402a81caa07f010c0924c95a07e410401780331929410681f8bb300722e5a81fc031006e00f45cc503d85220a1c13d8cbca07709ec143828d1b9d) (ReplayFast.packedGroup 6 0xaa8aac71f22a949060a886a106a548fe295871f0c220e1c377523d8d0a0cb291dc1d70a8948e62928544a46f19f40978314a3170e0c123918aa46b04b433c84c6a46708a46f8516186f64582918d231246638341128ee0a46708cc1168de4a463302c622822717b51d76406875ca45f0ce4095867b06293386670828f051237c2670cce1050632d2916d22d199e0a0c654522d851e0a246f2505d99ea0a047074d279cae3cb41408d269a474174691828f05063372691cf270502348a915c5e90d9548a609c84daa44f19e434950f78d3e142c87b5225873605740e552238a3a151a910c15d06d5487e29880ab077210ca90ec7010d5e1acc834856ea35b017c8d6517f8a6245fc0ac802aa38f098c31291c6a437029407452198c5a0334225521784ea2a6a90acde719a209d474051e9825e47a2909c18b20b148468f99044a41f01cc906c5d904c5482e1c48611241302bc15151f98cb619ca2e2c1530a1a438a2e1c5c30aa617123b3c0c903fe0aea3b1c76701c1035623384d681a705441ca81d101aa05d406980d70eaf1d8c3a7814481ab1d6c3ab874f0e4a03540a24163a3f2058c1745207809607ca8f5c62d23d5481615a81c50659480e02f814aa3f342c48fc82eaa403178413251ff8d3e1b1a8fec14b23f71d4c3cd51f98cc6140a8fbc05f184147d60578385221105660ac8119033547ce07e82e8a3e304e426c49e5816e02d44f251ef88f212fa8f6d13b057514061d783ad0a0147ae06682baa3d319f418951e78de6441c84551e5803604728f0c40d23c1434e08a8dba8fc3434c0ba47c78fc21f1a3e5c7650f95478e097867d0ff1478638087050a0a070422451df822a36ba8eec83302f145860a886a122c205e28edc14d22f745ec06f51d9840e0caa8ebc0430161094612882b8a3ab020c14f51d383ea0adc15a870f038a0caa8e8c467211d473e2d280590799422e066908aa39b1cec3d851cb83ae46228d0c39b234147260e080eca38f178c22451c58c0e192a8e1c4b70775470607e8122a0ab14b482a51bf8aaa159433951bd8a5e04828ddc4270a8d46e67758f1d051a37b28dbceeb19b20a2c6f651b58a5a442241cc721107146ce38e86072159459e3859166a193027c864435582a20d528d8c15902b600aa1aac37b06a946be05382a2a35b04ac0a547678e861d9a5d7c5b100c22eba8d5c159023206728d4c7030e121bba8d3c73b1009469638f86ab0ddd468e33f8714a3431abc1b4919f8cbe1c52154c61b055146761f58ee6a31f1c1415d476982ba463a395c72b0ed1466e01d8090a3331acc1b551978d52146c37751958c120a8a8c9c24f0e021c141b581c122cd4646127829ca31f093c8b3918d8e160daa8c5c15106ab1a841aa51898e42151a8c3c5d904c146162c483baa3070a0466351818e42439a3f0c7e1099142de38f90b6a2ff02ac08d819aa2fb0ad415d862704c945ee3a78740a2b31c7c8ac5179a0da0caa8bbc0bb087945d635a8506a2e70a640745171877e19f409784c8a2df1824324516d9962331c1358cd8a2d31abc8b4516b817e03b28b4c16105ce0db28b3c24f05711f963f28756a2cb029c0745163882610b28b0c6c710671d84419515f83b2030c076515d84ce0a7a051c0c10145456e31080c3210603ac20f8448a2b307648aa51578b36081a8aac52b0a8d454e2cc8444a2a3179c219514f8382039a8a6d0a70be5439e0eb90e6a263103488cc1670d6a141288ac70f09b142de29990b6a203030484650ef8b02170286fc1d90a8d434e3ac874ca16f075c2a35099877e0ff227bc1530d3e116c27b47478e8e038a846c6230571422e31682b89997160c2cc85c0975f038c3a3863e907f1ca43d6483d844237c241dc4a90241204e2bf85bc8ff306d43fc47478e8e204a322c6210c8920e630490ac906f188c15b482b820a1994177482980864262172c39d05c920961cf910090471394845481d850a332a01bc0372119205619c8bae901f14d489847f58d4e42da3f9c28d22290aae1cc82aa8f930e7c88c47a7859e434a3c7c3a121dd11862e8878e881709f486f42a987320aa2124c1df0491092e0ef824a880f0e942054315872e0c520f9c1dd03e507c60ee81f083df07740f74351874a101a188c39706210b7e1ca8350855b0e6415641e183c20b7a1dac3a107690e9e1d3846087870e8c1e1445d874e1172232c3a708c9117e1d3845e887714e421d47658f4e1d923c4c7a70f111d563d387548e8f1e9c3a341b58fea06d23afc7f50ebd1eee3fa87c88e8b1fd43a247a58fea1eea3a9c7f50ea51dd63d287748e771e9439d47398fe61ce23ebc7f30fad2036407880c8f73203c3dc4785901e1e123edc81d0fb51f8640e87e08f6f20743db4807905620a23f3c82b0fcd1f6641587d88f3f20ac3cf479390561e4a3b5c8370ed51c9641b87248fcb20dc3f247dd906e1f723e2c8370f891e7641b879c8f2f20dc3cb47ef900e1fba3f6c8150fd91efe40a87be8f1b20543c64737902a1cda3e6c8250f991e2e412878a8aa3208c2a8472390461c8a3e7c8230f9d1bfe41f86fe906b20e437f47f9907a1bfa3fbc83b0dfd1dae41a86fe8aa31fdc2a847698ff215420dac76903691d9e3b381b48ecb1dac0da47638eca06d2392c76303690036392800c8e471c8c0064353872a0d4a1aac39506a9)) (q (ReplayFast.packedGroup 6 0x2aa253dc0410afa0ed252bc39b24b10d1653585e5068a2be417e8a86868b2a1453585e5068a297c17e8a56868b0d1453d8a81091e2c145718b0c94f70bf493982f515050d163d8834514fa1ec417e8ac28f630a4c93d43458f620d1458647b1868a0bf454943458afa01041cd8a7b15020ed43d88775068a09a413b838d0dc62a4253dcaf505fa0e6c53d8b0a88c703dc23143458afa01041ce81e905ea08341a28a8295eb09dc17e857d00820e741da87b10eea07a4181820d068a2bd2571c39b032e2aa6372838e88c7194c2314a8594d617945548af705fa2a1256bc5850ce92aa653585e515512b2e2f28ac985f22be2554c2f9060a2a02552c5cf0be529ae2f28a6b24e62a7a54bc5650cd929ee3718299071929ae54e8a5914d629ec016830f07360e741cf82f3154206441c5829315322a6c15389d294d70bdc54e4a698eee07c22f2c5e507360e7493b8ab48bcb0b5c2f2857d253d1796496858f14d217945354a4d8b9e17ba2f2c2f10bca121c5188b788bcb17941cd839d06062932536c3b5212a17ba2f2c39d068a28c4020820d15e617940f4826904d649ec56c4a6b94622a4a534ca3114ed294e2f281e8949b49dc58b4a3187360e7493b4a2b8b9e17cc1bd90f0925b0e6c1ce91f28f0707ac11c45e5a50e1dca2c7c2d7253d019e14781e8805b00b454b929100ce4a9457e43a3a14e17ba033c78307b62a5c01692a515fd00b655287830aee076c0168a2b0bca019c0228419125a0e8c2c78a3103d21db452683db169e17342a8865316e22d7c2c4849f077529363c1892d1456019c2128a4c925b28ac0338419084a17940168aa50f0615dc54b929116922cfc59e86330b9a17bc402877503d208b451d40678bca00b455287830aee2a5c9488067146207a4496877115c61ffc55485cf0b9a2b2494c8b3c94631e0c5528227045a28ca496c78300ce17940168aa50aee07a43b887ff07b62b9c55485cf0b9a2b2c94c8b4e80cf2d145158783161e2a5c948871303921c1c20b844b0c9a019c5348a6d14d6297431d843713f5019e3898b0f0e0e28ac32681c9037a03ac20b85e5005a2a943c18577152e4a441cd839f125a08b494981e90ee61ce494d808d1462019c9464a318f062a5c9488ac907c628c22f2ca2b07622a9454b8ad70bca294a56bca9704d22ccc552828104ea2b02515c783152e4a4495c8a2a94a72a5c1348b33154a296c13b8ad68bcb109420c85e515ad28ae59183db165500b65528033008200b45158a372386294a5a2ca970f064a445a48a4d87b62db23c1cb0f149a2c3c54b9291168a0f745b442ab80d21db43b987710ff61ce43ff824b011a428c2f785f30c32035c38c8783055528a65148035005e2992514ca37007628a295ac2bf13bd2aa62b98a970c6a17bc134827105122ccc52d4aa5961e2ac454b9291154a0f6c5544a3f8e6642041a8492d83921c4c2258a3b1466290c51f863b01b610dc4965295858e256a587ca9725222c3c5528a2f07ba2aa2587cb0f152e0e741cf8809046e4a5256bca9704d22ccc56b8ae115de2b04212827514b92b5e54b826916660a0413592b714b6109456b5295a54a4a5454182fd15e94a5618192b4945700f494a8a2aa29719648874b4b8b0212ac1dd4b0f873a2a5c1cf859b0416003c587914b25224af45298b4b07c22e0a95ec01b001e12dc0914b0fa5722a5c1ce839f101208dc5518b0f16721dec17a8af8a5734af495c8a96a57b2a5c94892bb87ae0fa459f52b9a52228ec1e88a42a56f09a41358b3315894ad617a92a515014ace151829b251b17641334b3387360e741cf8261251a097a2bacb330aee15d45514b33966615f455852b1825a489c957d087028d4ab616389d8a4d3161493452ab89f211ca954c5650cdd4a9e007801b02454a961cd839d073e4a8e17582e90abe4a8600d820aa53f0e6c1ce8b3924ee2be294ec07304cd4a6e034808c8bcb1c341cd8713073a0e7c134929b0aba1794105801904bd4a6e1cd839f04d20a0c13b826115814a661cd839f252f178c03f8266a52b00cc0188a7aa527035c06c8ae6a15f42bc0f45291873a0e7c947c5a500b2082a946c55d0032082a945c76d0ee61dc484087390ffe0d4404684530bdd4a0e0359282a51301bc2e88408812301ac04852878f5e0ed2942c79b0ea6051a941c7730e720242940c6590cd90bc61cd839d020a1994178527f808e452a2f6c7ff0bd949f650a833913d949ee1cd839f0e4d2ae61cd839f230d2a5e55c8a96a4f306441c550a18ae6428293bc65b05d52afe03480909577008409147378e6e1dc255ccabf15720bd49398abaa4eb011c8e15273873a0d1a938c583077549be32c926d8b0219ca935c193207d49a63708674a4cf1b9c1c7472780e6097a2dac76f0e4e1dc43ff8577050618d42f7854f0b6949962659112a4c7132c930c5990799497e07f8122a38716248e14abf87360e74175865b157d497635c816b071d496e02383baa4b31b8c1c6511d8cb2447292bc39d068548d6272923488e3157c1e58470a4ab07940f182b688e311c426d519f8cc6467a929c6a10d8d0946015913b04a149460e88178a49f1c8486f524d8cd219ac87f425385720aec12981f90add1a3e33c84e10d1d492e30c8455058e18fa924c1d90e421522923c0a503aa067a922c1670d6a140a921c0bd017e) (ReplayFast.packedGroup 6 0x4e26385870526854d9e0eb853d26cd134602b84d107994dbe1ac82eea5d70f3496e52b5a56a24921e7d2eb26de0f3a9c3c2bd13bd4ce699c913912114dc681190cb8c6a40921e7c62d0e260f3c865801926e14e0e31a8fe6a7034e0c9c0534d8e161c149a65385a02e18d480c52eb8c5a4baa9b7c62d0e261344976801901924dba9c1c63b0c7236f29c0cdad0c6a36aa9bfce0707d2382a9bec7170d254dee65880d717c52cae0078b2aa6eb4dd44e45359a6b2272a704ce071c122f6a9bcc35725954dde3dd8820a68f010c9a35375811e4dac31c85811c8d425684a878ea6e71c4c316910d003203249b8c05726df45f484b82b4a6db2fb41f48e44a5d74bb41e3801901924bac8be835d05691dfe3bf81f0a6cf4b241c950d98b064c9431c90d8a6534d9c9948bdf07a62f82994c3e107da388286ccbe321b20fb471f5325a1ba4ca45f6408fa64a023c72b53258c6a4c929b5c5811cb54da627783c6a637395c98d8beca6774cec5f7536797ce38941eb8e2ea6cb2f8c86c936387ae38b29b0c3bf213213243dac7dd0f6938261eb8e08a69707642aa855321ae4d2a9afc03117bd207e0ec85488f731ee440f535d80c6265a9adc341132d4d6619a89bca6af06ec0c785f505694d564cb82c513754d4e0a39351835605d29a7c5b313314d3629586e881cb0714072534b81da030c3174f879f0e0fbc62353499a3a035c63e534783221f529a2c02101614d0e29786e8a67b26ec163890aa65b0fa45ee5313a6264cf4996533f867e254a99ed33d0b02386c143933f139125f6089897ca6831ce43bc533fa67a1604047533d9cb21f045f783e91c8d4cee1eb8e34812719ec34b408f8c72390a000c0930002023a99cc2c913554cde7098bdd266b0fa470b533392160b3c4cb533187d23f1a996d313265a396a997c34112a54cb62c08e568fef1fdc34b480b9036202a995c0c105694ca61f68e4ea64f285419f8968a64b18ec7225323856218ba990c9bf06ea273298ad31513314c7e06081d501d94c4e989931f26420a1c1f38e130b12387a990c63b13914c7e98f85891cb54c7e1f38e28a63b18b4976531b87c638ca98cd319050e0a1465b531999560a2470e5317935e0e0c4bc53158b5e266a989ce1726260a1c72253139c8a18d44e453119fd20fbc63f53078032098a96fc07b04c54ac672282871c2d42be01990aea43b13949584251a4aa0942129d0ff04a5349e385921c85cb15ac1724a5f8bca297a548c02f152116d611385b499c33384693522b8e3248aa8d6c1d32359434e28890d298d74b7c63540678072019a83bc57920ed427e2b9909e8ed30e143b444f78a1a13da932c27d260d37f609a8dfca4531a1c9144a6180822982920c37b248148fe24c9264a4471aac91f50f383ae488a230c3a121e5077e0ef8460a41f0a5c907511d89464472987c8a1118e0dec434530d84fe09ac74c530b81b603745cc5309872605741b64231a462088c1188beaa60f01a42e7824aa60b416409251f18d0e47c2981c5950b2e1c52189c67b062501c6039807105714c0621280e8a5ff075c2a152fd86062fba97dc70f0e16199c89552f9882610a22b0c5610ab216ea978c6ad25e14bde02b83c8a5eb4bd41f483dd1fb54bd663483d118b94bce0df81b903354bc60af846f0a46140a238c01b026611c2977c5db08254bb62ce83caa5d71c4c387813709b248ce02981ca9bfb07ec1954d61845e08d49194d359bfa358417c8d349bfb0c1417d8dfca5bb4bac97692df07c64b72976d2eb18d6316c1ed8c60a5d74bb496f92eb25b94bb66358c58a5d74b7c1fa8fd88557173c15552e99c860f7471852dda5ba3f9296fc3e925bd4b9e97383d507a2408a973d00907ce40022c8c59103e14b966d782fd1eb94b8e7aa82fd1b3d4b867b482fd1b7d4b7e1f783d71ff94b761fa83dd1fb931ae6358c7b07aa319a635c3e707a231aa857c213215e019296dc02d0426083c51952d9a33e0bba96bc0c3039548a69148139092e136296ad2d5022a043c4b252d5928a044c4c452d385b20c22968c6250add4b3e28c840d23c2151c0db81bb0a0a1c2c22452cd816e114c30b843ca59701cc13252c98e0a1c2c37440eb83b203aa963c19100e60a4c8eb52c58cb619ba961d22725831f7440b52bf81fa049295ec00f07754ae60c891d6a56f006c17652a580e6098a94fc191207d4a660ca8120a52702bc090529180420492946c31704054a2e3028392a50f03f408e5259807215dc140822703d147364f982c713a9470e2bb81e8a29f176413247cb8f9610ea866c0472147161c1dd4b798bb2184a5b6c4f508c52d7e32d8b4f81fa0bba5a4c27d157e47343c747f790361fda204c5cd0fa61ca43df87ad081200043c74b458b9a13d42014b3f8026155c1dd4b3d80fe178c2094b338cb60bba595c01901612c8e1ab838c962f00642094b0f86ae0e2a529c04114a52c2e1968346855302ec1544b05875e433257fc5cd14db15e45364afd836e453a57bc31720920bb257ac04f03e12b8e03585cd25152b0e3e987ed0a252aa6131855d040d2a4e1198df495230364049477980d602321a8c06b0b9a0d42126c5cf04fa0932006c77900192a1e18b82ec950b1a1c9144a61807200cc5d24a5f94be0bd49398a6095070e741068342907f20fc1da4a81841e07a253ec39b032a))) (q (q (ReplayFast.packedGroup 6 0x4604292895313864d744bd935b022205329eac233043208946e553cf834a4f3c830c5b927a132de8308cb6a7a719ac9c4417b822205ea8edc15f0a4614123f0c9c50d27017c0a541afa55e1a4a0d6d1db06fa043c0d681af0fc11b2e0bd88330d95476e0e98089021e476a9e8c6010c914f3e0d2862305930b249e7890b057a24429e7c90705934f3c16482c313754f3e4cb82bf13394f3609c832ca79718040d253c9a046089c72353c7a5c238d41f18eb6898f04bc26353c5821e044c4ca53c3825a034a9ccceb701ae328a4bec10f12f94b869708e58a5cb4b947234eb7a7322fba65fceb7195209ac65f4eb7850209bc6e848bf84de32b245dc3c725b9202e5d58d1b07de341a3e3c5af089e18f440586988e4b1d4c4108092878306dc28140f58f8e10f2043c27f050a32ca036c925016e14e40e988bf117627b475b8397025646b43a587510f2e1f143928743062610ec21e80f500da037c1e08af5010e0032852c1d525ad052e09693b9214a052a9e0c5250a814cf695a933ca77f04cc23b42aba5ce3fa20d2c2ab03494ee6276812d27714eee9dd8233044e2f8a9dec12b06254eee721822518f53ade49289ed12d2017c095922f03a63ada9dcc3bf25c719e42644e35a5c638d23f0c1cf0fc2051a9dbc23d03ea0d1c121534b8a361412155c2ab0afe161c9a5823d03ee18b497692dc902b16bc2768814a6974d2c9dad2b5267a27229aac2cb26aa27229d9c3ef07c638829d8cbe31c460fbc72153a992d20b044ad4e938206072a4e7c4e3139d23d61538e9288734ea411e42aba6960aaa1e1c59307850f3e15381de855723d40d283cf087218b495a82aaa3fb0a9c73c4eb789da47f221cc8f5034a0f3c2aa85530c5e3adc1419061050210e29a4c13906550b460f487710f1a0b4275bc8f5034a0f3c155c2ab13913aae3a7814894d312a494c48158e362052486ca690ed91e963d2881085570aac141906105024ad421cc64f056208f42c18d0b07d23472155c4390ae20834155858314c207a43b687770b024cf431693a7054a3adc75582391cf6243463f4eb783d21db43fd92651a3d10e615585a9267a18b49d3861513961c6c31e88110f76160c21c490da67a0a9402581ef061a0d1a155c571267a18b49d393b10c6a08f40f582b1041a31ec68d8eb700660aac0334439a7564d2421683bd121a100421c53b1841a34749d893492741001600285f29d5718b415881f725da3aaa9d8c23d05623ae431d8ebea7574ec463e4fff98fa40841f18ffe8bdb17b43b8539b8b9e17bc002c7fd100a1fec3ba800503d10f3e0d288f527564ad4316826b05060f3c12182390b060ac40fb8c071d4e4bb49cd43cf84d60a0c13f92b50e0a0f3c87393b3047a16049a683931fad4ece11b82b11d7e0fd460343cf8aa631f47e48eb9056208f42c183cf27633f9c1eb8ffe95eb164c57a53aba75627229d7c1b90a914eae99e862d274e06949d58243047216040fa93591f314eae0d293ab047a16044a9933d0c5a4e9c63f93ad80be242a9d5d33d275307d41a353a788aa113c48653a59efa31041eb8f8a9d573a8c75583d718094e8e27688149ebf0f847fe4db39b660bf47af536f82064dba9d0c039273a4a6a9cfc03900024e7639b81e8986f2f4417e8c369ecf0efc2d790069b7b3d9c17e8dbca7370f5c756539997a60bf461c41a7834e2f3a9cbd159072506969a5933282f705ec0d2817ca71f1c643ad875f103620c488286cb0df24e3a9cac03d03d1421e9a886f509da05248438694a723044c0a650b589de42d29a8c4ed0299069e17e8c34829b1a644108753029305340d38148862b208440b875f0f2e0c4418a82fd034e4d429c7c6350d214cce99c933313914e2e1e580c905694c7686c805926393e967d282cd264a4dd619a8914a6e70b3448f5325859a249a989c19707253e9650a833513d923d647a93751f4a08e412185830aaa4dcc989932525694c4e158939107d24c4a95ad2b5059a0b04488505b867e256a7cbd05b1f2e18d47ca538780aa082210bc22f042e2f527d2d37526964ce24b7c4e109ce25ba7c3cf871f4932de9c78cb6a6274c4c71442899c520a24656536b851238ca99cd33922720b344835365818203aa9abce45051232c2992c5830aaa03a4952939126ce4dac1f4931384e23752985c5210dd138fe71f930b07e60f945ef530b9c460fb45f14e3f97ce38fc1f48e2485974c2c16082cb133923d69a588f4a6174e1c4d550d980b2081a839cbd504362faa47ad375262641cc47a43cf8c5a4e2c1e75073a1b24d942e182370b0616a42a992b50c5a4c949948289221a0f3c00793570c9e348c1f6907291eb4c4c9ba90d926ca4c2c9ca893d11ea4e5c2768be707ea3932985d31326ea15549ca823d26164e5e2aa937304794c2e06e930b05624e429cad0d926714e4e72782711bb543669b290d9011d422633d9089235932de6ef826f196d4c2e98580dd254a4e465f6827117ad1f062c087c107d22fba9c7c28904e232929b9ce4526ce0a2415892a519614d9e72282711bb14d969b292b526721c149b9858126ce439c8aa8392a6c72f8c9b18e22a71b11444fd53738c5a08f40fb82b125da4c6e98d82711bba37641fa8bd6a6cb023c2c182cb05820b344838911046e18b448e844f1c8a0a249b28cb126e64e2e886800f26ad) (ReplayFast.packedGroup 6 0x1b450a4a0789e21502036c6230c4e13b43879333034a503c9fd90ff067e44e4315862d054a18544fd8925271a017c9f6806d141607d409c93e7065a0f2c1718019019245f23e3d0d70e1e189c3118491142a0694a0793fb21fe0cfc315862d13f624943e393df27da282a3e3c70521ce1f1a416c12d0cf213ac19f93ee8f8f188c9e284918922456431382cd0c4618ac31681a50e1e4c949fd940f123a1c6c87f833f0f8e4f7c27685af277e24823e3c627059a4c9424887c7216e23f23e3c627059a247c27581a50c46503c9fd90ff0e364ccc38781cf02221f1c9a6833f0cb6505490e8915124207d49e647c78c4e0b3448f84eb067e1c6c316891d0c2a179c3e347db8cf204b4957869689231c1424893cf0922069431194010c4e0b34315862d0e0a4c9448e89290bd21f6c85a93f712420f1c7b347db8c4e0b342488929034a188ca0793fb21fe5004166891f0bd24c94382852d27ee48ec2d784f120664bc4285892289231c1424887e1034a1244060862328021f6c4c98a0702224fdc9c893808fb7069431194010c4e17a41c992d502420dfc6c54491834a188ca008627059a1c3c992933327f6503c49488fd0e3643fc2f4838309224dcc47e81cf07260cfc0878f77243a0d1c9d689208923073c1c184eb02221444915882d10621f6c3af849102ee11640a881531232248c28c9244a8471c1487341ad80be02240d654218e2e50829e2c1a52802189c9e281210ce234ec1418dc0a843073c2758111282911b628b846d248950160e79404a83f043c0a650218bd2408282ed22d20b9507638587050dd6109c376541388de1484281540f917a0b3442553fb91820b34426520583ca078c0f39204a7e7493c3249399884e03a2983c70f1bfa424409c92ed27b6136a973d30707954416371867492fb2fdc1128dc892874b9475b83dd1c690aae97382aa911b1094324462792a6272c313918112851e1e2af85650c5d1be637c88072209189e313933f128625ec0d28787110622149a1912a8f0f06944e68717039e187c310870f11062214895810f243a4f7c4e2462792f622348ac8627068e25f4090933f128618844e0890b08a235ba313c88d267e048431391590f0e0b2269ec1b90a8d1e1e4be89431386073c310861d0c4e06944dd8883110a270448580bb225634f41c5915505c61c2c31394131376185438781b703720db41968245254a098c03f81eb055a4e643c386590ebe141c2e289c69a7b1c2c313861d034a220c442912b282618844e085391376503c6c68261137e19646a093f3054e04b469e89c503f64fea446c9430c3e187431381a50e164cfc1c9812112fa19c46c68d7926420d1ca07890f1119250e4a189c8906705dc4199104a8374bb426d5419883a03a2a0bc717282b04ac33d81aea8270dbc1b9940f137d50461948327026a081aa07c2e325bf0d9c96f8368a81b059413153438cd21c2c3829342a81707140765405821e4aba9a1c60526854fe6385870f05c6502c19650bf8e16119c54284ff0b3a103485f488d911622342b753f386e6034a234c46909ad4f8e28893e292ab187c2e04943a7e61c143f093f30e0a4f3c9f99159280a18c40d2940112aa250c0908671022a4fe29c8c1d92722010c07550e382a20dcc871540b837e0db2a02d3f30c62189ca02855f0aca457c31754098cd21ba28fdc10f05b2051c8fd8312a80f16bc34b54058e0a4fcc9e793f322b21c149f981a50cde1f840d28631280225f409093f98c62370431a93f8a807010c08e54018ba6184a9ffc53103414ff60f181e7064d48d62ee92a48fb313ac91a84910fb21f7a27bc53709ee1a7c3f38834a7f74bb454253f99b7e4fde2ca85ba9037206c9fac5af0d294b4631492d0a7e7189c99ec63126794fc638287e0a7db1394349c1d30d254f7e27793dea7d7114407a46278c4e188c4e453e782724fac54253cf8a5a437a9c8c7132609243e1c0897a8fc3149486f4627a1ae254c4e584ed12a6272c38d85af034a18ac31393e70c5a270431185bb279e1c3c99f939113864efc9f687e1121d4fb627793ad068e3e7a9dfd3bf27711f860e987e0a75b13bc9f65391a67e1c6c2d793ad27214fbe08981aea7db07d409c908f27d7199419653e983ea08f29f3c883110a15ba9efc46927bb135c269813707954f6e0f383af0cca15ba9e7c62321ae4cca9e5ce3107ae389a9dfc6790fba205c34b534f8b5e4d3a995c1e503c64caa37ac97d12aa04544a146998cb219ca34ac6990dea1a529b3c6e50ce108c6118822f24614d6e9ad9366935313649df84d2857b01dc13141a5834a45649e741a59352069431182bd0b724f2c32442bd939a278c15e89aea727405c7f183d51ff54d6e14193dc9d7b3af49c940f5825e03d24d4c9a9034a4d6c311906127b126a60d293cf2492493c9ad862327b616a42dc93d727be0af44d48525134926a638b85090d72460428c8979262e26a40e7811127cb1a7c0a993e38d8a4f864198176a7bf4f5c26e93df0a4a27629efc717133a0d04031814d022246044bf53dd9d7209ac72253dba7a206929ecc94b057a256a07ac3bf0cfa03d29ebc9ad057a278275ec26b05063af29add35b13954d76113820f17f13e2e7ca8f8b07aa3df29add35b20c20692973d2e71fee0f6c7ef535ba79e06949e586490b52493c92484dd0e2e)) (q (ReplayFast.packedGroup 6 0x1e0c9d1401f803e08e293ed27d0e4b13b4a1d82c70e4949f619c93db24f90f0e02783c2a60f16542dc861d0c424c1a9bad375124d4f6e16389d2a2f746b405a845122f536d603680af287236d4036944509de50bc14986210c3a16e432082370b2a1c3c1a393db02720eac1e58a1d003a47e4895934d285550bea2294390c3a16e4320806d053a1654387942f07564f6aa10c9151252247ca1088fca88b50e42dc86411b6a08dc03684f1288a0a74a25944f289244aaa27c7050e1e079c50e85251a79513629284be81eb279407a845113f9512ea15866927115116320944528930eb41d485250851511e0db8546a88b16e4a1753db868e04e454293db1439510e38d8924a87301b405785a91b6a43dc9c894392272445c197929500be4d340e984dd283e510c50584ef25aa04845e9544390461c5c50b541f858e1c6ca0f897e8e4b285c39289eca6a7073c0879352a873137419780832272445c94a943909de4d34492817d91fa247c96a8929039e14441c0938f02f936d603680af1b6950eea1d89dea5eb22f4163888ea55f075c2a44db58b2a1c3c6da85b90c424bd44b592af09cf217c42e912b09ce13844b2943fa7be259a97ad43f1b6a16e42ca944109da4abe2ca8db50b721c142a481b90c3a1504310870f255e28741e381e7288644ac32d901b08464bd2a21c3a91ff55106310870f2882138c46188c5141a13a489593df140951064fe805f08a231da479c4e709c223c49ef88f2a87f1c146da85410a9206e42dc8641046e44e4036870f068e28740f3943f053a51041c786e5269951069fc884d225550fe426942e8e4b46b438b87249b6b43dc6da9139287b445c27692949b6b44e494a8db52722017c644543b8e3642244e94db5a2724a5489c85a90e1e4e44a1c83470272423c50e81052036500c492863911fa043c6da5439a272445c1978921286f19e40968925280b1c6c47e94050d2d50d632090f6a8672484505c9db058e282a88bc927222e285294ac969252a23baa18c82b16be12eaa17c3470e0a1c4c38593030e1e07942ee8073277215bc1719385037e2872a16c1b90655369e63b8da71f2550ae1c793f9068d50263858705281150a60cf84a9033106b692481ad09e1509e2dc86030c9150960828a84a82f043c6b7540f868e08ea749c1011d25095612a8080a8173d7417c8e46a7f719cc37453f19f9218d47e353efa7de18ec31a8c7ca7df31ec31c8c8ea7cb196c17653cf8186111a9e2c9f306e6263a9c2c70b05260da49dc5017870a2d3a634d017270a0fd41ed8c68a70b32141ee9002a05f4e1431d8639205d36ce0b7939e961736cc7264a1d846e2c2a4bac97507d60fdc62549759f620fb46294971942e0e044c7496f9f9e3ebc1f78c5089bf137c27184ed09d2287226fc96f12e2137c4ba53b98bba099a7fdd2f518ee3f8c1eb8ffaa02f31dc80b83e31ff54eb663b8fe307de405a9d4d0510479369e09e8da6a72316049fb53438b064fda8aec01122b94cf62ce83c6a63702fc09a805aa177154c85d530d803a006400781fb20da016a978ca17131e0dec4f952e7928a0e044b652af8e1e4f7426c93db25da01645858238a53f231419f885ea45706e4a0551c9853e0a8c1c28266a2fb079414f5139a2ca01b287bc57f27ed42ee2aa862ea16b19ac96440f5941a27f407a89eea1330db41c7502182060d641744ebf8842151a756c053079522562ee82628d9703fc94f42c1a63609ac1418ebf1d5a0f8c603414b80f6072a036c62700da052c36593a8834b06dc8e4414b834a1c1416093cf02950b06382814b0fc21b2c16093c48fb303fc08e47b7a61a385c1368dd88d9706940a593f10d951d06253849325f51b2e3a086cb2302264a365c6270e0a439c1bf86ca8e83052c38287e10e81116633884588e83189c0b5837d0d970e4c33892d508b304846c6443b867250821ffd3fd112906b6294924e834b45640a540e5837203920a5c06d0c4e052c0bdc8ef057e256a0a5c06d035a189c0d2870b0e0a4ad47b386210c3e052c1cc82bf123a24a4426884b01761c5c895918111fa0e0c0e7817b123e044428893e5124614642a381b70a0611bc22c87d9124105ee0e7891d0a721c14387852527be151c49081b7277204b485d87e30eca054c491414b9222189c95a861f0c423d9c0d287050e1e074c4f189d7111e224438b912b230225fc1c1808902f6179c1ff852527be15044ed84dd00be0cfc0a543ff93c6276408885110d9505ee8c0897f0c42275c05b81d30c3e185438786490b52114402f84ed01be1d0439e873f0f6e1f143ac909907fe10ec4ed83b108024f7c21489d90a1205ea0d6c06d0c4e4ad47b39021216a18844eb8705067e4604295897f0a8213740d650b5a04201b448850218c4e01b495a81a5057e4082819c60526994086425884d225640848c088fca0434d0c0b5861f0e1e1c4c3fa86210e161c1429586050a824b24377915509e2196c32c838b036e06e41b692e709b53d9e4f082bf124d20ce08781cf282d06b622881ac8f8f1a7c2878153106512460dc8328858301b499e91590c4e0b040368705267a278c86f87e1279e142428c89d912fe27740e78383022243dc0a993e080db188c036896900da188c3168627034a0b344b588ef27ee45644b1844f0b5e5004810896c80db1f1c8ac84910c46) (ReplayFast.packedGroup 6 0x46540364533a272249a0f9d37722ed013e02781f289cf4a5c14f438987121c2c382853309cd0266a11809882ef075c8da4099803e44e40369117252a02640bb833f103627ac3068121140613ac308934d244614ac4f986f90a1a215c50846f9821e074c8718ca10eb6035c755460d813201b4419913902ee4a544f5810f1036445c19f85270c1a1bdc37c922313e61d34069812d28651be691193c48c1b44e494a810f25ea445c19f904d00da183442a836f070e50cc37c89f290ab149c3a6481ba2724a5488b809900da007c4198177067e1c6c16389eb021e206c09092ad09d618449a6852b10aa143442b89dc90ab1c6c6508db901ae18d40a6481ba2724a5408792f5222e0cfc826806d0c1a149c1b783870e9a2754a1986f98a6e4f0a0bbd139252a02640e9911710660cfc37c898312e21c5c4f5810f0f8e48745088a0b02ee0484338885514051be694a9117067e074c38d82c7130627ac1c0810f243a1f1c50589dd02ee048433888552559051e02f84550b5e19e40969360813344e4492913900da051c0c392950e4a445c47e86f90132247c40d875b0b8a248c308934d10af4b3c42b481b89d6206a04cd139252a051c0c391170a4e1d342d780988e9b1c1427785408df323f40368373244624620a3d139252a445c4198929030e051c492417789de47420a3c72528861c3c47e810f07021f1c90e89210272248c47b938f02ee06ac49a8147035e1be43a6493589ba13ac06a891e91ef142428890bf123d23d647e837b1231215628c90d29067215489c806d222e4a54049883311ea0e1c27681d302560ce44f5810f028e1d2c3cb93bd05b2473247ac83322724a5488b88f5012520ce89c92950126445c42a806d10660e1c276872502560ce447e91fb123120ce049892909da0ce441988fc90ab007c89c806d222e4a54049834710aa23dc94a8339126a048496a8c9913d6036ca0b49358e161c1429384e691ef44e488b92950126215447ac98309da0ce441989ea90ab44e488b809309da1c9419c944311fa043ca0a474f8a4e1bb2049c09312291d0e1b98375132505f61c087c681bf149c9e994092255007e06f801f22de01b206fc06d015e1c140369139222e020c385929501be1d3c03691390e0a445c06f80830e16061c29592230c22150437784dd06de215206fd139252a1c1488b80df02fa074c22a897113061d0c26e84eb0a82149428c92d5132a1f1c50f474393061c5c4b8833f03a627ac0878833243a1f1c3a1809291e718ec31c903890af1e1c85d867281bf01b405780de90870c146d740df80da44e4382911701be020c385929510ae1d3e29592230c221bbc1b784ed067e074c4f5810f10861d3c4f94843821e074c16389d50e9f05440ba875b0e9e017c0a4460d83a61c2c38285270dde1bb4334921d0c1a210c5054857a2724a540368705222e037c041870b030e14ac91186110dde0dbc2768855a52a1c9449288fd1232043c0a8817510361d6a421c59d24511d469568a028e4b073c47e40dfa272445c0be8083252a13b419f81d301be1c944b889830e2e27ac087921d0f8e1d0e5058a110a3242fc090867121a6280a392c33f00be16bca0f40df8126074c392805f235a16bc3a8874301be02d44ef417da272445c0419295030e13b449492952886249447e817d039e043c1c087c7243a248c49084ef23a220cc48a4841867e25b23a0cd671e660bf470246938796136a306c5d30c1a15ba273c6110ddd0b9607e9402813350cc2729436803f1d04387806d1b6a007c6fe85b927fa1654273930701324a7c172409990820264310806d1086217c45b86931165210e38793fd05c9210638793fd00da2314172474189ce36d489c911727224a5419f805f1891139e6da870f003e37f489c84e70b721c3c9fe806d109a0b96172912a8d771c3c9fe870506521d0469e42e5a7fa027405682e489cf44e40c385950b7644e487b9391222e36d42d4806d252a13b484984e709de247c08992931af1139e4888399124a445c94a84ed28861854a1984f10a6e19e409693890d2e501449488170a521dac7d486bb1f450ffe0828476862b31241eb8f88830f249c19f88ee81eb3fa480083d718fd02a63388f9881274f6c4f6401f8b2a44e44f885b9003e024c04cc6210e1e026427684e681331374a20896a81271884387809309da210c42088f32255024e310870f11ee215c42a84e309d244ac49c93df1269007e4f886210b721904036870b0e0a007c29585410a8e1ba40db809d015a2d2c21492ef024e196424b8672803f16546da906513e216e405480f50c42187432085a900da1c14387801f0132007c3108083015a0ffc4ad896d12c62514973895d0e2e114433d80931c163dc418a829311e903d631086150e1e230c46280f522564f7c33889fd08a23e62054c9f10c42419489c87050c2a249c48a88ef125224741cb867b0e2e20cc29c937d11fa205c879876b0d3e248a04cc0a90132075c95791cb0a52065c0c384f1053a079494e938520de42c426d8ead244927c683285a9227201b494a939121ee4d34a1e911724fa249448a867b025602bca0249eb931e25fe163897e9307285c16389e287ff074c310870f00be27c438b882321120ffc4f3898313d644ac228847127be27a408f81111add27c602f81d313e2278c8bd89fea747)))) (q (q (q (ReplayFast.packedGroup 6 0x3bee2478efaa0e7154c2ae86129e430f1c029c3cd00a611226aaceff1e42121c6aa50638baa184a830c70b0e02191a82fc52f0de140f605781a0a077411c775502b8e161c0432550058b6e16e486145bf8b3216fa7fec2370b853e5611280669f17173414190a09e6740c41f190049e0305bc0b98d489cd70eac735475b9f161d6c7c283d11f1d2fe665b8bf897ff17745ff449d8326127249ac5e712691c960e9872488d319fc2344eab8d524d2a746c339277911c633f847080cf15ec0334e8b8d0e4d22742c5a521b11f2e29c87ca945709ec5154baf88aa2eba736c59f263928363208a0c9cd716742b74bf19e521a34797474d97e21d325fcd05f17f2418c13a8ce297e340f45f88cab04ee33025f8c28f17e1399e7338fd907be3f92733c3eb07a63ff21b0c07b06c2040c0b44e639f9e0f9c7d74e0d87a60fac1f28ffc9b9716543174db9a24e123423f8db09b6b441c2154d3d8e161c3c26d81bf837e140a68ec2751d31343e81584871b7d2bfe57f8d3a994300fc0208d329907356c2478f04907b167c1024337866e20f25ffc59f26452fe682f827720c52fc613e82911ba525d64ba896e975b2e9c1ea8bac97ab12042459028866f4f549ae9072846b0cdc4de422b84522fc210fc23504562fac5ea821f17b508ae5ff822b04222fe25ffcbff188908d66418235043a08a46e54c83990637141108e0c990708b41098e6c97ff08545f94bd19f12121c7ce4b9797a631942438c8295ff121c72544098812118a50ece8904ee3c9a24ec043093a451241ec83d183a28745ec483d95fe20f46e14aff845a084c7334a1f983a08ac5ec4a1d845a08545f84a17983e2f6413b8bfe91ef23dc77c8a17181d23de47b8a1707a2304247bc8f71829285e1ee83e91ded284e50983f307ca303a509cc1507da3be24b8c9711e2d284678e82771d0d283e7858c1907c63c92506c5951025282e162895a93e327c460a8f1b07de3be24f8c9f107ce0fd460749f1983a0fa478049efa456069407692d71d5927ae02590ae93cb27ac4f789e517c527be10e82291b9127ae7358e0b042631024f2c21117ed27767be8c4107de3e524cacd9507d22f3a4c8c99118a6312c1f38c4e9323262c1fa83ef1f59262e9988fb0930f0ac444a497198320fa477e496d9b2604f47c0496788fe320a026c04d0096398a4b0c28f2299257665683d7195d0ffe33283fe927300f45e049358af2434247bc3d71e1123d67698ed507ae302a42bd3570506347414093568f8b37b41478cd88f0b1f143c24855983a0fb478048419be23a2c13b8f2c906732dc313481b9d0609dc6f447c79bd609dc74246f98f8e1be478083d11e1d1f1e77c8f0907aa3c6a3e2d03b1d1a09cc6f947a384f240f474647859d023bcc13b8de68eb73e2c1f383db1ef51d5e19c94148e9b340c74f82751c3918fe2d7863e8e9715dc30146f987b60f9c77b468f87ae343a301c275274111b6897940d22211166053842c887b4f843634313814e03aa0f9c585258906ae62480d719ed04a647a89288133260c1c089ea810b0c4c0d58352803f02648c0806d003e04a404c860722fa1874042885f01be11b40f9843c810b01b400f81290132181c8be861d03e64574236808510d61162042c01f013204a403686070c0618740f9915d08da45f4134810f010a007c04c806d0c0e187421ed15d08790216318847b01be0eb41d48029023a017c5cb8bc517a22f040428afe8c0707cc89c806d003e04a404c846d0c0e18748ae917d109a116606f843d87760d56295843283e701b404c81290c0e0e1c37c4129887a04a404c86210c3e187400f806d12d6217c0f9838f0a6611642b783550c120a821aac96d12c21a841ca8963016e14e438b89450c2a1c3c12293b906aa00643d1879f25da1e1441a86790cf6256c4b3895d055a07ac9f344598c060a8a0f9c09900da18242368129087a25ac4b6871710be026431089630c3e187400f806d0c2a45f42b786490b521164171895b08a21d2c4b383bf03e61a3a3a5c70f260e04e450e445992d625b438b862112c6187c30a870f068e41944ad84511f321164a1f867088b30efc27081f3244d10f689c88ef025302640368609025244e404c88fd1322188430f861d003e01b4387917d10d6261c19f805f27da262c236856f27be048433892d517a504a604c806d0c1204a419f86f906de026421e812909da01b422c871722de16a40878695029a208406b875f0ea64d4a37cc06d003e0a8a35dccf101ae310222cc099025210f446488c70c3e187431090610ade043c42089ff0e1e017c9f68a0f27be04843388bd2887b04a40e780990c42187c30e91390e1e061c0a2843d0e2e11b4425884d0ade043c3e3921d1246248423793df284219c422c92fb05c60e3a306c60922f914ce0f2829a88db418404c443da27224a20a2c381125104a604c806d0e0a1c3c46288c302520cbc8328145071e509c89582e321220ca40dc85490d7613c20a2c60d013104a629988c3118a0264036862113fa11440879427225618341c789e50a72073c00f89e108da0b8c02f812905c60e6429c870b0c2a1c3c3ab8145029e1d2c1b690c70f8a091421e82ad077a0efc0f593e7141904a6036870f02520ca450e916e88db27841cc810f039e0d1c4f78cf1015204ac06b875702a611b4509460d803e) (ReplayFast.packedGroup 6 0x146c2a046258a061c042a0440d8a36049a0d8d1dd0d8906be31293e7035e06c4206845723c21b6428f86748c4b06c40d7845723c21b6487441b18a6a14dc50481af0e3e1c84206870308ae06c433684ef0c4a292459883c50b751896277849f09622d0c26b41b18362115a221c525088307642a1440d835e1c7c22b8441081a110c2778670888306bc390840d088214dc29a85570abe25cc29b85351442288c2dd84ed0b5e2dfa220c1af0e42115c32c85570abe1c1438184d70b7606e40e2854308921054598440d88ae19640d787050e0210342228441089106be3128457035e12c425385068c4b18942a084ef035f06bc29a92cf1401189629a8537259e2822221c5350a6e28220d7c1af08f6281c295845708f619c20b3c1670d6a0da20d7c1af037611ec22b8547088618942c484150a564a048ba46258886189451c83d1147918961f483dd1649110e0d781bb0a92151c0e4847b08ae110c26793530e2a1b3c33681b18b1216040d844078ce2115a0d7d2cf0b5a11ec22b81af080e112422386250c420eac37d8589077600542b746fb88ae4e440d8c7d10361101e22b847b035e16b494884068cab160433645ad8c520f1422545ab968e0f9c55b440788f606bc22b87d124da06c65278b34835f19542038457035e06c43959352836314d422b86590c422e1451281b908aa151ca0c893a835f1bdc0d881a90a6a1bec22b86590cb613742d6872b26a6188421f8b85272206e42a385ab035e25dc2d78415168d16ae19f85aa8e570e749399065144d16b6089853521ce04544a345ab865e424419a895e880f1bcc22486210aae4fdc4d48535148e23844728a2507ea16b42d584070ca229042e6872b0805101e2ab93f713520fd42038a509353115c32c865b0ca226a2203c4570aae4fdc5238535144a196432d865107ce0fd42d98a2d13662bec00f8406948f115c32c865b0ca226a431983e70c760fd45288a2d15f6101e2038a66945b19642ab847b077610845238047149612145164a678a6a14dc5948b2f14ce03dc232907b0809101e29a853714ea10945948b2f158e03dc232907b080d29d69078af0935314d429b8b5916122ddc07b84650fa61efc2018407080a2e3c56a920f14e9195622b92cf0caa1c3c4d48659275e135a4d4c70f0c4a11ec22b89a90a0e16241dd80151cd5195623d84570892112c32a83c50a0e4a461d68589077600549484655a6a6196432a81c709ad4f9e22b85890b022cc69f38b3107e22cd29f3c3e707ca2dfa5a1c1b90a8529265248b3107a22d0a524c3d907ca2c92283c50716620fa4524450787e60f9451c4441838211042835089867242229edc71f0a561502991c71f26454a46207856ea2eb1114223870f038a136a8a6c16722e93aae29084fe8d631c7c35840e78086039a358c51b288e3aaa356c6ad0d6215ba5cac62108912d1e5a383d116692e4e061844a88e719742394b8da7ee16ec2cc844a970b1c3c21f84da949f0fa4527411f802a009c08f4b7b80224a425aec5970cfe15ba5a6c71d0c952cee02384a107752ade1ed8b248fa30f9c3e84a958fde144a2e8c0450775101e29c853500de17442034a798e3e207a52ac4411d5920ee2e7914c85cb064417244058a7214d420247d187ea28e23e6c1931075100e29c85350b9a100a202c06b0809115e22b8b3b07d2295222bd3db152a14e452a83f507ba0fcc0188b93169a2e142c1859927ce003c02283cd14f22adc26580d916f6115c0798485171a108420a8b9516ba0a3c98e44578b0614e43e887cd08ae18c42dd53e78a6a0eec9f3847b092a12949f68a78a7cf4f9c5ca85390a6a0eec20c847b092a2d745bd85cd080641ec07953ed971a2dec561c16f158603ca22fc16f0a2503ce29a853701e6117a9f3c5390a6a161c21283bb14f2108420b847b171a2d740b7806b0a264f8620290810fd54f7e3908540a7b729541fa83e907e62e4c59d927f17092a062be8a80a11313b484453d580b24f529e9c7210c42151c0dd844aa797410410553b3a7a64ecc9e553d58b4a0f2a9e9cbeb17be0f545f053c38d0613629deceb707c238d2900c35f24014e86311907d26e74dcc15b538f8aba15542e04661a33e0baa32ec6610cba1c529bbc67f0e2a198426d5373818a0992085c10b00c94d8688685991d5a016483e535d8b3608229abd34b056d4d4e32b86550e294d2e11b912c82f307441c1808902f14d26355836ca663046408d913a96272c4c0e553258afe16ea34bc67909ca1a5a991c5270a814c763bc87bd06a14c1e31092fb8e421932971c12d09ca4b8a901c1d324054bd602b83cca5cf011493852d78aa6155c9ee89a908ee006c1e5485590aa306479283ef1df926764ce89aaa55b3ca479584891e091d463a8891e90ab21541fb83eb181d4a7e2eb8412a5270f1c99e927d8b421c52914d3030b7546b62aa8565235947ee87b85c2a3a3166c11c44e789ce10c27c8c42f214610aa18ac3151f2147361eb8f04933b26741638906a36b473c15d862d267946b635393faa32b0eb41d484308e6f1cdc55f463f8e3618fa8bdc55f0ce545de2c085bb0abe49b28aec585152e184a89cc3ad0752159c2ac8613085143de11c90f38b3616ea871c55f0b75436685b8670a1a7270c9b98a029a1f343c7fb50bf93964c9450a50af8abe3ab2641cc831e55)) (q (ReplayFast.packedGroup 6 0xeac1d680cd08992b2e0af8500959346040579138958f1c7c3764ac5966620ac081812692ef13bc4bb4087810e386255bcf991c8e0bfc7e54aad9c563e241818d9895471ec469d82fb1c0513ee38a84fb152d1ee614a839287fb1ee41fe4a978cba11da546d29708612a0e325864d14eb1664899425582ca0952538cdaf090e404a03ec07d0825267e199899e8ba7174c2ea871493ef01b44fb4a6792960b3c4774a6585fe3f4a52fc60f0bfa15ba52cd0ff0ade176415c4a5783264bfa528c5552551293e082908e9497150c2a081bb0e0a0ae23beca4d0efa077a524ca490c764e0a524cfe50c723fd2523c9ad142a0b3c4934a41859e269251ec38113e9164682393f0849709c415385cf0b2200241254a378aba104a162c9d9058a280a516c9d90586247a500c5d9140128a606d929a944f0a549064a259a6e0bec6ff47a78f4e277c161892494471c743264a218c46007a504c2a300e60a72503c7030e1e1932500d14f04c201dc15d49f9905642424fbc0c1057526e60618b94936f1814325481d8bb20a5c96547a386de440c40e87a28fe70dbc3f9827f26311fce3f98df30516338a476c9b71202018c47649b780c2017c4a449b38d0e4f324d4cecf05fa356a3bfc77f1c5513e627c83fe92ef149c38f85449077157c2ab85ba801b0a9c00647b18f620bf41828f448f63363417c8d648aa307d415d427d8cf21384a0341ed8aaa2a5a002c1ed17022ab413e8b21000a29c43d88acf005a2d8c57583a184ee15ec10782a70c724e6a002c00515d502462589366800b07b45c08aad051e00e4002802d07360e7c10780670eda1dcc3fd873908122b3c94b809116a507b638381bd03da1512002c27d16420e6c0b5838f071600143088b80800b09f4590839b02d60e2c134838f0d7200b41d08aad0af6154453887b1159e2bac153820f00091546556857b0aa20e6c13e8b2102d60e3c1d08b7d071609a435c81c7039206f40e1839d02de17cc546880523e61dd4581806705ea2a0c5894737896e04822a8c27d16420e6c0b5838f0dca2e0a204c2a724c90e861cd839f0b9e1734567929716a509f65c1827d151a0bec5188b0285bb1d0c4c241ed83da10840aa427d955a0e6c1ce91f305f22c0a0f6c1ed17020ec413e83a114e20b741a243a183da2e0413e8335159e2e0c3718aad008200b41cd8275071e05ac5758737150109f6556827d16060be459042dd87360a6493c42db832a499a13eca31170507b61cd839d170607b493b8b0283db2ab40f6808307620d142048acf04ee01042bc81c7073607240de81c305f20bd45908b1303220e3c54186b9107607a20f6c409159e173c2bc83a1005a29c401d827d00d20b6c0b58abf03da1cca16dc409159e29c455682f9164201a413e803b0b9e15e41d0802d12ee07b63fd824d24ca077416e82db0aa207b4391497787361ff455286b9071d10262048b2105f22ab2204c39f07364a5c5c185e707621ec420489730dca10c2204c39f07364a5c3d88409037a070c296819a92e70e6c1c7440996a62e0c38681c314fa14145be911d16ea13d4241840892bf157c2ab85c0928f1c84304864a927703040758721249e109c325490d88f6048464148e582721a1c848832d03ea0d32470d0590245204e0168a2f04322a6a3f3c34d06551f96839881286eb154c2af8674810b0dd404247df84be052e03b814a8fa308441098c0a845708ac73047a197a235e23ceca5f14b11e66215929f08651e461488ca88eff3d4417e8d988e9318e484e46fb8b324c922f2c5630ab616f2245c55d0aaa16ea1a9c52d25fd0c468f88e851d1509261cf87210c461c520f8d12b0c8d003600681f082ab2b840168a370432012c37d85e515f2055459b8353158a173c188848b04d22a8c2bd803303d21db43fd877704920b640f746fb86a6122c0aa91d48b1f035c046435395c20d4c532858f01ae28da2c7c58f15c200b41078aa28d8b15ec1d180668b1f0d4c532839f07364a5c593848b04d2055459b8aa300ce00e49a0877286a72a8c3d883531631122e0aa839b0916441c93d842c8917055459b8ae1158a0c44138839d073e26dc1cd89b90b1e0b6457c415595c20e7c0aa848b15722b14188826d1375152e01080110239122e551815507360e7c2458ac50bb2099c0108ac907360e74174448b95460dbc122829b06a7020c565415595c200b458c8335158a0c4451b804b04320d4c134829914ca28a40aa8aa286a72c6452b8b38866b0a5455c4311805a0a9c56242df9e02325c0b88cd082ab01a40aa854d0a961dfc125415583d2045c3b6854f0ff6092a08bc90d03d1021619a82d90cf61a8438b80850f22205c41392d3060e4df434886c50d86122c2b983110f4249041a982df02aa09dc2d9803d03d21dcc3a484ed022d0c46350871705b20cd4042867b102e1a443c88307061a1e641888e8d042a252c0f585a9281d02163cb879d01091ad674280cd27a91716285880e8b5714342e287e5101d141e3f387de88af0e7c3158714880f44ac32641af8a6a14e40d789f908ae1ad420344578a0e1bec35a84570d5245540db9413081a132c339926d0b1216aa37dc6b509e2141a35ac507035e14e429b84ef13ed18962cc83c68a0f115c28386fb0a321ad42c48543036e1894395c659093e19b237dc539035e14d44fc46b58e3e) (ReplayFast.packedGroup 6 0x15b4013801d00460054284854909ba455428c847710be15ac2d584c5010602c4213829d06de04bc46988df115221bc0d888dc825f223c995925503c647ac0f28837056a02cc0dd870f240a21340f381c10e160db430a812f115613dc433412f8a72223c995925503c647ac0f28837056a02cc0dd870f240a213430a839502ae21cc474889f11ce07440a88453036a19f409786a30ec618dc3fc4157872a14e444792550e1e48140f281e3056a02cc30a88370d42116c46a88d710da226c0ab871903a2478a22dc88f24aa1c3c90281e303ca20dc22d887111c606c60e881b088b7203c22d81570fd221943b092508b572164423884910a6213c22d88508ad7234444c88cb119a229422d88ce898b15ac262886510ce21c4436845b10e5131626288ab09ef224c45388ad115e0e5c33e871909ed13162ad856903ca21ac2f3861305360dbc0da889d11c623a422d88d6836b07440da88d90b56239a0dac151072a074429c86a10e322be441888270f7606d43b584c5259921ae0f28bf922fa22244458881110e116e33e845a8ad7234c46f88a910de237446d869f06f61c640a881d10ad5217e387941a909b1c1491c86150ab6078c26e84ef27ee0cdc11e887f10fa21149f58876907f347467f417585fa05d20a4c1e5029220bc41accab04de374a417c26b050233020a4c1e524290176087805d0291204635486ec8a6702bc299480d83ce07941c283a88f3f0794308829c8ecb1ec470f475f86d20d942f092a48d2f1a5c96092e28223123c2438f9a804b449c08880248e8b3fec364c7450d920f941e98c668e8b1b2462c83d918b51b261f083f307da3f62363c48908fa3faa16fc2df1ddd1b0667f8fc502de360234dc7a7133918f65018a41123d185e53389688b8b171462583e31f6117161eb83d518a5156661e8559187d159e14992008ac3302c77083e31da915661e88c4084571f44115450b8e161bb2283c6ab070e4482280c7090dd9116e22d85070b89131e38d85af2111116e22d84c6897732fc25d44ff9cfe379413b8ee2897739fc6f28275199d0b3e1678bae88b31c84325443d86f644d2218c3f11fb90ebe75e8a1d1bdd0eb61d68cc905023a221d6c26b04ea33721d5c0410afa20fc5b643a982ba0d921d1d39307a20f9c80143898a6e14d423243138afa294a0bcc3051b6d054e019857b074607a205dc4b50861013e2be81e88053164c02740259b6e121c8134017802e02ec8ac88c8802f02ec46480250752005c1d6802902f2054c05886110851054e05d90b7119100a605d88c90a564654014884d017623243088885011242dc43540298176232457588b90052054c82683ad075e0c4c66b84f519b50c4e0bc802902a6413466f4179817614ac464415381762324295850a822313746dc40bb817621ac35c83a9075a14b4564842a81770c4c014889107320ea41d688c5087a1c5c0bc811106f6054c3b58835104e1e7c8c588850176074442680a708b210ac2f385090d8d02ee08888c50e2e0c4c0bc802911220e6421e81530dfe054405d41538a6a14e445c92cf1165044608881cf10bd044618983af075a228c8a688b902a6231438b843d005222441cc81790a6a1bfc05dc0bb0eca0e2408888b687130eac1d78a85112e04ac42f4313875a0ebc3508ae082f300a444883ab075a185430d844511650446096885e817700a444883ab075a02d405d884d279e22ca014c0290182051c1898110828f188c49d4111828e04441c98885075a21ac4648381159e22cc2ac85670756230430985e91f763f0421b8fc8828f4c7c0144111a2b200a2071c9a91be902de18f871480532b3c1d483ad075e213445981790e16188c46080b7059a221408884ff1172038c43580290862179c30888c90e321a7c28783810c2e1b1a014c1790222038c426862311822b3c459802907520ebc2b08147280612ea071c3a9022205e431183ad1182213405b82cd110a02bc21885e7071223243828acf116648ec0718147116904460bc8623109a02dc4608acf1166114c296852b0a4a21ac28083a9075a0444216443d87560ebc33d8679112e2a1445b4179887a2134390850b215a14ac464851911721a7c8c0886b02a614242f38609110a0e0c0bc875f10621b22285d181004a0ea400b83ad085210ac30480b0887b213421e80b681c7230438c8acf1166038c4358acb11721a7c28586170d81038e4608719159e22cc1d683af0702144430b86c723fe038a30bc617109a114c1d48831105e1eec40692cd0c7a0f541f18c5e8ad704549f14561918222d446285610b5e15ac01485590752005c1d781250ce6343a0a3c4dd09de231442f8147116d06c61bd81510d421c6428881b0887b230456788b308a60ea41d6843d085210b4296852b0a4a21ac280c8b50ad600a42ac926b0cea477a21ecaf111820b3444285e70c22232438c81110106109c5648297053221ac15c81c1037614042a388b92326143c8b088a28223230416688850c22232438c85e715e20ea41d6842b0a1214642968525117221ac45a81530d3e0e0421e811110bd038e34d8ad4816f213405b805f10bd02de42688c1159e22cc30b8453016e2bc40718745102218fc4624af986f6494a578c1d310bd2bae1d683af0d523aaa565c52315952b3e3168ace95c3228c34f914d11712b5627f88b8959f))) (q (q (ReplayFast.packedGroup 6 0x1de2460c28f0b9a1b12433d38f04c515b630e856c89ef4d6c27b4275a2da020c4338ded04ea3a1a45ed19f05d921462ef841289fb13f442845058d5a1412458c2c313b522a66f78d5305fa3b22441c82b22322c1243ec437263905960b2802a90f70c146ad48798e2a1ba44b948759b6e0bf47b0486390c60c0c17a8d5e90c735bc17e8f368f6b05940b0802a87f70efc8b887b507f5163e017858e90c3399c9c9485d93de23da42dc131020d0d9e98483669097447c2ec842c908b09640b2918d057116fe2bf85be8e7f1cfc112822719211f2e1ab882a8ec71c7c29585448eb304143328a8688f348f409884788eaf12d493547479b7636c42418d988e7f37d4797822d18411cf6871866c8d530cbc6b08231143d186e27587568c0f0b0c490460180ae0f2a005c63908b5000e0058003011916f60f186cd0dae17ec88d856e83bb429c84e406f8abe155c2de400d874a0774037800c8adb17e4325456389664a62229c58508a5156e94a81130ea1131600791e488d3029405793b488b70a0c112815288a7176437182950c25100623b86590d4a1bb21d4c71d23890aa62fc86010add091e74291f082a316542c1933d079611a495e4133915204cc26a40898b024b1200ec089003a212c0a8805f10b9054606881e7004e005475b811d032a472a0a7c6a9261502260f1814f0112116c422414f82a2053c430417593660d1a0a8c089098a00741a68151067e3b920a8c1e308b6216a0a7c4c5003a47da011d065068e3b9200ec01d098a053c011401d804615b400e855b0ac6053c339866f264613bc25583cd0b761be20a7c62101a215b42ad90ed169a19ba011c0231096114445840e1824e104a011c0b3109602d401182c70c3221743a388c28113156c0f185630b7608f2011c8bd1182079c462802307523b1c6f682fd1a9d008e0448023002a231c05881e510ce220a044c08910f6212a044c1e31cca03440448607070e02cc46480b50732218c43e887903a214e430d815101c214ac217885b0802114c3e540e19192218c0e880b3016a0e64041876308a6216a044c0b3119202d4068836f03ce008c0f280150162232c431887d10ea074404480e10e7a1cfc86387590552091c43c9349029e329c0ba8ccc9197078c73248c983c6399442248c591822312463ca21128d21ee05982c310f523162ad856d0cde079c1d492e49183460445e48b98b0a441245bc57f0c25015e02b9232916b01fc2f182629167032c01548af9d0a22b637993d49157128c93748a989a647c433f82ec914f321c7f783e920311f5e3eb8802914b491420e914c914715bc3fa85ba9143145c2778545037203523a3c1d300be1d1c31f489f808e03fc25081228b3b167493e4017802e296244ec01714bd226e00b91ec8d5b005c3564899802e2d720f8c01703e1101e00b8406912f005c9984893802e4322448c0172361223e00b90049117005c8bc40df802e037a444c0172619221e00b92d0910b005c9264251802e0942440c0172485094e00b825290ff005c8bf4877802e43fa439c0171a4d21c600b913e90df005c8954825802e2092436c017218521ae00b906c90d3005c837402b802e00aa2b7c0170add219e433826b2305219e6ec826f196120ce158829f1065219614082831a15217e9748bea8a47148c21648598a061e62429c70b0c9921460e187148757120c1d5484f86de2a8a3e8c20f0fa109f638d827c909b0104540456980e615a2027c041009d204e96d88128acf01cc2b341af835e2a2a424c1af15d1211e0d78b2c906306bc5224827835e2daa407c1af16cd20360d78abc8ff306bc58047e9835e2b323ddc1af15551e7e0d78a6e8ed706bc5b74761835e2d42351c1af16c119f60d78b728c6f06bc5a04615835e2d922f4c017054a02cc89d45e589c64efa2b4d38524690d5630283548a4710cc29184128a6708ac6e18de5043a2f6227bca111bd91316059884b058e22f2229c1e703c604ac0968877136621fa0abccbd04e6329a068c0d1216e055a068c0d110d10ea6013801502390346068884b22b2055a0a4c71f232d034606883a903ce07940ab912f1142008c00a80b10292220a1d4c79f02ad05261bb814882af008c00a853304d2055c262845309ee14241d485330166493c2b48247114115a62ad85690a6609a43098157118e079474f85e9117913160ab8533098a02cc29985e5048e07940ab8e8101660afc42545e58752228227bc3a91142055c29980b303ca091c74d84f70bca3a7a27bc1e50a66055c05982471ba60a0c27b45e5884e052227bc5e70f090ea60f281570a66078c1d485e509ee055c29981e50c2a374c74f82830f091856059853303ca0a9c3c245e583ce07941b281b706ce1c048dd43a982ae05242994157918e14cc13481e703ca0e0c0ab83a910d114ce29980b30ada156c0f181e50cde3bd473882a71d4116ae0d78b1e8a67220c2998883118e20341c088688a6714cc987456b80762afa27bce5d1b8e09dc73744c5814a052222dc5e5066d114e0588148872b4d241c541b59bf6382c17b8d32836326cc27841579106231c1bc88a08167223c0f181e524aa0ad4059852d025f06ec38285468167223c92a870503ca078c15a81bb0a8e223c995925503c647ac0f28837056a02cc0dd870f240a21340f381c10e160db40e287050c2a) (ReplayFast.packedGroup 6 0x20d499b864300ee188c1cf859b01a20aa49a9919f010e15fc075826d12c6005c1578de092c7021c03b862300e209a48eb884e905f20bc43948a5a76222945ef83f51c4d22961f383e917d521ce043842500ee107c37993d525b9005e31180d1211a005c40e815d234120d606880c1002e188c88081a523422072142c0730bc6441c452841284ff1c2c9c886ec810f09fc043828501d64c6403b8cb1106a32b45cc887307ba258c657487381d6021c142827f173232c498c83dd0df632ba41ac0eb010e0a1465883e9173109fe0758872810f03ac98c827f0afe01dc50e91eb106a176406882691c2e2f741f483f307ba27f470980871c2a184c210910d0b321c7c007886d16961bb250ec0eb263209fc4178bdd13fb03ac98c80771c2e0fa41ee8e131c2a258e20b88ad8de64d8213fc0eb1c3628fc075c8ad050609fc0758962915b09fc0758283143920a620c88ac8f6f04ec0e540eb80ee03ac3db882914b2190c4fe8aa3a0fa06ec8dd49fd8c8615fc40e86230bb203442cd856f234206dc8dd49a39f720fbc626482980ee1edc31180eb0bb20a0413f80d104d22a8c9d0907d23d632ec12c81c1041e29642bf8643105246842b785970b3242cc94f89fd13452a8e03b827f050233fc5d183e907ba33e467d84171159296603b87b7148b188c97d47b780ee09a43db80c1148a20bc13f8a59084a264252cc07726ca1eda173c2e70add279e113822518a51ede07585d904fe01dc13487b7084a279c52c899095170aec0dd915494df3edc62783d71f59279e41787b7084a09fc4c847b781d6176403b82690f6e279c52cc57f0c26294e8aa81bb148b01b415d49e78f6e09a411e93328f6f0a0413f87b71a0220be2bf90f28f6f0a0413f80770f6e33e420b8cff0de64f541ed8cfa8f6f0a0413f83ef174509c636b935281d709fc135882e80ef294c03b80eb263209c41438bed26da38a4022907f07e6393c5a58e5a84e301dc075931914a62f7499a8e13008a385c1f98e191696387a075c07704e2483c21287b714b203ac4f3444d81a211324f3c07704e210949078a59265a1eda138c27114a601dc1348835148a279c07482c884e329bc13840eb84da03aa138ca5300ee09a498c827104da0a1c5458dde84e301dc98c8a5304d238741388dd31517122c9524a6f94a601dc2bf8a8b04da29bc907842517ae29641eb8a871bad2a2e529857f00ee2f74537920f084a29641eb8e15150f16642dd4a6f84d203a49da4a5380ee294c53782871503395c5f683f51c8929be03b8a67947e386a52fcbd707ba375a41ac83504da0a146524a5380ee294c90784250f6e29641f38e1b04da377252cce1304da3752529c07710e721cc51f828519620fd45cc4a3f9c2e0fd45ee48739c360a1465a407790e601dc13f828312c731541408a3f1a0501de13f807701d2483c135896280ef21cc140828304fe01dc6818c55147f3f241f983e91fa23ecc0228b4b1fad01de439826b04fe01dc13482c9276a08dc4f3882f905e258e600842512c63a524f3c641241a1764500807b105121ce4f3828304fe21cc9078a1d9f923f541fa8c5490e7279c141826b04fe21cc74f49e784fe0a046808cff04fe0a041fa8ba293530c5c9474867895e19c203bca1d047209a44d48a3f10ce01dc4f34867935201dc1418a3f241e315452c8867047209a49078a5290cf09a4039886694b326a451f920f048619241654a3f81d209a44d48077147e090c11c8a59148a4c644f3cbdd1c2e0fa41ee8e1313ce385252cc269148a0a0c1408d0318aa09a45228a539f920fa41ee8fb31f76279e022805913cd29162cd80d1241a17642bf801900f609842b790490d5e0da2520d181276927f667e8cfb086e33fa4f3d2a500e61574522825e935301dc4d48dd304e209bc70e8cab084a4cda4d4c07704d60a0c4178e9f084a3a5460083e91d31258e1f487b690e73a742128e9507ce1eda226c87306d501de142826d04fe01dc65282871bbe37642128dd501d70fa45eb407784d2258c226920d00ee483c0754963947e4ad4134844d0bb20984906807b00da090c414c0d10b6e15fc32191a10add113650e82690fe601cc12f92a50aba48d44d4827f050e22d44148239089a010c520444d850e09fc71d87f304d2291405f81fb00b211347198e45086e27f44f3833912c52916068802b04160584170875e905309a43f9807304be4a942ae828704fe2acc4d480d104722fb4414817b027a34e48eb804302fe1d7c820825d279520a613487f300e60a1c13f8ab3037206ec4148a41860234e251fc2690591287650e89a9935209fc1368287050a3744707920f1951287e07e802a943b4f5c19f93d893533814135828305023a447bb920f19d5267635f8ef491e3162439548eb91e2044c08a88ea91e323c408788fe92e747f478e493ba1fa4a6a474c86d0dd1239e1818df490af1ab4428425d85c2097401547c590ae1f1478e48e3838606f40cd48dfa0e616ea46ec5b70551236e04e842f00fe0a7a46cc7030e1e192a46bd11709c250ca46ac3031c8d234e19585970b75234635f90248f8f1f1c78848cf8c4e0aec22c93b4919b41749168ee2919315ec84e90a703d11536140854c918f0a04464454d9192153446348cb8af63702464c0db00724e7446148c781b601ac51f88c2918b149425e48c38072)) (q (ReplayFast.packedGroup 6 0x16dc07586410c8615fc00e85a9002e2ae41ae85d9241a461c15e8b27116a15bc00c8021159e11249a9865d23461a0427880870276072c29e84bf076218143db82bf00be274c4eb83fb13b51ede490891d12521c5c2f243ad858216dc22b80eb0c82190c2bf8865003a005c13480050f720eb42ec920d230e0af4593856f002200640108acf23461a043db811c8f73001422b80eb10ca0b0413483ad0c82190c2bf801d0bb2483415e88b50ade004400c844926a6197488687452146108425e44578f722dac16080eb0c8615fc00b9133225a165c5b184568f7309a400b886501d60b045b5839f084e190c8e5854716ce18143dc4b6f803a23725b5c0eb04d22194212801701062dac9a3834496d709a443282c1059203ac3218017084e483c2a38b678b6e1904321801d036e063c5a3860505520e448cf836c96c7159c41b4b59884e4f7a5a1c1c5063a0aea075c2c101d62d0c2e14b359d6e21d41f992e488df14648b1428388de4bba075c01704d22cd465b8b5900da0b0407582370576031406491eb221a07145a18865003a122c1328b6305052d9621684330a322cf259ac01716b209a403682c101d608dc15b82bb038a2d0c432848b25962cd400e8b638b06096e12d8346966b2d64134806d058203ac11b82b7002e2d0c24592cb06ae219415d80c923d644340e28071257200741a38b350b02096a075cb4310ca2d6411c81eb03ea03aa5b0c35705d61594965425b84b60d5c5aec91506592d665a1886525692af69a98abc96a72f6c1f48e0696a305741c64b4d801e44325a3c5b90b6e1c244478acf07212c0e5818238968709a45a0c06d08b12ce60ea8390966f2c6485649358afa24d472d46b38b021b4491446af86da1abc359464f8b024d4c33742838506193a59ace350efe0f5c75b4b038b364f2a36ec57f264a41cc36e86d32451219690d8864949f293c8484aeb8b324f0a567c39b0e2a42e456744d98e22071c26c4a99855229ae56a91a2914f229c5358c6307ca31f2535c3ed07e63f9a4aec95d187a0f94620495d87da0fcc7be42899f023e4c1f48c4285070a241eb8b0305120f5c4ae82831a2122fe57588bf07a209d252dd0970fbd09ae1348ab914b609ac1378a6a94b72a641408a5a912702544494b278bc22c9a575caeb04d60a046624b318e3a191a043c17b010e3d9a597c58514a2184a590c60b0bf62452160c2c116421922596c7210c8d05f6087817c965342448e748bf917e09ac1408cc2964f0d7c1304b258cba443a590c2c10c0a005c134839323020b0258fc36d07212c6638e839290a71c0442949f993f2423a584c0570799205638f87148583205495a82c101d12c0e140936a85974adc1e542c19606205495a82cb034a08f4121834716320c5c0fe81eb005a005c1348b0905824d244f781d507152c261348243047a005c2b3871f16112c6600b826916312c0e13488151606005a58cc6d30dba2c22589d2a105d92c260f5802d063e01b438a4b0388d20e4a551c6d515452be648a871495e30144104468f95e22eb41f7868e902b205457c87212281205613493b72666456413493b7102a4cca580c04720e92bee134839295f32be49db82690c0a45649994af9802e09a41c993b7148a4c7c9994af19a0a34241f18ba4826742c409948bf917e3752575ccaf04de375a574c48f0e8d2b8606d80dd173209ac5cd4ad58baa2b3e357856e8d07468c341856e959b3d3c17e8d9690eb21d47284acba3020e4a564c35f07192af632e84be8d671acc2b74aab9a2634341eb8bb08a432cf4290843295471b7c38a45f5832e17d2543d21916792a067d1848f1f1129be2ce83ca940328046ca8bcf07ae3672500ca0107de0f545e14a0197820f8c6c749158d0a1a042b745df8bbe1c52432c269272e005a144c86505110b3667882811c1503ae13490bf01d63e94166481584d2245400b479b8efe3adc1f792e0859b13b41668815245e04ac492879b0ea6480a4f6ca01056d245698f8392824f049c3cc43ad875a32cc1378dda859b245416689ec94b31b9c1c940b3854a02cc1cf826510d2425a3dbd213031606043db435d86ba01ec8a74a538da61b7438a4a3f94de28fc62683d1189528fe1ee83e91f55287644786ee93fb2e8467683d719dd268e0de81c901d9258e07681c913dd22b64c7837713e520be4178c53115a313a417c82f1f720f747e3482f905e22b61ed83f5189921ce7ba8c3b07ea3dc22e2c5c513463eaa417c3e31f6d20a60dd918e84db09b467f428780e61d7c12f426d81b6035c62740eb91de0b344b44087a6ea0ce415f89d280ef07ac016919f0646174c2b74017905209b403b808701d64ce411e8017050e2f741f483dd1c2638542c18a86802f005c0758bed07d20f7486e8a871c6520a600b80eb256101de03b826d04d227da136c26d010f005c324808701d601dc417828717ba385c1f483dd1c2620a470a482f8c922fb472283e907ba38a47198829883222b2136c01700ee021c075826d105e0a1c5ee8e1707d20f7470988291c2920be2cd8bed1c8a0fa486e85ba84db005c0758a81050e299a00bc077002e021c136882f0c862a8a417c26d0afe005c043807704d220bc15b940127225072417c57f14a62de2136c087084a03ac452419d838206ec0ce4017810e1094075807710e615fc2cd882f0c86) (q (ReplayFast.packedGroup 6 0x2dae14f835705452d9e192832b03ce2452445d3fd11152d8e19f8a0496a70f847bd4ae19f02310c1eb8f8c947b197426b49ef870e099a12bc0d104ae0daa438cf6d1ee20f447b747798ef2469c84e474385d211c417546ad9a6a361470c82fd1e811a4638b869085cf30841f68f0484af095c17383688c1b1d0c51e45ff90d2135a03dc07b04cd01de03b80a70c1910ee8b28076835b4cfc4e541478bfe1c74438886d234501de8ac8147035a01dc5a9924903b21c848c087e115c2456c34186ad1396254c4e6897b138610ec4de46ad873a1c840ec92491d161a1c84884ef150a078c2cd914707fe19942dc86ad10de1c52341d16b2219189e3418714835b06b4313823727e5189e0d6924f03b2051c39091470b36189a0d6d15916a60d342db8077068e0e7492781d901d2108c4f7931b262603440d6890f147d06b60d68095284a26ca487c90f13992d4e92787210c4d2b261158de517b608646e24a019f7a0f7462b483da766280418285c48fa3188c41e422b84561f44112822317e52af61ad82ea86bb2b2455e835c813f39b447b4095812a027c0154b4786b64b625a1c06d25f5224e09b88928c4f01dc324864d0c4e10844f8437b86f626fa59cd35324d92cde38586ee906b0f6c637439598a23f3c1fa8fc2843b0e541c94211805a20d410e8211145d29ae1ee8e20846b08d44e54835805a28d41098a9e889b4cbc4e5437783d6081413ac02d2235091e4d98e85150903ae12389b280ef01dc30280e900ee005c21288f700ee03a453580eb106a483c13a89a3034a16644f7844d03aa0dda41ac6430afe44dc2cd883484eb29ac00b8c0d01d201dc21282751dcd21861f18be28d530fdc608466d8d5248c2218d3530cd90e8e430843107463f6c1ed8fec886338341ec8430963f4ddc9e1856e95f70cec19e896a95c31f8427843ab9da63b5c76f8ec11db60eac6f24ac99e123be41e98f1694d703a40528a6b15f52af61f283d91ded29ae302807780ee192250bcd37090a394a4eec9dd142328441fa83e91f09284661e83e7188909ee5088bd704f62f72508c277051a30024fec4ab0ce11f7e1ab8b390fbd26e61fa8be093270f6c1ee8bea91ab3ffc46a900707ea31b246ac3db07ba323a2f0c017142101de03b85e1002e13dc3f983dd07d21f1c665836d802e0db22f0c077271e09a407492a5226e44b42c1931f166e005c2f088d507d23b9c6f4828d1e05235600b8bd9183e0a3460645e1802e46e21bcc5e104c10dde1bb898506f2264a45fc28b19e921fe146828f19d521d67688de5051a3b8a432cee707da303240dc01714ba2bbc1478a9a8f473bc460683ef1dcd1d363d1874c86db0db478147f3802e285a1d6d09120c90e0e00c910c86ef0e0c1bb89f484eb0fa4775407780ee03ae324827501d101de03b80e9084a16dc4d1801703b2217203bc26900ee08dc89b83ad002e1e1407580e880ef03a41d680d1048608e42dc85b70fe610943218641106a48ac40d80770bf2096240dc017251e23da3f9c2430b6e08e407483ad002e1fcc134878500e6261c325871d103610644dc93d510ca2f646f583dd1bd9219600b828d183e3c741ee8f10903707ac016801710ba07543db47f39dd630343f983e91dcd1fce20c89b927aa0f7477447b9802e2b041398a9a8f6f0df41bf89928d03005c8db4157802e1a040ab828b04f2373a0abc01702ad0a061348ab905011a0600b921489ff005c7688ccf0516379222cc5f70bfe21b457c4457802e1fcc6f38cd1051e3bca1d6c0e904d202949cb436d802e206a1aecefd07a23c2a166c01709fd0b0638e85ff080d0a0600b8ac1242e297213ac425002e27c212cc32904b21c0c387906881d748d422c408791aa36ba00bc087058203ac432801704d24ad41cf86dc84d72dec95c425ba7ba07142244259922a0ca2095c12b250a48ba043c0eb002e021c22b82c10c8609a412c836d211642349b081bb1d7e22fa12cc08708ae0b044328275058203ac00b80870c8215fc432801d04d2096c13482c110ca007407580870b6e15fc2ec856f04d60eb422b823904b207d493f9065059a27f41408b5284b309a41608865003a03ac04385b70afe17642b7826b002e0d741d68457047207dc3a28047214618141c9838d0316096443f43ad810e03ac160857f002e09a41d6836d225a20da1d6c08710ca0b0422b83ad04eb20dc11b81f504ea32fc570937487f706ec2a343ad84d20b04432801d01d6021c2db857f0bb215bc1358643073e19049a9919f1285096e11b8b4304b627b21b6c36d0da62b221b6c39f0553190c981913284d70e7c32086430afe4d8406691e714d646d20bdcb9707d22e5c1ee8fde82774ef443a408790ca0b0413482c91ece115c075801d002e05ec27683ad010e49fc135813b057e16dc32086430c0a0aa48cf8547239606dc5a38b1e857f22d4215413b87f62372043c26908ae03ac00b8087038606f41cd813b0842066c340413b88ae09ac0754087810e219413482c9058203ac3208643003a005c15f84210276467c8e58547168e06dc1b686818c0a0e4215fc86504d20b24160817b1ece13b41d680eb0c82190c00e801702760fec55e84f123960afa1fdc6410c8614b42928b47234613c215fcb47234504ee432826905920b045b780ea810f219413482c9058205ec7b384ed075a) (ReplayFast.packedGroup 6 0x2aa6838903f09b6006c9764a8180da192a2b4c2390ad2037c1178a798662266e74584f0919f266c3254569847215a421687210876085c85686bb17da24022b4c7212106460421d8b2b0e424434325806d11e913ee26684fa87a70f4c57040df84721c842928547037606e40db8cbd085201d444c84ef2302085c21d801d18be2364325902b210642b419580df267a4bbc28188f52162005c2b488ce947b173422d49d180be252a4dac3d118dd26c65fd82a7180d266e84192ee828b051447e4999950235e2141c43b003a0a0c437495da3d62cf24aaced318160fa476c49518b9e29b244bc1bb112e066a4a7c6ab0715015e08c817f00ae00aa117c22f0c912526334866b0add226639093c085132574144422f816208bc2c18898845f02c441c822f1d0a1d12117c949045e0cc24a4c7212106150446c85250a32252484992d709bd2526058889992aa251a3efcaeb0ade226451e4341934a25941a08a048c4b2dec47745f58b0644b22f6cc3905ea2fba1e9c3d316a630f2117ce8b11b21d14195859925e9088e111822f17c516c6056804889ff160c92d44eb8b9a054a029c0530c490ebe2f681e881630ebc2e180b10cda266c4cc85af09d50ebe1d7843b0162095c4768b4318150ebe390843b075e02c42bf912d0a92095c47681bb142a302a1d7c3af0cda02c44cd8257129213b466d44eb9336095c4a484ed1f3d12ee2d889d0875f170c390864b016210ec476806d04ae302a192cc41027e35ba166d11f2342441a058c325002e13fc05882cd10aa2b2457d84ba864b02c400b857f0b862834899912d0e422a0c2cb854927be06e41958331084223d2166c95116b22e0a058c01701620b346708d2307ee22fa166c0b1002e2ba427f85c3271e1c84166858317f244b42e0930306be4e8459342cd802e25c2058c01709fe0ebc16683af0bea19b4022807315d202c427581d92456207c53c81a521ae0cc43ef832520862aa22fac3af10a914ce1a98392875f170c39085f50a910b3633683af10821fcc29982cc8beb075c9ed8392816301cc05844eb8c923b747708ee31db218cc4da894f173613ac87c84b7136102c62fa92ff01612b265648cf58e3e1b9c2a04ac98b0e2de4532c42127bd2546212885490eb4f5467a44ff86a64f6c27f47e58dc2150227fc4ff0cda005c98b8ef11dda303476885338d1a050c4a844ff8a661f943218541084e13fa299cafb10e913d65328fa0817712dc05d422ba09e3bd20efc4f503bd032e22580cb22ad08a66f68c1504523b6210bc533159208ac10b46bba1f61aec76c4cfba60615ba67cc915065533d674583c725ee16841954c85a75a33d464283e718b933d61fa83e91fd92f9e5f383e31c5d33be48a83269993504440448bf983e2f641478b9c90ff44641ff47918f22332445f8e0e8f23332443f8790933f267c4a54ceda082455a671c4a3211d336e66d8c4299bf423c83384d309aa168c9c343d387da0f4c61f42038622080c7428205026e4f0a66dc8ed133610ec9a785c31f3d333606082bc86d7040c1b54a6594ca3942665ce9305dd21d600b8874999333ac702828f1eed13fe57d84fe998b221c2224cc19982364a661c2fd1e79330671282fd1e912e862b28ba0997f207c25490de997b14942194cbb9eb60bf47214cb78a5e10ca65ace6307ca412a57fcaff1c5532ce18c83590395213e71582f91ea11d964278764995f2dfc70d45218a4210b2655c6d70d9a2be208fc0d10322047a4fbc43b13ee4d52654c6331ab106160c7818498db3c5c6368f249823154c8a1478785de1e1c96c4a0b9296282c4b448ad915a2722574c39d06622b7250ad33320fa0b223a3d12515d21d1a4e7c71f0ce1256650a8c1092af255c4e7895892af13842768956933f0cec4cf4ca58b0a174c366861298b30a7c62c82a2992f352c2418d5091cf239c7724c8f860a323a5a4cb491cfd323e17e8ec2990f184414f82a3070e4a5a641c1131af1177e2ed85de97db09a45f64c6d8c663c9a473c8e71ab52bee57d8c5f92960cfc4d64c59849e0e3a626cb6b05dd2e0e9ed87e4963f445458f4a158b662e0c50a4c11970626aa57cc39d15f12fce7e28d1902da36a211ac235132d212e2ae855510950b1616289a497e314942604bed916a2fe2237c46f08652ebe2419026975b0a0452981569743155c3094b9b97e23b925cac88708952e3e43b82ba970716c42d789ac970324544454b7f96fe0c1417c8d6296ff3d0c17e8d8896c3355c6f882fd1d95118e3e784628f0338e47ab82fd1b45077e0ef8781251109760f2825c8f8f005c3e345bd8c1616f230dc7170c35210600b8840921f1edc48745f5852617d246ec29316c101de03b88dc9137495444d4b4980762d223c2c0170f092af600b90a084a728a412948259452209216ac01705a90b4e00b82d2908b198c55e40c5818a2112426c017109901de03b801c94534cac00e427583d609d2168c01705a11df62bc877c84df09bc51446c5851e1b124b8ca1312e12df624b928096f70d04493444d860a35e212bc44d132d05860b0825696ef352c6f482fd1d892dd67f78e251cea3f8c1d08ea4945b28b44d2484b8aca212a043c0871f31147e21684130a3e10ca0bec1cf02f915a62b4909905390ca619493fd10d52dce14f8b6b04cd2ba62428ae91fd52dbe62082251c15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e22125c39d08b1086e10d824a91eb23d49b14a79a42211323a7c71f0e9d28a65148b8e93eb1c044fa437f86fe4c8240dc4b526cd1776140881a851717741454a1f83ce287a42ec9a310b902ce059826288b31c7422c46b38db61aca13fc70504fd27d63858b4685830b043244985889a4a1c8224983889a19dc82248919dd633640b98f1882e320440b981711931067e448819e86e30df41b8898482b72aec0ad942886ff0dc41bf89f4907f046c08c802a86d70bb41b582ea8d831b045f948119ace3dcc0b78cea8ecf414c7c4446d8bb211b48c3451b80da0adc9da42798282050c5e3410385da0bac081910a84e709e4139883e85671c7c28d881085170acc15e4273851609cc66342799962376413c8e1683ff1d9c0ff870f111524661638918889b11344c18e1f060234ea226cf79089a3842521c70314f11a3680d868d1f3126363369129042d1a36346902293070c0c17f8d8c9267445c19f929482f33f4c0bc8e5082534bc422a8128872b24cc1ca4883910612f2097c445025e111a499c3f107e6314a43fc449088e18a41e6480790fe20aa361c3f5184117f616e882e823b0d3408e8d1100f6161c11e85bb0b323462184cef11dd60fd4606411d80f6161c2fe801d068e245468886110842109420b811d12660a5418492f3065a08f42dd855f03ae1a7e9b7819a86130dbc2c385e7065e0e3c88c823d0b5216ec5218599287a1d5494a911712861c5c34a82d710321e4c40383090d86043c34f898c9267047403d8421207a18442128587126616ec14d85991306280442149339a2208f2495c933089e24aa68ccf1f1a273c4c1ee8c209a2308dc08e8cfda0a22d4e97092e507ea3ada555d0510ec919e65dc8d5707c63532264c4e50cf204b496184c894bf297c6ec46c199fa1b020b0cdaf2026121480f411d869a01ec2c38161008e49fc1a98237023a4a1c07c8347247a16ea0b2cf33191105860b0807b008e2aac2568353052a184400e816504792aae866807a82c301ec21284210b0e0582158c1f70561058611e804724b612b41a9816084a307dc1284161823a00842a083470e0207d40fe816094c34f543798c5e90531504414854293070b741278098836306c41a3435b86360d6c38a40c7818e112a49dc39b05d11bee6ca82fd1e9905860b092b280f7459403d46a19e264734610469d847a0d3214cc03300c909f65f6928e80f709f403d86fb11ed01ee13e807b286a15fc2dd85970b32260c52986c90abe0a5452185a905320dbc13485e7065e445c8768aab01ea1a5406d88f51032510c530880712521b0c34e86a112763aa41e88eae948715fca1a935694770f54614407b8c2209f42e1857f091616ec2af8599147e23dc03d809904fa15fc2dd855f0c22122c2e1807b0b3228fca1a8237056e093c16e498382aa260c1e883e91475260e0aa92bb14851f8e7da8fbd07ae315a13ec32f1a1627c4308818d09ba4b741de91170fc613bca19867904f91f8e33887dd96a6183630683e707d232423aac983125103ee07d81a084fb445c94a9433025a13243f187dd0eaa205c901827d26fa24fa5f6d08b17d903368da80c9019a0f22686c82522d217a2685c439069934266c88dab07de2f1a5f6cbed27aa154c9c54d0591ca0d1a03dc52d015e075c14d905504a601ea681c4ef23dd24de06e80db1749015e0c4805684db09b449b4d018432083c5f14cfd82e205cc64f4a938d9a1b5c914473f8e7e39645498bee99c3319406b8d0c8bd317a415a42b18562094266dcbed1d0933465dc82fd181105160eb852d23e9026604c814480f7067c884807a997b35542428efa88f3157c582847881f7048c07d819e990b00d401f8bb299070c5c9514c6185f6323c6f14c5fa39e423c9474c0b863e0d1a5fec4cb08e92fee265913c97db422c9ea8825215e0ad25efc3ef18292ebe0e08ba3837606620b2c347062e07ec0fe838f0c1e2274357916902c92e0e9dd8ded1e3608b460a4b658bd20ae20c6cc85031a2d941f583f718b52d960c68fe507da31ea10ac21516c92dee29492fe96cb32441098e7c842b08b410a8bfc8c1b31941fa8ff685bb183416e48b38cca12e2317c62f0e29031e06388b296b301442254b53a622408a285c7050a15140638185009687502c7e5418d87e60f941f88c60830706340c181ca964f0c146cc4abb80222aea34bc71b0d2d18be13a862e95d721b4376486ba3e619dc33192208d8f21ac1964473899611ca23fc47f0d8e2ebc7f84ae98e062ba223fd02d1fe611fc8144ae98e121c3c3134ae1834244245a74ac987de40c2110cbef1cb208846e64aa99fa63d8417c8e5094f31c2438787110c4d29ae2ce856e90873f2c4218e4694b7416c4f04a1d8b9e173474b426d84da036c06e8ba2926f334477580d9181908be38e822e926342542f848ff80264d1247ac8f514d62f7a47ac3d107d22f82312c2bd14b511c607e92d881bf037c12084708ab31494278447195f615620b4c4710c020f2c00c81688a1f23fc498850f126d15664ee80df84722bec06f87210c822a0c21d860911ea005c47685588ad3189448340df81be15a4390908316ca0a7a4aac3e91d6d08be21d801d1439037e06f8239045e29e410b856901be1c843258595045e43bc27890ad2106236421d801d230202740568869155225545168c831295) (ReplayFast.packedGroup 6 0xddc383872286ef29d43868707073e49fc1bb85c294eb49cc532c78300592816256812084e316141388a9293d712ac97348df8afe237a4a9d3910b021964437486b82ba21ac1b247df819a4862223c4450516111a3e4c23f01611cce0e789528e5f459c3e4467f81060a8a12dd3df04b61ccc2db864108361084029874484b74f7c399872f0c8619042bf843b003a01dc2fc841b0cba19fc12d44d3a39e4864502425b84b6134a39acae909a51cce5328a750e891cbe3218723837a152212dc59900a6096c3ef46b580da226a1d2c66d0b36085a18ec5890956174214bc59903b716042dd410d8932444a085c5c3225a037a045c047095a4702032cf5d00ca3da41fa8c3880cb30e47ae8d35187236ec61c8f5d1a6a0194734804b1c06084c6b28f5d063a3d640458f65084610846748f6b01b20a3c085408b9aca0c747ac83a500ca39a40258e0304260a5c23d803d1eba076c9738ce901b201ac0b7808b0e661cd4391872f021a0a6218ec0651cd2380c1098f5d082e106418e4297852e3b3a18ec41519d23dac7b280d90af60a3c6d9429780ca39a47018017041e0a5c1898f50852f35940328e691c06083c00b8f5d1872037402582971eb2042c67484251ed61734005410b874a00f40ed806b11861ccc39a87230e5e042a14bc0651cd230e47ae80dd1c06083c00b841919d2105c7b5857b13d6043c9cf41858af6005c0ee884c82870a5c5f64065987201946e18f6880cb3b3c0a18ce900ca30e20a1cc3902862c346dc8f5527aa36dc18e82371d0a419c35a8e6d057206142b38293016e2c642e14db79b723d5402c859b079a050c76780171e76424413e829326b1050e61c81431ed610946db41439e8a3b3c00b8e030af6050c7a884231eba30e47b286390066089435f90a88287050c61c4dc387ea3d72032c0651b6f3d440a1c3e91eb901960328f6b01ae380c11281431b6e35946ddd27f1ec20fcc7ae4db79e760c0c70141438afe005c11b912908761824480406581ae380c1128017006615ec7ca939f0ee61dc40b587310e721ebc3c6808d001201940a18f3b046e36ec15282d30c623ff20a1ce03006604f46b2812108f61e3c0a18db71ea136ee7428f551b730f747ae4db789fe12b47b04db18b9e2af2564cac9192231941f58c88959336c41f68ac89b633fdc1fb8ff09b5327dc164474390562a143a1487b9dea21ec6fa4da3a0824d726ced067055519562c084a719f619526cbc1a30e2936560359077234e466a5b1cb6312c9364e43b93b899f71b64367935319f50dde1ce927306ee037a593cb271f690ebe2bd83ae8d3f1a7c0d04d8f83d600b436891bf0c5d2d267718ccf16923b4a449c0d11126415a6c6c03925062d6255fcabf234e2a926bcc15705be25ea6b3ceed233a3bc22fbc243016109c638e85810d9a17dc320827119f5058e858924502c5358e8f5936092fb25f47324d61823a418a67ac06d25da0d72271c12d09c6480a65fc04301d12fae76983131bc91cf62c0873c97bf3c141898df4966f1c1459b48a1890629ea1e0c51708ce22842a287090781198638a831b0cc12d6601c81e895d72f7c77c4a3f80da27c2502d28f16b2082a48fca0513d2280c48f84c712c9289e47684bb1839287638f852b0c162baa221c44307be0fdc63749bf97ce33d45f540b7a3d618b405b4443a0120f84648431f8a96289a143c31f01d20a1c9158043014a4a1c11b8121068e0cb43818cbe863f03a405280a7050e45640908393121e110c2568990850f0c7c14380e9014e0af621d857f22b2237a143c0e9063e358405091af041a076407690c1034a0d1c1439159014a243c0ec80ed2182457c21d848b0d060af451f80a5121e3f5c20c8fcb143a36344df89c11bea30342278152937f26fc0878d529ac303a48ac80a5155745941c9431f81d2029418f8aab0479205603991c6863f08f40d280a71ac20d1c18b831f071608743558073130e20526b0d3a90eca029c1c948359ac20fd441a4d61a0120f7464847a598fe408c1f190008c7f391c812828f1a3d0fe62d7863f0f4a0fe26afc4ef07fd237646e827c99eb0f8471846a999ea0f7c35449bf802e25ea1b8c371137d26764ce8f309a3b34746a54d53802e254a6a8c14f10a21ba2680c06f24d925f6680897c92c315ec4b08066903f1c0c40f45918b2240ea6a6c6ab0dd71c7c3754d3791ea03d418a85ed05ea34d61f48f5096072c0c121472789763b82143c0d10f0a220414382e10e4d24d649a90d09a4f3e0c0888d72929f1ba44a786f09a47154c8bd41038cb6040a68ecd5707de2ee268ccbef05f230e2688c18d24c21d12661ccc31c2521964328eec995f0fbc7a54a27944e08725bfcdd91b920a9c6f64a37946e0f1a431c46d16f106d643181b489774c549a784ba944b2dfc5128cae937f26fc1b9897a994b1c243808ca499eb30741f08f0e97cf2f9c1fb83df17c111ae010846b0bfd04ce8f881329397005c4e547b98f722b7a675c2f91a8914ce67a85328aa301b42a893b499a707d48f5484f909e3ed2647c06d276a0e7c38a493b9a92323c6f348bd927622f2535c5d314d52dbe60780d919a510c62c28430845312147bf42238452088c5b74cc798fe347c06b8f1e97e7182403d4b8f9bda3bac1828d4e92273b0476882fb1a8d181e3038912968f182408e445985fe)) (q (ReplayFast.packedGroup 6 0x120c93988ab20ca2c42002c15515da005c3ae8b9114fa2e1c5588813062612243ea80048ebb2ac45478b9114620bf458345118f3a10f61bb8344849b0e6c0de81c303320b720e8c1d121364994126856b154a144438c843d0eba492a4b9c59b19911fde265914a83bf301c6458c8103be31ca2ffca430bfd1a6624f869889e73ae48068973203a077c8084397872e19ec3fb446389e6118a119c23317aa121481349b993c626bc1618928932b05b456f46b79a12265468483f50d6d059e88388b502ce2a1a018c4451a6600c45f148a38cb6079c2c088a30cdd264e8609146931b07946c949678af24272235c01308d508be0a3822e922b27dc50a48e58e3e053a43fc72121050f0627783c090c71c344fa41698abe05a2430c20d131913ee27d8b2489b3136458f485f975a2fe219cc46d1505067e068819e80bb0cec02e412b867204aa41ac967191120761b78c608507188414140538b32014a3d2c585195519163228621167117662ec82a28d5321d48f845d98c4a0a6a236c64d0693051c32541f1a0c210ec00e871d0dd219a40f8428b8d52283a131c6c70691008e13180231572176430581e514861c7c366871514b213bc13f90b70ce601b4229865b0242218c23688e520ca244a131c60b14b207943d2826310ee008c33484f084c71e94145806d04fe14ac52c85d9241e098c45a801910fe2ffc01190b708a6421411e82df066e25e23d2c52b14b21e9490788b509e2008c255842a8f4b008c066827f0e3e182c52c8ab90bb207943668cab1b2e41941a384ab0eb51e6647f87988e13357c58240e3839e0744477402384fe182c2ec81e50046245407143db906a1e921a5c85f0696264c4dc434b90c238b218fc31f1f1e0f74622431f87b60fd461f40e3868e4194312824326663b92011c71f0a56296413f834b0dda189464780e309e220741ab831f11ca008a18fc5d9241e098c45a89ec81c71894295871f14b209fc1a58c8f0dda45540db90b709de0e2c1ab8709063e038a384c6ed06ae2ae438a860b03ca21dc31686672526125496e434b8a56182c2ec81e50e121c2c35286ab0da621b41309107229e2074379801909de0f242d381f904020d2c4c14a939a4a01dc2428d209513395469d84851c9509fe55c86dd04fd207640e9107229e27b60088f9084ff14ac38f8ab904fe4c942cd93030d5627b45444a59a7b62962544cab9230e1aac981932494b3176445b8b790b0e063251ac2870685189686b862493df20746da499da1ee090a408d0490ade07f417646818d821a044bd417182e22044679816d1ae5189690780e8866b176414a83350c49232e363834690c7114c2c28347069a4fa49d488628b434f5411d44d589ae13542d083ca90af152c50f47b9884a01ea35bcbcf07ce2f02222c033007a2f1a1e2c629089206ec22283c50d6e137c29285428d6f18a421384450b32198e78b8f2507ea3062321ce0b06263df2313c2a313de0a7a213c629088a16642d290e10de6189c11e82c8833b06742138bae8c4f18a422290e10de6189c2cc916f0d35189e31484450b32169411e423397aa40b203bc0771b5d0866147831280ef01dc3218d9880ef36bc10c8bd30b0601dc2dd859907ba367a10cc62717a501de5e98d5b0432328c06b80771b8218c469d82251f2a1dc43c682d4843334ec5e98d5b044a005c03b88cb006607a43b887ff1b8218c410c909d1b49086633184191b3101de6ad8077041a2f4c10c82331a7e36fc2cd913280ef01dc65184250cc6366203bc60917a601dc313c6271b7d01de041843b00ee356c6d7801701b62402331c6431b5d193e1528c5e8c870fa45e9462787ea36ba218c2f500c90a060d08d78828f01dc213814680ef051c12d807709520484296814680ef18143048147084210ec8c082810c8201dc3219181028e182452c919f26a61d92140c39b02aa0d14140839112f610c41f48a3301b6242a218ca8902da2c721e6c0170f710b360e081bb0335051e2db857f0c82190c12d843b003a151c8e581b7037a0f3427881470862193c30486270bae0b342b7865d082e107c0ab89c302421d1a313d1cb0c86151c0dc81bb037a096c1e684f10c1216dc320843b0892189c595807707964dda313c6410c86151c0dd8449087600742bf81b70b6e14140dc81bd04b60f3427881470c4e15fc2ea8ad50d6e4ddc5a68f908c9f190c2a381bd079a16dc8e586090c82190c21d801d04b613c40a3857f15320e42313c5f90c4d0f363218547037a190421d801d079a1c2433188570c9e10ec00e86430a8e06f41e686630afe19042fc8077122a467c1a3904490af09c43a74663a396182494543cd8c86151c0de91cb0b6e15fc320843b003a174c56787150ade223c1e6899d0c86151c0de864126a6198c3b243cd8afe10ec00e85b70c86151c0de86410e2a096c27791cb24fe13142a583cd27a6215c3048057085526763048390931f06844bd47d5895e026e86c812080af010c3ea83770312007404d804300ae12a40c891ab095a126487390b723961c04382906b018e4b7424588df25f125fe4ce8f2a8ecf1d9c7d14723931e25fc47e4647805a07ac1ce927f0696037a1bbca75073a0cc453a925706ee2c5439187130e0e0e7c51a8add07de1a6c0aa84250c8d1c8e53a9257073a0cc4053802d03d60e7c6d48adc86ef) (ReplayFast.packedGroup 6 0x11ca0c1c005030513ee00284fa88e300142384169800a05a22eec0051671174e0028cec8b7b0014592459d800a332a2bac005194915ae00287868a2300142ef450d800a294a273c0051545130e00286b2897700145844467800a1b72232c00514dd111e0028600887b00142ce440b800a174a204c005152d0f3600288e08767001496c43a7800a48a21cfc0050cb90e76002935287370014982437b800a4c0a1bbc00524250d9600287f4868b001438a41cb800a072a0dfc3f71ebd035606a8467037d0cfe002843b003a42ac3fa8948866b123c03b430f822a01da179c4ab2309095e47684bb04ae3112178c0050296099a16fd37314510b6e00285bc84bb09748cc427984f2369a067c005254e033c47042a1802e37c41468f2c84a3094444d429b89564f7a145c45705be263a13bc5e7053a1b44610425f8b0a078c32d81f30ade1b3436b8274817b0b7405e890e849b03f43ab40cba43222d422340538c424864065400380a6362c6978d81000635fc2e68bbf00163522001c1e51af6106464d8bbf1a5e014c6c580031f2a3522001c7730e72014c6c58d8108163504697828f0af600e45718d7f01b2000c548876d0f9e07946bd824d1b12160c1f98d8507ba35f42cc911f0ca2097c0078b4b00ed097e1268d8903ca35ec93092630986360c1d384650a1a10546c3424d849a360210dc7fb0eee086a120c2771499084610880a70bb208466c08d49042209046c4824d87ea2efa120c06d01d22efc20c83dd21c235f40ec868280a72efc12084171afe36042128c9b0b0e35241fa83f307ba36246c28d7d00a60eec0078d2f221a089421a854c80a713bca1a805283cb07946c042419b0208466bd81e587d22efa0e8c047250d072617f82f3060234aa0e1c24f1a1906f62288455143106664e7854682ab01ec5974107867e489a071c3871a9902f6127836503821cba041c43b04d2020c666848b002e02f45ec8ded07ea37c205ec269010633342aa855d018202f412f81e5002e030c0e281bb038221742e88ead008a0a2c46a8881095a1254146810706ae20ba041c4f70fe6020c3f984f7018606ec34183dd0f8d020e1fa884080d3090c11e89a9043900b607187251289001600281c9037a0e7c0168a7501da1a6a016c02d0e261c1c326402d805a10ec00287130e0e251c0348a80805b001401681eb039206f41ce839f01da1a6c1a38238800b1024002927515e50016041800502aa0fbc5194083810649cc00285a9005a07ac1cf824101be431434d4069805a07ac1cf8da9028e4ed2002c00500d206640e18ad3010629cc1cf839b252e2d5c4098ab10aea231c5b441c383860744041839f07364a5c1088b1b14c605544098aa10afa231c58e421184220a8c308824c8423431401681eb073e0a8c323869b00f608e20e8c1c30536020e041843c8387268c1cf802d03d636a4389870706924ed20ccc069000a05541cd839f15be2b0494b8ae50332461c93d826115de29742e3857905220e6c4098a9b1b1a0dec4b0419983320ddc0e181c797e60a8a0e1cadf03322b7449682f315b506660cc8bf30cfe0d120ccc26903320bc41a24199873e0e6c94b8ae502aa0d1454d82110afa3632034c069048a001401681bd03860e7c1a283cd0106066414d897b038e0bc2034c1d1048a00140aa839b06ee204c1e6829b05b62bb456f8a9b14ba2bbc323857d009e180c03487730e72466c0b588ad08aa2b9a0e8c5e7000a091418783770e9a0a84084881305b6179c00282450e9a055454d81d114b90c3e2f38245000a06f40e1829d068a1e14041819912f60b6c178c99514fd0b6e016839f038f0a9c4dd4005800a0b6c27381c7037a0e7c1a28083218a14442b583350c121e9c03d86110bba0c3c17883b3289a1d421d9c34502aa0ecc55a8ad90c06036c5b8430f873e0e7404987a7068a020c00b815507360e3c187816b11c615f46c6841b16b517762b585110c12184451883450106431400b8155073a0e7c3d3809300f60c3c189847b0e7915ae288834501060e6c1cf829f252e0d14041842c8a230d1404190c5073e4ed43898707005a07ac2368da889cf0b6c204ca7f081228c4579440995b60bf454d42db800a0b6c1cf81bd038e1024577833515820ddc52e8155153615f4409803b0bba07a43b987390ad605ac323892d15b60e6c1c5838f05ea01ec3718ee48813055400282db153615f4409837714ba00ec2ee81e90ee21ffc084839b073e0744560929715ca363492e907683a315f401d81e90ee61ebc23087710ffe1ce43b687fb0c0607442b542db86ee1c341cd8707073e102416d85090a22191c37484e70719191e0a3864704b514463838377218a1c443868c8f05b614241cd839f0a2201ec273451186ee43141cf8a650d350c3e0168a9d061e2a7a16dc40906ee29dc204851117160e6c16d451182aa1024409801706ee0e6c1cf89350a2206541c5838f053e1ae494b879d15662a9c83b806b10061ce42c78a2e8f3b005c3aec31308f64a62288c70d07361c4c3838711073e21e43748aaf02d60e346c6829f252e2d52204c01706ee0554016839b073e206c288875d155e21343b687730ff61ce43ce8b8908122a34568479d838e0e6c0de839f066a1b8c568838f02d615aa3aec1551026005c1ce875d06260d1c1ce8a9f14ca0cc23aec155073a))) (q (q (ReplayFast.packedGroup 6 0x2e1497640058e3e14ac0ab8547036e00342a084ab0c0a1c4c18e82f3085e00440028699237e03820abd3db001a0bcc008800f0956055c278831d24ea1c4c8fc9159003a14ac38f8d2303461a641a3886d068a323c54289b308ca10fc4c382810dc610ba0abc00d0a561c7c0ab831d0a81055e006927502e2055c37186d10e26456485b871f27b612ac359917704ae08fc0fc425780da2fe412186f519b619e20fcd3330e2905c600681570da21c4c38f93db09561acc0ab93db02e20034389915900da12ac37185d1272208fc5138afb119905c60068171130e004417941718e3e003436884ab0e261aca0abc00d0e26456400e90b70a561c7c0ab802323521bbc59b86a70d5621b41bc92cb04ca00441799275016207e412b90650f2205c44bd41578e26456400e90b70a561c7c13a828b0dde17ec212854702ae06e40dd897b0472085c67c80f11122240411a90fa851709d4006871322b200742ba886d0f0a08e41d2899684eb00348ac801d216e14ac38f828b0dde09d42fd842505b625240ab839d0cb604840d6806d12250a2e006871322b20074295857510da166c18f8047008a090c999828a863f1c4c8ac801d10da166c2fb82f3001903c603682b927690036006847b0e261c7c29580f10776004c85b8121063e253c30283a70e161aac36983b30ec90c7e006847b0a5603c438f8713077600449739159003a184437488e90d4a16640958d51085d08063ff909e81e303c485b800d08f6048438991590a561c7c2e882010d56488c37686e9082e008c2a085470d6206dc10e870915261c940b080d911d601da13bcaf911790806006847b0e260eec00990b7024214ac38f820104ee2a2418f838b0a160ecc3d8431f8a5642dc006847b02421c4c1dd80130e3e184496483b316a5080685b88e504020aca13bd0b70a561c7c2048401269a0806308838a83bf07e416f412b87f62e52078d033144501a6708804d80ee00c617e8064801b1c4c8ac801d216e14ac38f812b001a17441dd8011002600c437886e9259223a435386ab07660e2c8aa81b9247a080431340318e26003485b81210256456400e852b0e3e18442fd86051642008c2a381b7037600c45c6801d037a210c369850d0716372c43b80f127f100c61ed871f0a56151c0dd81b9036e181400691590c22434c38980230256007459084170776003c85b81210ba200c4315871080630a0428680691cda1f9a006c12b22b20074295871f0772003459085410a8e13bc25681b9006201348e780818d3a0caa026c71f0a56151c0dd81b9036e18448ac801d1642181421284170bf61c4c85b812f009a1bb41c580f10fce2d7458782e10102222401540f195f2177c2cf8bff10ee0b8c357404d8c22456400e8b21084a1c4c85b852b0e161b4c43685a703fa1a041a68afb063d00c638f852b0a8e06ec2a084ad0c22456430284250b86119c011855105010036095871322b20074295871f0dd223a4353873d0b320034277813909b1003685b9159003a04ac1dc852b22461c7c37486ab0d4a1c4c47492c90d4e1cd40fe803104ae1cf42cc888f0b520cbc10686f1071616340a786b9076211e40ef84bd09ba03c420c8293198a0adc13b83f907ba01340064277a22e4a54a19805f2886179448e40f18a561bc485b871f0dd21aac1c5814f053e10bc4ae8c8680632d3c2a586c68053035c01b400d84d20c3420c809d052615042798cc50d8e0adc93f856b006203c4006857b03d21db43b887770ffe00a45528e5e801b297c6e48df5001a38da0efc71f22b2007438983b90a56448c96486e90d4e1aac474873503fa1cf42cc820d0de242dc1c58269061a31bc545861908320a4c2a0927f03be09dc5f741df983e26c40ef427784d21ae413b85f3007a11145da83a1176d186629586f1216e1c7c37486ab07161a9c31380210a96218c75b45f38af607a43b687710eee1ffc01485f30b9a2fd21fcc74d07f2017c49389210b5e1a5a1fcc95b11de25ac30c845507f11d364b4805f12491cf68ac852b25921c7c389801d11d20ee437491230d4e1aac39a81fd04791cd600e834d15f6095c2cd85a50402418434d856084af2e041938021076504ae12b91590256247a12bc71f206626da095c347077241943899159003a42dc295871f130a3b9400b812b04ae21b4422873503f208e239aca470b86185c2768fa109de12b406693c684af1ba41d38611276e095a095c12b0f061a6a095c02d01264a5488b84ed0256043c391462b8c560ae20dec1bd12551c966468076846708cc03b47138c1614ac38f85890dd21bc439285670e2610ba397d0b702411c4e305852b0e3e162437486f10e4a159c35590b707161c4c64347258c1614ac2c4871f0dd21aac85b858327a24b241db91590a8e06ec15c81210b12160c392869b047a090c6418b528e4b16242c186c39e3e1b0c797471597f2289a389c58327a216241db90b7024245649db834d11ce4edc31e8617022601da388c6f3079519160878002800b0014322470d800a28d2383c00511451b7600290a484e30014138414b800a052a359c0051b2d1a0e0028cfa8cab001432a42a9800a0aa233fc0050e6919860028da28cbb00144494287800a0a1a323c0050cc118be0028cb2816f001405b4603800a2c0a1adc00506b518060028a6a8bbf00143174473800a) (ReplayFast.packedGroup 6 0x10ca01bc1470b6e055c3878a21006e1c1c6f28ec10dca0be47684037841a10ec00e8581144221bc31089531bca3b7c76d865b1d8200dc97383ab1da601d4450848325de118c3d440379bca15ec76f88cd0866333c5ac927f0ee6351c35d8739006d0c6e0ab8670856b4e44245883b0ca9087e4bc83731341079e01082e104cd04c618d83230471047e2c484ab0ce5020637180810db61b9486f4081801a00143728432800b001404086db0cb6079c335886f0c950206002865b24da4f443394005a16e04c41c388ff06ae1b94002903f043e0c7c2c08081211644c49da83ff023e0ad411e833713490ad685b8131070e23fc1ab808121160c7c2c085530cb60bb459583170486081a040c31f0b02087c85b8131070e23fc002903f0cb60bb41ab86e50db61b4404083170646363c8e98c8f016219b44d2811f17f61be2040c581070e23fc81f865b05da0d5c37286db066e020413e82b706b61a1c9da823b221e047c4d240818b021c3c85d82b5038a020218fc00523f1087e18f800582620e1c002866b0cb642dc098838711fe0bb459586e50db61b440f3842900ea087c999832912922be473585950df10ca6208840f06a1087e0f3866b0cb60bb436d821f064607d42888810843f130c11e4131801a42dc32d82ef11fe0a4c13480210dca2b14175882b16be1b6c3688429119e04c413e864706461a1415b82390d36047c85e821f15f62faa098d0b70cb60bbc47f82930dca10a4562802103ce0bac098801b0e1e176c977843f110e18a44a4908b0b020ca400f86f886a3104c232848b25b90ca61a68d2323b10c7e2c485d0859f3b346f982fd1ab100ee01d839681a700ec069429180761bfa13ec6db0da20d12126c243181608f2116c93b103a33ac69441b3943e0ca20d4c6ab08e104de3029332823f32f464b8d5481e707ec363403b8cfa00ec08f80f3026e27ac42340f38352047c079867d0b0216642dd90ef028e18c401d88490ed6203c00b831f076506a63dd811f01e6166433e90ef041a16042dd8849002e09c4189871d08f6120c1be411f9062047c30a882703520fbc42341a9835200ea0d7c4cb09e105ce594827c826f185408fc83107da211c08f803b0846203c29c8425083208b43b58761168a41ec0d9411f835e05cc1e1884681e703cc31b40ff83ae451204ac0ff0086451408f817f031202544408137039505b6019821303d103ce0b680f3045b19f42c4803b0ba2127c35140f381e6185401d816d03530114179867c82db05b442340f381e611f424081af045a0e240d440f381e608b63e987bf02da00ec29c822d084a108c3b5880f08322d143b0422d87c228e2079c16d0cfa03cc0d79275108d06a601d867d0ff2093440740d58b0a1b5c2fd843d0add01ae69183ca80cf0f0438180d48077019c33e803b035e01ac25a822d0ff2196c93681a9104d08b6035867d007606bc40d85ab05f21eea0b9c3ed106101ae01d81af00ce19f429a853700d61dac14881730b560b3c3dd86a314f61ea43e7845d0ca243b20b9c291101e019c3cf853502e608b2167c4a30cb222e2148c80f00ce120c35184890c2a00ec0d7867d0cb248fc31b816d87ae20c2035c0670762454201dc79f00ce00ec29a82cf0ed601ac407848f07421e3a035c06702da209c03583eb0c2901ae167816d104e0a4431b867d00d61a8c24d80670cb20ec426592ab08590a461ea806682db19f403586a309361e7c03382cf0ed615e432c803b0b024a0435c86cf0db21b941bd80d10b5615bc0b68291157e36543f485e30ec10b3e33e806b0d461964167849b24d10b3e3cf80670a6a203c247816f045b0de428941a987de20c2035c79f00ce121c07987d30e521efc3f687ad08c21dac29a84050ec2106c22f880e80cf1e7c33e884724ea162416781af104e0e941dd883106a21eec00983e30c2a08b431b87f70d46019c4078421082a06a43b54067890a05bc29a806b0a261d843f884170eea019c3b543a58cfa14d423d84b1093e203c56186a286a320c41fb8826859f19f442382cf082e162493a879f082a06bc424880f0ed6005c0b783cd06a216ec2e185990b36083431b880d074a1ecc396873b15ea0b1c00043cd9092005c3b58415101e18c41a8c67d0b1214d41a885130a2a11ec24286b906fb4a0435143518cfa16243f587ef0f9e20040d985f10d461ae439542cf8f3e0df43b041a98ec206a43dd40d58e0203520d9c48501e506a629c835121021ff43e187750e761bf40d481b30dee15ec147806711860b3c84e415f8a3a057c0eb819a878749d433e43898ca603dc1c443b3883a1d821bcc7ef0f5a0de21d2c5390a6e0f0a035c06b0a7214d49f083a486fb212400b837c874b14d422f43a18f5a05bc54a437d906201ac20287bd0b1d0de653d87ba863f100c83c8966858b005c11281e8800f15ec31c80dd01b62ea45d385cd086e17bc3fe880521021dd400381e885174cec7154171858a05c431e427580f60a8a138ca2108d90996087807684af16a419b4083810603b2108c2870471039e07383cc83f310ec14385c282e305c409092d522b2068e338807682e305c405189c282e34c7c134898902424b541be93970421055e38e85dc81c31b8c0688270801b00343898699000a1844295871f0a82151c25581a3037219cc1ce831d05e613c4217800f09b6)) (q (ReplayFast.packedGroup 6 0x347c63f8cc7044a4e7a004c63f1a3e4f2401c902323861dcc39887391a3e31fc663858f00120a62148c72104b642b2141c8ed181907060e0889685031e24148402f9ade00bc64c82c91ad20a0c03b89eb1ae20fcc5de40d98b7600142e0402f977a34b41408d751a8e0b246b48225005e15ec03b8d77082e35b42a68437055235aa017cd47044a036401782c91ad20b1446387711ada1e3420b8d770c720b52164c3e917790aa62cc81da851f1b6c1ce428d8dae0d12141cbbd1aea0a061fa8d6e83b7076c00290ee82db15ec0b642358ce208be0908076826f170c33640bd817a10ec86b9354817b4ccc5a093330e420d3409b93330bf201b432690690592005c4af912d0b820ce415482df122a20dc2cb835f037607141b1832b0a8e439c11a8421017a21c20f8c1f1074a31220f8cbdb25fa2eca0b4c16907d226d20d7c0050c0a2cc485a81f0831f0014324415788ea3a2c8584153a16e0492014c017005105461c98280828f001411e40e790762d3a059c833003d02ae09081d501cd01f66568c9d05fa3392002c00506a201f4002836480fb0ca403e80ab0166137c00287210a9206e42dc85b7028e10ec00e887f0ada11b42b784d925da054400c846e815700142dc807d0156284a059c005113102ae44c85d080fb00147948631028e0014793820d0b6e16e403e80ab1bde337421d801d0d8a171c2b7865b115102ae2e884232056236419f8f29258a22a203ec00512e101ce1518037853e0e140ca8a8c800f0e3c5b58392800b001c0ab81af015601cc020828d016601f40a385b7041a10ec0a982fd0606063c1178005006e3b0400b8348831f01cc0a9830305fa063c05980ab0b724b140da83e91845054e039818f016602ac2dc820d051e19c4962847b0506054a147c0ab00e60104146818f016601f40a385b7041a10ec117800502a6005c51083490635054e6a382f51a8901ce146818f016602ac2dc85b7087600743188c85035e0a3c00b8a21063611ec16780b30b72063c0d7828f14420c6c23d80170156321414685790c624b1452881b502a60ed44a887ab0ffe17c435f83e900e50b3e1d08948851f379469482f70602378c1428de680e702cc5eb807317b90a36167818f016602ac2dc8147041a06bc147828c859f063c059807d028e10ec18d8671144208bc00282ce851f11ec18980171ab20c0c771428d9c1e34e417b83011c023874142c081258906be18f80b2831f1f54059c0b3028e02ac0c784f707d21fca0c7c007028e01f421480b304d222d400380b3002e16e447b8d6326960d6c47340b381660ca46fa4153815601f45f483e91c8102ce10680ab009e1dcc3d7800701660c4c450832908f61a840d78f22816701f41948f2a8157051c00380ab06523c0a055c32902a501ce33885b916fa0a4c039807d000e051c2db92a5072610a4055921f031e0a140fa82af0166134a0a9c07d000e16e42db820d0c623bfc6f48c0f0af600cc1ac8f05051a054c0f485cf0ee23a0c3ff85f10d7e0d84773428d828e001c6f483591e0a10ec1b6828d1dce4b1c1478b7686c310ec9638de90af6007431887710ffe0d842f586b9258a2dda1b0c5c70ade196c5bb4359800e055e03e8156869310ec00e86310d7225242e383ae851f01f40448081045d0a0e00b831284e300cc49c407d865201f20b4cfe91fbe0f74632407d800e23dc2db814700fa21fc9b4407d800e16e40a385b708760074390887f0a7a09c423688d9205618744378519230214ac338807d050644341e384cb088e05a4595866706c20d6414e4283800e1c8413888f680fb10b403e844711ed001e1d5800705060a3c1948c1a851f0a0c00385b90b6e0a3c88683c7001e13bc1dd428f86523c641ee8f0c800f0d2493f85b9028e08343188423094a10541dd800f221a0a3c00383b306f21f1406c83dd19a90ece06e80d726f628f468a437986f2036478a84eb1bd90de666b84eb194d001e1bc83b30b9a0f040038b9d0d8a2f621e0cbab0d8a2f8a003c0db000e2e621d9cba918e2036c609428f992a051c1068631051e0de41e085cd07662f843628ba687830ca460943b391922e6443e8be2851f3254106863106520ecc6f58cd51e0e0a3c2bd877887670ecc1ee8f14876717341ee8cd90d8a37b21a4c283028e0d2400683290ce23cc21a4c4ab094a40da141c3b324fe051c106863106920a0c20c8c93184201dc5f78c75002e15ec0eec1dd27290a0e1a48bb10506308406d8c7e869312ac1a44283828e49fc14183b30a1210ec3908547001a472c138902b036e2ee460b8503090a143c2558c208767051c2db83490e42420c25583291e3e0f749b48f1286931c84284828325ce16e41dd800f00220d240a3862125da10bc9778d3d09e10a0e28485b9028e16dc21d801d092a4b9c1dd801100261c841d9842f050613c21d9c4fb0b7a102428284cd09f90eae0a3887e874b0c0c03b43a18b8e29b21adc72104e2051c1ad887f27aa49fc47b4397919a2faa1c4c4c504150df602b88ff207d0de600b88be86cb226427f435b913213fc1a8c97106532884191c72108d90c7e11b85b7028e23643838347065a26cc0dc8559231102ae0a388d901be16dc2c090eb0e0e10cc21480ab06ca2942055c07521d6236421d801d0ade196418f80ab11950c7e1c9838b0e3a49144674157828e) (q (ReplayFast.packedGroup 6 0x14c02180e90146041c023869b00de4b745f6824f16be1f72037c0a3020e010c009806f189a2d3c2bf824f22522092029c04301d2028c00a80472122014c34d80cd01c9014e00a9091008e037c8e792dd002a424402380df239e028c0218011271e02ac029851f029903962e182310eb64ecc34782f512b2241c06b8c34815715fc08540a38486001411c859b264a041c02180150022011c11c81f50486166c0ed816916e601ae84891cf1a6d00560838043001e00541a382390486166c002820b03fa0f5c0518c58802b0d0c0b8801501561a6a00ac06b008e005419883d2802b041c02180e5053e093c151800f20ce47ac07380150db61b442324015802a0044007838f107e19c2073c331008e01ac1e0839d189101ae0b881070086039414f80470026003c19880e720ce085c65f869b049e47ac174910d00d606ac484890512063e1c16c86351e7101ae00784af00d5039e1988171020e010c072829f0026003c073935d042e32fc34d824f05d206042578d00830331240d5890512060b641bd8f3482e30394023800f0686037c3e8935d165903961a1800f008e039406f906726ba039e19880470eb50396023800f01ca4d741049067088a0e8c2a9855f0b46167c14684af0ce90396055869b008e041c03d821701ca2fb415b8a0d133e1d6a072c0ab0d36011c083807b042e028c1278295043e29e407285bf210a25d2072c5c30b8902ae8b281068147041c0238043002a0044007883f216e039c0c085d901ca2bf405580a30dba07540ca807300f6180c1988171141613a41e085c30eb60f2475684cb08d9039e07380150022003c41f8107008e010c0f6827500f64a6421941ed820e011c02182430472166c0fa932500e5039e85b80150022003c41f8107008e010c07385d901ca2bf405186dd03aa0e14039807b10ea07b415585d30afe234a0f6c0150026003c0f68b33040e2b5a073c34d002a0044007883f216e185c08380470026039c145837503b608c43ad93b305fe0bd448385c500be0e145998c27147630d2145c04705560c54145806f05fe10c480b87e281cf1a6c083804700262fb4066824f21222ccc07387dc830342dc00a8011001e20fc083804708be0d0c198869b08c62fb40c0824f0ce229e20c0c45f0d36011c00a8011001e20fc1a1833102e242dc30b84e90782118c06684cb032a06040c5845d23d6111c236c3750ecd118e3ad9177062911761a1906708b9117e023804308c6065422f843288c7041c0238043054609d4167445f820e011c03d82cf859e267222ec3310cc21d6a222d35d1b3907f639782430472166c023804307ae32da083c0bd03fa00142318cbf1aa616a400b811b12f61ccc08481ad217e111422f85510376041c276841b0fb6117222fc017017a07f40028cbf217e11146a985a9068e4e8c22f445d92ee1172125c28703b6456460841fd88c602f40238243047a07f486b82870faa128c62f83a283fb02f411e824300da00541a38d0b03fa4ed4230824b1661118e09090b708c3106c0838d52877f10c47cc414d82422aec291410788c6118405e80170d7206b44e587170652041c4e284ef0ce2270c4e481130b5e053402f890b22be0a1c4e0844f1f31041e4e58717002e06b4230806d020e132441083bd077e1d4c4e084e31726242a231c9cb0e2e118400b81ad07820d1c35c846308da25ec1c9890f039e043c7e9921d0006338c22e446d96f6118e4e58463002e1ae433892ff045d118e00b86b908c619c4296822f8dea08ba231c5290a2e25ec0be89c688c313b44e54329865202f222fc0171379117600b89c4888b1c6c4e444379822076a20dc0171399081e2af8557040e2d72208c83b22910a8600b82a11de1102667f8e171f8e1d2c74c440380061d0418182f71bf1026e60a809b1e2e100c1fb8f1a880b12cc92d4403880a100a1e1c5830785101604d8c150b063c5c1f083c31e11100e04d8ef91e2e0fb460a43fb8b0247ea1fcc5890d31026e04d8f1f095e12ac23d83fb17060fe21fdc09b1e3e12ac1fd409b9e3e100c04d8d4e880710142c08402880b3c6c5758589080737b417e91f91d8d10060ed800d06e90fee15488f687f33be46f68d4f171e0bf4763865b010243b4528831304d21f149bc85e0864b166426842799b4e09e4192428d8d9a0a321ebc57f01b10f5609092d5005d05662948158879b291c276861687830f04621436186c24c921e0c3c11f3e424c7c983dd1f1a0f0e2cc80d887830fd47c943af84520eae7cc88e70756006c9ae820d0b360ebc1d9c58301b10ebe00b83af17b60c4c61e43af87d23e221d5c229005e0ebc2c183aa875f08a423d802f00260eec1d5cbd1020a01a2114c59b03b50446693811104510e862cd80d8873b0fb47c4437b80d20f5c1f08f8924fe3e821bcc1810316072a1b6c041190900fe01f803d26bd019e28b806682d315742aa80d881eb05a407a4365a1ca0dea1b1c37b01b10d868e885c286b7432c78f43598ab601da1a8c29301790d268e08b42867f006c887431f819a4a7218dc30500ed0c0618b88dc85bf2f941fa8e4885ab1c7c3f242cf8afe090a164c5832686454c2dd42999132170a004c7dd204a408c9e48d1f007218fc8e185b50ee21ffc7c5900f082a0024276901b203e1dcc39c8c7f053200a40b58a0500ed0a66812857b0c7e) (ReplayFast.packedGroup 6 0x5a4071929c818f41941d5409f8b86006600c80050b360f5c0ed809f2366257c0b4880922ae04d400d850708760074177834d04b1027e00280bd00321c7489685830c96001404f4019800a080400c871d0c960ce41d48425017a23da00cc2010c82187c0ed92c908460dec06f4011870e4692007c00f2302003c304800f0c0a00441a6800f000a28fc1914011801e0d340028a0710a610ec00e8587084a1c841918a45080e102c03684210a822c040a8889504c2004400c83bb05e6051c24a90490ccd01ee22990988047125426582f6801f003c9cc8023001e07642a19159069a0a1c8b284ab22b9008e007834d22b20554143400f801e008c03d8611018e27f41a940c7801e0d342c2844500461ee403d86110842105c93a801d11e227f42a185410ce24b146088347036e06e40dd87030e0a0ee442d908f065a3c840fd802b04aa0e3c2fe40238046003400786e3216e0d34222858522aa06dc06391f922220dc44c840c78aea0d34222801d0cd2035496e4023965e003e0118587084a00342108417168e35843098b79280241cc5d080c7219a0eec007801301e604340b483da821b0f2c37993b502a103ce1a990e723b64bcc16684f10e0611dc2248692818f008c0068b47084a031c011800d168e0e4c1a680230b0e00345a38b790c2605a4212820d121e08f4136882f0812473c2778394818f075c1a984ad033501e61b784630dd9008e1a3807b00f204e406380f30046237c086402381e6008c03d871f216e14ac376812108c64b5400140f380f21a1c03d846701e61c7c3698c8f13e103ce03d80f300f204e41c981d7071a48948398ead08ce4b72079c07b003a03cc3ee410d9322243c1bf81d702ee489404a819c81e715fc46f82c510761c7c295812a818f01e48f882c5031901e6011807b09e214cc01184df09e201ec03c93db06a608bc3db896e80f30d3401184f100f608dc22382c504fe146c1ae40238a4a01ec00e802320e62e84079811d268e14cc1a3838d072610ac277810d02ba075c87381190236491425d87010e0a031c42c8b3d00f218bc1b340f380f6008c5d0811d003a03cc83983d7121e2642079c525069a075c8738353023602540cf815b068e1c0c57080f2823b01ec011907307ae2e845f884ef023a4b3c45d411d97e213bc29281fd00364baa011c11d004606bc369811d0e3e00741a38b210c1642dc1c5800d08ce45540db821d05c6180496e41af8a4e11ec08e90b705661d3c280850b0d4a003430581af08d61a9435585d5069a08340ef846308c911ae0068527216e23fc9ed805703f911969da82611bce3b9c42f831288c70dc4355890e83471ae40d1445f870219120cdc53103362d449ff445d866e26b2135c19104d5111e12d88de888b00140708410888700945b14401853e146a1e7d0251a3e391c460900e877f4e9c4e4433f89960cfc93143a7802a4702141c0bd05050e7646c902b04910dee002834c8013391c004809a86eb408c04d8e7b03963aea1aac6350687005c4e4430986f2131217bc3c70792157c19f42c58b320f5a146c59707ad0a2e6699064848f16143d286128437026c14f80bc83ab0efc72341cb8b9e2af410d87fc8363076c60885970b2a09f20c4c287069905fe11b88ca8183295c04ac0c1012a13c2060c0c1015e015a060c191032605fc9234095815e02540528056812b1f540c8819302fe062402191c10362075404a81cb050e0304123870c8363010c8e090b7015e06440bf828b0ebe06c41bf91811ffa2904184428b808647046824275906a3192139c29d03220a7a138c5550775099e01581f7113508ce23f90cd04650936261841083ff003c0ff42418af609020eac1b903a905660eb8158846312ac200421f80660b12103c04104e1009e013846a840300341aa406789de019a0fecd030981056e0ad854a83db10c47c441e58b021a0a0eac1c50cb906be0688a1c835713744df4165888605920d0c93716dd0606458860680d301dc03282f700d105c667b843119710536262803710ad020e04180e8820f1b040d0827312f503ae1f98c1c81cf0e3485b838a81cb15ec81240b79cf23ae41e7900c815708043b8406f87821234017405386060bfc0f2403784d20054023804300de02ac02982a301ca29a40738037016e03aa073c047002a010c029806f01ca02ac134801301ce083411b8005107631340d8847b17bd03ae4868bde81cf0d3403740e5802a011c4b840b7841a0d3201bc06f00a6342c02182a3008e00da029c05300dd02ae037804717e6005402387d5015630440ed88548157010c151881b053e01bc00890b7070e1b4436d8121069a19a433581af131a0e9c126827c80df039405b8239008602ac009801116d60ba462681f500dd039605b82430472166c00a81db019902de0728043015600540238013001e170c4af80df189a4d7484880e68157011c07280b70155039e93088f6816f03942bf80b723f50396023801513e1033677284311be902de002824281470d34125823c80df15945b94053808e2fca00ac04700a6041c5f9804300a6005408380470022003c151843314d2065414f82a300de2dac12780a3031a344411b89b2814703ac688406f909610cc1c782670a421b5436f80b680a7028c08380470086004c029806f12be02ac626406f80de1924304810680df))))) (q (q (q (ReplayFast.packedGroup 6 0x2ada0fdc0c30b3204f60ec89628187029c03680bd027a08f49ea80c30892107c0fd80a7027a02f411e93d5018601b42248419031a205400b843b13924fbc52483ef048602f411e81a5050e26a43ea821d144904f60538d53002e10ec4e4806d017a2e4c96e8c6b0126109422793ef028e4e0409e813f1f2e40bc18e828683f710ec23441e7907202f20aec24f070a05743b4886b1745078e0638e4683bf003c1b041cd83ce31320d5cbe7035639320e5c4df07810596036809a828f0024019804724ea051c2568348828f49d455b834d028e059411e4147a4ea406c1e1814718fd070e468901e83130a64938416582ca0d340c44165838612cc2a181b90942150438184d7239e062411b927502c9070e93a809b074e2d0a0c4d275156d002601981170396062493a901b008e12b40e192750012064495f81d4801349fc2569275008e428c00441c3839a49fc25681210322070a0e6c1cd0313077c26e818924ea07943464189a4ea07940c4809b001e1924685943c83bf078c0f281de83c7079493a800f031219240f1809a83cb160c1d041e39a16445a0efc2431359072e08b80330396078c0ef819b07ee026c324823d27de26aa0efd27509ba066c00781de83c7066c93a902283bf1a3411d89ac83af15cc72241cb8066073425681cb033649d486690250136002411d835106e9072e0e581cda4ea406a0e5c19b095a048406081c3801e1f5400441a38cee07520cdc19b0346070c2b180e9039649fc9ef810a839749fc41441c385ca064439b81d4834708e40cdd27f01a2066c80d419f98b20e4a0cdc34d0136227c1e180d1050e001400e927f0b0613fc0b484b30cfe20a446b414787c240020a1c5832695045e1068033170617d44be40a5806e287a019c0a51c4600cc17f82f51fd23eb47a38581050902967be81a3006702948b78147014a026c08b80331492003c7be8bed052a3eb417f8e22806700cc08b8fe50136066c1068d07054a388c92c87710f1a0b4c06b8c5a8067029471181171fca026c0a381431492066c1068fe70ae60a9462d803305a1066e0cd809a822f388c08b8fad033e0bfc7be419f822e3eb4711819f060a36420cfc0a5033e045c1518fad0182029401b8e2305f24a1c7a341179c46067c0528117086610b414f929716d63d1c17e8fe91036364208bce23033e3f9c0a38117038626a47a38fe9031a0bf43ea8d90838702941498ea31fca026c0e58e72833f003c08bc243022e042a0cdc9ab044e388a0a3cc5b1fb20f841f18fe31fca031c7f4412d93a2241a08bd1650149034e194809a814b029404d80bd01a6067c7f340a5813602f40968005276a026c05e8e23022e3f9c2bd8c5b028e1dc43ff801703363a8c55286b90eda1fec07480a512f6070c20e8fe1145643c47d6834f0721070e7f480c70881045e04d81170b3602f40029324833704b404d80bd000a066c2bf8b790a5606ba0cdc12d116a10b40b492a4828f087c2bd8fe9088a3f9a096c117013602f40fa823720ca3df208bc09b017a083403680171ce604b47118147054a47ac15d81bb038a03240cd800f01a2433c62d804b0066045c2c9910d1fb1066e711809b1efa0c0c6c8801503360bd47a34147813602f40968147000a4ed20d1c0d11fd1051e0a38210825b026c05e80d31fce03ee007823a81a7179c04d8fe50c920d52067c2dd0386026204ac5410a861c0c2484093802e2702039c47b02422aec9da803700e60734067852d01f501ce23d8121216e1d5488b8717276a078c55d80372382044c30d882d012650cc8479091001e0254039827123910046089847b0d364ed40d18755222e007c4998359005e003c1a380d30022077a069d0b7005a1c8c0898373000609f43439433025a20b406994428367473c96e41a38226066623d81a281f742dc3aa811308f6068c234847b276a00dc0eb80fb070a077c55d91c1254e439c0cc870300ca0b6404981b3001e10bc20791c883c700dc92f41df93aa24644f941b187da0f020d7d20f057d067e0078242833b0f0401784811f39066e07e8a1f029617a20bfc0c12805056e03b830517dd055600782a282a3239c17280cc828f034411c41398aca195c32d92de81e74b1452880f2826b15042a18703285904ae00280d1018e037c1488972823b19bc16e865706d103460b4811d01a2160406c859518220794691934b001e031c38f91a50a8a0d1c0dc923d001a50c208ec37b04990446088802e81e733bc83240c781e6111400280c7003a0ad41188433085201d40b4812b082604742618148825703cc00280c7003a0ad441d82970b0204ac38f8410823b03cc0028410807f00fc69840f3846203ca086c979058623f2085c69b013503ce2c085c306f6042a071cbc105fa309a063c0c708760fea063c0f30876038c00785810362034406384330142025c08691a9023a44a4131411d81a205fa086c43b082103ce8ac808881c712ac8bb40c7a2b243a204fc09f0462310404f83c107b20f0c61f409f988230f41e882a9187d01460288308809315fc2cd83b301ea038c9ea86f317da0124149841d0de1012604f80e303ea03d45f693d50de601fc316823703c603cc02480c704cd03ce90591bd0865038e07a91cf013e08dc94780e3070e42444158687003220ec5a788e7003e139c3a384bf22ca1d42071c2a3053a) (ReplayFast.packedGroup 6 0xf9462840ff8072315c0688c3b01fe04ae1818002807300e46278991072a0c7462b4039830a313c095899100720a8a0c2c21d006a313c0958991007231541aa8c0c82df08744d540398c4a00e2095c991189e04ac62a8153a60200e2095cc01189e09ec2e78c57025600d42bb86330bde20143ba939524ea000a095c9e7181903fe5ee80470b060bd46128c570cb603f425b81530ce9039600c821c81a7031c14840b7819a420a037c965066627a2029c47b14f501060cb822e80770fdc01ac035043a3f1c01d8fd50392264201dc03b0bce08746298e1b1de20a842c889c908b60a8c2e684191f7d00ee4c58c52807303340e4403581263bc2000c039006a000410e80cd031e40ac46c822312fa09242cd8205062e2d0a01cc041006b00ec01c821d019a063c01a80d101ca04aa01dc0350002087406982690066078c189803901a2031c029806e807300d40008842806b000406980cd054600ec108821d0072031c0698033008600d40008269016e20143ba804f1c8212a41a440b78002034c13480cd0c62259c2f881c3083a403a01dc0cd043a06fc01cc211019a229c10880330072107406982690c6200ec4b388050eea013c71f403ba0160fb46384039842200cc01a901507da31e201ac035028e0874066818f006a00cc08b8039007602dc072c9eb033500ee000821d01a2210a01ac5090002087406680d304d218c401d803501ca03440e18335062632844988e4481cb02dc28480e5043900d6284821d006a039606393de806b00d405bc001156d00d601d85090002087406680d304d218c406881c3016e0c4c7228be3006a24c205bc509043a034401c804308f6120c80980ff231100ee01d80410136089463f4041843a0344111403b843a088c0688e468073033406982a300030874020812b1c8e0874020812b049a033406982690076039408b8b590ee61ce401c80b702de331c0004039808208740958039203d01060c280cd008231f410e80cd07da40640dfc0c7204901060c2821b01a6026c1498039043a18c40df8041180a0fb475980c71d750106020821d01a609a431885cf12a2116c2448212837f31e40df8eb4843706141d881e3843a078c71f4185807206149ef41bf8b9e116a0c2c1170066034c149821d018e106405b8e4701a609a4066863101ca4e543b887ff037e409205bc00900ed00e601c824101a600e404d8293043615f40c2821f0eda1dc43fd87ff083a15f41d880cd01a6063c1348631037e4eac45780b6830b061410e821398ee031c63f41858072026c10d8213019a18c426e825b18fa2f1c004841d076231c40c286c917ee1274530425b8072108c1f680328483108c01940398436084c10e80cd01a609a4318824d025600ec01c80e50066045c00481e91b5a1dc43ff909d082a368210dc213043a03340c78d3300120ec4120825b0256086c216929706ae0d340ea421b819a063c10d4241842634cc00480cd1c8a034c149841d1bb20ec406680d3031e09a431882631c6d084e06680d3031e09a431882130526026c211841d006609047228e371bb2098e3be82a516fe3a1447a4241843a090463f80d10606027a120c0330afa08740698269019a18c410f87710ffe06fc81280c7114d084e10e812b019a18c41098033022e10541e74213843a04ac01d8e468387070c7e541bfa13a0904758416d837e31a201dc21d0256001401d83b104b60334126807718fe409407a83ed12be3a1480d8e7b0426086423d8487067e404a01dc3b104b60334318824d043a16a4002812b18fe18fc81280f507da3a1480d80df1cf60cbc109816d0d8a26b43b687710866153c2e585c90eee1ffc53492070be23f2c35e803a83af15dc0eb4261819a42b212dc0cd0739066e13c894a8257001404d80bd0b020334151828501a200140638291019a23640958973033606d212ac00f0865093612a8d17049a031c68f424d849a0ec44054255849a0fb45d5424d9a3e051c64f8cb104aa034412642559a36095468b83f7175509560a38cb11a0e327c68f84ab0b1247e417e8ce6849b0c0c678424b8126026a118c0cd0c950876066864881c303340c740c3801e0b5407090a30186004c32d82db13360bb2070c0e125b908060108798819b03349ef825b0402108496e40cd8c12181410e800f0486033210ec00f000a031c05e821d24fe239a10ec005017a080447b41bf837e319c1ef8c7a840308740028200843b0b1430280cc8403080400785a084030b1498341c98b0e1094007899d10c226ac0e484550ad1072635d8906819b003c390860921ce243c1c98afb10e5030e00780cd00d2072420186e30ce2033400781c9080601a425580c30dc61084229854325fe06dc1c790f521d9033693a85871602080421080c3001e411410e9173052a03341218a4b0d35087600785f68403077c061c587001e030c12d8b01018e01a20fdc1c90805030e00780c303f649d482241fb8186227c5038853087600748b792750cce0b0456540c3801e01a40e48403018612c400781c9080601a414d80c283930724017830505f637da061c00f00d21b8c33840a7997636aa049d0d701d210ec00b80a7017a01b44e48d530186092c0fd8b930126113c100874504f208461d881468403030c05380170876272403681fb1726024c22780bd0496031c0ea808705ca)) (q (ReplayFast.packedGroup 6 0x4b741eb828d0b360c9a058c07b001e3cfc0ea81b50dc6219a051c0c3017d01ee03d8095819a077a03dc09500f62b2204ac07b0162003c0a981d480f7028c30880cd0b0a19bc41d86570ce20254058800f0a4a0d4c2a19065036e01ec08e8f7102a632d204ac0b1001e19c429280948163039405882ed0abe4f94066800f07ae040411d8337066226b41e082cd1735040607280b105da157c00793e507ae155c17480cd133a17dc57882050ed20452058c0cd001e0b3c058801b01ca08242ae90b101fa0cc466f800f04be0674462810c8163003c080801b002603948588123026a02c40a9843509aa0f2411c818902d9048e00d80210026039485885d7082e048c30782b51a2102c607e800f00260394858813502a6428c4f2842104f212f432d8239016225341e2825a8247003c09180b0826b06340078135058a0f4a09ac0e50662048e0078238822b03340078243029a2bec1e082cd11cd039600780e50e3e1d8c2fd8271024606e412f832a81cb03940f98353022a149409a818d001e054c2508086826b12e40e884bc822b0d4c00781150246003c09a86a9149e27e484791e105c611da09ac00f08ea08cc0864123801e15049578525022b1464210812107fe0094847810c81cb0f5c0b4800f0b360a3419581b901ca033441d81c50b3a170c1628133088a051409a85250842055c26f812108860f02086cb63039503960668763116d02fe066915c8147003c05884450bed025e01b812280cf2824052405da7020bc46ab4019889a29e400a81ff143d00161a68067012e0b0c16389ab019a1924033809705860b1c4d5801900ba03344af914913061134002805d00ce025c16189ad09ea0c4427089a6812f07e404b8263017e006405140bf84c64604033810d017e025c02e80e904fa0394087c4ed0781039613180cd000a117a04bc21d0495019e0df824b019a21fc10889d680bb092c8c0824b01ca045403382c304960174066887f0422260202ec11500ce0b0c4f0811500ce0dbc15d834d021e060404b88210ea6138402e410f8586043c4e9833d062242440a884dd05ae1e544108695044e0c1a087c33d0cf6043c0a8882126fa1a4426e820304ad05463a9805d09ba080c10b405d858601744ad410f867a060404b881710321e5c3c9923723d207ac10782d7066e0c2c084806909c2054204bc1810e2e0cf404b40678496019c08780e50335043e125811500ce05f40e4833b021e018c2d9908682fb03940cb4067817e04540e4833d0e2e019c0be810f039e48740c0417d85e6045204bc4e1244d019e08a82f3022a0cf40e4817d069a0f540338096839304340e441158496045405e8979216e0e148c0838e842311440004115935a092c1a6811501ca26bc38b816b019a21fc4a5802d15f6043c90e802f134e005417b854b098a084427784d4822b092c0b5827b022a039411a41058eb204142f442f7802a1f6217aca7100650bce07482c312b503ce57d834d12b2170c0798c4484b303040a6400586f6001207cc3e91f69001693f82f3095210cc1798169000a49fc06f859b0086015c0579403250e131407c825904110bce8c0812085e332a404d4207822a000a01fc36d040e00fa132c2f91ab9080657b8c82821708bc13282a08107020c085412d81060802079c0830259007600e80f280e7020c039410d81060432008c0830021033e04180ce84d7020c13542dd8106100216cc08306f90a0e0418282848f00741234267803a099a16ac083077d0b4604183588253020c09442cd81060f320e0c01d03810b06041851a857f020c96342bd8106249213bc01d04ed03c604180f081ab007406a41bd810606f2016c08300590aee04189b8856b00742ff42b3803a1ed2150c0830e45015e0418056853700743634299803a19fa14bc0830aa106060418180852b020c499429181061d5204cc08301310a1e04188fe850b00744a4427f8106242a13ec0830ad109ee0418a2c84e300745904259803a0962136c0832769098e04187a684b7007444e424d8106434a125c0830d3509060418750830f020c0c3423f810650ca117c0832529088e04191168437007444242138106475a108c01d10d100ae00e802a83f3020c48341e38106246a0ecc01d0add072604188fa837f020c48841a5810624ba0cdc08311f1065e0418940831f020c49e41858106245a076c083127d03a604188ee817f020c49340a3810624a204bc0831245007600e8083a436020a049c90f08c61bba041d159155603a486f870103b2025c86b80a301060d1c04b8441050e1f5418b80930459020e07680bf012e003c04181a52456092c21d8993251a174c2ae836905e20a7448790471391028e051809681d303a40c28093084627c20c2c09701a207e20a8c0c7078104f6249833e814305441154097812e02842d2813c8143028404b824303ca024c47b40a1a2ca025c0ec81a52182174c74280bd15f6158204bc0a1012e11ec9158e8b065613c440f40a181d2459412580a1084a0af411f833114210286049916503b210ec11c80830662170c3934097831e061411f80e90142025c1a087e106621c0c4454185842e092c21d818501d2063c11f89ab22ca1f240cb842509563ea43198fa6832f27740c7c43b0472170a0c2c239042e269207fcb9b08b900e65ee80ff189600e46278c57018e) (ReplayFast.packedGroup 6 0x76c04a81e5126a059c0fa82a5046e0834080809f01ae3ea40dc82d30c72068a0dec2ed0cee0eba0d1c1a3010d06e604f878b0ede087c9bf410183ea419205ec00f0486040405e81af835e03ae4f880eb01e6042600689fc81d7026c0d7810901d6198a0d7c1af01a2026c07a83c31a2506be0d78971036b160c0bb41af8032031c47341a9863a1b0a0d2c43f162e4bb20ced02f18d9000600082d480230004008410b8002042a0cdc00107f501ce0008072819f000406741978002280a0c9c0011355063e00082dc831300044ce418780020d520c2c0011391060e00082d083030004160417d80020b220bbc00123f505d600082bc82df00040de416d80022e320b3c00110750596000829082c70004136415780023ff20a9c001049905460008240828b0004117413780024f1209ac00103c504a600089de823700044fd41198002063a076c001030902ee00080ec815302a409087d501a212dc0c640a9a1b2046c08c84b5096e03043ea800f24760d1c382834d01520a8c1c2825104e64a5c05d40a9800203044b880a9038209b208ac09b1e5e0fc479440d58002035206fc63301bd04261fa83f11831040e22b82a3020625ec1c0810910f6048407c890e8213106c23186ea820f03141334103854642dc0bb837e81f3000407c90b70a5e1c7c006894f00f60084369860b09de0d8c3ef826d13e103e682f800f022a1c7c293810681e703cc07acf05026a3082079c6c31842026c1ee83c31e2503c6000834d01c221843368049042d038600080f281670004150830f048102660008099040e0a82058c0b3051d015e02b807f80fe051c1d880190faa1f7203fc7d5003218340578a048033038404a927f00fe006408184328033031c93f801901ea064409084c509de498200cc7cd003200b600085c2803301fc0578001018e02543788019052201fc00a802d01623ff44c240b1800208bc2d4810904720cbc12c82230e2e03c40ba823e8033025406386f100fe0a7493f824f003208e48f580c104b203e44ff8b43000202c422880ec81f3000437881c3025203e401c401980020a7412780c714123ff400c407f8002005c04a80c7068601fc02b826b05b242dc0c9841b0386115413f407f812a49fc2198a69000249fc216806d017a0054136813701fa2d9403f8266826f000493f8433085a0054063813705ba3ff482241378952059c2cc832514aa060c29e839a821b3bd4032c2f900c903860868c2101c204d478240e1984249fc0708f2e821b49d406389f0820729a415140df983e037c09a8f03021a3c9c93f8102826b0fa404d40df81be3cb40708c1e81bf037c0688f30821b0fcc04d41039e5a03861fa809a81bf3b8c6ac83031be5034e1d28e5a819b20f43ea83a2816f0fbc01a40a1842a0882000c721016e038410e81690e42000406682610462001430f83b308de0e0c47b406383f2018c074408b9a3200e2038c03907e60fa47d740018116000410e810301be166c0ed80a08003038457d809f0206037c07080050c4601c410e80d3054a18c48968571021a3824112821f0ee21e3416980dd0001043605e800517da0a4c1278018820704341db821d02061c841b1410d826e04d407080df021a040c1248e8511ed04de973888c826b03840f3800480330064822412d8182152c109409f813e3102055c573015607a204fcc49025a30f40a98c47013e311431982430cda05ba096cc49013e31141f38c40824f0b9c7944011802208ba091c0c1207d04760668466813f034404f40498b020122086c0cd11b1007e00f80048207033481540f189ca1f6a061c5ed189102fe159825c81530a5c05e40a39322108c18e86f081170dec10e4083995e3d8a00ec0bf011609a4051807b001e020c2c280c713fa19c423d84ef0c8606cc00e40838106028c01080cd0152026c14582948153028c0078f988107028c010807b001e020c8f59219239e13bc57d80a8810703340518082817f0334007820d026d022e0668b2f019a237c051807b001e021c0ea808b0fb9028e04a80cd01464c9c22a81868147054c0614021814600840a9800f017e061c7c483e9189102fe06684552719028e01080a302a601ec00780c703e6304433884ef017e0f1c3ad40d5816203b42288a1a8163115422781a48147008485b815300f614ac3089155036e028c16c81210a96126409340a3a2aa06ec051800f0c220334034844d016203c447340a38e3e003c01090b702a601ec2c286e30dc21b342a381b9210a18440fd865b01aa17ec16d810d01462d9c10d81af02050456007904481cb196c36680d481631b9c1ab800d13dd008601085870afe155c2a980b1001e4b7443a82ca804302c4010811500f603340078087011603944ce8afa822b1b8c0f94107889a142c0d486ec8043008408385870afe04040668ba120e602c408a82ed00360f2c96e4115820e161c2bf800f10ea4b72083c11500f6041c5808842820f04040668ba10162418c5bc836b001e21d446f92dc80430404058852b023a1a9435582ef169e00848a78107216e0a1a08ecac7022b0404058807b019a196c2ba81f301aa028c2558165021b07cc2fd90b70dae043406685750b0a091c13b81630259043603d865b094e49a2080c60f019a003c4ce886101e5039600780c3058a4e92061c00f13b902fe007906510ea))) (q (q (ReplayFast.packedGroup 6 0x3c0c7835701ce0bac177805519a6006c886874309e200340ac8c5881432b2404a80a3008a414415580ad07de028423d8bfd1a1d02b605680a181420c4a056c47b17fa2e5a051c0451e0a003c49a8c65043e1db43bb822500fe055c0b481671cee012c0c7835701ce0bac1868055054a07ba03fcc651fee0fd40194045803a01140568935012a00fc0f487730f5e028c53d4045815a0114473807f01763384074407f926a00fc04a807f03d102b6106802d0cd9011600e81f1074a239c02282251f1202b467b40a3814610ca03fcc0f18c62e943b8878d0ee61ce404a8033085a436c13781a1030a300c1698b6b00fd02b610c831507de26643d080ad1f4d02ee86a896c815b199409e40a388f610b427c8a7107d22e5a04ec2ff0255000e00183051985000e1328002810b046407680bb010a04d202fc9e1037e256c04e8129001a278c38c8a5b00be16bc9a8409d92b6027408989d8813b256c4f0809d065e028c19781bf03a604a400689e30e3216bc276805f098e115441189d313b647c41de83fd27e9028e0df81d3025200344f1871909de276c2d7805f104502764f081bf12b6074c094800d13c61c6404e84ef13b616bc02f8a5b104502764f0895b14b6043a04cc0d11551024e27a8019089900863b290b1004100be1e08019005d01fe15292968027004c0394047801a1182009c01301a2066a009c58302ee05a40b383c300fe011c2c1800f012604ec17782eb1056004c1dd84bd084614bc29882a3033e0152049c00f078601fc023813b00fe011c0998b6b25ce108c20c888280ff06d40398001018e011c2c1800f053e0a8c1e183b302ce003403f836306be0d940af838e80ff003c29d853f12861a7c0034073801a11840d7404783ca011c1e18583167649fc93a816905320034230809512ae3ca2023c1b502ce01ac2c183b30b2e003c2028047068e236c14d406b801e2d3c12c8b6a80af015c17f8e2b07da2fba02bc03907da3ed200cc019035e01ac230401980c2015c00c824280af01cc007807f14d2015c2194073835e12b493f8d0b00e5015e0608057024101fe007807f05450076006801c80e705440398144807700ec01c405b86363962015c00d00f202641c7839306ae02b404e82e520a20d1c18c82e1005617a408580930a8606ec07a81150786016a04cc079015e00348288b23030203ca049c00101e901e61a68347062e034411e406385fa30c2030c07901c201840314079869a2bec04f407785fa30b203ac1ed1c5501261f783f7198101160698fa880432bfc18d8fcc803f19ac3348252802305ec17a400d8e3e42dc006852b27b645540dd8021085210cc03a801109de007c964894f1aa203c422591cf008a12fc03b801b24c608f2022c07f0865007e9ed801109de00342958021086610a403a801f22aa06dc38f84970da21034022843d146e103c1424045801a4f6c06392dc8023003429580210852007c8aa81bb036e4f6c38f90b7008a46b40088049018e1b4496e84cb099e10340d28344809346b4219842900ea1ba4964894f1aa21a942b382b90b5a07640a8858b009201e411c802c802342dc090800d0a560084219842900ea45540dd93db0e3e0044964814f1aa21d1c239844a80234f6c022852b216e0484006801f018e020404980991a0a00440d740998242044426592dc81270cbc1d6407984d20d341068bde808b13c49ed4021803e184408e80bc803f45540dd81b727b614ac006871f216e007c27780790042184402280930d56442c88886ed01ca032a049c371012a0a0c0d980fa80f34f6c295800d08661bc406380a3001a14ac219801f029210a403a871f0dde21448aa81bb166e112c35393db09de469418f90b7053a024a00fc52b0e3e42dc09080990006007c59b86f1234a177402e8136803f182c308807906e2118c00f81390ce5026685b92d480ef149c38f88e5271212fc1cf81fc808b15fc0b64023812a061431d80de803f1614010862d0d65005e96e80c726510006000809b0762000408b8419084a005c00f8023095612b481181d706b6403c723902503ba01da011c0450776007c00084250b124dc41d88001028e1064211819702c2201c972401f8b0600b40c4801f015e031c2c1927f0002050c0b3884305262094085401f801a1182000c0950832007c01181630de60002011c0cf0351007e18e80cf0d8602bc00f800d0832059404c816f0242033c07c8423084a035c1fa80d500461c9206ac0cf07b50266057800d01f21064379815100fe026200fc423001a033c07c8419084a12ac27781a902ca035409786f3084e007c79040d581ae18ec0ba84510235033e07c84190846011421280c70b06040437880af02fa0f0c0f280d512fe033c50040f9808a03e414980af063a05c493f8583001a0e3c0f28d0d021603ca0b2c0d50de605920b8c171063a1b0c07c80af00fe042a0b8c171047a106418e86f327aa0f6a0b8c425063a1b0c479873f032503e6080831d01f1040604a841902fa000207cc095030a109447986c281af40d401a86bf2071025600b81ae80d342dc054806880d742dc842806981f20482028c0950b36076c0f2816902ce08dc02881f502c601ac02ac1cd053d014600b809502ce08dc02882eb037a2dac9ac4051846e059c2cd81db130601a40b880d70416015402840d78b36) (ReplayFast.packedGroup 6 0x6400783ed07d2406a007c009005602a40118003001e3fdc11b80191e0a0afc0124009801e008c01580a9003200246498ff907d2324c1f6901a801300ac1068023003202a40938015001231945d8821908f6497c13a4009841a0254011802b003202a4016875d00123fc2016c02304a900ae011800500560344026402b8006001401986fb07d2029a011c0030762004c011801901523244818800987e60022011c0130006003c04a800516c200cc015857b0046087c3b884190ffe029c3a487808047000c009800525c22d8411e800700462c2a015c0051b79008e0098033000a0fcc0534007801e27f4058811e800700140038023005a001400183ef005500b600c80a90053213c04583ed1551008e00385a9000a008c00080290152004401d8aa88053001c011802b000a00041fb86ac8047001c007800502aa008c054810d0022061c7eb4023800e16a40aa8005045a4edc0b140078052001c01185a901522b22011c0070052008c02383eb0059008e0028048800f00a41d88007015200241fa83f119110086007829f055e0ac41bb800d033d001e01485a9001e02540038185004601740ce809b007204fc6a940078052012c2d4800708461064149843907f215dc2d4800f012a008417e805d009e01040168043176e2f345e28a4d08fa1f5c5b64021812a0834002803f00822eec6158039007a02aa003c5a9001e0a7c21c8095041a32548e187710ffe1db407782450052012c1fc85a9047a15dc007800705fa014c020802d1772010c31a909d0ca603dc5e29297069e0784186928f07be0082029c0290096013e1fc85a9047a0f8c1fb8c5f1b35001e02f8399012a083464a91c30ee21ffc3b987390b5208f40f58005009e01040168c09173e2af400385b50b92172c156868b0d120a02027c3f9007f16a411e800507c60fdc62f8f52805316a4027803f0052342c0b14029841a013c014403f803200145bb83ef19a100a604a85a90032014c875803f23861dc43ff87730f5e15dc00780290526015417e806307de0ed40208bb703322a92031c00516ee2b346d88d4280ab00fc2bb800500c60fbc02a4063800a2ddc5668db11d1d00a62d4802905fa006435b4029812a006401f91c30ee61ebc2bb80050052011c02acbbb1866123c1da4029812a006401f91c30ee61ce42d4800507de020c5bb807d00523572029c0050f35013e00c8109009700140264047800a038a021c00517920bf46174041800a30da01cc00500ee2f1a019c005034d00b60028063179500ae0028039060a0be45dd4021800a2f0c17e8c2880230194002c061000a004c9d4824280170ba459f82ea800f02d405c808c800b0184005801101a202a40078007000a4fa493b9191008e00b2008c0610022002c0078007054a00141068237004203f40158033002a1ad2015c0fd02fe071a010c935012a00fc18d8b2703d200e43b687771ce20fb402581ef02f20c34010804080230184005800f000e00149f4823d03ee004400c806723e604b40628103143e00546b3400b80c20014015800b00f6001c11c81f703ea010c3bd93e5013a0eba021c44d045629e407e8067002a01b4083403390f600640934007800e0182016c7a3060a3472003c02d08f6001c00780050066034402180fd00320e9c091810310c9010e068847b030603d2019c007000a08f44d480cd055500b6003802d015203f40078005006605fc0814033812a08341898005005a00640388032805b08340038005005a0104068831b164e05e41f68038808302540638313164d00b60038005047a26a441e401186363ed405b8038800f01840038005216e090c005807b2412058c044822a800f01840028243001601ec11c859b041a001c32d8581162607640988dfd00222d7c03380bf02c6010c090809508f60e5c17f83131dcd004604e80110362027a003c005041a02542268007045603f402780150ee604943d78052801713740638092800f11647da4005800e0d1c002800b000e47cc1ab90b10ef6006403d802d02d606440ca815d097211fc0a9806f169100b6005800721621dec00c81210a4a12e2002c007068e002c00390210cee1dec00c80050c06062c01640058abe0814002895f01fd00b600580070cee157c1c48238800f01840058019000e42dc0ca802d19a607d411c831900820de459180c919ea0ada016c00b000e06541068095003200b4054804102c64ab45ef40418152006407e806b1166025a016c00b000e062c098801900f608e46fe83210082002c0ca8191216e05ac04a801900f600b45918163035a4ab45a44041814a052c13940078016010400c807b05ca053403480068083002c090847b0016083404a801900f60b940a69287002a06b41cb400b801601e4030802d0015004600881451a960c0c769402d8102196c8a482428057090c030402580660fcc5ba40118176027c62e81411781002e01280450016025401585250081002e07a800b041a0894113802d1921002e02280f5004a16c414980af012a002c189847b016604145f680108017025401f8045001e24d40f4876d0eee03d4632807f0066055c73b804b068e0c340f79207054e153c0058ea6808b2ab40f883e9010d00960518045001e015405080f5005a083411b8095031e1f2c012831280ab0284022801b81ea059c0b48157005a)) (q (ReplayFast.packedGroup 4 0xa002c00500660002002c0010026001411b802d0b320364003802f1085001e00e8013000e002c016859901b20a4c01c802f007d002e009801b0545001e3bf895525c900160008013008900061218035000a000411e803d000e0fe4004c41914c1001e01e8b3506020022002c03504860074075803105460a7c005809107f208f401e8011000a473c2d2800714c2193c0cb908f14aa003c00b8084801700d4121823d007a2d4c8e780590076007414f831716d60084175800b0cbe009a00ac02b07ee0052019c013006500ee00c8cfd047900861748041001d004601d80dd01b6004200fc02100bd005e00f805e8007000c00b4043800606aa020c2a5040100fe0018b7e807b000c1a5403b80064dea01ccbed00bd00d600188a48067000c71f40318006023a017c0030f8100b600188f48057000c6f84025800637a2011c0031bdd00560018bd88023000c5cc400f849e017a004c00314ce056c02d83f702f10016001800505be00241fa8bb3090a2fa2004c003142d00160018d331c7a1214720400380c2000c1218013047208a400284310062030c03a83ed005d000e00280030012003c00980d1109e022c3b2801907da0262007c005144a00d40548010801302541068023005600640548009001e3194189847b0d9609d2007c02b0152) (q (ReplayFast.packedGroup 2 0x16001801d0546000400c823d0086063444f80088007000c00080190086004c3a24003800a000c000800700a208dc0c882bf029a05ca003c001003200dc121818d113e193c01c8293003d00160008019006608f2001c0010032008c001802500260052001c0010032008c1f2809a8003000400980050552) (ReplayFast.packedGroup 1 0xe60184006800300020064002801302ce10dc003806b0051001e04980570511)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29870 : (runProg 6 (evenMask 217) (s29870,get4 s29870 0) p29870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h58 h68 h76 h82 h88 h90 h96 h100 h102 h104 h112 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29870 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3814,(R (R Z7781 u58 58) u104 104),(R u1 Z4 1)⟩,⟨Z961,(R (R Z5733 u32 32) u96 96),Z961,Z961⟩,⟨Z1871,(R Z6782 u68 68),Z1871,Z1871⟩,⟨(R u102 Z2791 102),(R Z7225 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z244,Z4262,Z244,Z244⟩,⟨Z1088,Z6118,Z1088,Z1088⟩,⟨Z2140,(R Z6872 u68 68),Z2140,Z2140⟩,⟨(R u127 Z3057 127),(R Z7400 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4768,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1300 26),(R Z6423 u104 104),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2343 u111 111),Z6989,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3248 127),(R Z7528 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z703,Z5094,Z703,Z703⟩,⟨(R u26 Z1519 26),Z6682,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2569 113),(R Z7121 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3524,Z7647,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7830 u104 104),(R u65 Z28 65)⟩,⟨Z980,Z5854,Z980,Z980⟩,⟨(R u102 Z1967 102),(R (R (R Z6805 u58 58) u68 68) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2840 127),(R Z7248 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4470 u32 32) u96 96),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1126 u88 88),(R Z6190 u82 82),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2171,Z6897,Z2171,Z2171⟩,⟨(R u63 Z3128 63),(R Z7443 u58 58),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4853 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1381,Z6514,Z1381,Z1381⟩,⟨(R u102 Z2382 102),(R Z7026 u58 58),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7553 u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z722,(R (R Z5247 u32 32) u96 96),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6719 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7145 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3593,(R Z7681 u58 58),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z5999 u68 68),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2016,(R (R Z6822 u68 68) u104 104),Z2016,Z2016⟩,⟨Z2886,(R (R Z7274 u82 82) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4544 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1186,(R Z6294 u88 88),Z1186,Z1186⟩,⟨Z2188,Z6935,Z2188,Z2188⟩,⟨(R Z3198 u58 58),(R Z7489 u88 88),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z581,(R Z4903 u124 124),Z581,Z581⟩,⟨Z1414,(R Z6575 u104 104),Z1414,Z1414⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z7071,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3394,Z7583,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5365 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1772 36),(R Z6738 u68 68),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7172 u58 58),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3668,Z7710,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4114 u76 76) u124 124),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1071,Z6054,Z1071,Z1071⟩,⟨Z2107,(R Z6845 u68 68),Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R Z7308 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z377,Z4697,Z377,Z377⟩,⟨Z1273,(R Z6362 u88 88),Z1273,Z1273⟩,⟨(R u36 Z2250 36),(R Z6956 u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3220,(R Z7509 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R Z6631 u104 104),Z1490,Z1490⟩,⟨(R u113 Z2532 113),Z7102,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R Z7626 u58 58),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5462 u32 32) u96 96) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1827 36),(R (R Z6755 u68 68) u82 82),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2744 113),(R (R Z7201 u58 58) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,(R Z7741 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R Z7795 u58 58),(R u1 Z8 1)⟩,⟨Z967,(R (R Z5738 u32 32) u96 96),Z967,Z967⟩,⟨(R Z1896 u38 38),(R (R Z6793 u68 68) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2795 102),(R Z7229 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z261,Z4294,Z261,Z261⟩,⟨Z1092,(R Z6142 u104 104),Z1092,Z1092⟩,⟨Z2147,(R (R Z6877 u58 58) u68 68),Z2147,Z2147⟩,⟨Z3079,(R Z7406 u88 88),Z3079,Z3079⟩⟩,⟨⟨Z459,Z4781,Z459,Z459⟩,⟨(R (R u26 Z1311 26) u58 58),Z6439,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2348,Z6998,Z2348,Z2348⟩,⟨(R u127 Z3253 127),(R (R Z7532 u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z708,(R (R Z5141 u32 32) u96 96),Z708,Z708⟩,⟨Z1546,Z6694,Z1546,Z1546⟩,⟨(R u113 Z2575 113),Z7125,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3543,(R Z7651 u58 58),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7839 u58 58),(R u65 Z32 65)⟩,⟨Z984,(R Z5954 u68 68),Z984,Z984⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6809 u68 68),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2849 127),(R Z7255 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z290,Z4490,Z290,Z290⟩,⟨Z1153,(R (R Z6206 u82 82) u104 104),Z1153,Z1153⟩,⟨Z2175,(R Z6905 u82 82),Z2175,Z2175⟩,⟨(R u127 Z3153 127),(R Z7452 u58 58),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R (R Z4858 u32 32) u96 96),Z512,Z512⟩,⟨Z1390,Z6539,Z1390,Z1390⟩,⟨(R u112 Z2387 112),(R (R Z7039 u82 82) u88 88),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,(R (R Z7560 u58 58) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5263 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6723 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R Z7154 u104 104),Z2647,Z2647⟩,⟨Z3632,(R Z7687 u58 58),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4002,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1045,(R Z6011 u68 68),Z1045,Z1045⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6828 u58 58) u68 68),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7280 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4552 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1194,Z6314,Z1194,Z1194⟩,⟨Z2214,Z6941,Z2214,Z2214⟩,⟨(R Z3202 u58 58),(R Z7496 u88 88),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z589,(R Z4921 u76 76),Z589,Z589⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z6594,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z7084 u88 88),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3418,Z7592,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5370 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),(R Z6742 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2701 49),(R (R Z7181 u82 82) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3686,(R Z7716 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4146 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,Z6066,Z1076,Z1076⟩,⟨Z2112,(R Z6851 u68 68),Z2112,Z2112⟩,⟨Z2997,(R Z7331 u58 58),Z2997,Z2997⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4726,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R Z1282 u90 90),(R (R Z6375 u88 88) u104 104),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u36 Z2257 36),(R Z6970 u58 58),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3224,(R Z7513 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z669,(R (R (R Z5009 u32 32) u76 76) u96 96),Z669,Z669⟩,⟨Z1496,(R Z6642 u104 104),Z1496,Z1496⟩,⟨(R u113 Z2536 113),Z7108,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R Z7631 u58 58),Z3465,Z3465⟩⟩,⟨⟨Z887,(R (R Z5601 u32 32) u96 96),Z887,Z887⟩,⟨(R u36 Z1831 36),(R (R Z6760 u68 68) u82 82),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2768,(R (R Z7205 u82 82) u88 88),Z2768,Z2768⟩,⟨Z3741,(R (R Z7753 u58 58) u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R Z7821 u104 104),(R u65 Z20 65)⟩,⟨Z972,(R (R Z5744 u32 32) u96 96),Z972,Z972⟩,⟨(R u102 Z1905 102),(R (R Z6797 u68 68) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2799 102),(R (R Z7237 u58 58) u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4328 u32 32) u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1096,Z6162,Z1096,Z1096⟩,⟨(R Z2159 u58 58),(R (R Z6882 u58 58) u68 68),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3093 u58 58),Z7423,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z472,(R (R Z4802 u32 32) u96 96),Z472,Z472⟩,⟨Z1363,Z6470,Z1363,Z1363⟩,⟨Z2367,Z7007,Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R Z7537 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z714,(R (R (R Z5146 u32 32) u96 96) u124 124),Z714,Z714⟩,⟨(R Z1550 u96 96),(R Z6706 u58 58),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2598 49),(R Z7130 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3563,(R Z7659 u58 58),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R Z7847 u58 58),(R u1 Z37 1)⟩,⟨Z988,(R Z5970 u68 68),Z988,Z988⟩,⟨(R u102 Z1975 102),(R Z6813 u68 68),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2859,(R Z7262 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z294,(R (R Z4522 u32 32) u96 96),Z294,Z294⟩,⟨Z1168,(R Z6222 u82 82),Z1168,Z1168⟩,⟨Z2179,(R (R Z6910 u82 82) u104 104),Z2179,Z2179⟩,⟨(R u127 Z3164 127),(R Z7461 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4884,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1396 26),Z6551,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u102 Z2392 102),(R Z7043 u82 82),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3357,(R (R Z7566 u58 58) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z737 15),Z5295,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,(R (R Z6730 u58 58) u68 68),Z1712,Z1712⟩,⟨(R u36 Z2666 36),(R Z7162 u58 58),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3641,Z7694,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1052,(R Z6023 u68 68),Z1052,Z1052⟩,⟨(R u36 Z2037 36),(R Z6834 u68 68),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2912,(R (R Z7286 u58 58) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z353,Z4646,Z353,Z353⟩,⟨(R Z1204 u32 32),Z6334,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2224,(R Z6948 u88 88),Z2224,Z2224⟩,⟨Z3210,(R Z7501 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4935 u76 76) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1469,(R Z6603 u104 104),Z1469,Z1469⟩,⟨(R u49 Z2524 49),(R Z7089 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3436,(R Z7596 u58 58),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z760 15),(R Z5415 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1819 36),(R Z6746 u68 68),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2719 49),(R Z7190 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3699,Z7725,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4170,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1080,Z6082,Z1080,Z1080⟩,⟨Z2125,(R (R Z6856 u68 68) u104 104),Z2125,Z2125⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7352 u58 58),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z406,(R Z4744 u76 76),Z406,Z406⟩,⟨Z1287,(R Z6395 u88 88),Z1287,Z1287⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z6975 u104 104),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3228,(R Z7519 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z690,(R (R Z5040 u76 76) u124 124),Z690,Z690⟩,⟨(R u26 Z1505 26),(R (R Z6650 u58 58) u104 104),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2541,Z7113,Z2541,Z2541⟩,⟨Z3491,(R Z7636 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z940,(R (R Z5607 u32 32) u96 96),Z940,Z940⟩,⟨(R u36 Z1835 36),(R (R Z6765 u68 68) u88 88),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2777 u38 38),(R (R Z7212 u82 82) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3749,(R Z7762 u58 58),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R Z7825 u104 104),(R u65 Z24 65)⟩,⟨Z976,Z5820,Z976,Z976⟩,⟨(R u102 Z1957 102),(R (R Z6801 u68 68) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),(R Z7243 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z281,Z4438,Z281,Z281⟩,⟨Z1122,(R Z6174 u82 82),Z1122,Z1122⟩,⟨Z2166,Z6889,Z2166,Z2166⟩,⟨(R Z3097 u58 58),(R Z7437 u104 104),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z492,(R (R Z4838 u32 32) u96 96),Z492,Z492⟩,⟨Z1370,Z6494,Z1370,Z1370⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z7018 u104 104),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u63 Z3266 63),(R (R Z7548 u88 88) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z718,Z5205,Z718,Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6714 u68 68) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R Z7136 u58 58),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,(R (R Z7672 u58 58) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R Z7852 u58 58),(R u1 Z41 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5991 u68 68),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1998,(R (R Z6817 u58 58) u68 68),Z1998,Z1998⟩,⟨Z2875,(R Z7269 u82 82),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4536 u32 32) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1179 u88 88),Z6242,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2183,(R (R Z6916 u58 58) u82 82),Z2183,Z2183⟩,⟨Z3177,(R Z7472 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),(R Z4892 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,(R Z6566 u58 58),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7051 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3378,Z7575,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z743 79),Z5315,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1756 102),(R (R Z6734 u68 68) u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2686,Z7168,Z2686,Z2686⟩,⟨Z3656,Z7702,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1063,(R Z6034 u82 82),Z1063,Z1063⟩,⟨Z2083,(R Z6839 u68 68),Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R (R Z7291 u58 58) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z366,Z4670,Z366,Z366⟩,⟨(R u26 Z1236 26),(R Z6346 u58 58),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2240 u111 111),(R (R Z6952 u88 88) u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3215,(R (R Z7505 u88 88) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4950 u76 76) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1479,Z6619,Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R Z7093 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R Z7611 u58 58),Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5457 u32 32) u96 96),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u36 Z1823 36),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2733 113),(R (R Z7195 u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3708,(R Z7734 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4206,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1084,(R Z6099 u58 58),Z1084,Z1084⟩,⟨Z2135,(R (R Z6865 u68 68) u104 104),Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R Z7381 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4750 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1293 26),Z6410,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2326,Z6982,Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R (R Z7524 u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z695,(R (R Z5062 u32 32) u96 96),Z695,Z695⟩,⟨Z1509,(R Z6670 u58 58),Z1509,Z1509⟩,⟨(R u49 Z2547 49),(R Z7117 u58 58),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3500,(R Z7642 u58 58),Z3500,Z3500⟩⟩,⟨⟨Z950,(R (R Z5727 u32 32) u96 96),Z950,Z950⟩,⟨(R u36 Z1839 36),(R Z6776 u68 68),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u102 Z2782 102),(R Z7216 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3773,(R Z7768 u58 58),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,Z7788,(R u1 Z5 1)⟩,⟨Z964,(R (R Z5735 u32 32) u96 96),Z964,Z964⟩,⟨(R Z1892 u38 38),(R Z6783 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2792,(R (R Z7226 u58 58) u82 82),Z2792,Z2792⟩⟩,⟨⟨Z247,(R (R Z4270 u32 32) u96 96),Z247,Z247⟩,⟨Z1089,Z6122,Z1089,Z1089⟩,⟨Z2141,(R (R Z6873 u58 58) u68 68),Z2141,Z2141⟩,⟨(R u127 Z3061 127),(R Z7401 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4771,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1302 26),Z6430,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2344 u111 111),Z6990,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3249 127),(R Z7529 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z704,(R (R Z5116 u32 32) u96 96),Z704,Z704⟩,⟨Z1520,(R Z6686 u58 58),Z1520,Z1520⟩,⟨(R u113 Z2570 113),Z7122,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3536,Z7648,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R (R Z7831 u58 58) u104 104),(R u65 Z29 65)⟩,⟨Z981,(R Z5855 u124 124),Z981,Z981⟩,⟨(R u102 Z1968 102),(R Z6806 u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2841 127),(R (R Z7250 u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z287,(R (R Z4472 u32 32) u96 96),Z287,Z287⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z6194 u82 82),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2172,(R Z6900 u58 58),Z2172,Z2172⟩,⟨(R u63 Z3140 63),(R Z7446 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4854 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1382,Z6534,Z1382,Z1382⟩,⟨(R u102 Z2383 102),Z7029,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3317,(R (R Z7556 u58 58) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z723,(R (R Z5260 u32 32) u96 96),Z723,Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6720 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z7149,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3594,(R Z7684 u58 58),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3976 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R Z6002 u68 68) u104 104),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2022,(R Z6824 u68 68),Z2022,Z2022⟩,⟨Z2896,(R (R Z7275 u82 82) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4546 u32 32) u96 96) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1188,Z6298,Z1188,Z1188⟩,⟨Z2189,Z6936,Z2189,Z2189⟩,⟨(R Z3199 u58 58),(R Z7490 u88 88),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z585,(R Z4905 u76 76),Z585,Z585⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6583,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z7072,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3395,Z7585,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5366 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R Z6739 u68 68),Z1791,Z1791⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z7174 u82 82) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3670,(R Z7713 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4122,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1072,Z6058,Z1072,Z1072⟩,⟨Z2108,(R Z6846 u68 68),Z2108,Z2108⟩,⟨(R u113 Z2956 113),(R Z7311 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z378,Z4698,Z378,Z378⟩,⟨Z1274,(R Z6366 u88 88),Z1274,Z1274⟩,⟨(R u36 Z2251 36),(R Z6957 u88 88),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3221,(R Z7510 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R Z6634 u104 104),Z1491,Z1491⟩,⟨(R u113 Z2533 113),Z7104,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,Z7627,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5463 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1828 36),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2745 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3724,(R Z7749 u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R Z7798 u104 104),(R u1 Z12 1)⟩,⟨Z969,(R (R Z5740 u32 32) u96 96),Z969,Z969⟩,⟨Z1897,(R (R Z6794 u68 68) u88 88),Z1897,Z1897⟩,⟨(R u102 Z2796 102),(R (R Z7231 u82 82) u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z269 u38 38),Z4310,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1093,(R Z6143 u104 104),Z1093,Z1093⟩,⟨Z2149,(R Z6879 u68 68),Z2149,Z2149⟩,⟨Z3088,(R Z7408 u88 88),Z3088,Z3088⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4788 u32 32) u96 96),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R (R u26 Z1314 26) u58 58),Z6442,(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2354,Z6999,Z2354,Z2354⟩,⟨(R u127 Z3254 127),(R Z7534 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z709,(R (R Z5142 u32 32) u96 96),Z709,Z709⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6698 u58 58),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2593 u82 82),Z7126,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3546,(R Z7653 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7841 u58 58),(R u65 Z34 65)⟩,⟨Z985,(R Z5958 u68 68),Z985,Z985⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6810 u68 68),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z7256 u58 58) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4494,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1154,(R (R Z6207 u82 82) u104 104),Z1154,Z1154⟩,⟨Z2176,(R Z6906 u82 82),Z2176,Z2176⟩,⟨(R u127 Z3154 127),(R Z7454 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4876,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1392,(R Z6542 u104 104),Z1392,Z1392⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z7040 u82 82),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3326,(R (R Z7563 u58 58) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5265 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6724 u68 68) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2655 36),(R Z7155 u104 104),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3635,Z7688,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4006 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1046,(R Z6015 u68 68),Z1046,Z1046⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6829 u68 68),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7282 u58 58) u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z344 79),Z4622,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1195,(R Z6322 u104 104),Z1195,Z1195⟩,⟨Z2217,Z6944,Z2217,Z2217⟩,⟨(R Z3203 u58 58),(R Z7498 u88 88),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z590,(R (R (R Z4926 u32 32) u76 76) u96 96),Z590,Z590⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z6598 u58 58),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2509 49),(R Z7085 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,Z7593,Z3432,Z3432⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z5371 u32 32) u96 96) u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1814 u100 100),(R Z6743 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2705 49),(R Z7185 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3688,(R (R Z7717 u58 58) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4148 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1077,Z6070,Z1077,Z1077⟩,⟨Z2113,(R Z6853 u68 68),Z2113,Z2113⟩,⟨Z3008,(R Z7336 u104 104),Z3008,Z3008⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4733 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1283 u90 90),(R Z6382 u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2258,Z6971,Z2258,Z2258⟩,⟨Z3225,(R (R Z7515 u88 88) u104 104),Z3225,Z3225⟩⟩,⟨⟨Z671,(R (R (R (R Z5010 u32 32) u76 76) u96 96) u124 124),Z671,Z671⟩,⟨Z1497,(R Z6643 u104 104),Z1497,Z1497⟩,⟨(R u113 Z2537 113),Z7109,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,(R Z7632 u58 58),Z3467,Z3467⟩⟩,⟨⟨Z917,(R (R Z5602 u32 32) u96 96),Z917,Z917⟩,⟨(R u36 Z1832 36),(R (R Z6761 u68 68) u82 82),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2774 u38 38),(R (R Z7206 u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3742,(R Z7758 u58 58),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R (R Z7822 u58 58) u104 104),(R u65 Z21 65)⟩,⟨Z973,(R (R (R Z5745 u32 32) u96 96) u124 124),Z973,Z973⟩,⟨Z1923,(R (R Z6798 u68 68) u88 88),Z1923,Z1923⟩,⟨Z2801,(R Z7238 u82 82),Z2801,Z2801⟩⟩,⟨⟨(R Z273 u38 38),Z4422,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1110,(R Z6166 u58 58),Z1110,Z1110⟩,⟨Z2163,(R (R Z6883 u58 58) u68 68),Z2163,Z2163⟩,⟨(R Z3094 u58 58),(R Z7427 u104 104),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u26 Z475 26),Z4807,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1364,Z6474,Z1364,Z1364⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z7008 u58 58),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3261 127),(R (R Z7538 u58 58) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z715,(R (R Z5147 u32 32) u96 96),Z715,Z715⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6707 u58 58),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),Z7132,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,(R Z7668 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7849,(R u1 Z38 1)⟩,⟨Z989,(R (R Z5974 u68 68) u88 88),Z989,Z989⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6814 u68 68),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2871,(R Z7263 u82 82),Z2871,Z2871⟩⟩,⟨⟨Z300,(R (R Z4524 u32 32) u96 96),Z300,Z300⟩,⟨Z1171,(R Z6226 u82 82),Z1171,Z1171⟩,⟨Z2180,(R Z6912 u82 82),Z2180,Z2180⟩,⟨(R u127 Z3165 127),(R Z7469 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4886,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1397 26),Z6558,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u102 Z2394 102),(R (R Z7046 u82 82) u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3372,Z7567,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z739 15),Z5304,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1726 36),(R (R Z6731 u68 68) u82 82),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2667 36),Z7164,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3651,Z7695,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4030,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1053,(R (R Z6026 u58 58) u68 68),Z1053,Z1053⟩,⟨Z2040,(R Z6836 u68 68),Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R Z7287 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z356,Z4650,Z356,Z356⟩,⟨Z1205,Z6338,Z1205,Z1205⟩,⟨(R Z2236 u111 111),(R Z6949 u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3212,(R Z7502 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,Z6610,Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R Z7090 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,Z7600,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5432 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1820 36),(R (R Z6747 u58 58) u68 68),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2727 113),(R Z7191 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3701,(R Z7726 u58 58),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4186,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1081,Z6090,Z1081,Z1081⟩,⟨Z2130,(R Z6861 u68 68),Z2130,Z2130⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7355 u104 104),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4745 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1289 26),(R (R Z6398 u58 58) u88 88),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2295,Z6978,Z2295,Z2295⟩,⟨Z3229,(R Z7520 u88 88),Z3229,Z3229⟩⟩,⟨⟨Z691,(R Z5042 u76 76),Z691,Z691⟩,⟨(R u26 Z1506 26),(R (R Z6651 u58 58) u104 104),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2542 49),Z7114,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,Z7639,Z3495,Z3495⟩⟩,⟨⟨Z941,(R (R Z5660 u32 32) u96 96),Z941,Z941⟩,⟨(R u36 Z1836 36),(R Z6767 u68 68),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2778 u38 38),(R (R Z7213 u82 82) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3756,(R Z7765 u58 58),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R (R Z7826 u58 58) u104 104),(R u65 Z25 65)⟩,⟨Z977,Z5836,Z977,Z977⟩,⟨(R u102 Z1958 102),(R (R Z6802 u68 68) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2826 63),(R Z7245 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4442,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z6178 u82 82) u88 88),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2168,Z6890,Z2168,Z2168⟩,⟨Z3124,Z7440,Z3124,Z3124⟩⟩,⟨⟨Z503,Z4846,Z503,Z503⟩,⟨Z1371,Z6502,Z1371,Z1371⟩,⟨(R u112 Z2377 112),(R Z7019 u104 104),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3269 63),(R (R Z7549 u88 88) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,(R Z5206 u124 124),Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6716 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),Z7140,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3578,Z7674,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5994 u68 68),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2001,(R Z6818 u68 68),Z2001,Z2001⟩,⟨Z2878,(R Z7270 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4541 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),Z6246,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2184,Z6921,Z2184,Z2184⟩,⟨Z3185,(R (R Z7473 u58 58) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R Z562 u76 76),(R Z4896 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1408 26),(R Z6567 u58 58),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u112 Z2492 112),(R (R Z7052 u58 58) u82 82),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3380,(R Z7577 u58 58),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5316 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1762 u100 100),(R Z6735 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z7169 u58 58),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3658,Z7703,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4054 u76 76),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1064,Z6042,Z1064,Z1064⟩,⟨Z2084,(R (R Z6841 u68 68) u104 104),Z2084,Z2084⟩,⟨(R u113 Z2947 113),(R (R Z7292 u58 58) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z369,Z4674,Z369,Z369⟩,⟨(R u26 Z1241 26),(R Z6350 u88 88),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2241 u111 111),(R Z6953 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3216,(R Z7506 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1480,(R Z6626 u58 58),Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R (R Z7094 u58 58) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3454,(R Z7615 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5458 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1824 36),(R (R Z6752 u68 68) u82 82),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2738 113),(R Z7197 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3710,Z7736,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4210 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1085,(R Z6102 u82 82),Z1085,Z1085⟩,⟨Z2136,(R (R Z6866 u68 68) u104 104),Z2136,Z2136⟩,⟨(R u63 Z3025 63),(R (R Z7382 u58 58) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4753,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1294 26),Z6411,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2338,Z6983,Z2338,Z2338⟩,⟨(R u63 Z3242 63),(R Z7525 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z696,(R (R Z5077 u32 32) u96 96),Z696,Z696⟩,⟨Z1510,(R Z6671 u58 58),Z1510,Z1510⟩,⟨(R u49 Z2548 49),Z7118,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3506,Z7643,Z3506,Z3506⟩⟩,⟨⟨Z951,(R (R Z5729 u32 32) u96 96),Z951,Z951⟩,⟨(R u36 Z1842 36),(R Z6777 u68 68),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u102 Z2787 102),(R (R Z7220 u82 82) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3794,(R Z7777 u104 104),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R Z7790 u58 58),(R u1 Z6 1)⟩,⟨Z965,(R (R (R Z5736 u32 32) u96 96) u124 124),Z965,Z965⟩,⟨(R Z1893 u38 38),(R (R Z6786 u68 68) u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2793 102),(R Z7227 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z258,(R (R Z4272 u32 32) u96 96),Z258,Z258⟩,⟨Z1090,Z6126,Z1090,Z1090⟩,⟨Z2143,(R Z6875 u68 68),Z2143,Z2143⟩,⟨(R u127 Z3062 127),(R Z7402 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4772,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1305 26),Z6434,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2345 u111 111),Z6992,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3250 127),(R (R Z7530 u58 58) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z705,(R (R Z5127 u32 32) u96 96),Z705,Z705⟩,⟨Z1534,(R Z6687 u58 58),Z1534,Z1534⟩,⟨(R u113 Z2572 113),Z7123,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3540,Z7649,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R (R Z7832 u58 58) u104 104),(R u65 Z30 65)⟩,⟨Z982,(R Z5866 u124 124),Z982,Z982⟩,⟨(R u102 Z1969 102),(R Z6807 u68 68),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2846 127),(R Z7252 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4482,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1129,(R Z6198 u82 82),Z1129,Z1129⟩,⟨Z2173,(R Z6902 u82 82),Z2173,Z2173⟩,⟨(R u127 Z3151 127),Z7448,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4856 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1388,Z6535,Z1388,Z1388⟩,⟨(R u112 (R u102 Z2385 102) 112),(R Z7033 u58 58),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨Z3319,(R Z7558 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5261 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6721 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7151 u58 58),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,Z7685,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3982,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z6003 u68 68) u104 104),Z1023,Z1023⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6826 u68 68),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2906 u104 104),(R (R Z7276 u82 82) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4548 u32 32) u96 96) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1189,Z6310,Z1189,Z1189⟩,⟨Z2209,Z6937,Z2209,Z2209⟩,⟨(R Z3200 u58 58),(R Z7491 u88 88),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z586,(R (R (R Z4910 u32 32) u76 76) u96 96),Z586,Z586⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z6590,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7082 u88 88),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3397,(R Z7587 u58 58),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5367 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R Z6740 u68 68),Z1808,Z1808⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z7176 u82 82),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3680,(R Z7714 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z162,Z4138,Z162,Z162⟩,⟨Z1074,Z6062,Z1074,Z1074⟩,⟨Z2109,(R (R Z6847 u58 58) u68 68),Z2109,Z2109⟩,⟨(R u113 Z2958 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4699,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1277,(R Z6370 u88 88),Z1277,Z1277⟩,⟨Z2252,Z6961,Z2252,Z2252⟩,⟨Z3222,(R (R Z7511 u58 58) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,(R Z6635 u104 104),Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R Z7106 u58 58),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3463,(R Z7629 u58 58),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5486 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1829 36),(R (R Z6758 u68 68) u82 82),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2750,(R (R Z7203 u82 82) u88 88),Z2750,Z2750⟩,⟨Z3733,(R Z7751 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R Z7801 u104 104),(R u1 Z18 1)⟩,⟨Z970,(R (R (R Z5741 u32 32) u96 96) u124 124),Z970,Z970⟩,⟨(R u102 Z1899 102),(R (R Z6795 u68 68) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2797,(R Z7235 u82 82),Z2797,Z2797⟩⟩,⟨⟨(R Z270 u38 38),Z4312,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1094,Z6150,Z1094,Z1094⟩,⟨Z2151,(R (R Z6880 u58 58) u68 68),Z2151,Z2151⟩,⟨Z3091,(R Z7409 u88 88),Z3091,Z3091⟩⟩,⟨⟨Z463,Z4791,Z463,Z463⟩,⟨Z1341,(R Z6446 u58 58),Z1341,Z1341⟩,⟨Z2355,(R Z7000 u58 58),Z2355,Z2355⟩,⟨(R u127 Z3256 127),(R Z7535 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z710,(R (R Z5143 u32 32) u96 96),Z710,Z710⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6699 u58 58),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2594,(R Z7127 u58 58),Z2594,Z2594⟩,⟨Z3547,Z7655,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R Z7845 u58 58),Z35⟩,⟨Z986,(R Z5959 u68 68),Z986,Z986⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6811 u68 68) u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2852 127),(R (R Z7258 u82 82) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4502,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1155,(R Z6214 u82 82),Z1155,Z1155⟩,⟨Z2177,(R Z6907 u82 82),Z2177,Z2177⟩,⟨(R u127 Z3162 127),Z7459,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4880,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1393,(R Z6543 u104 104),Z1393,Z1393⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z7041 u82 82),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3328,(R Z7564 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5266 u32 32) u96 96) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6728 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2661 36),(R Z7156 u104 104),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3637,(R Z7690 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4008 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1048,(R Z6018 u68 68),Z1048,Z1048⟩,⟨(R Z2029 u111 111),(R Z6830 u68 68),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7284 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),Z4626,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1198,(R Z6323 u104 104),Z1198,Z1198⟩,⟨Z2218,(R Z6946 u88 88),Z2218,Z2218⟩,⟨Z3208,(R Z7499 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z591,(R Z4929 u76 76),Z591,Z591⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R Z6599 u58 58),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u49 Z2510 49),(R Z7086 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3433,Z7594,Z3433,Z3433⟩⟩,⟨⟨Z758,(R (R Z5372 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1815 u100 100),(R Z6744 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),(R (R Z7187 u58 58) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3690,(R Z7722 u58 58),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4162,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1078,(R Z6074 u104 104),Z1078,Z1078⟩,⟨Z2115,(R Z6854 u68 68),Z2115,Z2115⟩,⟨(R Z3012 u124 124),Z7340,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4735 u76 76),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R Z1285 u90 90),(R Z6390 u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u36 Z2262 36),Z6972,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3226,(R Z7517 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z688,(R (R (R Z5011 u32 32) u76 76) u96 96),Z688,Z688⟩,⟨Z1499,(R Z6646 u104 104),Z1499,Z1499⟩,⟨(R u113 Z2538 113),Z7110,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,Z7633,Z3488,Z3488⟩⟩,⟨⟨Z936,(R (R Z5605 u32 32) u96 96),Z936,Z936⟩,⟨(R u36 Z1833 36),(R (R Z6762 u68 68) u82 82),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2775,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2775,Z2775⟩,⟨Z3745,Z7760,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7823 u104 104),(R u65 Z22 65)⟩,⟨Z974,(R (R (R Z5750 u32 32) u96 96) u124 124),Z974,Z974⟩,⟨(R u102 Z1955 102),(R (R (R Z6799 u68 68) u88 88) u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2806,(R Z7239 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z275,(R (R Z4426 u32 32) u96 96),Z275,Z275⟩,⟨Z1111,(R Z6167 u58 58),Z1111,Z1111⟩,⟨Z2164,(R Z6884 u82 82),Z2164,Z2164⟩,⟨(R Z3095 u58 58),Z7434,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4827 u32 32) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1366,Z6482,Z1366,Z1366⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z7009 u104 104),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7539 u88 88) u104 104),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z716,Z5175,Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6711 u58 58),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z7134,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3569,(R Z7670 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R Z7850 u58 58),(R u1 Z39 1)⟩,⟨Z990,(R Z5982 u68 68),Z990,Z990⟩,⟨Z1977,(R Z6815 u68 68),Z1977,Z1977⟩,⟨Z2872,(R (R Z7264 u58 58) u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4528 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),(R (R Z6230 u58 58) u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2181,(R Z6914 u82 82),Z2181,Z2181⟩,⟨(R u127 Z3166 127),(R Z7470 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4887 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1398 26),Z6559,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7048 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3373,Z7569,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z741 15),(R Z5310 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1737 u38 38),(R Z6732 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2669,Z7165,Z2669,Z2669⟩,⟨Z3652,(R Z7696 u58 58),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4042 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1057,(R (R Z6027 u58 58) u68 68),Z1057,Z1057⟩,⟨(R u36 Z2049 36),(R Z6837 u68 68),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2940 113),(R (R Z7289 u58 58) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z359,Z4654,Z359,Z359⟩,⟨(R Z1208 u32 32),Z6339,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2237 u111 111),(R Z6950 u88 88),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3213,(R Z7503 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z630 15),(R Z4945 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1471,Z6614,Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z7091 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3439,(R Z7604 u58 58),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5443 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1821 36),(R (R Z6748 u68 68) u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2731 113),(R Z7192 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3703,Z7730,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4190,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1082,Z6091,Z1082,Z1082⟩,⟨Z2133,(R (R Z6862 u58 58) u68 68),Z2133,Z2133⟩,⟨(R Z3016 u90 90),Z7357,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4748 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1290 26),Z6402,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2300,Z6980,Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R (R Z7521 u58 58) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z692,(R (R Z5045 u76 76) u124 124),Z692,Z692⟩,⟨(R u26 Z1507 26),Z6654,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2544 49),Z7115,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,Z7640,Z3496,Z3496⟩⟩,⟨⟨Z948,(R (R Z5662 u32 32) u96 96),Z948,Z948⟩,⟨(R u36 Z1837 36),(R Z6771 u68 68),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2779 u38 38),(R (R (R Z7214 u58 58) u82 82) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3763,Z7766,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R Z7828 u104 104),(R u65 Z26 65)⟩,⟨Z978,(R Z5841 u124 124),Z978,Z978⟩,⟨(R u102 Z1959 102),(R (R Z6803 u68 68) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2834 127),(R Z7246 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z283 102),Z4458,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z6182 u82 82),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2169,Z6891,Z2169,Z2169⟩,⟨(R u63 Z3126 63),Z7441,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4851 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1375,(R Z6506 u104 104),Z1375,Z1375⟩,⟨(R u112 Z2378 112),(R Z7020 u104 104),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3292 127),(R (R Z7550 u88 88) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z720,(R (R Z5211 u32 32) u96 96),Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6717 u68 68) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z7142,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z7677 u58 58),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5995 u68 68),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2002,(R Z6819 u68 68),Z2002,Z2002⟩,⟨Z2880,(R (R Z7272 u82 82) u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4542 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1183,(R Z6267 u104 104),Z1183,Z1183⟩,⟨Z2185,(R Z6932 u88 88),Z2185,Z2185⟩,⟨Z3192,Z7481,Z3192,Z3192⟩⟩,⟨⟨Z579,(R Z4901 u124 124),Z579,Z579⟩,⟨(R u26 Z1409 26),Z6570,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u112 Z2493 112),Z7057,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3392,Z7578,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5341 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,(R Z6736 u68 68),Z1765,Z1765⟩,⟨(R Z2695 u124 124),Z7170,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3661,(R Z7704 u58 58),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4078 u32 32) u76 76) u96 96),Z158,Z158⟩,⟨Z1069,(R Z6046 u88 88),Z1069,Z1069⟩,⟨Z2104,(R Z6843 u68 68),Z2104,Z2104⟩,⟨(R u113 Z2952 113),Z7296,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z372,Z4682,Z372,Z372⟩,⟨(R u26 Z1242 26),(R Z6354 u88 88),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2242,(R Z6954 u88 88),Z2242,Z2242⟩,⟨Z3218,(R Z7507 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1481,(R Z6627 u58 58),Z1481,Z1481⟩,⟨(R u113 Z2530 113),Z7097,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,(R (R Z7617 u58 58) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5459 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1825 36),(R (R Z6753 u68 68) u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2739 113),(R Z7199 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3716,Z7738,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4222,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1086,Z6110,Z1086,Z1086⟩,⟨Z2137,(R (R Z6867 u68 68) u104 104),Z2137,Z2137⟩,⟨(R u63 Z3037 63),(R Z7396 u58 58),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4757 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1296 26),Z6414,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2340,Z6984,Z2340,Z2340⟩,⟨(R u63 Z3244 63),(R Z7526 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z697,Z5081,Z697,Z697⟩,⟨(R u26 Z1517 26),Z6674,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2551 49),Z7119,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,(R Z7645 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z952,(R (R (R Z5730 u32 32) u96 96) u124 124),Z952,Z952⟩,⟨(R u36 Z1843 36),(R (R Z6778 u58 58) u68 68),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u102 Z2789 102),(R Z7222 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3810,(R Z7779 u104 104),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,Z7794,(R u1 Z7 1)⟩,⟨Z966,(R (R Z5737 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1894 u38 38),(R Z6791 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2794,(R Z7228 u82 82),Z2794,Z2794⟩⟩,⟨⟨Z259,Z4286,Z259,Z259⟩,⟨Z1091,Z6130,Z1091,Z1091⟩,⟨Z2145,(R Z6876 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R (R Z7404 u88 88) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,(R (R Z4773 u32 32) u96 96),Z455,Z455⟩,⟨(R (R u26 Z1310 26) u58 58),Z6438,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨(R Z2347 u111 111),(R Z6994 u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3252 127),(R Z7531 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z706,(R (R Z5140 u32 32) u96 96),Z706,Z706⟩,⟨Z1535,Z6690,Z1535,Z1535⟩,⟨(R u113 Z2573 113),Z7124,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3542,Z7650,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R Z7836 u58 58),(R u65 Z31 65)⟩,⟨Z983,Z5907,Z983,Z983⟩,⟨(R u102 Z1970 102),(R Z6808 u68 68),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2847 127),(R Z7254 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z289 102),Z4486,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1130,(R Z6202 u82 82),Z1130,Z1130⟩,⟨Z2174,(R (R Z6903 u82 82) u88 88),Z2174,Z2174⟩,⟨(R u127 Z3152 127),Z7451,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4857 u32 32) u96 96) u124 124),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1389,Z6538,Z1389,Z1389⟩,⟨(R u112 Z2386 112),Z7034,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3320,(R Z7559 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5262 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6722 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,(R Z7153 u104 104),Z2645,Z2645⟩,⟨Z3620,(R Z7686 u58 58),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3998,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R Z6007 u68 68),Z1025,Z1025⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6827 u68 68),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2907 u88 88),(R (R (R Z7277 u58 58) u82 82) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4550 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1192,Z6311,Z1192,Z1192⟩,⟨Z2212,(R Z6939 u104 104),Z2212,Z2212⟩,⟨Z3201,(R (R Z7494 u88 88) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z588,(R Z4916 u76 76),Z588,Z588⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z6591,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z7083 u88 88),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3399,(R Z7590 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5368 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),(R (R Z6741 u68 68) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,(R Z7177 u82 82),Z2700,Z2700⟩,⟨Z3683,(R Z7715 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z194,Z4142,Z194,Z194⟩,⟨Z1075,Z6063,Z1075,Z1075⟩,⟨Z2110,(R (R Z6849 u68 68) u104 104),Z2110,Z2110⟩,⟨Z2961,(R Z7317 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4706,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1280,(R (R Z6374 u88 88) u104 104),Z1280,Z1280⟩,⟨(R u36 Z2256 36),(R Z6964 u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3223,(R Z7512 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,(R Z6639 u104 104),Z1495,Z1495⟩,⟨(R u113 Z2535 113),Z7107,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3464,Z7630,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5600 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1830 36),(R (R Z6759 u68 68) u82 82),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2753,(R (R Z7204 u82 82) u88 88),Z2753,Z2753⟩,⟨Z3735,(R Z7752 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R (R Z7802 u58 58) u104 104),(R u65 Z19 65)⟩,⟨Z971,(R (R Z5742 u32 32) u96 96),Z971,Z971⟩,⟨(R u102 Z1900 102),(R (R Z6796 u68 68) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2798 102),(R Z7236 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4326 u32 32) u96 96),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1095,Z6158,Z1095,Z1095⟩,⟨Z2154,(R Z6881 u68 68),Z2154,Z2154⟩,⟨(R Z3092 u58 58),Z7413,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u26 Z471 26),Z4793,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1343,Z6454,Z1343,Z1343⟩,⟨Z2358,Z7006,Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z7536 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z711,(R (R Z5145 u32 32) u96 96),Z711,Z711⟩,⟨(R (R Z1549 u90 90) u96 96),Z6703,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z7128,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3553,Z7657,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,Z7846,(R u1 Z36 1)⟩,⟨Z987,(R (R Z5962 u68 68) u82 82),Z987,Z987⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6812 u68 68),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2855,(R Z7260 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u102 Z293 102),Z4510,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1167,(R Z6218 u82 82),Z1167,Z1167⟩,⟨Z2178,(R Z6908 u82 82),Z2178,Z2178⟩,⟨(R u127 Z3163 127),(R Z7460 u58 58),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4882,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,Z6547,Z1394,Z1394⟩,⟨(R u102 Z2391 102),(R Z7042 u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3352,(R (R Z7565 u58 58) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5267 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6729 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2664 36),(R (R Z7157 u58 58) u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3639,Z7692,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4022,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1051,(R Z6019 u68 68),Z1051,Z1051⟩,⟨(R u36 Z2036 36),(R (R Z6832 u68 68) u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7285 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z349,Z4630,Z349,Z349⟩,⟨Z1201,Z6330,Z1201,Z1201⟩,⟨Z2223,(R Z6947 u88 88),Z2223,Z2223⟩,⟨Z3209,(R (R Z7500 u58 58) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z618,(R Z4934 u76 76),Z618,Z618⟩,⟨Z1447,(R Z6602 u104 104),Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R (R Z7088 u88 88) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,Z7595,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z759 15),(R Z5406 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R Z6745 u68 68),Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3697,Z7724,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4166,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1079,(R Z6075 u104 104),Z1079,Z1079⟩,⟨Z2121,(R (R Z6855 u58 58) u68 68),Z2121,Z2121⟩,⟨(R (R Z3013 u90 90) u124 124),Z7351,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z4740 u32 32) u76 76) u96 96),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R Z1286 u90 90),(R Z6394 u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u112 Z2269 112),Z6973,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3227,(R Z7518 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z689,(R Z5036 u76 76),Z689,Z689⟩,⟨Z1500,(R Z6647 u104 104),Z1500,Z1500⟩,⟨(R u113 Z2540 113),(R Z7111 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,Z7634,Z3489,Z3489⟩⟩,⟨⟨Z938,(R (R (R Z5606 u32 32) u96 96) u124 124),Z938,Z938⟩,⟨(R u36 Z1834 36),(R (R (R Z6763 u58 58) u68 68) u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2776 u38 38),(R (R Z7210 u82 82) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3746,Z7761,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R Z7824 u104 104),(R u65 Z23 65)⟩,⟨Z975,(R (R Z5751 u32 32) u96 96),Z975,Z975⟩,⟨(R u102 Z1956 102),(R (R Z6800 u68 68) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2814 63),(R (R Z7241 u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4428 u32 32) u96 96),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1112,(R Z6170 u82 82),Z1112,Z1112⟩,⟨Z2165,(R Z6887 u88 88),Z2165,Z2165⟩,⟨Z3096,Z7436,Z3096,Z3096⟩⟩,⟨⟨Z481,Z4835,Z481,Z481⟩,⟨Z1369,(R Z6490 u58 58),Z1369,Z1369⟩,⟨(R u112 Z2375 112),(R Z7017 u104 104),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3265 63),(R (R Z7547 u88 88) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z717,(R (R Z5197 u32 32) u96 96),Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6713 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z7135,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3572,(R Z7671 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R Z7851 u58 58),(R u1 Z40 1)⟩,⟨Z1005,(R Z5990 u68 68),Z1005,Z1005⟩,⟨Z1978,(R Z6816 u68 68),Z1978,Z1978⟩,⟨Z2874,(R (R Z7265 u82 82) u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4532 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),(R (R Z6231 u58 58) u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2182,(R Z6915 u82 82),Z2182,Z2182⟩,⟨Z3175,(R Z7471 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),Z4888,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1403,Z6562,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7050 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3375,(R Z7571 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z742 79),Z5314,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1755 102),(R Z6733 u68 68),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2680,(R Z7166 u58 58),Z2680,Z2680⟩,⟨Z3654,(R Z7698 u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4044 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1058,Z6030,Z1058,Z1058⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z6838 u58 58) u68 68),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u113 Z2943 113),(R Z7290 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z365,Z4662,Z365,Z365⟩,⟨Z1235,Z6342,Z1235,Z1235⟩,⟨(R Z2238 u111 111),(R Z6951 u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3214,(R Z7504 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z634 15),(R Z4946 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1478,Z6618,Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R Z7092 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z7609,Z3451,Z3451⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z5456 u32 32) u96 96),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u36 Z1822 36),(R (R Z6749 u68 68) u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2732 113),(R Z7193 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3704,(R Z7732 u58 58),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4202,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1083,(R Z6098 u58 58),Z1083,Z1083⟩,⟨Z2134,(R (R Z6864 u68 68) u104 104),Z2134,Z2134⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7361 u58 58),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4749 u76 76) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1291 26),Z6406,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2318,(R Z6981 u58 58),Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R Z7522 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z694,(R Z5048 u76 76),Z694,Z694⟩,⟨Z1508,Z6663,Z1508,Z1508⟩,⟨(R u49 Z2545 49),Z7116,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,Z7641,Z3498,Z3498⟩⟩,⟨⟨Z949,(R (R Z5726 u32 32) u96 96),Z949,Z949⟩,⟨(R u36 Z1838 36),(R (R Z6772 u68 68) u104 104),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2781,(R Z7215 u82 82),Z2781,Z2781⟩,⟨Z3765,(R Z7767 u58 58),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R (R Z7829 u58 58) u104 104),(R u65 Z27 65)⟩,⟨Z979,Z5844,Z979,Z979⟩,⟨(R u102 Z1960 102),(R (R Z6804 u68 68) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2837 127),(R (R Z7247 u58 58) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z284,Z4466,Z284,Z284⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z6186 u82 82),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2170,(R Z6894 u104 104),Z2170,Z2170⟩,⟨(R u63 Z3127 63),Z7442,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4852 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1376,(R Z6507 u104 104),Z1376,Z1376⟩,⟨(R u102 Z2379 102),(R (R Z7021 u58 58) u104 104),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R (R Z7551 u58 58) u88 88) u104 104),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z721,(R (R Z5236 u32 32) u96 96),Z721,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6718 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),(R Z7144 u58 58),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,Z7679,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1020 u68 68) u82 82),(R Z5998 u68 68),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z2015,(R Z6820 u68 68),Z2015,Z2015⟩,⟨Z2884,(R (R Z7273 u82 82) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4543 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1185,(R Z6290 u58 58),Z1185,Z1185⟩,⟨Z2187,Z6934,Z2187,Z2187⟩,⟨Z3197,Z7486,Z3197,Z3197⟩⟩,⟨⟨Z580,Z4902,Z580,Z580⟩,⟨(R u26 Z1410 26),(R Z6574 u104 104),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u112 Z2499 112),(R Z7067 u58 58),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3393,(R Z7581 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5352 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1770 36),(R Z6737 u68 68),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2696 u100 100),(R Z7171 u58 58),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3665,Z7709,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1070,Z6050,Z1070,Z1070⟩,⟨Z2105,(R Z6844 u68 68),Z2105,Z2105⟩,⟨(R u113 Z2953 113),(R Z7300 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z375,Z4690,Z375,Z375⟩,⟨Z1261,(R Z6358 u88 88),Z1261,Z1261⟩,⟨(R u36 Z2244 36),(R Z6955 u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3219,(R Z7508 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z648 79),(R Z4986 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1482,(R Z6630 u104 104),Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z7100 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,Z7624,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5461 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1826 36),(R (R Z6754 u68 68) u82 82),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2743 113),(R Z7200 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3718,(R Z7740 u58 58),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4230,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1087,(R Z6114 u88 88),Z1087,Z1087⟩,⟨Z2138,(R (R (R Z6868 u58 58) u68 68) u104 104),Z2138,Z2138⟩,⟨(R u127 Z3056 127),(R Z7399 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4761,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1299 26),(R Z6422 u104 104),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2342 u111 111),(R Z6985 u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3247 63),(R Z7527 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,(R (R Z5091 u32 32) u96 96),Z702,Z702⟩,⟨(R u26 Z1518 26),Z6679,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2568 113),Z7120,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3519,Z7646,Z3519,Z3519⟩⟩,⟨⟨Z960,(R (R Z5731 u32 32) u96 96),Z960,Z960⟩,⟨(R u36 Z1844 36),(R (R Z6779 u68 68) u88 88),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2790,(R Z7224 u82 82),Z2790,Z2790⟩,⟨Z3813,(R Z7780 u104 104),Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29870 ok29870)
