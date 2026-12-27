import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s15549 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1080959575597514798) (lf 1106053) (lf 1106053)) (node (lf 3288719377) (lf 6979813424) (lf 3288719377) (lf 3288719377)) (lf 7584161833) (lf 107214597963800)) (node (node (lf 11745239183) (lf 972886380290555912) (lf 11745239183) (lf 11745239183)) (lf 102816351084699) (lf 139104664461525) (lf 1135009371618508858)) (node (node (lf 10537361547) (lf 81367887380500) (lf 10537361547) (lf 10537361547)) (lf 12322920488879339913230) (lf 1007727) (lf 7600878292670588829712)) (node (node (lf 1384489) (lf 107756703416356) (lf 1384489) (lf 1384489)) (lf 8191345281055680184474) (lf 3440975) (lf 1080983764853276696))) (node (node (node (lf 4630814725) (lf 6272523563778688778248) (lf 4630814725) (lf 4630814725)) (node (lf 1089973376418857106) (lf 120953259130928) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1135039063399416036) (lf 878297595318222876)) (node (node (lf 9731940489) (lf 76972793561100) (lf 9731940489) (lf 9731940489)) (lf 516155) (lf 16577650871) (lf 138551552344160)) (node (node (lf 88521223348365) (lf 972885281584218132) (lf 88521223348365) (lf 88521223348365)) (lf 118211795902611) (lf 8657969249) (lf 9150539902853831098384)) (node (node (lf 57728185999369) (lf 1098987168514752548) (lf 57728185999369) (lf 57728185999369)) (lf 121510733455517) (lf 3375473) (lf 7822203199355556839452))) (node (node (node (lf 7305658333200028598407) (lf 828737101985251336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4093943829) (lf 1098997068683182136) (lf 4093943829) (lf 4093943829)) (lf 62129722695729) (lf 837761900606865448)) (node (node (lf 1946361877) (lf 801717703512834060) (lf 1946361877) (lf 1946361877)) (lf 11953940565910645915652) (lf 1121531563521802424) (lf 79171279847440)) (node (node (lf 1319055) (lf 1062940778772611108) (lf 1319055) (lf 1319055)) (lf 119311307530389) (lf 3424537) (lf 1080949679992307736)) (node (node (lf 7315267627) (lf 7748434245155675324458) (lf 7315267627) (lf 7315267627)) (lf 1585337444088922144) (lf 3539325) (lf 8855220874082240544808))) (node (node (node (lf 10403029131) (lf 8707628889501600137224) (lf 10403029131) (lf 10403029131)) (node (lf 1515577) (lf 9003002015344788996178) (lf 1515577) (lf 1515577)) (lf 16577880275) (lf 1116988376039227438)) (node (node (lf 14429642899) (lf 1062968268711362572) (lf 14429642899) (lf 14429642899)) (lf 1663051) (lf 114852675792889672658419772) (lf 6715371526736136437776)) (node (node (lf 1368227) (lf 108856349163556) (lf 1368227) (lf 1368227)) (lf 119311441748119) (lf 3391797) (lf 95663954444312)) (node (node (lf 7315365901) (lf 9003001993354556440618) (lf 7315365901) (lf 7315365901)) (lf 8929278100447367282850) (lf 878304191582781456) (lf 1116985074618466344)))) (node (node (node (node (lf 1597573) (lf 9298239972726016966702) (lf 1597573) (lf 1597573)) (node (lf 3288670225) (lf 118760409694256) (lf 3288670225) (lf 3288670225)) (lf 15906726059) (lf 117660831105048)) (node (node (lf 11745222791) (lf 666609713886167052) (lf 11745222791) (lf 11745222791)) (lf 137451504287898) (lf 1135043461982748884) (lf 1080977173353726030)) (node (node (lf 12550627467) (lf 81370840170516) (lf 12550627467) (lf 12550627467)) (lf 13893165199) (lf 2105591) (lf 819734303461523472)) (node (node (lf 26940786663433) (lf 14496006180) (lf 26940786663433) (lf 26940786663433)) (lf 1810525) (lf 3359063) (lf 1117024657037197336))) (node (node (node (lf 10000375941) (lf 7305541231908302716936) (lf 10000375941) (lf 10000375941)) (node (lf 4094058533) (lf 828760191998033970) (lf 4094058533) (lf 4094058533)) (lf 7449731119) (lf 878304192388087836)) (node (node (lf 5570207763) (lf 765688906493804556) (lf 5570207763) (lf 5570207763)) (lf 1507488) (lf 13872496543863466164280) (lf 1135039060579942512)) (node (node (lf 990878240020267148) (lf 9002902902068126203924) (lf 990878240020267148) (lf 990878240020267148)) (lf 51132995625029) (lf 17249018097) (lf 9150566924451595370512)) (node (node (lf 101166412513416) (lf 129749620686884) (lf 101166412513416) (lf 101166412513416)) (lf 16980353181) (lf 3539313) (lf 8855256896282189807644))) (node (node (node (lf 2751602697) (lf 118756382900232) (lf 2751602697) (lf 2751602697)) (node (lf 11363716799950966112276) (lf 1062958370958917692) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 13577380161132323209264) (lf 1080956280485314600)) (node (node (lf 117108525670547) (lf 909804095509331980) (lf 117108525670547) (lf 117108525670547)) (lf 5839118407) (lf 8389615707) (lf 6198808649475800924176)) (node (node (lf 1237135) (lf 882798990016725028) (lf 1237135) (lf 1237135)) (lf 134704738771141) (lf 3391773) (lf 927833887449874456)) (node (node (lf 4093992973) (lf 118758664798250) (lf 4093992973) (lf 4093992973)) (lf 1990885) (lf 3539327) (lf 7896026211044618059816))) (node (node (node (lf 13624500363) (lf 882780298319101960) (lf 13624500363) (lf 13624500363)) (lf 66524279136297) (lf 16309182643) (lf 837769597188259894)) (node (node (lf 963870385950048390) (lf 81367081975828) (lf 963870385950048390) (lf 963870385950048390)) (lf 8634058124478159274122) (lf 139105067245805) (lf 8043537100045640073232)) (node (node (lf 1368103) (lf 134148203610148) (lf 1368103) (lf 1368103)) (lf 9076798002144061571222) (lf 3424567) (lf 954863182198259736)) (node (node (lf 26941189316623) (lf 1062947375842476080) (lf 26941189316623) (lf 26941189316623)) (lf 16443613413) (lf 981891930814890000) (lf 9298275998224501112872)))) (node (node (node (node (lf 1597575) (lf 1080983764853325914) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 1098986069003108400) (lf 1466419) (lf 1466419)) (lf 15772246187) (lf 131954482479128)) (node (node (lf 26939175854089) (lf 828739301008506892) (lf 26939175854089) (lf 26939175854089)) (lf 4094124061) (lf 7986667575) (lf 1135024766928781398)) (node (node (lf 51129237069837) (lf 7305712375291212873748) (lf 51129237069837) (lf 51129237069837)) (lf 1974417) (lf 2056431) (lf 7822257235954015617040)) (node (node (lf 26940786647049) (lf 134148203708452) (lf 26940786647049) (lf 26940786647049)) (lf 68725718605853) (lf 3244381) (lf 7822176177757792567324))) (node (node (node (lf 10134560903) (lf 6567707497755597504520) (lf 10134560903) (lf 10134560903)) (node (lf 7852154917) (lf 1098976173398392882) (lf 7852154917) (lf 7852154917)) (lf 16175194287) (lf 1080953531236483100)) (node (node (lf 12013707411) (lf 828739301008605196) (lf 12013707411) (lf 12013707411)) (lf 17181376672) (lf 136905775554745) (lf 756683904919994384)) (node (node (lf 270351) (lf 118757188763668) (lf 270351) (lf 270351)) (lf 46734814781461) (lf 3375377) (lf 1134986279256850448)) (node (node (lf 102816082649227) (lf 801734195516145706) (lf 102816082649227) (lf 102816082649227)) (lf 778319) (lf 3424633) (lf 1080949679992864796))) (node (node (node (lf 756683911430455428) (lf 747672308155727880) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101717107957927) (lf 1099008059235991612) (lf 101717107957927) (lf 101717107957927)) (lf 140753663541484) (lf 819750800632234030)) (node (node (lf 116558232961156) (lf 76972793757708) (lf 116558232961156) (lf 116558232961156)) (lf 963883583311200390) (lf 16980599019) (lf 7600761199080276983824)) (node (node (lf 2214830097) (lf 990885382684229668) (lf 2214830097) (lf 2214830097)) (lf 9003002018649834406084) (lf 3359007) (lf 92365419511832)) (node (node (lf 3288637453) (lf 7305793452179133595690) (lf 3288637453) (lf 3288637453)) (lf 1990887) (lf 878287698908119056) (lf 9297978760649094119464))) (node (node (node (lf 9731940491) (lf 74773770403848) (lf 9731940491) (lf 9731940491)) (lf 8120639513) (lf 8389599349) (lf 1080971125167358006)) (node (node (lf 10330428896601853558792) (lf 909808493555646484) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1941701) (lf 1153060609606975724) (lf 9297915697060171284496)) (node (node (lf 127005338443943) (lf 118759201587236) (lf 127005338443943) (lf 127005338443943)) (lf 14564376788) (lf 3391803) (lf 954876376337989656)) (node (node (lf 96218744414351) (lf 891813885987192880) (lf 96218744414351) (lf 96218744414351)) (lf 16040911047) (lf 1116999919636250640) (lf 9297978763947629002798)))) (node (node (node (node (lf 1335443) (lf 1135039055815114848) (lf 1335443) (lf 1335443)) (node (lf 133603213598867) (lf 1062958370958917680) (lf 133603213598867) (lf 133603213598867)) (lf 16980484331) (lf 138551552344088)) (node (node (lf 10035244966473436872712) (lf 909804095509135372) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 499741) (lf 16712130743) (lf 1135026965952036954)) (node (node (lf 85837127663781805736280076) (lf 118757188403220) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 102158438002440724053245970) (lf 8658067569) (lf 9297996761853464100880)) (node (node (lf 57727112224777) (lf 1062957271447273508) (lf 57727112224777) (lf 57727112224777)) (lf 68725718556701) (lf 3473761) (lf 9150341751067296202780))) (node (node (node (lf 13355835527) (lf 747672307484622856) (lf 13355835527) (lf 13355835527)) (node (lf 7852236857) (lf 118759604322360) (lf 7852236857) (lf 7852236857)) (lf 16040911023) (lf 1134996726765027356)) (node (node (lf 12013756563) (lf 118756651433996) (lf 12013756563) (lf 12013756563)) (lf 1614019) (lf 136905641107641) (lf 927820693310210064)) (node (node (lf 516119) (lf 91262686642212) (lf 516119) (lf 516119)) (lf 64327672045589) (lf 3490065) (lf 783712100156669976)) (node (node (lf 1053944578863022218) (lf 93465468076074) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1585337444088922204) (lf 3375485) (lf 9298275991627431346204))) (node (node (node (lf 92368641532038) (lf 765686707470549000) (lf 92368641532038) (lf 92368641532038)) (node (lf 1107986675685277862) (lf 990910678431400004) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16577896691) (lf 963877534318641198)) (node (node (lf 3691192343) (lf 882782499758440460) (lf 3691192343) (lf 3691192343)) (lf 7047012421) (lf 16846315707) (lf 8855139796094808195088)) (node (node (lf 6509830161) (lf 97859890708516) (lf 6509830161) (lf 6509830161)) (lf 1761367) (lf 3522847) (lf 837765192095219736)) (node (node (lf 7315267597) (lf 8707755008982864412714) (lf 7315267597) (lf 7315267597)) (lf 1925283) (lf 878297594512916496) (lf 981877084186689576))) (node (node (node (lf 702640716170477700) (lf 9002812823478508863496) (lf 702640716170477700) (lf 702640716170477700)) (lf 16711622825) (lf 139104664576213) (lf 107214866743354)) (node (node (lf 3959660571) (lf 1062930883167944724) (lf 3959660571) (lf 3959660571)) (lf 1941645) (lf 1153060609204256988) (lf 783705506442493968)) (node (node (lf 8486322024707362447522) (lf 118759604289572) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 51133398278219) (lf 3227973) (lf 1117009263874179096)) (node (node (lf 130853629149326) (lf 1098979471933243440) (lf 130853629149326) (lf 130853629149326)) (lf 15503777959) (lf 92369915805720) (lf 9298086850338686091310))))) (node (node (node (node (node (lf 1138821) (lf 1116988373153349678) (lf 1138821) (lf 1138821)) (node (lf 7583703087) (lf 129749620326448) (lf 7583703087) (lf 7583703087)) (lf 8121032745) (lf 113262784528408)) (node (node (lf 13892722831) (lf 990910674404868104) (lf 13892722831) (lf 13892722831)) (lf 138001260109995) (lf 1135043461982863588) (lf 1135014320964337722)) (node (node (lf 12550643867) (lf 882786895388868628) (lf 12550643867) (lf 12550643867)) (lf 13893198023) (lf 974959) (lf 7822239221555506102288)) (node (node (lf 26940786663461) (lf 108856349261860) (lf 26940786663461) (lf 26940786663461)) (lf 9224371956933029675162) (lf 3457359) (lf 1135026961187029016))) (node (node (node (lf 9463472261) (lf 630578717843881992) (lf 9463472261) (lf 9463472261)) (node (lf 4094107699) (lf 129749620686896) (lf 4094107699) (lf 4094107699)) (lf 1957999) (lf 819744752848519196)) (node (node (lf 10805715085) (lf 1062926485121433612) (lf 10805715085) (lf 10805715085)) (lf 516151) (lf 2039929) (lf 1117024659922944112)) (node (node (lf 121506572181645) (lf 8117450179329202356244) (lf 121506572181645) (lf 121506572181645)) (lf 133605361361107) (lf 17249050873) (lf 9298113855443775946768)) (node (node (lf 101716168335497) (lf 14496366628) (lf 101716168335497) (lf 101716168335497)) (lf 16980353243) (lf 3457393) (lf 783712103512260636))) (node (node (node (lf 1122313) (lf 74770817515528) (lf 1122313) (lf 1122313)) (node (lf 7852236837) (lf 118760409694268) (lf 7852236837) (lf 7852236837)) (lf 13577380161132323242088) (lf 981891932425502760)) (node (node (lf 46731190542357) (lf 828739301277106188) (lf 46731190542357) (lf 46731190542357)) (lf 15369674949) (lf 1153058410315055288) (lf 1080943082922508304)) (node (node (lf 1826977) (lf 93461709930532) (lf 1826977) (lf 1826977)) (lf 134704470319301) (lf 3473689) (lf 1134992876326060056)) (node (node (lf 4093992997) (lf 8117369126630537445418) (lf 4093992997) (lf 4093992997)) (lf 942187) (lf 3383707) (lf 9150368779262130241576))) (node (node (node (lf 11476770955) (lf 801715503818473480) (lf 11476770955) (lf 11476770955)) (node (lf 3825655849) (lf 120960775422044) (lf 3825655849) (lf 3825655849)) (lf 16577880243) (lf 1116999921649516590)) (node (node (lf 12282159239) (lf 1062926485121990668) (lf 12282159239) (lf 12282159239)) (lf 12175328519691862294538) (lf 114852675792889672658288700) (lf 6862945479326081286160)) (node (node (lf 1400995) (lf 14495907876) (lf 1400995) (lf 1400995)) (lf 119311441649815) (lf 3424565) (lf 1080959575597105176)) (node (node (lf 11068532865974057385996) (lf 97860561813552) (lf 11068532865974057385996) (lf 11068532865974057385996)) (lf 7047258181) (lf 927848735286345744) (lf 1134999473396383784)))) (node (node (node (node (lf 1138823) (lf 9298276001523035996206) (lf 1138823) (lf 1138823)) (node (lf 7583703081) (lf 990899676335603760) (lf 7583703081) (lf 7583703081)) (lf 16040943819) (lf 119859854393368)) (node (node (lf 13892706439) (lf 666609714691473420) (lf 13892706439) (lf 13892706439)) (lf 137451504222362) (lf 2023543) (lf 1117005970372755534)) (node (node (lf 14698111115) (lf 1062930883168043028) (lf 14698111115) (lf 14698111115)) (lf 8781650092016033906830) (lf 2105583) (lf 8855256889685120040976)) (node (node (lf 57727649128487) (lf 120952453562404) (lf 57727649128487) (lf 57727649128487)) (lf 53332555817045) (lf 3424599) (lf 1135039055815114776))) (node (node (node (lf 13221601413) (lf 630578721601978376) (lf 13221601413) (lf 13221601413)) (node (lf 4094058517) (lf 9002839868166017318962) (lf 4094058517) (lf 4094058517)) (lf 16175194347) (lf 963877533110681628)) (node (node (lf 5570453523) (lf 972870987395973132) (lf 5570453523) (lf 5570453523)) (lf 2097336) (lf 13872528070710259417144) (lf 1135043456478969976)) (node (node (lf 990879889489035404) (lf 8117513229723985657876) (lf 990879889489035404) (lf 990879889489035404)) (lf 64327672045651) (lf 2105593) (lf 9298140877041540218896)) (node (node (lf 12349415560) (lf 134148204068900) (lf 12349415560) (lf 12349415560)) (lf 794719) (lf 3252619) (lf 927827291588378652))) (node (node (node (lf 2751668233) (lf 74773770305544) (lf 2751668233) (lf 2751668233)) (node (lf 11363716799950965997588) (lf 14496366652) (lf 11363716799950965997588) (lf 11363716799950965997588)) (lf 13577380161132188991536) (lf 1080971124227833896)) (node (node (lf 117108525670533) (lf 945832893065166860) (lf 117108525670533) (lf 117108525670533)) (lf 127008023109831) (lf 8389615675) (lf 6420169578360718196752)) (node (node (lf 999887088542466190) (lf 909820588183601188) (lf 999887088542466190) (lf 999887088542466190)) (lf 119311307415701) (lf 3440925) (lf 954855485616750616)) (node (node (lf 7315365931) (lf 93465468174378) (lf 7315365931) (lf 7315365931)) (lf 1876163) (lf 89619861536784) (lf 819747497601056808))) (node (node (node (lf 7453250302387237781643) (lf 891787497708060680) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 66524279136281) (lf 9224480056519836713138) (lf 927848737836482614)) (node (node (lf 84626873552489231146975240) (lf 801722100888141844) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1941707) (lf 141304224719085) (lf 756683908678221840)) (node (node (lf 30239724216359) (lf 828760191729549348) (lf 30239724216359) (lf 30239724216359)) (lf 9076798002144061472918) (lf 3506487) (lf 1080963973643681816)) (node (node (lf 25841409253391) (lf 1098976173398310960) (lf 25841409253391) (lf 25841409253391)) (lf 15906676933) (lf 107212048171024) (lf 819750796135940142)))) (node (node (node (node (lf 1204363) (lf 1117012562409160794) (lf 1204363) (lf 1204363)) (node (lf 3959873587) (lf 118760543928368) (lf 3959873587) (lf 3959873587)) (lf 1941613) (lf 136350381572120)) (node (node (lf 26939175837705) (lf 76969840771084) (lf 26939175837705) (lf 26939175837705)) (lf 8389107771) (lf 16712130803) (lf 119859854442586)) (node (node (lf 85835946946058649289785356) (lf 972875385979420692) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 16107815056) (lf 2023663) (lf 8043618164838932889616)) (node (node (lf 57727649128485) (lf 891820483057057828) (lf 57727649128485) (lf 57727649128485)) (lf 68725987057749) (lf 3375457) (lf 8043537106642709839900))) (node (node (node (lf 11208302727) (lf 8117233999950018412552) (lf 11208302727) (lf 11208302727)) (node (lf 7852154901) (lf 9002902918560800620594) (lf 7852154901) (lf 7852154901)) (lf 16040943823) (lf 1080971123422527516)) (node (node (lf 14161191059) (lf 76969840869388) (lf 14161191059) (lf 14161191059)) (lf 565315) (lf 136905775325369) (lf 783705503086870544)) (node (node (lf 221207) (lf 1098997066267262996) (lf 221207) (lf 221207)) (lf 64327135158293) (lf 3408145) (lf 9150666003643397701648)) (node (node (lf 837765199679471754) (lf 828755793683021866) (lf 837765199679471754) (lf 837765199679471754)) (lf 1827035) (lf 3449251) (lf 1116978477548699676))) (node (node (node (lf 79174032212100) (lf 972868788104249352) (lf 79174032212100) (lf 79174032212100)) (node (lf 101717107957911) (lf 972886384317087812) (lf 101717107957911) (lf 101717107957911)) (lf 1990771) (lf 878301994572759086)) (node (node (lf 954848892909928580) (lf 1062926485121630220) (lf 954848892909928580) (lf 954848892909928580)) (lf 1035941177349128326) (lf 16980599003) (lf 7822122127965194256400)) (node (node (lf 6509830173) (lf 93465468026916) (lf 6509830173) (lf 6509830173)) (lf 8117540287063797563540) (lf 3408159) (lf 1080956277062172696)) (node (node (lf 7315267621) (lf 882798992432857130) (lf 7315267621) (lf 7315267621)) (lf 1892547) (lf 756694357259911184) (lf 954855486422417448))) (node (node (node (lf 10537246859) (lf 1062924286098276360) (lf 10537246859) (lf 10537246859)) (lf 66524279021593) (lf 8121131093) (lf 1116999922186387510)) (node (node (lf 10330428900450345598984) (lf 945837291111481364) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1613965) (lf 1153060609606975708) (lf 6715398548333900709904)) (node (node (lf 100616656707719) (lf 97863514603556) (lf 100616656707719) (lf 100616656707719)) (lf 16644776150) (lf 3506491) (lf 981901273039798296)) (node (node (lf 131403384971431) (lf 118759604289584) (lf 131403384971431) (lf 131403384971431)) (lf 16040911015) (lf 1134996725959720976) (lf 837765194645454894)))) (node (node (node (node (lf 1597587) (lf 1135043453861691488) (lf 1597587) (lf 1597587)) (node (lf 837769598262853778) (lf 14496366640) (lf 837769598262853778) (lf 837769598262853778)) (lf 16175177957) (lf 756694358065217564)) (node (node (lf 10035244966473436856328) (lf 945832893064970252) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 1024061) (lf 16577880247) (lf 131954482479200)) (node (node (lf 85837127663780156267462668) (lf 1062930883168141332) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 102158438020455122562727954) (lf 8658067553) (lf 927820694518611984)) (node (node (lf 31339370061833) (lf 118760543928356) (lf 31339370061833) (lf 31339370061833)) (lf 12839492372788973043740) (lf 3490145) (lf 9297915703657241051164))) (node (node (node (lf 11208417415) (lf 765686706262540296) (lf 11208417415) (lf 11208417415)) (node (lf 3825508373) (lf 1062950674377441336) (lf 3825508373) (lf 3825508373)) (lf 16040714415) (lf 1135014318951071772)) (node (node (lf 14161240211) (lf 76972793659404) (lf 14161240211) (lf 14161240211)) (lf 1630403) (lf 141303956054201) (lf 954842291477086224)) (node (node (lf 86441664369572614215221262) (lf 91263491948580) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 64327135043605) (lf 3522833) (lf 954848888546885656)) (node (node (lf 3288686629) (lf 1062942977795948586) (lf 3288686629) (lf 3288686629)) (lf 1585320401457348640) (lf 3391869) (lf 7600842277067709333544))) (node (node (node (lf 92368641532036) (lf 7231889363602151653384) (lf 92368641532036) (lf 92368641532036)) (node (lf 1107986675685277846) (lf 118760409989188) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 16846332147) (lf 981880387217866798)) (node (node (lf 5838675991) (lf 972886380558991372) (lf 5838675991) (lf 5838675991)) (lf 4765294601) (lf 16846250203) (lf 9150287701274697891856)) (node (node (lf 10805813393) (lf 101158828245028) (lf 10805813393) (lf 10805813393)) (lf 12618104422856248672278) (lf 3440941) (lf 927837185984806936)) (node (node (lf 4093943821) (lf 9002920928561263624234) (lf 4093943821) (lf 4093943821)) (lf 1990851) (lf 819744752043212816) (lf 8855419032465845207080))) (node (node (node (lf 3154255887) (lf 828737105206640648) (lf 3154255887) (lf 3154255887)) (lf 136351858475176) (lf 139104933028069) (lf 1080966176089964602)) (node (node (lf 6107144219) (lf 1098959680723779604) (lf 6107144219) (lf 6107144219)) (lf 15906414733) (lf 1056887) (lf 8855220860888101011472)) (node (node (lf 8486285992611741450374) (lf 101162049536036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 51133398212635) (lf 3260741) (lf 1135023662652096536)) (node (node (lf 130853629116558) (lf 107756703416368) (lf 130853629116558) (lf 130853629116558)) (lf 1108016365720617126) (lf 107213658325016) (lf 9150539919346505515054))))) (node (node (node (node (node (lf 1204357) (lf 1135002771931267118) (lf 1204357) (lf 1204357)) (node (lf 62125695688745) (lf 134148203708464) (lf 62125695688745) (lf 62125695688745)) (lf 16040960235) (lf 116561319460888)) (node (node (lf 11745222795) (lf 118756383457288) (lf 11745222795) (lf 11745222795)) (lf 102816283967642) (lf 1135043461982863572) (lf 963883583041880142)) (node (node (lf 14698127515) (lf 891794094777827348) (lf 14698127515) (lf 14698127515)) (lf 16040714443) (lf 115457138689183988937637950) (lf 7896026197850478526480)) (node (node (lf 22542605918217) (lf 111055640952868) (lf 22542605918217) (lf 22542605918217)) (lf 9224371956933029609626) (lf 3162451) (lf 131948912312344))) (node (node (node (lf 10000343173) (lf 630578718649188360) (lf 10000343173) (lf 10000343173)) (node (lf 3825623077) (lf 134148204068912) (lf 3825623077) (lf 3825623077)) (lf 7584211023) (lf 878301993364799516)) (node (node (lf 10805715081) (lf 765688905688498188) (lf 10805715081) (lf 10805715081)) (lf 516143) (lf 13872528070710259515496) (lf 1117024662070427760)) (node (node (lf 8117288054694580748428) (lf 9002893894868871446548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8929206032956583854226) (lf 17249050865) (lf 9150548910053085855760)) (node (node (lf 12349415590) (lf 129756868476964) (lf 12349415590) (lf 12349415590)) (lf 16980353237) (lf 3482023) (lf 8855220867485170778140))) (node (node (node (lf 22541666230281) (lf 882780298319003656) (lf 22541666230281) (lf 22541666230281)) (node (lf 7852236821) (lf 1062957271447273532) (lf 7852236821) (lf 7852236821)) (lf 13577312605488510992432) (lf 92369916264488)) (node (node (lf 5704458261) (lf 882782497342455820) (lf 5704458261) (lf 5704458261)) (lf 1026937276495052932) (lf 1153058410180837560) (lf 1116971880478343184)) (node (node (lf 1269911) (lf 828755793682972708) (lf 1269911) (lf 1269911)) (lf 134705007239381) (lf 3490073) (lf 783718697226534936)) (node (node (lf 2885984269) (lf 828755793951522858) (lf 2885984269) (lf 2885984269)) (lf 1892581) (lf 3408255) (lf 9297942731852075089960))) (node (node (node (lf 11476787339) (lf 828737101985349640) (lf 11476787339) (lf 11476787339)) (lf 3825655833) (lf 16846315731) (lf 1135002774548742190)) (node (node (lf 14429642887) (lf 747678904554389524) (lf 14429642887) (lf 14429642887)) (lf 13893197963) (lf 114852675792889672121417788) (lf 7600815242275805528080)) (node (node (lf 1466531) (lf 6979715108) (lf 1466531) (lf 1466531)) (lf 9076798002144061571270) (lf 3359031) (lf 1116988373152940056)) (node (node (lf 11068532865973654683660) (lf 882803388063301680) (lf 11068532865973654683660) (lf 11068532865973654683660)) (lf 7852564549) (lf 954870333050617872) (lf 9150666016837537234984)))) (node (node (node (node (lf 1204359) (lf 1080963973644025910) (lf 1204359) (lf 1204359)) (node (lf 7583703057) (lf 107759119401008) (lf 7583703057) (lf 7583703057)) (lf 16040943787) (lf 13087014936)) (node (node (lf 13892968591) (lf 765688905285795852) (lf 13892968591) (lf 13892968591)) (lf 1126002723126591642) (lf 8121147479) (lf 1135020366734786638)) (node (node (lf 14698373275) (lf 1098959680723877908) (lf 14698373275) (lf 14698373275)) (lf 1974479) (lf 2105567) (lf 9150404794865009737744)) (node (node (lf 57727112241161) (lf 6979813412) (lf 57727112241161) (lf 57727112241161)) (lf 68725987057755) (lf 3473751) (lf 6420223628153316507676))) (node (node (node (lf 13221666949) (lf 666607514057605128) (lf 13221666949) (lf 13221666949)) (node (lf 7852236851) (lf 118759201669170) (lf 7852236851) (lf 7852236851)) (lf 16175194343) (lf 89620667432988)) (node (node (lf 10134659219) (lf 8707628891700623392780) (lf 10134659219) (lf 10134659219)) (lf 17181376672) (lf 13872528070710125199416) (lf 1135043458626453624)) (node (node (lf 270363) (lf 9002956945263654748180) (lf 270363) (lf 270363)) (lf 51132995624981) (lf 2105585) (lf 1080943082923098128)) (node (node (lf 1400875) (lf 91266444820518) (lf 1400875) (lf 1400875)) (lf 778331) (lf 3375481) (lf 8855419025868775440412))) (node (node (node (lf 92918464454791) (lf 1062924286098178056) (lf 92918464454791) (lf 92918464454791)) (node (lf 93696104730989123407855638) (lf 134154915053628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16175194349) (lf 1134999476013858856)) (node (node (lf 85771907383428) (lf 118756651532300) (lf 85771907383428) (lf 85771907383428)) (lf 118211393151111) (lf 8255135803) (lf 6715317483540607893520)) (node (node (lf 1318945) (lf 945849385739436068) (lf 1318945) (lf 1318945)) (lf 134704738771093) (lf 3490077) (lf 963862685005709336)) (node (node (lf 7315218445) (lf 1062942977796046890) (lf 7315218445) (lf 7315218445)) (lf 1876131) (lf 107212047581200) (lf 8855256902879259574312))) (node (node (node (lf 1155085) (lf 118756382998536) (lf 1155085) (lf 1155085)) (lf 3825541145) (lf 2007157) (lf 107214598307894)) (node (node (lf 10330320810210796666888) (lf 81367887282196) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1663117) (lf 139104664527069) (lf 8855193839290336739344)) (node (node (lf 100617059377319) (lf 97860561813540) (lf 100617059377319) (lf 100617059377319)) (lf 9076798001593970114710) (lf 3522871) (lf 1116992771199516696)) (node (node (lf 91277957943850287122169870) (lf 101159096746032) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16443547845) (lf 1080953530431176720) (lf 8855256906177794457646)))) (node (node (node (node (lf 1335435) (lf 9298239996915272777818) (lf 1335435) (lf 1335435)) (node (lf 102816619585683) (lf 990900775847247920) (lf 102816619585683) (lf 102816619585683)) (lf 8389533805) (lf 136352529055768)) (node (node (lf 10035172900632860393480) (lf 882782497342259212) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 4094124061) (lf 16712130791) (lf 1080983768276009050)) (node (node (lf 85837127537679366701088780) (lf 801722104512135188) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1728595) (lf 1153058960071049438) (lf 837748701971038224)) (node (node (lf 31338833158153) (lf 118760409694244) (lf 31338833158153) (lf 31338833158153)) (lf 53332555767837) (lf 3408225) (lf 756690505747988508))) (node (node (node (lf 13355786375) (lf 8707529810309797806088) (lf 13355786375) (lf 13355786375)) (node (lf 4094107685) (lf 1098997068280528946) (lf 4094107685) (lf 4094107685)) (lf 16040943791) (lf 1116982328255512604)) (node (node (lf 12013723795) (lf 882782497342357516) (lf 12013723795) (lf 12013723795)) (lf 614467) (lf 141303956283609) (lf 819734300642705424)) (node (node (lf 221199) (lf 9003001981259928535060) (lf 221199) (lf 221199)) (lf 64327672045637) (lf 3440913) (lf 9298239956233342550032)) (node (node (lf 1053944579064422562) (lf 93462515286058) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1827031) (lf 3506553) (lf 1134992876326617116))) (node (node (node (lf 756683911430455428) (lf 747672311913824264) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 100617327796375) (lf 8117513256112264724548) (lf 100617327796375) (lf 100617327796375)) (lf 7852679251) (lf 837765199141748782)) (node (node (lf 116558702747780) (lf 7305793435686459179020) (lf 116558702747780) (lf 116558702747780)) (lf 1035945575395639430) (lf 16980598971) (lf 8043483056850111528976)) (node (node (lf 2214797329) (lf 1062942977795899428) (lf 2214797329) (lf 2214797329)) (lf 9003002017000365523092) (lf 3440927) (lf 1116985074618007576)) (node (node (lf 4094042125) (lf 8707746001783609655338) (lf 4094042125) (lf 4094042125)) (lf 1990891) (lf 878294295977984016) (lf 9298113868637915480104))) (node (node (node (lf 9731940485) (lf 1098953083654111240) (lf 9731940485) (lf 9731940485)) (lf 12416639145) (lf 8389566549) (lf 1135007172595253302)) (node (node (lf 10330428900450345582600) (lf 118757188206612) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1941725) (lf 1153060609606910172) (lf 7600842263873569800208)) (node (node (lf 127005875314855) (lf 1098976173398310948) (lf 127005875314855) (lf 127005875314855)) (lf 16644776148) (lf 3547567) (lf 116554675683352)) (node (node (lf 96218677297294) (lf 101162049536048) (lf 96218677297294) (lf 96218677297294)) (lf 16577781959) (lf 1135014318145765392) (lf 927837187193028654)))) (node (node (node (node (lf 7158066364012550996100) (lf 5460866824533992112136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1089973376620322978) (lf 129756868476976) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 16980517101) (lf 878294296783290396)) (node (node (lf 9731956877) (lf 118756651335692) (lf 9731956877) (lf 9731956877)) (lf 8389107741) (lf 16577781975) (lf 136352529055840)) (node (node (lf 85837127663781805736230924) (lf 1098959680723976212) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 120410953392339) (lf 8658034801) (lf 9150512881256066826256)) (node (node (lf 57728186064937) (lf 108858631045156) (lf 57728186064937) (lf 57728186064937)) (lf 14832853205) (lf 3514795) (lf 6715398554930970476572))) (node (node (node (lf 13355901063) (lf 74770012209160) (lf 13355901063) (lf 13355901063)) (node (lf 7852204069) (lf 1098979471933276216) (lf 7852204069) (lf 7852204069)) (lf 8855513644349823500462) (lf 783718705078321192)) (node (node (lf 14161436819) (lf 1062926485121531916) (lf 14161436819) (lf 14161436819)) (lf 1663171) (lf 1153058410315284696) (lf 963849490866044944)) (node (node (lf 1319067) (lf 118758396182564) (lf 1319067) (lf 1319067)) (lf 119311307530437) (lf 3375385) (lf 981870486713761816)) (node (node (lf 4094042155) (lf 801734196187250730) (lf 4094042155) (lf 4094042155)) (lf 12987084341976450695200) (lf 3416479) (lf 8043564134837543878696))) (node (node (node (lf 5033271307) (lf 7305676339897124077576) (lf 5033271307) (lf 5033271307)) (node (lf 1107986675685179542) (lf 9003002007648207601732) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16443662547) (lf 95668451147822)) (node (node (lf 5838921751) (lf 891789699013197836) (lf 5838921751) (lf 5838921751)) (lf 7047012361) (lf 16846250171) (lf 9297861653864642740240)) (node (node (lf 1319069) (lf 4026925092) (lf 1319069) (lf 1319069)) (lf 12618104422856248573974) (lf 3506477) (lf 954858784151683096)) (node (node (lf 7315365925) (lf 9002956957358282653738) (lf 7315365925) (lf 7315365925)) (lf 1990819) (lf 878301992559493136) (lf 9298140890235679752232))) (node (node (node (lf 5301739535) (lf 1062924286098374664) (lf 5301739535) (lf 5301739535)) (lf 94905178124558541550665754) (lf 139104933028053) (lf 1080971125435793466)) (node (node (lf 6107389979) (lf 765693304540315668) (lf 6107389979) (lf 6107389979)) (lf 1062970471896088716) (lf 1056879) (lf 9150368766067990708240)) (node (node (lf 8486322021408760414342) (lf 1062950674377408548) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 50033349713947) (lf 3162443) (lf 1080981565829988376)) (node (node (lf 1071952929991475342) (lf 14496006192) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 8121098345) (lf 95668450738200) (lf 9298113871936450363438))))) (node (node (node (node (node (lf 1335429) (lf 9150666020136072118318) (lf 1335429) (lf 1335429)) (node (lf 62125695688721) (lf 891820483057057840) (lf 62125695688721) (lf 62125695688721)) (lf 16846266603) (lf 117658683621400)) (node (node (lf 13892706443) (lf 666609713080860684) (lf 13892706443) (lf 13892706443)) (lf 137451504287914) (lf 1135041812513980628) (lf 113262784675918)) (node (node (lf 12550627475) (lf 118757188304916) (lf 12550627475) (lf 12550627475)) (lf 16040714439) (lf 2105595) (lf 8043600150440423374864)) (node (node (lf 57727112241189) (lf 115454224334884) (lf 57727112241189) (lf 57727112241189)) (lf 9224371956382669815962) (lf 3277139) (lf 138546787385368))) (node (node (node (lf 13221568645) (lf 7231754255613330292744) (lf 13221568645) (lf 13221568645)) (node (lf 7852204083) (lf 1099008059235991600) (lf 7852204083) (lf 7852204083)) (lf 7584210991) (lf 837759151358033948)) (node (node (lf 720655664502898824) (lf 6789167508031340363788) (lf 720655664502898824) (lf 720655664502898824)) (lf 17248493729) (lf 13872528070710259515448) (lf 1135039058432458864)) (node (node (lf 990879889489084556) (lf 972886381095862292) (lf 990879889489084556) (lf 990879889489084556)) (lf 8929206034056095482002) (lf 2105597) (lf 981863890047156240)) (node (node (lf 11342758024) (lf 134154915053604) (lf 11342758024) (lf 11342758024)) (lf 14832803997) (lf 3506545) (lf 9150368772665060474908))) (node (node (node (lf 1677860873) (lf 891787497707962376) (lf 1677860873) (lf 1677860873)) (node (lf 7852040213) (lf 118760543928380) (lf 7852040213) (lf 7852040213)) (lf 13577380161132323242032) (lf 107213658783784)) (node (node (lf 5704491029) (lf 891789696731414540) (lf 5704491029) (lf 5704491029)) (lf 1630279) (lf 2056315) (lf 1134986279256260624)) (node (node (lf 1269903) (lf 93462515236900) (lf 1269903) (lf 1269903)) (lf 121510599237781) (lf 3375389) (lf 819747494782369816)) (node (node (lf 7315218469) (lf 882798990016872490) (lf 7315218469) (lf 7315218469)) (lf 1925349) (lf 3441023) (lf 7822239234749645635624))) (node (node (node (lf 11476885643) (lf 74770817613832) (lf 11476885643) (lf 11476885643)) (lf 8120639543) (lf 16846315699) (lf 1135014320159031342)) (node (node (lf 14429905047) (lf 765693303332306964) (lf 14429905047) (lf 14429905047)) (lf 129207314800843) (lf 114852675792886373586534460) (lf 7822176171160722800656)) (node (node (lf 335909) (lf 129749620228132) (lf 335909) (lf 335909)) (lf 8191327264458147414166) (lf 3408183) (lf 1135002771930857496)) (node (node (lf 26941189349415) (lf 97863514603568) (lf 26941189349415) (lf 26941189349415)) (lf 6778560549) (lf 963877532305375248) (lf 9298239969427482083368)))) (node (node (node (node (lf 1335431) (lf 9150666024534118629430) (lf 1335431) (lf 1335431)) (node (lf 62125695639569) (lf 1062957271447273520) (lf 62125695639569) (lf 62125695639569)) (lf 16846250155) (lf 131952334995480)) (node (node (lf 26939175854093) (lf 76969035464716) (lf 26939175854093) (lf 26939175854093)) (lf 499771) (lf 8121147447) (lf 117660831187030)) (node (node (lf 1286173) (lf 801722101559345172) (lf 1286173) (lf 1286173)) (lf 1695889) (lf 2056439) (lf 9297978747454954586128)) (node (node (lf 31339370061861) (lf 129749620326436) (lf 31339370061861) (lf 31339370061861)) (lf 53332555816989) (lf 3490135) (lf 6715371533333206204444))) (node (node (node (lf 9597689991) (lf 666607514862911496) (lf 9597689991) (lf 9597689991)) (node (lf 3422855189) (lf 1062947375842558002) (lf 3422855189) (lf 3422855189)) (lf 16175194319) (lf 107212853477404)) (node (node (lf 10403094675) (lf 801717702841729036) (lf 10403094675) (lf 10403094675)) (lf 2097312) (lf 136905775554777) (lf 702640708586242064)) (node (node (lf 270359) (lf 990910675210174484) (lf 270359) (lf 270359)) (lf 64327135158341) (lf 3285391) (lf 1116971880478933008)) (node (node (lf 3959808043) (lf 118758396723238) (lf 3959808043) (lf 3959808043)) (lf 778327) (lf 3408249) (lf 9150566931048665137180))) (node (node (node (lf 92918464454789) (lf 1098953083654012936) (lf 92918464454789) (lf 92918464454789)) (node (lf 93696104730989123407757334) (lf 129749620686908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 17248952557) (lf 1135014319756378152)) (node (node (lf 116558702747794) (lf 990868890009960460) (lf 116558702747794) (lf 116558702747794)) (lf 1035945575865442498) (lf 16980599027) (lf 6862891436130552741904)) (node (node (lf 2214830105) (lf 118758664650788) (lf 2214830105) (lf 2214830105)) (lf 134704470204565) (lf 3522845) (lf 981877083783626776)) (node (node (lf 4094042149) (lf 1098971775351881770) (lf 4094042149) (lf 4094042149)) (lf 1925351) (lf 734172510832263184) (lf 9150404808059149271080))) (node (node (node (lf 1946296333) (lf 990866690986606600) (lf 1946296333) (lf 1946296333)) (lf 8120639529) (lf 68727597867093) (lf 1080963977066709046)) (node (node (lf 10330428900450345598996) (lf 891794094777729044) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1810629) (lf 9445872513900345131228) (lf 9150341744470226436112)) (node (node (lf 96218610196615) (lf 891810587452260388) (lf 96218610196615) (lf 96218610196615)) (lf 136903762043093) (lf 3359035) (lf 954865381221548056)) (node (node (lf 91277957943850287122137102) (lf 882806686598234160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 134156258156740) (lf 1116982327450206224) (lf 9150404811357684154414)))) (node (node (node (node (lf 1597579) (lf 9298276025712291807322) (lf 1597579) (lf 1597579)) (node (lf 133603213631667) (lf 108858631045168) (lf 133603213631667) (lf 133603213631667)) (lf 16175177963) (lf 138549404860440)) (node (node (lf 10035244966473436872716) (lf 891789696731217932) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 8389107771) (lf 16712130775) (lf 1117012567442522202)) (node (node (lf 85837127663781805736280084) (lf 9002812830075578630164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 50033618231379) (lf 8658067577) (lf 9150422809263519252496)) (node (node (lf 57728185999397) (lf 107759119400996) (lf 57728185999397) (lf 57728185999397)) (lf 68725987057693) (lf 3440993) (lf 8855193845887406506012))) (node (node (node (lf 11208351879) (lf 9002677715489687502856) (lf 11208351879) (lf 11208351879)) (node (lf 4094107669) (lf 1098976173398753330) (lf 4094107669) (lf 4094107669)) (lf 16040911055) (lf 1116999920441557020)) (node (node (lf 14161207443) (lf 891789696731316236) (lf 14161207443) (lf 14161207443)) (lf 680003) (lf 141303956283577) (lf 837748699420622864)) (node (node (lf 188431) (lf 1098959680724336660) (lf 188431) (lf 188431)) (lf 51132995510293) (lf 3457297) (lf 9298275985030361579536)) (node (node (lf 1053937981793255562) (lf 882798990016774186) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1827023) (lf 3187075) (lf 9298239962830412316700))) (node (node (node (lf 92368171745412) (lf 765686706665242632) (lf 92368171745412) (lf 92368171745412)) (node (lf 828762948696850582) (lf 9002956971651933814852) (lf 828762948696850582) (lf 828762948696850582)) (lf 7718199347) (lf 963865988708352046)) (node (node (lf 1237015) (lf 972885281047347212) (lf 1237015) (lf 1237015)) (lf 8486466157489704943750) (lf 16846315739) (lf 702640713149677584)) (node (node (lf 6509830169) (lf 1098971775351734308) (lf 6509830169) (lf 6509830169)) (lf 9003002018649834291348) (lf 3490079) (lf 1134999473395925016)) (node (node (lf 7315365937) (lf 891806191687614506) (lf 7315365937) (lf 7315365937)) (lf 1925315) (lf 783715955024183312) (lf 9150548923247225389096))) (node (node (node (lf 10537279629) (lf 801715504489578504) (lf 10537279629) (lf 10537279629)) (lf 16711622839) (lf 139104933028083) (lf 1135014320695902262)) (node (node (lf 1269787) (lf 81370840072212) (lf 1269787) (lf 1269787)) (lf 1810573) (lf 1139548161054703836) (lf 7895990169053459496976)) (node (node (lf 6715398561535624495238) (lf 101159096746020) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1794139) (lf 3178821) (lf 1080980466318344216)) (node (node (lf 130853629149350) (lf 1062950674377408560) (lf 130853629149350) (lf 130853629149350)) (lf 16577781927) (lf 107212852920344) (lf 9150512897748741242926)))) (node (node (node (node (lf 4630683653) (lf 630578717038575624) (lf 4630683653) (lf 4630683653)) (node (lf 1089971177395601554) (lf 134154915053616) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 16980484325) (lf 783715955829489692)) (node (node (lf 9731956873) (lf 990868890009763852) (lf 9731956873) (lf 9731956873)) (lf 8389107741) (lf 16577781943) (lf 138549404860512)) (node (node (lf 86322065875085) (lf 7748515297854340235284) (lf 86322065875085) (lf 86322065875085)) (lf 133605092925651) (lf 8658034785) (lf 8855391997673941401616)) (node (node (lf 57727649128457) (lf 1062958370958917668) (lf 57727649128457) (lf 57727649128457)) (lf 139103053766869) (lf 3539297) (lf 7600842270470639566876))) (node (node (node (lf 13356032135) (lf 801715503818375176) (lf 13356032135) (lf 13356032135)) (node (lf 7852204053) (lf 1062968271664152632) (lf 7852204053) (lf 7852204053)) (lf 1974385) (lf 878301994170105896)) (node (node (lf 1220629) (lf 1098955282677366796) (lf 1220629) (lf 1220629)) (lf 1728707) (lf 1153058410315284664) (lf 981863889643962384)) (node (node (lf 1319063) (lf 91266444738596) (lf 1319063) (lf 1319063)) (lf 134704738771155) (lf 3408153) (lf 85768349646872)) (node (node (lf 3288686605) (lf 7453286339975785627690) (lf 3288686605) (lf 3288686605)) (lf 12987084341976450695200) (lf 3441021) (lf 783718700582027304))) (node (node (node (lf 9597722763) (lf 765686710423339016) (lf 9597722763) (lf 9597722763)) (node (lf 1107986125593821334) (lf 118760544206918) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16443662515) (lf 107214061436974)) (node (node (lf 12282159251) (lf 118756651892748) (lf 12282159251) (lf 12282159251)) (lf 7046995977) (lf 16846119099) (lf 6420223621556246741008)) (node (node (lf 1319057) (lf 107756703318052) (lf 1319057) (lf 1319057)) (lf 119311441748167) (lf 3359023) (lf 981880382318559256)) (node (node (lf 7315169293) (lf 1062968270724628522) (lf 7315169293) (lf 7315169293)) (lf 1597603) (lf 837759150552727568) (lf 1080956277062631464))) (node (node (node (lf 5301985295) (lf 972885280778911752) (lf 5301985295) (lf 5301985295)) (lf 94905178124558541550600218) (lf 136905641205973) (lf 1116994973108994106)) (node (node (lf 10537361555) (lf 801722100888240148) (lf 10537361555) (lf 10537361555)) (lf 12322920488879339945998) (lf 1007735) (lf 9297942718657935556624)) (node (node (lf 8486322024707295297670) (lf 1098979471933243428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9224371956933029675210) (lf 3359055) (lf 119853210615832)) (node (node (lf 3288719401) (lf 120952453562416) (lf 3288719401) (lf 3288719401)) (lf 66528037642281) (lf 107214061027352) (lf 963865984212058158))))))
set_option maxRecDepth 524288 in
private def p15549 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x135a57cc0b104352bde073836a95eb29ac579c5c909c51fde03e807b0fed2bc6193835494eb146c53a4aef857e0af41c04aed8426278a575c08d03f52ba6012805315830034066453f8a7e044a2c0cac10b0114d607a853501292b9e2a0855095cb00a403c4ae3818203640774ae187f200fc16a457b811a15ea56fc43b06252b7601285bb00390d3e1a78a7695b702c40684ad98b16165a2d4c42500fa16a256bc47915452a362968a8881ff03fc08084888a770364079440182be2a3204dc4010092111429d809a84ab095410f4ad587822ab407a4ac9884e01ec2c98599150e14dc2d18a8f1592025a569c4d90512118e231851495a30574567c52d055d2b3621481ec9597057454b4ac9839a111a563c03500a52b1603d84270b5109fe07c84cb04fd2b0e20481b49583162c1804a8b9516111a55fc3c1155a03ca29ac5410a692ade0238ab701352af603f82e295670e5c09a43bf89be0e1a09ac153041a01bc1df8ab30b3204d429b809695770b2455cc49101ba0c022e0c10d0709154e26885528a9f153c2e04ab78a6e16641e04ab382a62aca035c2e500d52ad608684df0709112e289836a888b112c27e844483f302040fc4481883e12042774ab3877e2a6e2a48118953303e408c453f89a214fa545c5a707812a0e104883c8b4f166c2d3457b887607e2297c52f0af529d653584e50b9316ac2ca45c7831a25922e2c34700b5170e1ae85928b7b057415845bb805e00c40a545b794ea0efa2d4c097088e14ee29d85a88b67146c2d2c39714d5167621881f68aeb02f42348220877b00a45414305857a0c1218cc51f0779081628c8a8a82d708140b542c183ba2a620f6c2a503d9093e151824e85670acc16042b7856e0c6217fc3b105fd15562ba85548adb15d42b6453b8aea14ea09dc59d027515362ce854c8a73167429c45458b3a15122d1c5a50b45160e2d285828ac716cc2b1458b8b66162a2d5c5bd0b7515c62de85708ac316f42b0435d8b860d722c4c5c30b1115fe2e1857e8adf170c2b745658b8615922c8c5ab0b2116162db85848a0b172428245598b8a14122abc5c70a0904ee2ab813a8aab156409d45518aaa04ea1aec551027509f6150827c84ff0a8413f435b875e0d6a180c3af06b90b8e1d88300856b0ad4171431b856e0c6a535c3ab07790ee61d583b887770eac1dd42c585720b12520c16115350efe0ac83be87cb0acc1f24a39806a28e226bc2a114810ece1d984d686170edc18541b382c606ca0dbc163036d06d60b181b486ff0ecc1bf42e9857a0ba21dac16514d505f60b0817c82f305840bc417f82c205fa0dcc1630371086e0b2821a843f059410f4327857e0c9a0bbc16102ed0b5615d82d486db0ed41b6436b876a0daa1b4c3b506d108760b2821c8443059411042d785760b5a169c2bb05a50b3e15d82ce85a30aec1684325857e0c921b2c3b506c90d9e1da8366870f0ecc1c3438387660e0a1c0c3b307010e161d98384952b058c54a4a9f87be2a7a558c15d151929e61da8a78947f059451f4aaf81de2ab62cb85418b6615022a9c5530275163e2ce858e8ad316cc2b44aab88621142554c089010a007252ac3d3002205ea199c33314a92a9e28f839514c2054c2cf81170a9f15d42a74aa589aa0a1a1e0c3ab07810b1601382c4954710b421583e09543165c2d8c5b30b6129861d58153072a0ef252ec93514ba0cc45304a9f87a600440be4a9d801200440284a9b806605f21fbc3f707e6145254cc1d703c2223a2c3c4d505110ab629382ac8abf161c2af4a978206049a54ac41100d206e252fc51708e2138a52dc15d055110d621c843507c1294e52f8a5b05ba294a52fc2df05b6297a182c30505d12a4e2878507098529be1fc8a6e9523149c27a4a8f884e0a94103807b03d92a3629382ae9517109c20a8446877f0eac29083be9513057c157424d85460932543c5c30abd15262ca84d18b7a1522267c4d1099e0f820bdc16102f529be0b08a6e83df14ac13b82b082d7109c0b581ee89af135c19183828b3716742cd4a85805202bc00e4a41899a03f413e44dd89ba10ac28a4a3f88d202f410f44c5810204ae0af80a6825304a409e812a8983131428484c094730f2c1e282d292f328e451f8a41048625e2541c079023e04840a54a3f92f20fa451f81dd14712a0625080e704b529fe005800300a529f6005800314f7028402943e587ca007c19d82c094f312840738368869b15142ce85b481ab0d3402d40cf886207ea02dc0d5000a033a02cc05b000201622d0c0cd015f02bc056814a89f30edc21d830a89ef13dc28384f88b0f170c2d0457d8b6e15f2297c52f0b0d29de15c82c494eb026c539c5990a6f169429b4a7181c2039400e40df81c6037c00e4a6f807e05f2536c15d055d16e62b785c30b7129ae058821e89130134027801c890b12241e48484947b25fc45281df137525fe0e981d1037622b24b5c88f12ce07344a14881934a258c0ec889c844f0b6416f8880844b05841e8821702fd088e111897f044e26441128a30844725ac11c8223046a25d24fcc9f9047208d44b44a2b8a0e040c1444227844e08f44b64a2992ba08c44f1497f945225ae4bf822d048625aa4bfc97f045228aa4fcc95b048627e2514c977145208c451e4a69806e00ec0a54a6783c2075c0e588a494cb072c0eb81dd1285) (q (ReplayFast.packedGroup 6 0x26a656f86ec934b147c56249a182f600fc51c496f874e0bf2403c10709111cce40382010e6521fe43f827104ce1ad243fc70d04ca1b123f2c2710fc9203e407827104ce1daa407c80f04ca1e22426c84d1351213e427887e85870b0c1f748ef934223bc119896e907300c41b646ed8dda0834101820b0dbd05ee01f817a831720e40c5884a914726940e0894e90ff25540df88a2909f07640e0888c8f830f0c4274227910a089c43f46ed8f821bb40ff86fa8f83080410487c096e31b0c100876285ab00f41b182d48f532dac3d44b6f8e162dae0ab8b6a8fdb080440387ed0ec620040ac8b6b891e036428f8b6a96db120435d4b6b8782165c5b4c5410ad216c412680ef0466129a5b3c48106e92d9628b8471094d2d8e58781b696c300cc018825e96bf147c4cfc157078126664d48999133d2a8628f8aa096bb03043c14b5b81de04cc0894b598292029a5a5c15f05612c56009807895ab0e9427741f383e62c5456a4aa195420f0258ac1d7131907d604081f495ab07cc4d444438b32168c2214ac985be0284421499985b226623f3c13d028e029a2e0c2d9118d110601a82d283e70f1c22085c103ae07043ed894705e6018c4c081b7087607cc3f381a68b8311041e387db131e0bcc0de899912aa018c0db81f30b8128e621d893692830c1c49b45c1834e0b642e0899e8fcf28e416c8982888311043edc7db03ae075445147db912607644c745c1860e28e2220c3c70a22142c17b82ed09ea11040eb81bd12aa018c0db81f31282062c53685c10fce0a7c3cb45c1841a0abc0af86f1053e1b22220c5110a1613d44c5898f088207044a38063169606dc0f9893b031629b43f38797072217043ed484d93320b7c4264ac582ae2b52048c15701212ade1038ac488170834564420f82aa2ada04dc20f01350c162058304856b007c15a446f8a2e11ba470c38d1629095601d82548b3723842cd4b198a322c622b8c1530ae114ee0aa853a833b08040ce460982a6182208cc38f023112061d2848095670a7c559431987560c62102c203040905ae152816a82e714b415840e381c605ca58bc4a1162d16ce0a985b2833b07fc2e9418f9082063c0ce884a96af00940684af789422bda5a9c3a116a50936247824c96ab29ac57d82e296a70c7451bc105070528ce0138052926f0fc416941a18072052a0b9c17304b906560cd81a1032924a64948913045223d2494c241045625c2488c911046208bc49449119222091c5194915926e28dc1238914926f08c41178936876f0edc041814a962f2c5c073833f06d518261c78a6a8c0f181c30483e0925f0e544974b5182aa055c3974249842609225a7c43307c12d3620a8519088d2d2e03181b89693142c28884ee823303ec08c4b4782a6045a08cc15302312c4e28f8b12953700cc029431b8a3e2a6a02ec37906360172520c1a31481205603181b68b6f05642db47b7902a1eda069c01301a5205640a838f10312d1620481b8959b102421045a78b4e111a055c379015502c622f80b104412a8655084aa8f0f055c3c1c0ef0a82165c1e0450d88be08820a1c50d02860aba3bfc02d0696034239ec73d0f0e1dfc1cb87828f0f0e3c1c88786907f01fc5664559883a0c4a26bc4cd0ab2135a418c03300ad1d0e01a82d08e7f146c273446f87560e4c23783191542129a39ec73d0e861cfa416c52909850f0e1e18231046620b21e1c831048e20fa18dc3c306352d0e269837e96830dd424b8370967f09440be4b3d84a2087a59dc4a1162d115e29782b2815702ac22b831a94f7008c53d4b398a5e0ada15ac3310565017602e837905692cde0198afc966b028457e4b3381b62c4c1a6c34d01dd2cc61ea8482843b087410d83d1001a05fa597c3f9007e05fa596c35f006a0b5253dc03514f52cae00980d0869f00b41a74b2981660342593c3ed06920b121a7c3ed069d119e0b1816103ed118e233846289cb132c2724af38a12144c228458d871a132428d81530b660a74579458980ee056c093458380fa16342c485830b260b8c27e8b20964b043426f838295eb146c57a4b23893e097a590c15907812c7e0af887b84f221ea58ec1fb142f142c536427f853e06bc13f4571872e04622acc5710ab1283650b82db14191f561cb87d4832b06544b2497b8b92139a43dc52b05612106420887b12f606444fa487b833e06644ad484190ca21ec0c988409637238c2b6859e950b018c0b18a849537054c07d838f153629aa586c26b1619238e13580d9091e093a470c8e103be07644b248e19176074c450459b9352288c0e888e28b1f123458985b50b36163c1e0812f06b5220644088e103be074c45c48e1943a07444704b19882a139a58bc0e706d91d0e1c68742962b132453a4b13891a129a586c0d9161902ee05d80b702952c460138056952f049c54b810103712c3e001800b00ad2c3628f8abf82ae2afa585c10302952c26081828a8a77011c29d4255844a0952035c101010e01aa583c95d116607144da45c380c616a620481b68a97040c2c34547841201bc44742a18a4205642d440eb804601e2048c3ab01b6170c1e0408f81f20a840a880910226023c04985510a8203aa048c54b0a8e15041ae809101d52c161f4848295d710ec5754b03808e03ca580c0c1029e045a57fc23110e92bf6012805295f7160c2cc44d78426) (ReplayFast.packedGroup 6 0x3ba382c39708e214d629a8a6a8e0309d45a546f796fe2dec37b8b7d04d62daa21bc437169d1bde254850b087e26a437646f5871213ca076caad01d91bce1918a368de30314239811c8d7f03640ab826516b90d961b4836501ca0b4a35ec2bf05760d9235cc165057e11a41f0446b843611aa35ac02300ad163e11989708b1b055c0618aaf14c113ee4ce82db132d12a62858a89095112b618f8374895310c456f419b895a13ec254418f831e066c42045818aca09322a7c54f041207fc37e454f8f86080437745358b2e16542d885ab094e13fc52f44e386d6249c1b244bf80ca06da240c0c50f21067e0cf88a2869b20144058b6b0fe10cf60ab80d90b910b8e03f80dd05c5045e26480fb09c6153c08b42e3859212442c0419f8376074c4ef4193836e019405341838326060c42a41918a362afa097c33d06d9046e08d8311025d06260cf8189032224fa161c97f109d04761a684a6823704bc217811d023612fc28582c30d7201fc2c782e314da1aba171c6c50a6a1b0428f85110a16108c28981530782165c2c985b10afe0b8c16382c90d7a1ad4158813f06d60db41ba831d09021afc2c686c68d6b098413a84a7091e1ad229ac5110a1611c42398b6d0d8d0b0e0978ad1025e047408d84bf0586142c15585110a16098413c82750db61cbc5a8870d018203642e48397072a1cdc24087208587106c2178ad10a2614d413a80e3126e09c4251897905860dca2cdcb1707dd14d613882a50a2214d438d86d70e120ec403f814f01820364077853d0aca0d7412680f701f2084414487148a6b09c425185110a16108c28981570dca2dac2cb85930e021b342a0858b0afe01fc14c80c116ae0b8c4d280ef0e0a0b1c2cd80d706d62d9c38744bf825e10c408d811d085e106c2c786fd0dea1acc37c81570dca165c2c58b570dee144c1388b6b0de609d40718979126e0b0e1ba8b17058511be060846e812709c428f809282370804097811d085e10c4285842302361d843ad81590b1e01f43b2851f0782165c2c985b10afe0b8c29a84bf10c201bc5368738897f010c16e84be8a6b1444285847108e61d9c240875c897f12b413081aa823704bc100842f0862142c08d87f5008e163c03e880304e212fc299ca6d0f4512fe0aa806f018214d208dc12f15a20554097811d040210bc21885110a16011c378858f0f4e1fdc14c806f018212fc04a84810a66046c3fd458f823a142c36f44bf82aa0a6403780c10b1e1fe4405807d097e025423f85330ffa046e268839502351bc628f8047161a08042858271158a03044d4879c8dcb147c1e046df84f20aaa2e4caaf077504760978431023a08240ff86b3009609b42858a6d08621acc365841b0df2053c06085110a1626942c780f10dfa1bfc2a0847b0b2e2764277411d825e2b4408e425f81ce097a08ec12f0b92016408e841b0dd61ac4364814f01821444285858f0de21204373805b072a20d441981d905ee207208ec41b0d621b240a7843101820a6436f842f0dca01fc288850b08461d0437884810dce016c375839507761654268811d03b2074447c474188361ac4364814f01820a64375859b8a360e5c2a48b5500da0b742cd45c9886210bc10087450f76011c2e48ad10f19172603e81550a22108c14c806f0182025429885330afe134417f811d02260b841c480f701f60e143de458f81820a742d983970b2e16542a084d101da04cc5a3446f853a15220f9c7c504021bc2097c50b151204bc2e481f307d214443618b7104121d4c25f87c10f12203c3b5848f0d861e140ac841f0a3e104c3c5829b08e211bc47088f70eee1e043a083a7146e2d4c18a858f0ef904b622188ef05ba04b22e4c50b151208340f983e90fda12fc09785c90d890d6e06e835a8b93142c3608a6d0d5e172420f86c68b930a642e448f7872e16cc14e897a8fdb142c544812f0416083435845c988e21722049c29902ae0f042ca84d101821e0c56281330126044a26bc2a309ad1f0613a816d034914fe07c853e8887245447b8973135504b609687c0825f142c1558b8303e6110c07a812f07d212fc130831308761ccc39687ed16dd2e0e0978b818a1626a613a82aa914f26a444881bb114d26a60e881bf12891cb639682011001110e07a8443135125ce119824712e5110e0f983e901ea110c25f8adf16fd12fe285851304f212fa5bfc203041a1bf2221c1f3082603d42214b7d84060834379444388460ff42218adf16f7083410186f88b0316041714931839e075444e444382ae110a493c0e106492486490892705b224c25abc0db16ad2de60a2825e96ef03641264a9982a60a5454c4b57859212341804a538a420f02488c521077123de48a88f691df2444477453f829e14fc077422794a6089a4c9c2df05ba264a221c52108860f02573cae701dd07ce07a81f29633148455f43c386b20dca0f9c1f307862c62539c0e704b927661c483ba93ab009c54d487996ae10f60068052878707cc1e383c5087a074c0dd83c2887b142c53f8a6d01d50f0e1798adf087a205418383c290c305641e08a73012920de28582ae878721844ea82db13b104b61e18837045e21e208dc11b025a0472097c9a901eb142c54440f181ea04bc0784b75818e2a9a5b9c133022d2c660e78a3983a6074446945c9872e16cc2e48b188a930e5c2d985490239))) (q (q (ReplayFast.packedGroup 6 0x17fc359820d0ec62a8c0628ab10e720a6420e80c70eb203e45ba880f0eb9031e288850b09e22b3c22f813d0b0d03163b380c515a21ce2062c159085e1d6c03e85fd0bfe2a8c2888423053e01bc2d985490b2616542bf84d105fe04642b882e10ebe03dc1c38323018e1d7203fc4a900fe038c10085810e66031456886da818b0314254807f01c6080439b872f0a36046c2f785810e6617c4551854f053e0e5c0778721018629843a085930ade09fc38b825b10fd044614f827f0b721392077c29f023608043978b510bde17c455185b30b2615bc13f8717069a1ca423781d911c1038e2548581018a01fc39986fd0952202c40180e315a21e9a071c15500de11ba062c5810952142c03f873316a2031440182ab0a9e2ac43d380c1023619843318aa304c209d43f780d901c6203c3fd40c5823601fc10085ef0952160439985f11546153c28582ab15621b6c060826104ea031438640e3872a1722062c0d9085e1c743978b51085a108c28982e30b921c941ca877d0ff21c82049c53d0a7501fe03f8311022101fe088842f0856038c04982010952031438d83b100fe08040ff86eb15621b5c14c80c1054a144428582ab055e09d409e870901de159c38a81af042623f457c89bc81df1c2406c8271029e0a2c2c381b700d2084451f838716ee1c9c2b580fb02750316254809301c6044408982710a3e10b42158ab10402046c288850b05560abc13d813d023a159c07786cd0b9e17443678213154606bc14789bd08be1dac06240ef84e2147c10085110a1611cc06082990e8203bc1c485db0bba1c0c56b84f2823b09c428f81570516161c0db800b002605fc10f845f09e60e240d38a6b0086165c2a0856301e203043664113885a10ac10081ff0236144428582710a3e2ac415582750d92174c2ea847301820a641f086e70e8211e437a411181c6024c10085810952100408e40ef82ae147c2b1859714d60e242ad80d9091e0eac15280c1022603bc236853d1692159420988e316ee079c0f482310aa204440f2411d8e5a147c55886d9029e1bb4285827108e61c7c4d486b881c70e7404980e3062207ca089c0c1029e129c08e85b50b5e04cc2a685610226074412541f3840207fc375873117021c2450b847104e2145c0f986d6873b038c04981ff0b0212a4285872d0fbe2d2c3808261101a285c2c0881908e2145c3d881f3829e1bfa071c4a90b02024c071839d085610bc216831103e50ece238851f0a6907ce28f81570756080408d85110a16108c1d982ab04c207cc13a84750dba17cc2fa87190e1e0f84147848f01b2135c378872b0e7e1c8a23ac51f02ae0eac10082a5053611d423884c90a6a147c0ab83ab07120e34310848f0ac6155c26587110bbe178429987128c43176c2ee87030e0e14ce37983e089931b3c36684cb091e1c2a0f9c157040207fc0f9829b08ea11c436485d30dce175437183e109961cfc57a838d0dd10ece28f8157075608040ff82a50a16108c53685cf0dba1b242e886d107c209c423a807f04b61b4c366848f01b2158c2cb85570aa229ac26480f707120ecc36a439d8a160e745368b4b04c207fc3cb87010f510e76100850b14da1b62071c09301ea038a1a6c10d103908661ce8b2481c708042c080e304e2080408d84730431096e285851304ea085c158813f04b5086628f81570a160a6406087050e821c8c2f985f507120e3c551872b0fe20eca071c51f02ae1cd413887048127038c2c084a90236024c400865d0cbe10ac217842d07c209c43fa83b1069a1fac06c853315621e8c06082990a22142c03787f70fe60abc09e8587051608640db806300060334445434d8952024c071850b069a14ce20086f8869b08244d487be8127038c55885810952046c0ab851f01261e94310861f085610b41f08271069a1e7424780d90de2203c3d0434d81c612a4049850b08022ac43654093895216040718401012609c428f829901821fb43a0409381261bea071c50b151209c42c084a90a16038c1a685330a1629b437b470b8ac6155a1a6c0e3029e0d3440287eb0a2e11c437fc48f01b21eea1a6c7c30699038e071850b14da142c365c9a90d95038e08d814f0e1610ac217842d0dfe1be440282090a2e11c406087bf166609d407187fe8dff053c28589a90a3e1c143e282090dfd1c2e40087c310111b2e36582090f1911ce28f84728def2dac3ce4581895203d437b4567881a06d2239c157072a1c2c0618a610b1a07542ca813309a20452124c2f90989031606c8581106a1b3c369824d08e603142b38561049120d62c082130d9d16060a780d9091e030437880ef0e2214f41098580903b0e741d9436b86d60db23bec45d08f20dd41b2470b8b1a04cc385473f87421bca385c0c3154d1ae6385826b0182207423684710efa1cd22b1c0d9091e2da223ac1570a360e4c53585950b56165c2b1829b018a11d439f81d30495038e28980e31502039c49b86b906d920ce16483c115f62af240ec0d9091e0472407c4790ff3144428587f88ffb146c06083970e811fe620e8ad486d712b41b547f78522023a3f8c13d055d1fb62888389083a2a423e1c51702a61c123dec2d316751eee060811c8f170ff42554789805203323c2c40508411e0620688148efb1444285876b874a13ca382c29d0e091d060a78a6b0b2e16542a084d116e6) (ReplayFast.packedGroup 6 0x1d0a220c30f08811b4e05286d2880f00d45884405880a101c28a44ab89560aba362c93311ea08c44894235847a08d452646bb8a46130a2dbc98903a223322aec3c716610da605e8a7881c303841b4455b8a26142c261455588ee11ec1f045478a561b12145c2af0a0e0a2a29cc4a104f50fd61fa849705ad0da624b836889df07ec067811b0f09128e20484a2895705040fd44a3968a06d403281fa88b302040fd43ff82b21b92160c2c1039e1f6a160c2c112ce076c45e425f8942097a1d9c9eb045e24321cdc2310486091c487431d863a08bc1208a30863b247411489168543050c22c4219863a0862127c0af01a1082e15180d90aa9026e1d986bb01361d2c1058049049d082e04d874b02ce0ecc35d820b0e760a84028800b00f2151a150c3b30d76082c39d809b0e96008c2a3424f81361d2c0b383b30d76026c541874a83c7059c41e409b81361de409ac52b0dbd026e1d986bb04161cec03784a30eee08343ba81350e96026c02485b68137128c3bb81350e960ffc1d986bb04161cec3ba8ab30ef6149c106806f07120e3c3b9809b09a6104c277846d073504d60f1841307661aec251877704161cec3ba8ab30ef6149c14c813507120e3c3b984d309e9078e1d986bb09461ddc105873b0eea1474106806f02a20a8455b87710eba023421d87c103f615ec3b48169035a123c14c826703c6156c2ae85690a72093c09b8096894714b41d986bb04161cec03784a302a20c343ba83750ee2147c372807d0b2e166443085b10a6e012436c874b0eba1f043b4848f04ce12ac55582f905be0bc446b46d9840201ec04b46d78a5a0aaa36ac23312d10ece1d984010ef50ece105873b053a0ecc368c52b15110ece3bc86d102be082c39d82a904c21dd40a983b28da3082c368873a8da714ac15746d1872e1dd2367c47114091b3643a8a2505be2842105c20b0ef21b2e2958a6c8d930f141e884868137056404d420b89462ac43bd848508e20a6c10587690d8e1dbc0818ad10eee10545288a05041a1aec17a85888417296c558877b08e2128c24282750e96059c105877712d2082418886ba8417082c4b446c7852609f2310c52b0c411b1613b84990985102e290840b089107f60b181fc8d872bdc0bd85508d832a8c22846b98026000c06642e388520b8a2d6c35506e109f61338213091e132c13e85ad16c915be296845084fb15942b7827c8d6f0e5c0a98af48d6704fc15846af82be0aa2310c2770b7917860a4836c870f051c1c343bf821a0efa1d1c3a306fd034e00180d28bb7009c563402b805629da2e4c529092e12f22e3c52705550c065298ad90601140e23b847b086d13ee24c851488c300fc23044f194d205fa24ac9d113a60b7442d446591ae236c16c88de83ef07dc4c984fa88c30fe416941f79096211416c8846810b10c4067808503ed116e23284610a29021604281b888b3116c22c85148927125424983e089c714ac5a544a582aa2c0a224c52116410e6e28e8b210b2e16642d885a3094a140c224436589e20e6a192c3c507920d942718325001a0b4a2dcc86d14360b7c50445b3859e04442d3c3f50a29169657081fb08760442233c467003a2aa401981fa83fb05840fe4591857a0ae417e4581878a0f3c210457994160b7c4374573880e10822b8c5110a0e11422b5c81110320e443d845678fc60e443ca45619442285416c8a0a89af22ec0e289b884ab02d412a42c38586135a2abc26b16ed15462508a7282f70fe40bd454f93ea27bc16c89f08a9b00d441c43f387e6268222ac45501522ce22a4c035006214f61b6837281db055c076453b800a003402b442383c2108a26bc96b09ae28f40e288bc83c3299c0f08893038e22a20f0c1df03c114d6003800f00ad14ce01a893687071444289836d028a0e0a278c5910af10cbe197833b11e511d629085a7122105e61f981788307060c23a44e583b622b20c3c88510a6061c42444d792d6071c51e41e1839a07844a344c985ea13ca254c9f513de0b7c432447990520b64415418b919a26240e289c88313070c41041838312060c0c5447588f221c423a883c88f311e42e3893888f306640c289ac832f21c40cb883c88eb06640c3885088e721cc41e81c710ad11be59d8372885b10b4438886b05b221a2216ca0d05ba0b7c503442b885a10aa22fc9651372071c5114443936e071c4af442d94ca26ec0e18966885726d450181c712b904be1ba812f06e5108e46989cd038a263a206c51307e20d94088439d92560cbc491436b9426286c16c8a08869b0b6c46e40c3818624ba13ec24d026609f2191ca7f034d0b8628b85a484ff06ac12dc1a50497008c54d41f38046014a0f4c15915410106166804083cb053c0608b5a816702cc1a841d98476212209dc2f3044d04761b9822682130424403411387fa110a088c3f1059d03e609f8b5881df144c1b6836b057e10da030c06100be052a01cc03905a5038e20681b680ff03d403f40c786a60d5c22e8482818b09c43e1407f823601fc062820104061b142e585cd0d862a8c07186c115621abc14c841d018e1adc07c8b75101e1aea071c0c500fe080410186c30d8e2b4435786c100fe031410086c50a2e080c361811b0b96173455181ff0d62038c35b825b10fe1f0a071c39704fe04442b981d90a9a2a62062c4a900fe1d943b0811b0bfa)) (q (ReplayFast.packedGroup 6 0x17fc2c18602822b062c00b819f00360ae400482bf019a17dc1aa846d0c1a18a4305851f0c12165c2d88b130a4e1a1413385fb0c021c042e6806f0a3e18242ca84d102a60e3c07d831b046e04520cfc3a5002d062e00b83a5078605f40218271091a006c15c8009057e0d441a9846d017e033407885450b6a129c568851c818b0b64481401787960314356861904e20f6c241801b05720afc0e381eb04ea19dc10f801706aa0e2427f86a10a3e0c642b18596802f005c1eb808f036e199c004801b019a0e8434c818b033e06bc2f08682833f0af415f837d075e0efc1bc83a683170d1c091819f03150efe4ee823113810ebe4ed8231137d0e9e4e1823113c10df615e82bf129e25344a5834706f907ae0e3801707ae023c0db80c50cce0f2c356861904e20f6c241864f04f607fc0b381eb12850df61bc895083d7005c1eb808f036e199c0048619003606bc34181eb0ca603320f5c2bf057a023c33381af0d060efc34c82bb16761a441d7864f02ce295408e82b906aa13fc0f580c1074e18ea0f5c2a5057a0afc47888e511e60df40f58ae689ff055c35041c7802e0f5c04781b700120314356861904e2071c29681731696057403c88a70ce1071e00b83d7011e06dc33383cb0d52108410189b312b6071c4fb440b82b2102a273c3db07960f5c1e982bb057e1234247860716761802062c62505360314130868709ce1a743fe863689cf145c062826105720f6c1e58483057e002400d8625019a0d541c4829b08e21a2420984e70b7e16c45b284ff0bce05a2344c3cb0012189415c83db09060afc00d80cd06aa005c1eb808f036e0bdc16146878c4a18542fb87c30c191a16136826f0c2919c64d9895b038a22c2062c6d707b60f2c24180090036189406683d70536031421084150dd1196615c82bd12dd189631283cb05360f6c241865908e20e8434b8077074e17c434e808f0cc608041c689fe8cb3005c1eb808f036e273c4c881bb1409189614d801707ae023c0db842307960f5c31246539612141c5364429885220ca1d0c3a10df505a615d82bf091a123c0b443e780fa01ec1f3463385760afc3358b3b0d09053615d82bf029918ae1b9817c823b0aec15f80db01b20472310c3fd0ce117a615d82bf0ca62cec32c45e78d6e2bd40ab85f6822f0e3c0a9851b022d1796152808f0cbd115e212842707cf1a1c2c1865e833f067c0ed81c31155067e44e81c9129d02ae0cf842a804300841f3845701550ec61d889948bc3040c14244d3948e0b6452543b193360b644d143a98dfa05f2155c0110012015a0fcc52b055505f615d82b9044d047633b8b3b0d21044e1c48397071a18aa07ac5e10615023e1d4808f03f2057c08e887b0f82044c08e87c1010203d40fd81a30761044e004801b019a0f6c1e58483043e057c0b9851d018a044c33986370d3a1afc30a40c58d521a6c3528611018a18ca08ec011010203d40fd83d302fa07bc15d82bf16760ae4004883102390ea6200808e83f307e404742e185720af403b83a905f907e61ed801b002e0f5c0fc821f05c107e63e08081002e2c740ad801107ae0f4c50b81f903721be459f82a885c31be40dc8a1703f1023e04782e109a516361cd831c8ad317dc2a9c6210c010a8e06c82a30aa62c02170c52d05ea2aaa139c2bb057e036406d81698cda2cec347414d8bba2cec2f3408f811e134c2968a6d0d1217c40a685cd0f82175413982bb057e2cec2f380db0bd6147c00d82b9001217442c685e5019a0dcc1a9414d8bba053434485f109a62ac431485d10bd217ac28f8acf028217340678169163618220a6c5dd0d1217c426985eb0bea2b4456785d1029a05042e682e1019e165c0b4856911c51a2626986890d7a09e42ea8a9d0dbb2a7c0c146bd8dae134a344c52d0de918ae2e886fb0bd1023e315808e8a3b147434e85210d49147628e851f0d3519f60b381f68c870dbc35e42ad82ba0ab2315cad109a5189656884208b230dd411344c78c860e3c323408f811e005c0048078841314b455541518c4a2cec315408f80220ae400482bb011e054430e820900aa10b20a8c67d0b22023c0a886890c9e104c15e82bf053e191c47086dd0c86131c1bf4689811e0044004805504120ae415d842c831320940c4881e8cfb164420e84d28c530af415f8b42811f0ae415e82fd0c521f042c180110012023c20e805307630f6c00d83cb00120aec10f80cd035609e4241812c811f0f6c00d83cb07ae002433886890c6610841d8821f0e060a6406686110cfa1bfc06c80c104ca023a314c7c1087e0f6c00d83cb002e0f5c00485910842087c06687030372083437f86290c4a084c4d888af038a2562381c5270fe2161a37fc3db0036087c03788af111e08bc44446bd892e1af2269c58306250e8e15e82bf09a60e8a2c1c43b0dfd0b26164858315751bfe15d82bd011a0c2a37ec0110012014a27ac52509ea144422846fb820a2bba27cc08d09f11be65158a6c8def090c4b846f584ee0aaa379c93113111bc618684608dd72b8457587428dd3246c4c7824714a11b9e373824306391b9e37388fb045a23aa373c22b048a25d2372c3a506a91b8e575893703f51b7e187846083df057c0f746b580b21b7c01a86b5058228e43ed46df8dc61b7c1e284408dc70f3c22046df88020c4421046dd872e054c53a46db861e) (ReplayFast.packedGroup 6 0x6bc42c4017800e003c02a8045033a01440b281630be6005c0ac81e90a622a1c0a685e10d0206bc41f830d0d1905362f9801502c6001c03c863900de062209cc16502c60a7c14b86410bc2186a098c16502c60a4c14e85df0bc2173a028c645001e001c0288130823b00540038ad100f203f2022c04502c2058c0fa811c826f0a3c14c862682670a6c1478680826305840c1411d808a0474189816102c61672025c0490096172a08ec08d087607f207ec16301fa043c08cc893037e251a087c1bb03a222a207ec163160d01160228651021e03f432a816502c6084c4b689bd0376278a022c10f008a03f432a83dd02ca0f340b0816304be195c08c826104ee09d4330863d091a047433284830996145c5b285af0b5613840b38957038225a208ec5fd02ca058412f8657023209d431e826101b6043c07e86550032058c00381671562187c06680c111ce23a40df853e823305940b0811784b2095c28486b2822b146420a84e0808b0114087c0fd0caa0a4414981150cc9011607e865502ca003c003810f0cca11c433086d10bae045c13b82790ca217f4028863d0426011443b411788da0594111410f821e0456558861e821f17f40878019000e030406688ed02ca0e6a07ec16502c6178430f80fd018217f2086c165063a264207ec16502c617845528665021a187c14e801101fa196a086c61f053a059400c80070bfa0334060839b11d903f608b865c8023043400840d984f2016204cc35f15c1025e1448285081e205204ac18d033224f2048c4af096a1452047cb35014229f4018802f0779006e289850b0979005e32680490be500460b2816309be0a32004c191002e0f6c1e583d707a600243068521011e17fc20585cd0022054c2fb801b07720e2437d860b07161814321830f0aa6181c171860280370024306801102a604c400b8191011e17fc20585cd163e17ec2c98a8702d615a2008c0090322183404785ff0816173410185210316294c54585930b2a104c20a8a8709a2186418782e10746180c2fb860b107e0a640e68118801303f40c88115011e00240ab8a530b2e164c2ca85990b3e150454384d10b4614840088137026604e406c80db012a17a4101840b040a07b4545814d023a072c0e6841303ca0b8404840118322055c08a80170f062afc0608011163e09e40cf8047012e174415685f48023055c08a8783017e2afc0cd8043002e14ac1ed801b057607bc5a5821f097204b2004c009002e004415c82bb01322c7c02b867d0c8d03f607e83a8833f0644101820d011e176204cc273032210fc08a85eb06260f9c0238155094a160c2a1865f0a6e081c04c41918322067c00b801107a60024047817f04f22c7c02981a8832300440048057033e1b740e3819f0c9618fc54685d5022a17ec06c84a502aa15042cb8647022a06441dd864f07122ac431484c70c3907a603d82010131071e0e3831103d1067e00b8277033d07a6308804b0c95071e0cd81c70bf5066e025819a838f01242e6419f802e14ac047819f14aa1acc03e419f8356005c008800905562c7c02940f1892203c2089c30b0625025e04b8113082a11d20cdc0470ba905f628884f282d30b7c4eb41518a5616f208ac26103f2005a03ec49904b9005e00b807d01fb05f405082b9057611941b5893103a2262200bc017002200241ba81ea81230eac15d82bf0122082c0a840f58a260db2078c31706b5025e21284270bc6160c2ec4095884a109c31985830bd1024e106844680fb0dd400bc07d0d3a0ae403e8017074a0af4049851d083a0bf403680fd0be2025c34584fd011e198c03d82a50c2a05540e38697075a0aec15f83191676011c339809501b214c429b835d0afe166417f837b0775025e049830d0a39024e03e861501fa17c40aa83c10b3214dc03e808f0cc6185407e85f102aa005c20586d900de1a940368637083a196203ec093002e03c407a809700fa0c445af85970b620aec15f8b3b0a3e0ae408a80d904d61e1c05f848f094e11b43724115808e177203ec01701260aec15f80f1167603d404b8b0d06220c342ee851f05720af433583a5083a0bf403e806d10c1025e04982bb057e03c459d80f5062217342738601022a025c2fd4115880609a40f4409781260aec15f80f1167603d418880110012014c0cd85990a6e17340ac83d3012e160c07dc17f034d025e2e680170a4a0ae415e8603074a107403e82fd00da0c6c04b40f585760afc0788b3b0126147c00b819f0a4e03f4189811502d2066c2cb85b101f611b427982bb057a0afc287851101e9066e5af83ff0b9905a62938261056104561ef83cb05760af409f814101de0c2a07ec401002d03ee253819b091e1882078c62b07ae0f4c08a83cb07b6181c049801705720afc0218b5f0b2e15041b983a506a602fc13880f08127045400b82bb057e05a43478b3b0cda18341358093151a147434d845701f618bc07e85450b6a1e2a07ec60d029e0aec15f8b3b15c619b207dc66d038e1a4c1d685e502d20f6c00d821f0a9619e426682130a0a15b42ab40938c1a0aec15f8b3b0cda09ac06c81c70d2617ac0aa80930bd60f9c1d685e50aca0d7407d824d01fa08442a58678863701fc22843198022002418c40fb8c5e17942f580fb07ce0d7218cc37303d7014c0be41c7873e18a208ac017156204520c5c427084a)))) (q (q (ReplayFast.packedGroup 6 0x6fc2e182fb042a088c0de895305be20ea111c1bb020e06fc2e182fb041a08520ddc1bf014206ea0dfc1bb020e084c11182f1037e075440f82df112906fe0df8223820e08cc0ea81190b520bc444a806500ce02940a582d90446225a119c107023216a4178898100ca019c052814b05b2260c111c6f306c61b6a08cc119037a075444641bb85f2041c10981bb037e0754108c81f05be0bc444a41bf820e210c16f82068377041c0dd8107112606fc1088946842b26040de8948842726340ea88a0837706f40ea82111119041e0e981cf0426041c05081bb149e21f417982df148906ee17c8212820f084c0e981bb039e041c17c89cd0f0220541ea840f0ade1bb413c827505ee2a442ae8a510dd208c41da8a2e8427084c0e781d111a2073c0e881d311a6043c2d482f1118a019c032800b05b20b7c4638825040a02940a58363061e0b42109c1cf03a2074c469810f0b520bc446288d105be29fc412420d90860b7c4c641ff85b2260c0ff86f2840f0bc44c041078d5e041a0ffc3f905a9041e10381ab041a07fc083820683ff07fc10682110fb507fe103820d03fe041e0d280230066041a0ffc1ff041a074c0e888d3042329fc2d44107902a018c1e781070365083610681ab042207fc4a381bf1126028410681ab042207fc4a381bf1126096c106421183fe043c10681ab034a00cc05081f3021d08360ff820d128e07fc0df88930382263c103898d05f62b244c0420d83a607fc0dd89cd021e081c4e582fb138e0b7c050885883ff1abc0ff4199833205fa105c03503e507fe10381bd039e07fc0ea827f111907fe357820703fe16a453f81aa83ff1abc0ff4107800e00740bf8107042a025a0ffc2c100c6075c0e781ff14b62b9411b88f8840f1b5c37641ff83fe073c0de81d703aa25144be85c31121081649885b683ff25dc0dd81d303a2271451d85c31185005e0ff8016840708ec11f8968840307ec01781f283ff091c1d941fd833a014a038c071003906a60d4821e83f30904121890c83eb1b14123822f146904762c6811d11d907be17384db070e0c2a0f6c03b006e052a05ec0bd08d22cf20f5c025032907a60f481eb125a0cd448f41eb86520cac49241e9873a24d20f3c4d509e50796033814a83c709e436b41e19446283c16f82d910e614cc50c4143917622d416f82d9104614cc45b4139828604e2098c143026104360a1810c80ab050c02a408f8286023a048c143012107360a184048397050c1274061828601820e3c1430b65070e0a184f0835f050c27d41a98286118a0d0c143161501e60a180788177050c05d419f82862b4a0cec1430b75066e0a183bc8333050c1fb4197828613720cac1430b4102be0a180ae8323050c28a414b8286052a0c7c261032a063c0cb418d8286047c2d0418b828604c4169418987c60ad20b5c001158101762be858500b9059e01280cc82cb0e343c9401f87c6007c159415586f20d920a9c49106b5053620b841b003104e6296845a826f02a419882b6826b20f457f88628267243447f823111d104c601e81a080ab0154092406980d210440db411d932208cc4b6411781160072086c3f10b4d002600485548213002436040ff8012119a07ec009092503de004850281bf00240844093801203fa03dc009086d01e60048a8480df002421a405580122b72028c0091545012e00484ce8093002406f4045801229c2010c00909110076004801c803300241f040178daa256200ac3290041004618f83d10f79003e45281c3111d001e0078ab1000e05940b1800f154a04dc0b1842b05f203f2003c007037a06ec0084007802e05940b1800f154a011400a8007003201e42ef806f0402229200bc00f0802005a00cc401001d005e0b1800f008a0054003807903c2005c31685cf003218c4024841d02c613944aa4049801e058c20e84228033109c2908a8f0abe024a00bc29501f90046022816102c625744a381e71275003e00b83cd07b2003c54684210021005e00b83cd07b2003c5468421008a058c32481ff0855005e1e6800f02be0f740b28163163e0abc2838483050e04cc00c801700a900661e683d9001e2a3421080110d4d005e03b80fc802301140b182030855003e0228165079a0f640b1800f0092005c00880190cde012c2f086690842105414b81af1399012e00b8011001e012400c8623079a00541ec8163000e108403c829f084500660248ad100a2188a008c01107ba05941e6822303f2120a008c00f04f20f341ee848302ca00640b1800700221b9c06685e102650046007801704f20f341ee848300220114025820702ca058c02a85e10d9e0594576867e80ab059400c8007019a0434238839b0c6a184c06088ec8097059400c8163000e04c42f7827d08e2177c08685e10199004602580110bd9014614f811c8023011403d816502c6012c30786a302aa1b1c33d80110bc20a1434a863101ee0eb41c8829d0545012e0b28019000e2b4406686e70239005e0078049002e19d2024c16502c209d408b40178c2e04d4355826b16d61a7a007c045079a0f640b1819d001e1084215400f802e003c025804902720472025c04b0ba5003e00b8007001e0154022819d02ca00540b18051029a01e40c4806f050a04f4567406f8c4e01bc2ef414d82ca058c2f08007001e015402881e30c8101460228163052e) (q (ReplayFast.packedGroup 6 0x2c607f81e90672040a013c009004d015e1f481cd09d21082013cb0f00b21abc01380250a76034402b8059014a02c41a082af0a1214ac2a440b1804e14ec0b38059013e029401280570062068415785090a5609ec4fe8b610162287c1218962804f0164369802706ea241c4b1824113f9009e01380b9080e0bc45888343164e00c41b380e88173016405c827b0d5d02e629d802700b202e41a2833f018e0c3c17e837301ce128458b854d00220862063c02701720cfc02c830f06e612842a6801108022c1205cc02700b2073c17a83e90802031a05ac0b9016a052a013c26304ba14d42038027048d098e13d818484bb073c1238059014a027c17a835506e60d840a581330aea0a04007425b84c61db212cc26d04ca1f3a117c241045e278a10cc2d308c20f3c59182e90432088212bc4d50a4e0642122c24512d1030e02d80c28267005c09942338a160c2a013c027009208ca127c035128109362878507097907ee1e4842080df01bc0fd424b8012258c45c81db13f9091e4fe8a1f048a241a11fc00908bd04de0f88136846f0024215421580122d320f7c43303dd079e29381e6829b001c0a6420384da1f920e8c00903a227f2081c32d0206295a0cdc37306ea08cc2cd401186e600441ba41879252085205dcb2f034d013e0278021008a02ec1b640ff94ba03fc19981e8817f02940cd4017817e005a0c2c9f913da080c4804095830e02544d78185134508ce1b984a1025d088e4db82df10ad085648c8a2d045e2622109c7d50f2108461418ac2841b0e541c9879a831f063c4204207801616a2102c49d07f508064af8a11046227920ffc009116a257c0e289b6838300240e041c78a5212f42e4850f038d07d63ab82710fd1075e500886705be27ea0e0c1c1141d0756004847283a328740ee8962839325944b082d912bd003e00481d1001e076c0e48942801f002400741d392ba2814123890083a3002458341cf80120b044ae88b303be280a062c909018a24120e0c009088506fe1aa8374827304e41508354837b011c37741bb8a720dca0d9c7b7072e0e343d6419f86c211aa0cbc369150101760c8819700b9066601981988337027c0a5418987d21574210417185422c120b6c6e104ca1ac203cc00b00f105a613c81aa826f050409b4155814602740a54137897e0f3c0e1411b81520642000c00b0001041e083847905be0d3208cc523035d041e46a88d905ba209a081c33703d103fe0f4833b14b9017626c80188003000402e40ed8d8a07d42c789a681d70f540dc40e986e62202067c10d05a502a624f849b0031025e076899e810b12c425b819080f3004c074403b892a00ec0b4885c80770b6416d885e802b018c04b81b2801303ac00a800900f2021401d81d705e62604575898d041a0b640b889830a6607ea01dc0eb002a002401d807905e60214426899902e200d43714085802a002403c82f3010a2604125820c810b075c00a803b001201e4179824b109901e6004801501420bcc03c81d7010901e600482f3014200ec00a884c80bb003407f403b85f2002200fc06300762b92004c0150fb6084c1788009112a007c16f881e803f00543ed811905e2002444a800701d6007c0408213014a0b6437988970d6a1bac1b1805d0295002600a87db0232102417880eb003e0204004821303aa01e4042c20d1301002600384ef03f6142c288807f087200242644079802a07543ed82f11302007c05280eb0102046400382d903fe260c0a586b500bb019c06f8b44807f00d423086e2803f00fc0ea80150fb622841088015007e075445087db01d60bc444a82d90de6225c17580350dd6226457e835f110e226c19882f5003e227c14c829b02a900fe00a87db010a00544c687db05e2260416c8983006a03ac01f8aeb05a200543ed82eb130a263444983e30de62bf41af88ed130e02a419882b50aee017417a898a807f00543ed898d007e260c16c8206807f00544c687db007e0fe4570835900f20216106820680f300543ed8207002a1f6c08c8409000e01e400c84530de62bf459688ed130e0624297813680f300543ed83e907d626444c086f315fa2cb44768987065e11541f2401583a6073c00a81d111a6293c04280eb00f22bac0e7801503a6293c0e888d305e6291416c82df149221f4299820080f3073c00a81d3149e07444698079010b02141798a44810b0b7c050887c80f3074c0e78015149e074446982f3148a0b6416f8a4910fa00fc0f9403b80c6066c090803b00f1005617c8103081203ac08d8107010a033c0a38431089e067c0e781d111a2001c17882f505d6053446288cf11920b7c16c8825118e0814375810d06be0a0c46580151181041e08d8311020d046e17c80eb02da020400381bb09de07ec2858511023601fc0378477099106ee0e781d111a205b40e881cf05e2231418784610b8105c604481f282db0be40758107021f2bac189410783a2073c46881d1039e041c17888c4820f03ac083817102da07440e782df104a2cdc520888b0476230a083c1d1039e0b6416f88c70d6a2092081c1cf05f2043a075c10703761f6c075810303ae0bcc4264103820e06ec3ed898d01d6210c17982df130103ae08381bb0fb6040c0de81d701d62552081c10703761f6c4c781c1128e03ae03181b30142008c075815d020607f20ddc1bb020e) (ReplayFast.packedGroup 6 0x66112801902ea087a049c08f0126079c5614093874a10240db80cd011e034c0048092819b056c204807705ea2a5a047c3e901171004566406f810201ba030c1b30ad50106020802900260334039804195ca2b440038ae50386047c09081ed01da023c1b980410625017e00381410292017c04581c300c103b608881510222030e25d8a6c815b0d2c02d402581860d2c16283c516820dc401284410159030e002877e818307cc01980548177102403281b881730304240407980f20192015c3ed069200aa042c3e90ae61e140428188813f068c013409383a607e405c408d82be10242e1819280e311dc0844055834a009a023c04900e100ee17c824a8037057c154803b0a560fa4126801b0322125c58f802707d60f14083822680770f241f483eb008e057c02a82750075015613d80a3013e07ac061404785f20bd4023815b079a049c3f38093004d011e20d83eb07d20f2417c82f505d6011c05d815d159606841898055028a04140768afd01f200d4046844b061501560ce80548177051c0a0802f00ab2bf4092404788360bd417c83c702ba011c1898a970af5011e20d83eb008e015405d822680ab1bb42dc4047808e106c1e682f905ea0bac0ae8313000a29fc02a8129028e009402985bd006a08ca07cc02510f1011e0d5804681d3009c0234071813a06340aa403b804e036a01cc34100b5000e0018029039d000e012831100062c7c03884010311000e3688311005a000c01280290fce057c07c83b7014e016c13d84010b0200e40744003804a00a43f3815f01f20edc05384c5005a000c1888ab1025616042d48039007504ae01480cb0d960dd44404119829a055a00fc1f1003d03ae0e28856817b0d8c1b940a3963e01c60518071061e0bc40d384610b220c3c0d3846105e202f4074c119044d028e0518275058603a40d340a380e200a403b809d01460652074c137025502f6188815f08020be42c084c502da069a05ac25301d6052a038c1a70dbe09d40af81a700e21f9c26280a7026e04b4145816680e309d40af887b034e0abc284807105e6089c04e80e9017a065c12a853c80e3069c0b7809d02be058409680b500e107d60fa890283ef0d7c21640eb80ce0a0407581a083eb242416f882e820f0c3c167403b83ee00ec0e2810680af143c283805683df2c9454a81b909b60dfa0f4c4d712c9079611488fe826704cc1aa41db920208bc4ae417785320a6c3cd414d82ee05343f140d1805203420ecca5911060b7c53140ad81a22ca405641cd85ea0bac1c0406f800e01ba035c07300d504de0a38136827314b409c418d827a0632080cacb024e04045a240f181e21ecc3dc838d0f5d06f600481bc8387032c064801c822304443c440f181e20e5c1c78816815b02b41b641bd92d228140ed88be835f08b44ac4197816a086a01bca6f09f200da0c5c4d3148505f659e83d1167d04661a0846e800b001421e40c3818603b2059c119116902361a880b3064d02262d28089011a0b420bcc579144103f609080fc816702cc1ab40a98152085c5bc858682ef08340ab40f181e2206a0b6c7e7038502ee13a80ba826728fc099416784a2087208bc22b045e256201bc17b02ee05e401b830a810f021c08b41658a1605f20acc0031655012e02584f282af084c3e9411385d6044a0a9c15302ae08b437b4157946a08a44d34153949a28b41188988821b043400c414d87321e5208ec1310296062c043801c80cb01940f24111800a2c52030c06115c90396088845080830394020411991760b7c41140418116010208ac35f040a053202ec3fb00b903f6064811f02620072036c11d00d903c61c8881281bb0e5c0b240db801216e2061c0b5043d01d64fc8167039a2812038c07500e1025e439883d03be208a036c06d0eaa099c3a3406d84e20962023c1e9012e13040fd818f01860e2402387510a56151c2618747092e1d34036875306221ac40ac83bb0b2e162c55c82c705de089a036c5f901ba138c358404780da0c4402384ed05ee2202036c265044200242a387cd09c61b842908047041e13b40368880818707a4061809783f6063c04b80fd01b61d543a882670e8e1b0c078874c81fb14b421884510b8e05c2078c3110d62056428f8745085203c206dc311001206f44364097801211b404b80db08da09c410182590fc212842a88af7032e2a040ab83f30a1a294c2ca85990b56168c08a825703e9025e004809701b71d543a983fd1435025e13882030fc21f5c0ab852101b6294c2ca85990b56168c08a81f50a4e0ab43cc80c1012e2d2c0de40c383f6063c271800703d2156c54980c30ea21ac406e87530a5220b40d784970e8e1d3416480f1861a1d2206ec1591526156c23684490b2e16542cc858b0b56168c08a87570d7611ec23e81190916125c07e874b0e8e1d3455d815301ba0c040788749062a0b1c0f7874e822b0a6c08a821481872a4c2ad82650442030c023c52b0a8e130c0b68497008e076410c40c384ca046423e87c7055a030c3c741158a020452110c5470f9506f613881bc8433099402387d10f961f2428d80db012d07a60f481fb801227ca0f4c235131208e44d341cd847a25720d0c0b50441059e4fc89ec823b09b4137825a82070f540fd40ff884e10943cf40e98dce0472063c4eb09d2046a013c0270142016205cc24511d1))) (q (q (ReplayFast.packedGroup 6 0x1b5a007c3770ace03741c7879a8007000c5688003083a003c0018311089e113413c817105e2004c0d18ae9001e09e4001844d05ea00ec1ba8373027204541aa4013801e09d41788003089a113c13c8171034e0bd401d830d00320dd41b9846106aa0c8402340038006003c17a831305e2005c009827904ea00ec0048375005e04ca009c0030626005c17582f105ea003c009803b04f209d40048313000e0dd41b981f706aa006403580cb0192006a009c00305ea0be418980170042003c13a80130b0216a400580fa8043003c13a827905d60bc42bd84f9011200ec1af837506aa019400c401f83de042c0e6401380060c4c00980178006001c02680848027107c20e8527001e09e4001803b055e0dcc1ba814106260e9401481650596044a007c027002e000c0048313001e0bac01b80130af61024003843b003e0944178803f0d9a04d410082310089004e004800f05e205ec046400f8076000c00b831315d60be4009850b054e12ec00784090b5212fc01080bd00e1004e013801700060204004831315d60be41788049002629b40bb81d6802f002417880170de2023200bc02700121134227804f00be064417882f9002e09ec1b9825f01060844024401785f20c34178841b0012113c226804f00be009c00384b900ba0dbc02a80830322009c00485a90422056400b81f480bb0124251805d0112081c168405f896606ea02ac0270091013e01382f101b501360338307009d012e015831280930184059803f038a088a021c5db025d010603480e300f500a6003804a803f0fa402184208033006400186b915ca007a00cc16b00062bf413d80ad01aa0be40048029008201241868103076a00640de40498012000c57e82d308590106004858100730c3402a81a6805303542e282f903ce1064045800e803f0dcc0b5800315fa002401c85c5015a1ae417e809f062614b42b8856f019e0e0c182401580e6010400f8015024209e4558811f03da001c01481c315b6021a00fc063023e048401481fd034e0056091811f0b1201dc02680730242047c0038029002a09ec189804900be052a00ac041023e0be40148adb062602ac00a801f15d501360208027027601cc0208007023e0484014804d026203440e58b290612038416b80af0a5612f455886c8810f12140a9407782422b3a031c123023e1622020c06300ee0102031c0c306e9006600c8a2880c300240f4402f95fa00d4017816b15a2285c0894047835204b2022c2df13cd00fe4af883d05be259201ec279004d00ae00186ae8037011400e8087059a03d41854003807a006c368800304f5006e015803d00360742015c15f001200f401f8275034e04dc05180a7005601840d3403f807a006c04a403d808e00f40ea823f05860bcc16f81c0807b011c0af803f013a0bc40ff803d00120b7c0f440478142003a001c01b039e0024003815f013a018c05a80a50006011a04ac0a1039d023e047805881270bcc17881ce80f700d405b407186260b94185406785e213ac20f8007055e04fc0a08113001203dc077837306d5013e02b84eb0542024a00cc243035d004e2e384090b52019c0da84d505120064027801b0b52004c1e48b3d00e1006600d85a9002610240da84d500ce0a24005804f02c60064038404f8b52102400981b5001600ec381817d003610240da84d502c6025425c83e909d609ec08d804f00f6156204ac409036a0bd40f34071864616a201ec009107a025c411801b01d5003601e800905e60034216403d86220364060400d861a031c006800b000e00f4068804d02d500f636b803d09720c34188820b08c201c41af836f04ee0be417b84f705e602c40c1826104f22b4404d87c70fa6046405c833c80e30c3417c852901c900f605f830d00e21b5c258852901760bdc17680c7001a001c06686c9090e0b3c1928ab50a1a025401e8186812b0bcc17b830d019a11840388311041602540d3811903b1033629480bb05f2001c23f8108818f0be4294893708a102fe18681c681770a8422e842f081902de017830a812f002404b4051800e0142057c13107e902a60d28199035502960ed811703ca23a204fc303085901c617c852908f6001c038403d807a0034014811f02420472049c3e909d61064086408f93aa0692046c0270859022e35c81b8810714b421884aa81030604013818280ff0b7450c407980fe15ba037c0091401017e041805e80370c4400d406582ba0402027c3dd0151013601480fc80870fa4063402180ca06da00dc08b0042006a01fc2f9014d0086004804f0042027c02180a50102033404781eb0309008602780a5004e0134178803f0086020404784590dc6144c288841f05ea01bc0108b4501761f04009819f00f10186187805588c210b2027c249008500fe021808105f20c3c027803f0989013e02782610d5d013e56683eb008610b42a78027014a068c41b84588043029404081630362037c010804f017e02dc05785ac8087033420481ad0826024c5668581036e2b0c03483eb0016019c17a8ab5061e0b4c02a8261011a010c5b180a5017e035c004856100c21cf458c80d30f561ed407f87a3042a157c41f40d3829e03cc2a185a3088a0ff443d80f080ab10240db800b012616040348acd07d60bd45618ab500ce004c08180cd011e1ae404680bf00aa05fc0738af106e1) (ReplayFast.packedGroup 4 0x441798039005f0044006802e802f12b41b94011806a004c008803b007a21cc00b807e807b010c01a803b002200f402082dd03be2582021c03b002200d441182dd002e22da020c1df107900f60088016807700440b4802e802300ec00880470062006c020803d00850106009888080770024015830d0026093c0f0814303be072201ac035002600245114035801225940ee806e8017002c020402f802601e2015c0130add007e0098570802f1bc40d340038012000c009804d005e0fa43c28057012200ea001c03b009a0bc400b8003003e069404c82f5006a00ac0df8013031100d600181ab003f005c02680130006012c1788035009215ec01d80270132063c17a801f14b600240078178806b000c074804d0026005c0bd82f10b02000c01382d5001200d403684a8802f002400182f1085a00ac00b404d8006171a017c00300e900ae015802e808700ac02140498056043a023c02b146500160158004808b00ac53f401d8056014a003c0070039003e00787dd01ba1f6201bc2f306d500d62a8807d06e500ce049818a805300d40158afc80430bdc00984f48037004c579401983560046188805903c60c4402c81a50066023c0098571000e08240b980790a5a15bc09f830d0152093c1b580110336042200bc54f018a08ec0e440138006)) (q (ReplayFast.packedGroup 3 0x74002800b08760002003c1cf0012001c17981d703ba00fa002c0050095001e511800d10e6001c50e80291432009416c8a0e801b001c0068a0f069e289c0168967143a0d2c1188adb13d1003616f8a22800f242c4b38241140500160028013039d0016002802705e600840028acf027a0bdc176830d02ba002400f8385085a05e42308081001d001600c8005002200341798017002a0dd401a8a7b000d005e002805b002200d41798005001a29ec1ba800792420ec41208032800b0044006801b002600d4011802f000a01140038a7b006200dc179837306da005c19f83ef00a200aa01bc01114f600da002c005006b) (ReplayFast.packedGroup 0 0x6073c11b80070046)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15549 : (runProg 6 (evenMask 217) (s15549,get4 s15549 0) p15549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h22 h26 h36 h44 h76 h82 h88 h90 h94 h96 h100 h102 h104 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s15549 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5503 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1185 22),(R (R (R Z7519 u88 88) u94 94) u116 116),(R u22 Z1185 22),(R u22 Z1185 22)⟩,(R u36 Z2666 36),(R Z4072 u76 76)⟩,⟨⟨(R u79 Z334 79),(R Z6851 u44 44),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1490,Z3008,Z4510⟩,⟨⟨(R u79 Z646 79),(R (R Z7084 u88 88) u94 94),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z2002 u40 40),(R u63 Z3238 63),Z4830⟩,⟨⟨Z970,(R (R Z7238 u82 82) u94 94),Z970,Z970⟩,Z2343,Z3683,(R Z5048 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1286 u90 90),(R (R Z7561 u88 88) u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R Z2801 u86 86),Z4132⟩,⟨⟨(R u104 Z392 104),(R (R Z6914 u82 82) u116 116),(R u104 Z392 104),(R u104 Z392 104)⟩,(R u63 (R u15 Z1569 15) 63),(R u127 Z3063 127),(R Z4720 u112 112)⟩,⟨⟨Z708,(R Z7132 u44 44),Z708,Z708⟩,Z2113,(R u63 Z3272 63),Z4887⟩,⟨⟨Z990,(R Z7264 u82 82),Z990,Z990⟩,Z2381,Z3826,Z5095⟩⟩,⟨⟨⟨Z139,(R Z6752 u82 82),Z139,Z139⟩,⟨(R u26 Z1305 26),(R Z7681 u44 44),(R u26 Z1305 26),(R u26 Z1305 26)⟩,Z2872,Z4206⟩,⟨⟨(R u26 Z471 26),(R Z6960 u94 94),(R u26 Z471 26),(R u26 Z471 26)⟩,(R Z1737 u38 38),(R Z3121 u116 116),(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R u79 Z744 79),(R Z7186 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2166,Z3434,(R Z4918 u76 76)⟩,⟨⟨(R u22 Z1080 22),Z7417,(R u22 Z1080 22),(R u22 Z1080 22)⟩,(R (R Z2479 u40 40) u44 44),Z3879,Z5219⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6791,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1394,Z7839,Z1394,Z1394⟩,(R u113 Z2952 113),Z4362⟩,⟨⟨(R u79 Z551 79),(R Z7029 u44 44),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1871,Z3199,Z4771⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z7206 u82 82) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2219,Z3564,(R (R Z4962 u76 76) u112 112)⟩,⟨⟨(R u22 Z1096 22),Z7485,(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u113 Z2540 113),Z4004,(R Z5308 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5507,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1194 22),(R (R Z7526 u44 44) u88 88),(R u22 Z1194 22),(R u22 Z1194 22)⟩,(R u113 Z2733 113),(R Z4100 u76 76)⟩,⟨⟨(R u79 Z343 79),(R Z6887 u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1496 u94 94) u95 95),(R Z3017 u90 90),Z4640⟩,⟨⟨(R u79 Z658 79),(R (R Z7092 u88 88) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u104 Z2010 104),(R u127 Z3249 127),(R Z4834 u112 112)⟩,⟨⟨Z976,(R (R (R Z7243 u44 44) u82 82) u94 94),Z976,Z976⟩,Z2348,Z3716,(R Z5054 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1293 26),(R Z7567 u94 94),(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u63 Z2826 63),Z4144⟩,⟨⟨(R u1 Z415 1),(R Z6935 u94 94),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z3095 u44 44),Z4728⟩,⟨⟨(R Z722 u94 94),Z7144,(R Z722 u94 94),(R Z722 u94 94)⟩,Z2141,(R u127 Z3295 127),Z4896⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R (R Z7290 u82 82) u116 116),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,(R u102 Z2394 102),Z3832,Z5124⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z6759 u44 44) u82 82),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u26 Z1311 26),(R Z7703 u94 94),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R Z2884 u40 40),Z4242⟩,⟨⟨Z492,(R Z6984 u94 94),Z492,Z492⟩,(R u36 Z1770 36),(R u63 Z3127 63),Z4751⟩,⟨⟨(R u79 Z751 79),(R Z7192 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2176,Z3452,(R Z4929 u76 76)⟩,⟨⟨(R u22 Z1084 22),(R (R Z7439 u44 44) u94 94),(R u22 Z1084 22),(R u22 Z1084 22)⟩,(R u113 Z2527 113),Z3886,Z5241⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6796 u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1403,(R u113 Z2958 113),Z4422⟩,⟨⟨(R Z562 u76 76),(R (R Z7039 u82 82) u88 88),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1923,Z3208,Z4779⟩,⟨⟨Z917,(R (R Z7214 u82 82) u88 88),Z917,Z917⟩,Z2238,Z3575,(R Z4984 u76 76)⟩,⟨⟨Z1135,(R Z7499 u88 88),Z1135,Z1135⟩,(R u113 Z2572 113),Z4032,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5863 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1235,(R Z7530 u88 88),Z1235,Z1235⟩,(R u113 Z2745 113),(R Z4112 u76 76)⟩,⟨⟨Z359,(R Z6905 u82 82),Z359,Z359⟩,(R u26 Z1506 26),(R u63 Z3037 63),Z4692⟩,⟨⟨Z680,Z7098,Z680,Z680⟩,(R u104 (R u102 Z2072 102) 104),(R u127 Z3254 127),Z4842⟩,⟨⟨Z982,(R (R Z7247 u82 82) u94 94),Z982,Z982⟩,Z2358,Z3745,Z5066⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6735,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1297 26),(R Z7587 u94 94),(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u127 Z2841 127),Z4178⟩,⟨⟨(R u65 Z440 65),(R Z6947 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 (R (R Z1657 u88 88) u95 95) 96),Z3101,(R Z4734 u76 76)⟩,⟨⟨(R u15 Z728 15),(R (R Z7164 u44 44) u116 116),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2145,Z3392,(R Z4900 u112 112)⟩,⟨⟨Z1063,(R Z7398 u88 88),Z1063,Z1063⟩,(R u63 (R u15 Z2421 15) 63),Z3860,(R Z5187 u112 112)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z6765 u88 88),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1369,(R Z7732 u94 94),Z1369,Z1369⟩,(R (R Z2907 u88 88) u116 116),Z4318⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z6989 u94 94) u116 116),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R Z1813 u100 100),(R u127 Z3152 127),Z4760⟩,⟨⟨(R u15 Z760 15),(R Z7198 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2183,Z3460,(R (R Z4933 u76 76) u112 112)⟩,⟨⟨(R u22 Z1088 22),Z7444,(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R u113 Z2531 113),Z3980,Z5246⟩⟩,⟨⟨⟨(R u102 Z277 102),(R (R Z6803 u88 88) u116 116),(R u102 Z277 102),(R u102 Z277 102)⟩,(R u26 Z1410 26),(R u26 Z2978 26),Z4460⟩,⟨⟨(R Z589 u44 44),(R Z7045 u82 82),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u104 (R u102 Z1962 102) 104),(R Z3225 u94 94),Z4783⟩,⟨⟨Z950,(R (R Z7222 u44 44) u82 82),Z950,Z950⟩,(R (R (R Z2290 u76 76) u100 100) u112 112),Z3591,(R Z5029 u76 76)⟩,⟨⟨Z1167,(R Z7503 u88 88),Z1167,Z1167⟩,(R u113 Z2632 113),Z4044,Z5442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5870 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1280,(R Z7537 u88 88),Z1280,Z1280⟩,(R u102 Z2787 102),(R Z4120 u76 76)⟩,⟨⟨(R Z378 u40 40),(R Z6909 u82 82),(R Z378 u40 40),(R Z378 u40 40)⟩,(R u26 (R u22 Z1517 22) 26),(R u127 Z3051 127),Z4708⟩,⟨⟨Z695,(R (R Z7123 u44 44) u94 94),Z695,Z695⟩,Z2107,(R u63 Z3266 63),Z4848⟩,⟨⟨Z986,(R Z7255 u82 82),Z986,Z986⟩,Z2367,Z3761,Z5071⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6748 u82 82),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1301 26),(R (R Z7638 u44 44) u94 94),(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u127 Z2850 127),Z4186⟩,⟨⟨(R u65 Z449 65),(R (R Z6954 u44 44) u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u113 (R u65 Z1695 65) 113),Z3113,(R Z4743 u76 76)⟩,⟨⟨(R u15 Z736 15),(R (R Z7174 u82 82) u88 88),(R u15 Z736 15),(R u15 Z736 15)⟩,Z2155,Z3397,(R Z4906 u76 76)⟩,⟨⟨(R Z1074 u86 86),(R (R Z7408 u88 88) u116 116),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R (R Z2475 u40 40) u44 44),Z3873,Z5192⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z6782 u94 94),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1389 u95 95),(R Z7759 u44 44),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u113 Z2940 113),Z4348⟩,⟨⟨(R u15 Z518 15),(R Z6998 u116 116),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u36 Z1821 36),(R u127 Z3163 127),Z4765⟩,⟨⟨(R u15 Z767 15),(R (R Z7202 u82 82) u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2189,Z3467,(R Z4954 u76 76)⟩,⟨⟨(R u22 Z1092 22),Z7459,(R u22 Z1092 22),(R u22 Z1092 22)⟩,(R u113 Z2536 113),Z3992,(R Z5303 u112 112)⟩⟩,⟨⟨⟨(R Z294 u86 86),Z6817,(R Z294 u86 86),(R Z294 u86 86)⟩,(R u96 Z1438 96),Z2997,(R Z4500 u112 112)⟩,⟨⟨(R u15 Z621 15),(R Z7051 u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u104 (R u102 Z1966 102) 104),(R Z3229 u94 94),(R Z4809 u112 112)⟩,⟨⟨Z965,(R (R Z7233 u44 44) u82 82),Z965,Z965⟩,Z2300,Z3635,(R Z5040 u76 76)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),(R Z7511 u88 88),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u113 Z2636 113),(R Z4054 u76 76),Z5487⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5504 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1186 22),(R (R Z7520 u88 88) u94 94),(R u22 Z1186 22),(R u22 Z1186 22)⟩,(R u36 Z2667 36),(R Z4092 u76 76)⟩,⟨⟨(R u79 Z335 79),(R Z6874 u44 44),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1491,(R Z3013 u90 90),Z4512⟩,⟨⟨(R u79 Z647 79),(R Z7085 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u104 Z2004 104),(R u63 Z3241 63),Z4831⟩,⟨⟨Z971,(R (R Z7239 u82 82) u94 94),Z971,Z971⟩,Z2344,Z3684,(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6717 u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1289 26),(R (R Z7564 u88 88) u116 116),(R u26 Z1289 26),(R u26 Z1289 26)⟩,Z2806,Z4138⟩,⟨⟨(R u104 Z394 104),(R Z6915 u82 82),(R u104 Z394 104),(R u104 Z394 104)⟩,(R u63 (R u15 Z1572 15) 63),Z3071,Z4722⟩,⟨⟨Z715,Z7133,Z715,Z715⟩,Z2115,(R u127 Z3291 127),Z4888⟩,⟨⟨Z1004,(R (R (R Z7284 u44 44) u82 82) u116 116),Z1004,Z1004⟩,(R u102 Z2382 102),Z3829,(R Z5098 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z6753 u82 82) u94 94),Z141,Z141⟩,⟨(R u26 Z1306 26),(R (R Z7692 u44 44) u94 94),(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R Z2880 u40 40),Z4236⟩,⟨⟨Z472,(R Z6971 u94 94),Z472,Z472⟩,(R u102 Z1755 102),(R Z3122 u116 116),(R Z4748 u76 76)⟩,⟨⟨(R u79 Z746 79),(R (R Z7188 u82 82) u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2170,Z3436,(R Z4920 u76 76)⟩,⟨⟨(R u22 Z1081 22),Z7419,(R u22 Z1081 22),(R u22 Z1081 22)⟩,(R u49 Z2518 49),Z3881,Z5220⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6793 u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1396 26),(R (R Z7843 u44 44) u116 116),(R u26 Z1396 26),(R u26 Z1396 26)⟩,(R u113 Z2953 113),Z4364⟩,⟨⟨(R u79 Z555 79),(R Z7034 u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1896 u38 38),Z3200,Z4772⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2224,Z3566,(R Z4963 u76 76)⟩,⟨⟨(R u22 Z1100 22),(R (R Z7490 u88 88) u94 94),(R u22 Z1100 22),(R u22 Z1100 22)⟩,(R u49 Z2544 49),Z4020,(R Z5309 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5508,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1195 22),(R Z7527 u88 88),(R u22 Z1195 22),(R u22 Z1195 22)⟩,(R u113 Z2738 113),(R Z4104 u76 76)⟩,⟨⟨(R u79 Z344 79),(R Z6890 u94 94),(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1497 u94 94) u95 95),Z3018,Z4644⟩,⟨⟨(R u79 Z659 79),(R Z7093 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2029,(R u127 Z3250 127),Z4835⟩,⟨⟨Z977,(R (R Z7244 u82 82) u94 94),Z977,Z977⟩,Z2349,Z3719,(R Z5055 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6728 u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1294 26),Z7577,(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u127 Z2834 127),Z4168⟩,⟨⟨(R u1 Z426 1),(R Z6941 u44 44),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R Z3096 u44 44),Z4730⟩,⟨⟨(R Z723 u94 94),Z7159,(R Z723 u94 94),(R Z723 u94 94)⟩,Z2142,(R u127 (R u96 Z3297 96) 127),Z4897⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z7291 u82 82) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,(R u63 (R u15 Z2411 15) 63),Z3854,(R Z5168 u112 112)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z6761 u82 82) u116 116),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u26 Z1314 26),(R (R (R Z7724 u44 44) u94 94) u116 116),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R Z2885 u40 40),Z4244⟩,⟨⟨Z503,(R Z6986 u94 94),Z503,Z503⟩,Z1808,(R u63 Z3128 63),Z4753⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z7194 u82 82),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,Z2177,Z3454,(R Z4930 u76 76)⟩,⟨⟨(R u22 Z1085 22),(R (R Z7441 u94 94) u116 116),(R u22 Z1085 22),(R u22 Z1085 22)⟩,(R u113 Z2528 113),(R Z3974 u76 76),(R Z5243 u112 112)⟩⟩,⟨⟨⟨Z244,(R Z6797 u88 88),Z244,Z244⟩,Z1404,Z2961,Z4440⟩,⟨⟨Z586,(R Z7040 u82 82),Z586,Z586⟩,(R u104 (R u102 Z1953 102) 104),Z3214,(R Z4780 u112 112)⟩,⟨⟨Z922,(R Z7215 u82 82),Z922,Z922⟩,Z2240,Z3578,(R Z4988 u76 76)⟩,⟨⟨Z1141,(R Z7500 u88 88),Z1141,Z1141⟩,(R u113 Z2573 113),(R Z4036 u112 112),(R Z5439 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5864 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1236 26),(R (R Z7534 u44 44) u88 88),(R u26 Z1236 26),(R u26 Z1236 26)⟩,Z2753,(R Z4114 u76 76)⟩,⟨⟨Z365,(R (R Z6906 u82 82) u94 94),Z365,Z365⟩,(R u26 Z1507 26),(R u127 Z3045 127),(R Z4696 u112 112)⟩,⟨⟨Z692,(R Z7102 u44 44),Z692,Z692⟩,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R u127 Z3257 127),Z4844⟩,⟨⟨Z983,(R Z7248 u82 82),Z983,Z983⟩,Z2360,Z3758,Z5068⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6744,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1298 26),Z7604,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u127 Z2846 127),Z4180⟩,⟨⟨(R u65 Z441 65),(R (R Z6948 u88 88) u94 94),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u49 (R u1 Z1669 1) 49),Z3107,(R Z4736 u76 76)⟩,⟨⟨(R u15 Z731 15),(R Z7166 u44 44),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2146,Z3393,Z4901⟩,⟨⟨(R Z1070 u86 86),(R Z7399 u88 88),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u127 (R u79 Z2443 79) 127),Z3861,(R Z5188 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6774 u44 44),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1370,(R Z7736 u44 44),Z1370,Z1370⟩,Z2912,Z4320⟩,⟨⟨(R Z510 u90 90),(R Z6990 u94 94),(R Z510 u90 90),(R Z510 u90 90)⟩,(R Z1814 u100 100),(R u127 Z3153 127),Z4761⟩,⟨⟨(R u15 Z762 15),(R (R Z7199 u82 82) u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2184,Z3462,(R Z4934 u76 76)⟩,⟨⟨(R u22 Z1089 22),(R Z7450 u116 116),(R u22 Z1089 22),(R u22 Z1089 22)⟩,(R u113 Z2532 113),Z3982,(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u102 Z282 102),(R Z6804 u88 88),(R u102 Z282 102),(R u102 Z282 102)⟩,Z1414,(R u26 Z2981 26),Z4464⟩,⟨⟨(R Z590 u44 44),(R Z7047 u82 82),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u104 (R u102 Z1963 102) 104),(R Z3226 u94 94),Z4800⟩,⟨⟨Z951,(R (R Z7224 u82 82) u116 116),Z951,Z951⟩,(R (R (R Z2293 u76 76) u100 100) u112 112),Z3595,(R Z5037 u76 76)⟩,⟨⟨Z1168,(R (R Z7507 u44 44) u88 88),Z1168,Z1168⟩,(R u113 Z2633 113),Z4046,(R Z5450 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5871 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1282 u90 90),(R (R (R Z7558 u44 44) u88 88) u116 116),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u102 Z2791 102),Z4122⟩,⟨⟨(R Z379 u40 40),(R Z6911 u82 82),(R Z379 u40 40),(R Z379 u40 40)⟩,(R u26 (R u22 Z1518 22) 26),(R u127 Z3057 127),(R Z4712 u112 112)⟩,⟨⟨Z696,(R Z7126 u94 94),Z696,Z696⟩,Z2108,(R u63 Z3267 63),(R Z4879 u112 112)⟩,⟨⟨Z987,(R (R Z7260 u44 44) u82 82),Z987,Z987⟩,(R Z2373 u38 38),Z3762,Z5072⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6749 u82 82),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1302 26),(R Z7641 u94 94),(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u127 Z2852 127),Z4188⟩,⟨⟨(R u65 Z450 65),(R (R Z6956 u88 88) u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u113 (R u65 Z1701 65) 113),Z3116,(R Z4744 u76 76)⟩,⟨⟨(R u15 Z741 15),(R (R Z7177 u82 82) u94 94),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2156,Z3399,(R Z4914 u76 76)⟩,⟨⟨(R u22 Z1077 22),(R Z7409 u88 88),(R u22 Z1077 22),(R u22 Z1077 22)⟩,(R (R Z2476 u40 40) u44 44),Z3874,Z5214⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z6783,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1390 u95 95),(R (R Z7760 u44 44) u116 116),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2943 113),Z4350⟩,⟨⟨(R u15 Z519 15),(R Z7004 u44 44),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u36 Z1822 36),(R u127 Z3164 127),Z4766⟩,⟨⟨(R u79 Z786 79),(R (R Z7203 u82 82) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2212 u44 44),Z3530,(R Z4958 u76 76)⟩,⟨⟨(R u22 Z1093 22),Z7467,(R u22 Z1093 22),(R u22 Z1093 22)⟩,(R u113 Z2537 113),Z3998,Z5304⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z6826 u116 116),(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1444 u76 76) u90 90),Z3002,Z4502⟩,⟨⟨(R u15 Z622 15),(R Z7052 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u102 Z1969 102),(R u63 Z3233 63),Z4810⟩,⟨⟨Z966,(R (R Z7235 u82 82) u116 116),Z966,Z966⟩,Z2304,Z3637,(R Z5041 u76 76)⟩,⟨⟨(R (R Z1180 u88 88) u95 95),(R (R Z7512 u88 88) u94 94),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R Z2645 u116 116),(R Z4056 u76 76),Z5492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5505 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1189,(R (R Z7521 u88 88) u94 94),Z1189,Z1189⟩,(R u113 Z2727 113),(R Z4096 u76 76)⟩,⟨⟨(R u79 Z340 79),(R (R Z6875 u44 44) u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1494 u94 94) u95 95),(R Z3014 u90 90),Z4628⟩,⟨⟨(R u79 Z648 79),(R Z7086 u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u104 Z2006 104),(R u63 Z3247 63),Z4832⟩,⟨⟨Z973,(R (R Z7240 u82 82) u94 94),Z973,Z973⟩,Z2345,Z3697,(R (R Z5051 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6720 u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1290 26),(R (R Z7565 u88 88) u116 116),(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u63 Z2814 63),Z4140⟩,⟨⟨(R u104 Z397 104),(R Z6932 u88 88),(R u104 Z397 104),(R u104 Z397 104)⟩,(R u63 (R u15 Z1573 15) 63),(R Z3092 u44 44),Z4724⟩,⟨⟨Z719,Z7136,Z719,Z719⟩,Z2134,(R u127 Z3292 127),Z4892⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z7285 u44 44) u82 82),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,(R u102 Z2391 102),Z3830,Z5099⟩⟩,⟨⟨⟨Z158,(R Z6754 u82 82),Z158,Z158⟩,⟨(R u26 Z1307 26),(R Z7695 u94 94),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R Z2882 u40 40),(R Z4238 u112 112)⟩,⟨⟨(R u26 Z475 26),(R Z6982 u94 94),(R u26 Z475 26),(R u26 Z475 26)⟩,(R Z1762 u100 100),(R Z3123 u116 116),(R Z4749 u76 76)⟩,⟨⟨(R u79 Z747 79),(R Z7190 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2174,Z3437,(R Z4922 u76 76)⟩,⟨⟨(R u22 Z1082 22),(R Z7423 u94 94),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u113 Z2525 113),Z3882,Z5221⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6794 u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u26 Z1397 26),(R u113 Z2955 113),Z4366⟩,⟨⟨(R u79 Z556 79),(R Z7037 u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u102 Z1901 102),Z3201,Z4776⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2236,Z3572,(R Z4964 u76 76)⟩,⟨⟨(R u22 Z1101 22),(R Z7491 u88 88),(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u49 Z2549 49),Z4024,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5647 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1198 22),(R (R Z7528 u88 88) u116 116),(R u22 Z1198 22),(R u22 Z1198 22)⟩,(R u113 Z2739 113),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u79 Z346 79),(R Z6902 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1499 u95 95),(R u63 Z3024 63),Z4646⟩,⟨⟨(R u79 Z660 79),(R Z7094 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u104 (R u102 Z2059 102) 104),(R u127 Z3251 127),Z4836⟩,⟨⟨Z980,(R (R (R Z7245 u82 82) u94 94) u116 116),Z980,Z980⟩,Z2351,Z3721,Z5058⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6731 u82 82),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1295 26),(R (R Z7583 u44 44) u94 94),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u127 Z2837 127),(R Z4174 u112 112)⟩,⟨⟨(R u65 Z434 65),Z6944,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z3097 u44 44),Z4732⟩,⟨⟨(R u15 Z726 15),Z7162,(R u15 Z726 15),(R u15 Z726 15)⟩,Z2143,(R u127 (R u96 Z3299 96) 127),(R Z4898 u112 112)⟩,⟨⟨Z1023,(R (R Z7317 u88 88) u116 116),Z1023,Z1023⟩,(R u63 (R u15 Z2417 15) 63),Z3858,Z5184⟩⟩,⟨⟨⟨Z173,(R Z6762 u82 82),Z173,Z173⟩,⟨Z1364,(R (R Z7726 u44 44) u94 94),Z1364,Z1364⟩,(R u104 Z2888 104),Z4250⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z6987 u44 44) u94 94),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,Z1809,(R u63 Z3140 63),Z4755⟩,⟨⟨Z758,(R Z7196 u82 82),Z758,Z758⟩,Z2178,Z3456,(R Z4931 u76 76)⟩,⟨⟨(R u22 Z1086 22),(R Z7442 u94 94),(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u113 Z2529 113),(R Z3976 u76 76),Z5244⟩⟩,⟨⟨⟨Z247,(R (R Z6801 u44 44) u88 88),Z247,Z247⟩,(R u26 Z1408 26),Z2965,(R Z4456 u112 112)⟩,⟨⟨(R Z587 u44 44),(R (R Z7042 u82 82) u94 94),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u104 (R u102 Z1954 102) 104),Z3220,Z4781⟩,⟨⟨Z948,(R (R Z7216 u82 82) u94 94),Z948,Z948⟩,Z2241,Z3579,(R Z4989 u76 76)⟩,⟨⟨Z1153,(R (R Z7501 u88 88) u94 94),Z1153,Z1153⟩,(R u113 Z2575 113),Z4038,Z5440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5867,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1273,(R Z7535 u88 88),Z1273,Z1273⟩,(R u22 Z2768 22),(R Z4116 u76 76)⟩,⟨⟨(R Z375 u40 40),(R Z6907 u82 82),(R Z375 u40 40),(R Z375 u40 40)⟩,(R u22 Z1508 22),(R u127 Z3049 127),Z4698⟩,⟨⟨Z693,(R Z7104 u116 116),Z693,Z693⟩,Z2083,(R u127 (R Z3263 u95 95) 127),(R Z4845 u112 112)⟩,⟨⟨Z984,(R (R Z7252 u44 44) u82 82),Z984,Z984⟩,Z2361,Z3759,(R Z5069 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6746,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1299 26),(R Z7626 u44 44),(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R u127 Z2847 127),Z4182⟩,⟨⟨(R u65 Z446 65),(R Z6949 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u49 (R u1 Z1678 1) 49),Z3109,(R Z4738 u76 76)⟩,⟨⟨(R u15 Z732 15),Z7169,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2153,Z3394,Z4902⟩,⟨⟨(R Z1071 u86 86),(R (R Z7400 u88 88) u94 94),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u127 (R u79 Z2446 79) 127),Z3863,(R Z5189 u112 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z6776 u116 116),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1381,Z7755,Z1381,Z1381⟩,(R u49 Z2920 49),Z4322⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6992,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R Z1815 u100 100),(R u127 Z3154 127),Z4763⟩,⟨⟨(R u15 Z763 15),(R Z7200 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2187,Z3463,(R Z4935 u76 76)⟩,⟨⟨(R u22 Z1090 22),Z7451,(R u22 Z1090 22),(R u22 Z1090 22)⟩,(R u113 Z2534 113),Z3984,Z5297⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z6805 u88 88),(R u102 Z286 102),(R u102 Z286 102)⟩,(R u96 Z1425 96),(R u26 Z2984 26),Z4466⟩,⟨⟨(R Z591 u44 44),(R (R Z7048 u44 44) u82 82),(R Z591 u44 44),(R Z591 u44 44)⟩,(R u104 (R u102 Z1964 102) 104),(R Z3227 u94 94),Z4805⟩,⟨⟨Z952,(R Z7226 u82 82),Z952,Z952⟩,(R (R (R Z2294 u76 76) u100 100) u112 112),Z3620,(R (R Z5038 u76 76) u112 112)⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R (R Z7509 u88 88) u116 116),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u113 Z2634 113),Z4048,(R Z5484 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1283 u90 90),(R (R Z7559 u44 44) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u102 Z2793 102),Z4124⟩,⟨⟨(R u104 Z383 104),(R (R Z6912 u44 44) u82 82),(R u104 Z383 104),(R u104 Z383 104)⟩,(R u26 Z1519 26),(R u127 Z3061 127),(R Z4716 u112 112)⟩,⟨⟨Z697,(R Z7127 u94 94),Z697,Z697⟩,Z2110,(R u63 Z3269 63),Z4881⟩,⟨⟨Z988,(R (R Z7262 u82 82) u116 116),Z988,Z988⟩,(R u102 Z2379 102),Z3763,Z5089⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6750 u82 82) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1303 26),(R Z7642 u94 94),(R u26 Z1303 26),(R u26 Z1303 26)⟩,Z2855,Z4194⟩,⟨⟨(R u65 Z452 65),(R Z6957 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u113 (R u65 Z1704 65) 113),(R Z3118 u116 116),(R Z4745 u76 76)⟩,⟨⟨(R u79 Z742 79),(R (R Z7183 u44 44) u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2164,Z3432,(R Z4916 u76 76)⟩,⟨⟨(R u22 Z1078 22),(R Z7412 u94 94),(R u22 Z1078 22),(R u22 Z1078 22)⟩,(R Z2477 u44 44),Z3875,Z5217⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6784,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1392 u95 95),Z7765,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2946 113),(R Z4354 u112 112)⟩,⟨⟨(R u15 Z531 15),(R Z7006 u116 116),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u36 Z1828 36),(R u127 Z3165 127),Z4767⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,(R Z2214 u44 44),Z3533,(R Z4959 u76 76)⟩,⟨⟨(R u22 Z1094 22),Z7478,(R u22 Z1094 22),(R u22 Z1094 22)⟩,(R u113 Z2538 113),Z4000,Z5306⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z6837 u94 94),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1470,Z3003,Z4504⟩,⟨⟨(R u15 Z634 15),(R Z7071 u94 94),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u102 Z1975 102),(R u63 Z3234 63),Z4811⟩,⟨⟨Z967,(R Z7236 u82 82),Z967,Z967⟩,Z2313,Z3661,(R Z5044 u76 76)⟩,⟨⟨(R Z1181 u95 95),(R (R (R Z7517 u44 44) u88 88) u94 94),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u36 Z2664 36),(R Z4062 u76 76),Z5493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1192,(R Z7522 u88 88),Z1192,Z1192⟩,(R u113 Z2731 113),(R Z4098 u76 76)⟩,⟨⟨(R u79 Z341 79),(R Z6884 u82 82),(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1495 u94 94) u95 95),(R Z3016 u90 90),(R Z4636 u112 112)⟩,⟨⟨(R u79 Z656 79),(R (R Z7090 u44 44) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u104 Z2009 104),(R u127 Z3248 127),Z4833⟩,⟨⟨Z974,(R (R Z7242 u82 82) u94 94),Z974,Z974⟩,Z2347,Z3703,(R (R Z5053 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6721,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1292 26),(R Z7566 u88 88),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u63 Z2815 63),Z4142⟩,⟨⟨(R Z400 u88 88),Z6934,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u96 Z1651 96),(R Z3094 u44 44),Z4726⟩,⟨⟨(R Z721 u94 94),(R Z7140 u44 44),(R Z721 u94 94),(R Z721 u94 94)⟩,Z2135,(R u127 (R u96 Z3294 96) 127),(R Z4894 u112 112)⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z7286 u44 44) u82 82),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,(R u102 Z2392 102),Z3831,Z5100⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z6755 u82 82),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u26 Z1308 26),(R (R Z7700 u44 44) u94 94),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R Z2883 u40 40),(R Z4240 u112 112)⟩,⟨⟨(R u26 Z478 26),(R Z6983 u94 94),(R u26 Z478 26),(R u26 Z478 26)⟩,Z1765,Z3124,(R Z4750 u76 76)⟩,⟨⟨(R u79 Z748 79),(R (R Z7191 u82 82) u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2175,Z3451,(R Z4924 u76 76)⟩,⟨⟨(R u22 Z1083 22),(R Z7434 u94 94),(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R u113 Z2526 113),Z3883,Z5240⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6795 u88 88) u94 94),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u26 Z1398 26),(R u113 Z2956 113),Z4368⟩,⟨⟨(R u79 Z557 79),(R Z7038 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1911,Z3203,Z4777⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R (R Z7213 u82 82) u88 88),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,Z2237,Z3574,(R Z4965 u76 76)⟩,⟨⟨Z1130,(R (R Z7498 u88 88) u116 116),Z1130,Z1130⟩,(R u49 Z2551 49),Z4028,Z5311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5650,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1201,(R Z7529 u88 88),Z1201,Z1201⟩,(R u113 Z2744 113),(R Z4110 u76 76)⟩,⟨⟨Z356,(R (R Z6903 u82 82) u88 88),Z356,Z356⟩,(R u26 (R u22 Z1505 22) 26),(R u63 Z3025 63),(R Z4680 u112 112)⟩,⟨⟨Z671,(R Z7096 u94 94),Z671,Z671⟩,(R u104 (R u102 Z2060 102) 104),(R u127 Z3253 127),Z4837⟩,⟨⟨Z981,(R (R Z7246 u82 82) u94 94),Z981,Z981⟩,Z2352,Z3722,Z5060⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6734 u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1296 26),(R Z7586 u94 94),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u127 Z2840 127),(R Z4176 u112 112)⟩,⟨⟨(R u65 Z437 65),(R Z6946 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z3100,(R Z4733 u76 76)⟩,⟨⟨(R u15 Z727 15),(R Z7163 u44 44),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2144,Z3324,(R Z4899 u112 112)⟩,⟨⟨(R u22 Z1025 22),(R (R Z7389 u44 44) u116 116),(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u63 (R u15 Z2420 15) 63),Z3859,Z5185⟩⟩,⟨⟨⟨Z179,(R Z6763 u82 82),Z179,Z179⟩,⟨Z1366,(R (R Z7730 u94 94) u116 116),Z1366,Z1366⟩,(R u104 Z2899 104),Z4252⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6988 u94 94),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R Z1812 u100 100),(R u127 Z3151 127),Z4756⟩,⟨⟨(R u15 Z759 15),(R (R Z7197 u44 44) u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2182,Z3458,(R Z4932 u76 76)⟩,⟨⟨(R u22 Z1087 22),(R Z7443 u94 94),(R u22 Z1087 22),(R u22 Z1087 22)⟩,(R u113 Z2530 113),Z3978,Z5245⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z6802 u88 88),(R u22 Z261 22),(R u22 Z261 22)⟩,(R u26 Z1409 26),Z2977,Z4458⟩,⟨⟨(R Z588 u44 44),(R Z7044 u82 82),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u104 (R u102 Z1961 102) 104),Z3224,Z4782⟩,⟨⟨Z949,(R Z7218 u82 82),Z949,Z949⟩,Z2271,Z3589,(R Z4995 u76 76)⟩,⟨⟨Z1154,(R Z7502 u88 88),Z1154,Z1154⟩,(R (R Z2593 u82 82) u116 116),Z4042,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1274,(R (R Z7536 u88 88) u116 116),Z1274,Z1274⟩,(R u102 Z2782 102),(R Z4118 u76 76)⟩,⟨⟨(R Z377 u40 40),(R Z6908 u82 82),(R Z377 u40 40),(R Z377 u40 40)⟩,(R u22 Z1509 22),(R u127 Z3050 127),Z4704⟩,⟨⟨Z694,Z7106,Z694,Z694⟩,Z2084,(R u63 Z3265 63),Z4847⟩,⟨⟨Z985,(R (R Z7254 u82 82) u116 116),Z985,Z985⟩,Z2364,Z3760,Z5070⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6747,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1300 26),(R Z7631 u116 116),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u127 Z2849 127),Z4184⟩,⟨⟨(R u65 Z447 65),(R Z6950 u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u49 (R u1 Z1679 1) 49),Z3110,(R Z4739 u76 76)⟩,⟨⟨(R u15 Z735 15),(R Z7171 u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2154,Z3395,Z4903⟩,⟨⟨(R Z1072 u86 86),(R Z7401 u88 88),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u127 (R u79 Z2447 79) 127),Z3866,Z5191⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z6779 u88 88),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1388 u95 95),Z7758,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u49 Z2932 49),Z4346⟩,⟨⟨Z512,(R Z6996 u44 44),Z512,Z512⟩,Z1817,(R u127 Z3162 127),(R Z4764 u112 112)⟩,⟨⟨(R u15 Z765 15),(R Z7201 u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2188,Z3465,(R Z4936 u76 76)⟩,⟨⟨(R u22 Z1091 22),(R Z7458 u116 116),(R u22 Z1091 22),(R u22 Z1091 22)⟩,(R u113 Z2535 113),Z3990,Z5301⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z6807 u94 94),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u96 Z1427 96),Z2992,Z4468⟩,⟨⟨Z618,(R (R Z7050 u82 82) u116 116),Z618,Z618⟩,(R u104 (R u102 Z1965 102) 104),(R Z3228 u94 94),Z4807⟩,⟨⟨Z964,(R (R Z7227 u82 82) u94 94),Z964,Z964⟩,Z2295,Z3632,(R Z5039 u76 76)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R Z7510 u88 88),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u113 Z2635 113),(R Z4052 u76 76),Z5486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6714 u82 82),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1285 u90 90),(R (R Z7560 u44 44) u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u102 Z2796 102),Z4130⟩,⟨⟨(R u104 Z386 104),(R Z6913 u82 82),(R u104 Z386 104),(R u104 Z386 104)⟩,(R u22 Z1520 22),(R u127 Z3062 127),(R Z4718 u112 112)⟩,⟨⟨Z702,Z7131,Z702,Z702⟩,Z2112,(R u63 Z3270 63),Z4886⟩,⟨⟨Z989,(R Z7263 u82 82),Z989,Z989⟩,Z2380,Z3764,Z5094⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6751 u82 82),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1304 26),(R Z7680 u44 44),(R u26 Z1304 26),(R u26 Z1304 26)⟩,Z2859,Z4204⟩,⟨⟨Z459,(R Z6958 u88 88),Z459,Z459⟩,(R u113 (R u65 Z1705 65) 113),(R Z3119 u116 116),(R Z4746 u76 76)⟩,⟨⟨(R u79 Z743 79),(R (R Z7185 u82 82) u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2165,Z3433,(R (R Z4917 u76 76) u112 112)⟩,⟨⟨(R u22 Z1079 22),Z7415,(R u22 Z1079 22),(R u22 Z1079 22)⟩,(R Z2478 u40 40),Z3876,(R Z5218 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6790 u116 116),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1393 u95 95),(R (R Z7788 u44 44) u116 116),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 Z2947 113),(R Z4356 u112 112)⟩,⟨⟨(R u79 Z550 79),(R (R Z7028 u44 44) u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u36 Z1834 36),(R u127 Z3166 127),Z4769⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z7205 u82 82) u88 88),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,Z2217,Z3536,(R Z4961 u76 76)⟩,⟨⟨(R u22 Z1095 22),(R Z7481 u44 44),(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u113 Z2539 113),Z4002,(R Z5307 u112 112)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z6843 u44 44),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1471,Z3005,Z4506⟩,⟨⟨(R u79 Z645 79),(R Z7082 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z2001 u40 40),(R u63 Z3237 63),Z4812⟩,⟨⟨Z969,(R Z7237 u82 82),Z969,Z969⟩,Z2342,Z3680,(R (R Z5047 u76 76) u112 112)⟩,⟨⟨(R u22 Z1183 22),(R (R Z7518 u88 88) u94 94),(R u22 Z1183 22),(R u22 Z1183 22)⟩,Z2665,(R Z4064 u76 76),(R Z5495 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15549 ok15549)
