import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s33772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 13288276038) (lf 57349)) (node (lf 96218878664843) (lf 7600833263271384809500) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 963886874261880884) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 122609506795594) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624369291) (lf 1134996726765027356) (lf 1062957271447437380) (lf 13624369291)) (node (lf 65424633258023) (lf 8855211866882985787432) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603593) (lf 1135020364117164108) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615675) (lf 8560117989505461846028) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 963880282359513160) (lf 5838921751) (lf 5838921751)) (node (lf 105565599924380) (lf 9298239969427482083368) (lf 105565599924380) (lf 105565599924380)) (node (lf 8929278100447367282850) (lf 1004411578487455764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 1098992668220751892) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627507527822) (lf 900815587817930768) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333745223) (lf 1080958476622889004) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 14966931530) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 97867675353126) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 3539327) (lf 134154512400466) (lf 1204363)) (node (lf 1351139264859242508) (lf 954848888547082268) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 8929188018558074372242) (lf 9298023804341949300790) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 1098993770618060882) (lf 16577880275) (lf 16577880275))) (node (node (lf 774704907278172292) (lf 864785697394393132) (lf 1099005866386817128) (lf 774704907278172292)) (node (lf 9076653869361651925158) (lf 954855485616848936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 9298113889528636407886) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658067573) (lf 1044912086343942156) (lf 8658067573) (lf 8658067573))) (node (node (lf 1515681) (lf 1135023667417153620) (lf 1515681) (lf 1515681)) (node (lf 11806492703664705568800) (lf 927836086473228332) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676933) (lf 122607492284452) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 114360618139684) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 900825483422728208) (lf 1368227) (lf 1368227)) (node (lf 58829174317131) (lf 864786791067549742) (lf 58829174317131) (lf 58829174317131)) (node (lf 68726792233005) (lf 891817741525762098) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162443) (lf 8707908129171172032550) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 113262784528400) (lf 9003056040948131495986) (lf 10000375941)) (node (lf 1071961176664227982) (lf 7896107269240841109532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973385237) (lf 954868679756578880) (lf 5973385237) (lf 5973385237)) (node (lf 112434676543674628493180980) (lf 801717702841630732) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1204243) (lf 1135002774548742190) (lf 1204243) (lf 1204243)) (node (lf 106115288719529) (lf 8855274917277769089064) (lf 106115288719529) (lf 106115288719529)) (node (lf 630813) (lf 122604942032908) (lf 630813) (lf 630813)) (node (lf 2105595) (lf 8707628896098669903892) (lf 2105595) (lf 2105595))) (node (node (lf 15944730714125) (lf 900805692213133328) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 7379562415175108132908) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781927) (lf 14966636582) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 114361155076132) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120685952352403462) (lf 954876376337989648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315497035) (lf 7822347324439237607470) (lf 7315497035) (lf 7315497035)) (node (lf 1135039063399415980) (lf 1004413779926663224) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3440993) (lf 9002839863767970807850) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1384581) (lf 774704902311346204) (lf 945857082723811384) (lf 1384581)) (node (lf 8929061901273685835922) (lf 954848890963263516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098995421161226388) (lf 109959216463944) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880247) (lf 7231889365801174908940) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836931262867980292) (lf 864793393975787578) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16845856923) (lf 954855485617045544) (lf 16845856923) (lf 16845856923)) (node (lf 942187) (lf 105012756414476) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 801722103438393364) (lf 2105473) (lf 2105473))) (node (node (lf 188431) (lf 981877083783626768) (lf 188431) (lf 188431)) (node (lf 98531217821735768226848834) (lf 963864884029259820) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205353373736) (lf 1004411579963850794) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375413) (lf 1098986069003108388) (lf 3375413) (lf 3375413))) (node (node (lf 1333122668064743462) (lf 7084306414808068325404) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 114912858267791) (lf 981890277923356724) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 122608700555332) (lf 16040911023) (lf 16040911023)) (node (lf 3260781) (lf 111063023042616) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 13556711498) (lf 155659)) (node (lf 129205167055019) (lf 8855211860285916020764) (lf 129205167055019) (lf 129205167055019)) (node (lf 102157552558725185994768402) (lf 1135023662652096564) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011597586640) (lf 1062960575552520266) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 24740957921293) (lf 819747502097350696) (lf 9003074065242245660740) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 7084333443002902364200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882121) (lf 116556286296140) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599019) (lf 936856484028383244) (lf 16980599019) (lf 16980599019))) (node (node (lf 1761431) (lf 119859854393420) (lf 1761431) (lf 1761431)) (node (lf 138550948757660) (lf 6862972516317008347180) (lf 138550948757660) (lf 138550948757660)) (node (lf 7047258181) (lf 105013293285396) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 1062930883168370708) (lf 3293443) (lf 3293443))) (node (node (lf 270365) (lf 1135002771930857488) (lf 270365) (lf 270365)) (node (lf 128106595147973) (lf 864786790262145070) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 14094426194) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 115459861659686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 107213658325008) (lf 129757942218856) (lf 1597587)) (node (lf 15906218125) (lf 85769960456220) (lf 15906218125) (lf 15906218125)) (node (lf 5973385299) (lf 100063611813942) (lf 5973385299) (lf 5973385299)) (node (lf 16309182643) (lf 129755190755416) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 927836092177694764) (lf 1099008059235991640) (lf 5301739535)) (node (lf 1515577) (lf 1134999473396023336) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 981901275053113428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 9003074034455920082956) (lf 16980599029) (lf 16980599029))) (node (node (lf 6107389979) (lf 117660831383638) (lf 6107389979) (lf 6107389979)) (node (lf 17248559289) (lf 1080958476085526572) (lf 17248559289) (lf 17248559289)) (node (lf 7986815079) (lf 122608700391460) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 13153894436) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414894044227608610) (lf 1135012667535654928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99740291233316286277107722) (lf 7822320302841473335342) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824868412175078228012) (lf 122609506598962) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3342667) (lf 108863060230186) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4765048839) (lf 117660831105040) (lf 882806687940509752) (lf 4765048839)) (node (lf 63225878470707) (lf 927827290380402716) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852433477) (lf 105561169952832) (lf 7852433477) (lf 7852433477)) (node (lf 1135041812513980628) (lf 909804095509135372) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10134659219) (lf 13086851124) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897448) (lf 7822284270745919422504) (lf 105565532897448) (lf 105565532897448)) (node (lf 8389238813) (lf 14966423564) (lf 8389238813) (lf 8389238813)) (node (lf 2105535) (lf 108861583835156) (lf 2105535) (lf 2105535))) (node (node (lf 10537361557) (lf 1134992876326060048) (lf 10537361557) (lf 10537361557)) (node (lf 97926681079912863791333380) (lf 864785694508711980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 1004411579695415334) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522857) (lf 891813885987192868) (lf 3522857) (lf 3522857))) (node (node (lf 127005875314855) (lf 116556286296080) (lf 127005875314855) (lf 127005875314855)) (node (lf 5167947789) (lf 954858786567913518) (lf 5167947789) (lf 5167947789)) (node (lf 7584211051) (lf 122607895248952) (lf 7584211051) (lf 7584211051)) (node (lf 3539297) (lf 1098971775352111146) (lf 3539297) (lf 3539297)))) (node (node (node (lf 109962438164612) (lf 107212853116956) (lf 1098979471933505592) (lf 109962438164612)) (node (lf 29140480991253) (lf 1080949680529866780) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 8043735289215570313288) (lf 65426915254343) (lf 65426915254343)) (node (lf 1112522164304265398) (lf 97865930522636) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 83418980840616371454885892) (lf 981886984287633466) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260044443) (lf 92367030419496) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 1099000914021089292) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 8707691946493453205524) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 783720896249823248) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 1135001672419475500) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506789388457) (lf 122606955724842) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 1098987168514752548) (lf 3424567) (lf 3424567))) (node (node (lf 15637749927) (lf 7895963154052764991516) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125297862) (lf 954873077803057204) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 1098986074036666436) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375473) (lf 127555697705016) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 14094565458) (lf 1138821)) (node (lf 8633859947400709554314) (lf 783712102170083356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605092925651) (lf 1135026961187029044) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896947) (lf 122609641062482) (lf 7986896947) (lf 7986896947))) (node (node (lf 81000834017446539126980612) (lf 107213658619944) (lf 945866978328461386) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 8043564134837543878696) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 117655797940300) (lf 8120901705) (lf 8120901705)) (node (lf 16846315707) (lf 891789697939456012) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 138549404860492) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 7895990184446622285868) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1098983322371915796) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 11140382756) (lf 3178765) (lf 3178765))) (node (node (lf 1319069) (lf 5100699664) (lf 1319069) (lf 1319069)) (node (lf 15638012103) (lf 1135002771930906670) (lf 15638012103) (lf 15638012103)) (node (lf 15772246187) (lf 15570821224) (lf 15772246187) (lf 15772246187)) (node (lf 3260741) (lf 134151559610406) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 100066497314832) (lf 828760193877082162) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 7379562406379015110684) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704933445) (lf 954865383637680186) (lf 5704933445) (lf 5704933445)) (node (lf 68727597867093) (lf 1099005865245966440) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222791) (lf 94568939716652) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558569) (lf 7822239234749645635624) (lf 35737953558569) (lf 35737953558569)) (node (lf 745501) (lf 1135023662652391508) (lf 745501) (lf 745501)) (node (lf 17249050861) (lf 882786895388770324) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698127515) (lf 1135026965952036954) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 819749695282135084) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 122609640030244) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 14093533220) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 981894675969933328) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 9298059828740921819182) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104127639725) (lf 1044940128856637490) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195219) (lf 129753781469226) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1630343) (lf 131954482479120) (lf 936859785516105784) (lf 1630343)) (node (lf 102816619585683) (lf 1080949679992700956) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319301) (lf 9298113881832055013440) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980628) (lf 1062926485121433612) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013723795) (lf 837769597188259894) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 864783495485456424) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827023) (lf 882810539720867852) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 9932832788) (lf 2056383) (lf 2056383))) (node (node (lf 10805813389) (lf 819747494782369808) (lf 10805813389) (lf 10805813389)) (node (lf 117111478853765) (lf 7822320301741961707564) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642281) (lf 1062972118746890278) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 1062950674377408548) (lf 3457325) (lf 3457325))) (node (node (lf 8486285992611741450374) (lf 1135026961187029008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 61028197556295) (lf 864791188308672564) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 1098983324787834936) (lf 7449731119) (lf 7449731119)) (node (lf 3309923) (lf 13960101938) (lf 3309923) (lf 3309923)))) (node (node (node (lf 5033517067) (lf 107212853313564) (lf 909834882774548548) (lf 5033517067)) (node (lf 64325255864357) (lf 6715389554328785485864) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 963880279473832008) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 13959790604) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117108525670547) (lf 105564055633984) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980123835) (lf 8855392010868080934952) (lf 16980123835) (lf 16980123835)) (node (lf 1990887) (lf 860280997248581652) (lf 1990887) (lf 1990887)) (node (lf 1056881) (lf 8707745989688981749780) (lf 1056881) (lf 1056881))) (node (node (lf 1269903) (lf 864785690750451728) (lf 1269903) (lf 1269903)) (node (lf 8486466157489772093634) (lf 954857687056285740) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8855486620552901755048) (lf 14966734898) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326265) (lf 115454627168292) (lf 3326265) (lf 3326265))) (node (node (lf 32438747504683) (lf 9297915703657241051164) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 113254932774964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 122609506762822) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3539313) (lf 111063828348996) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 16376266868) (lf 1138823)) (node (lf 24741897609229) (lf 819740897712701468) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361377491) (lf 7379562420672666271798) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 134155385569396) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907278172292) (lf 107213658980392) (lf 9003074068540780544074) (lf 774704907278172292)) (node (lf 135801968418983) (lf 864783491727261736) (lf 135801968418983) (lf 135801968418983)) (node (lf 8255135819) (lf 131949449314380) (lf 8255135819) (lf 8255135819)) (node (lf 9298289549712696230074) (lf 8707773006888699510796) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1515671) (lf 1135020366734786638) (lf 1515671) (lf 1515671)) (node (lf 1564855) (lf 819749693805723692) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 122606955348004) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 1098969576328445988) (lf 3326221) (lf 3326221))) (node (node (lf 303139) (lf 864791188308672528) (lf 303139) (lf 303139)) (node (lf 15638077641) (lf 819750797746552878) (lf 15638077641) (lf 15638077641)) (node (lf 68727060930661) (lf 860288695843356722) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211591) (lf 7453313359374526644262) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 105564055535632) (lf 9002902918560800620594) (lf 4630814725)) (node (lf 131403384938639) (lf 864776898415689756) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 8043681241621995257920) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329169461) (lf 81373255860236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 149534722342924) (lf 954858789453594670) (lf 149534722342924) (lf 149534722342924)) (node (lf 66524816023605) (lf 7084387486198430908456) (lf 66524816023605) (lf 66524816023605)) (node (lf 696397) (lf 1135039055815180400) (lf 696397) (lf 696397)) (node (lf 1056879) (lf 1044916484390027284) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 756690501989793808) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 8855256905078282829868) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 129757338239012) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 16375513124) (lf 3309861) (lf 3309861))) (node (node (lf 30239724199943) (lf 117653516156944) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058124478159274122) (lf 981880382318805038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127590573) (lf 1099000916571226162) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277145) (lf 7453313361573549899818) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13355901063) (lf 138551552344080) (lf 114361558040632) (lf 13355901063)) (node (lf 837769598262853778) (lf 927827293198991388) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134154714497220) (lf 954873077803089992) (lf 134154714497220) (lf 134154714497220)) (node (lf 8121147479) (lf 6789149493632830849036) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 963870386754863158) (lf 14161436819) (lf 14161436819)) (node (lf 12550824091) (lf 7896107275837910876200) (lf 12550824091) (lf 12550824091)) (node (lf 843877) (lf 1004413776973873164) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 6789203541226405904404) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 92364077334544) (lf 270359) (lf 270359)) (node (lf 8412670170696942895236) (lf 900814491527741484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820840) (lf 860285396771553322) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506479) (lf 945863679390810148) (lf 3506479) (lf 3506479))) (node (node (lf 31338833174565) (lf 6420223628153316507676) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858300615) (lf 954865381221548084) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 1004413780731969604) (lf 16175194287) (lf 16175194287)) (node (lf 3342697) (lf 129754318340146) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13624254603) (lf 981874339434151964) (lf 1062963874422947908) (lf 13624254603)) (node (lf 11363716797751741530132) (lf 774711499985092648) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108007568553951382) (lf 9298239987019668127816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445145505848) (lf 134149814779916) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117108525670533) (lf 981891934036115520) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953428125) (lf 9298122875837170237480) (lf 12953428125) (lf 12953428125)) (node (lf 1925315) (lf 1004400583371014164) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 936859783100186644) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564823) (lf 954857684640038928) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 9298122878036193493036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 14966882372) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 1062977062656868388) (lf 3522875) (lf 3522875))) (node (node (lf 58827831894059) (lf 6862963500321660567580) (lf 58827831894059) (lf 58827831894059)) (node (lf 131955422773448) (lf 131948912148532) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419347177) (lf 1062958376529264710) (lf 141303419347177) (lf 141303419347177)) (node (lf 3277173) (lf 127556503011396) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 127556637229126) (lf 155653)) (node (lf 129204361732267) (lf 7822194192156302082076) (lf 129204361732267) (lf 129204361732267)) (node (lf 63228026216531) (lf 981901273039798324) (lf 63228026216531) (lf 63228026216531)) (node (lf 1085498367919587536) (lf 1004418179181199434) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624500363) (lf 1135014318951071772) (lf 1098986069003272260) (lf 13624500363)) (node (lf 65424633159703) (lf 774711502937882664) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 963886874261880908) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255332411) (lf 8707691942095406694412) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237139) (lf 109962102505544) (lf 1237139) (lf 1237139)) (node (lf 138551351525548) (lf 1134999473396580392) (lf 138551351525548) (lf 138551351525548)) (node (lf 1876069) (lf 909832138022010900) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 945837291514511380) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 95662612267024) (lf 1318945) (lf 1318945)) (node (lf 57730333745221) (lf 9298239971626505338924) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846266603) (lf 1703999) (lf 16846266603) (lf 16846266603)) (node (lf 3473729) (lf 101166210285606) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 89620666875920) (lf 15570108504) (lf 1335435)) (node (lf 11611234445) (lf 963856087936040988) (lf 11611234445) (lf 11611234445)) (node (lf 8929206032956583854226) (lf 900819986133090358) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 1099000918718709842) (lf 16577880243) (lf 16577880243))) (node (node (lf 94568470126724) (lf 900814494413422636) (lf 1044950569250914386) (lf 94568470126724)) (node (lf 9076653869361651925142) (lf 963862685005807656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 981897976518230094) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8389566573) (lf 1062926485121859596) (lf 8389566573) (lf 8389566573))) (node (node (lf 101165808402580) (lf 981902379597906006) (lf 101165808402580) (lf 101165808402580)) (node (lf 1441222253865320480) (lf 954857684640104492) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443547845) (lf 105015708942372) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 1044928579017981988) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 105558217064464) (lf 1400995) (lf 1400995)) (node (lf 58829979623499) (lf 7822284274044454305838) (lf 58829979623499) (lf 58829979623499)) (node (lf 110016824881924623630630988) (lf 1004411580500721714) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195211) (lf 97867943788586) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 116559171977232) (lf 7453367412465659838520) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 8043681221830785957916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 963875879145537600) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187076642734132) (lf 828739301008506892) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3422724115) (lf 102265520603188) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 9297996775047603634216) (lf 12953526455) (lf 12953526455)) (node (lf 1024029) (lf 1004393985764278284) (lf 1024029) (lf 1024029)) (node (lf 2105591) (lf 97866467393556) (lf 2105591) (lf 2105591))) (node (node (lf 18143888187405) (lf 85767007469584) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734143692805) (lf 864785691555921964) (lf 46734143692805) (lf 46734143692805)) (node (lf 15503777959) (lf 1004400584578973734) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 97862440861732) (lf 3326247) (lf 3326247))) (node (node (lf 100617059377319) (lf 963886874261880848) (lf 100617059377319) (lf 100617059377319)) (node (lf 5167996941) (lf 7896161322331974303790) (lf 5167996941) (lf 5167996941)) (node (lf 1135037413930598572) (lf 122609506648120) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3473761) (lf 8707746001783609655338) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646725) (lf 783715955829489692) (lf 8707809059874974351416) (lf 1646725)) (node (lf 31339638579237) (lf 9298113862040845713436) (lf 31339638579237) (lf 31339638579237)) (node (lf 134154714382484) (lf 1135017065582264392) (lf 134154714382484) (lf 134154714382484)) (node (lf 16577781975) (lf 7305676342096147333132) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046450943836164) (lf 102265520750650) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 963862685006004264) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 122604942458892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 8560090972305744085012) (lf 8658067577) (lf 8658067577))) (node (node (lf 10551816850932691550222) (lf 1080956277062172688) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 98531217785703672605851654) (lf 981879282807177260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 1004413778987139114) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391797) (lf 108857557303332) (lf 3391797) (lf 3391797))) (node (node (lf 1333122668064743460) (lf 7379454319987958022172) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 131405666967695) (lf 105561169854516) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 1044942878508122180) (lf 16040714415) (lf 16040714415)) (node (lf 3309933) (lf 13960151096) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 286739) (lf 3539321) (lf 127556905664586) (lf 286739)) (node (lf 129204361715851) (lf 774704905868115996) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438002440724053245970) (lf 981902372551442484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 1062972121162809418) (lf 1990771) (lf 1990771))) (node (node (lf 42333143965709) (lf 837761900606865448) (lf 909835982286176326) (lf 42333143965709)) (node (lf 101717107957927) (lf 783718699239850024) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 1135023662652096588) (lf 5973385289) (lf 5973385289)) (node (lf 16980599003) (lf 882782498684698636) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 131952334995532) (lf 12282159251) (lf 12282159251)) (node (lf 138551351410844) (lf 7084333445201925619756) (lf 138551351410844) (lf 138551351410844)) (node (lf 7047258149) (lf 122605479329812) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 1098959680724205588) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 100059182432272) (lf 4362346513) (lf 4362346513)) (node (lf 13490512069) (lf 900815587817979950) (lf 13490512069) (lf 13490512069)) (node (lf 16040943787) (lf 14966997074) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 11140792358) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 94568939094032) (lf 134155988795496) (lf 7158066364012550996100)) (node (lf 129753983303820) (lf 1134992876326256668) (lf 129753983303820) (lf 129753983303820)) (node (lf 48933972369477) (lf 954863184614424630) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056519836713138) (lf 129757338239064) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 963864889196724268) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558581) (lf 7084369471799921393704) (lf 35737953558581) (lf 35737953558581)) (node (lf 745557) (lf 9298140914424935563348) (lf 745557) (lf 745557)) (node (lf 16980599021) (lf 9932406804) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537361555) (lf 1080983768276009050) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119008) (lf 1135001672419278892) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 108864469516324) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 13288128548) (lf 3326229) (lf 3326229))) (node (node (lf 88255274378863047984037892) (lf 109956263641104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 7896107279136445759534) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623227781164) (lf 945860937054306354) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3359055) (lf 13960036394) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1171591) (lf 119857706909712) (lf 8707746009480191049784) (lf 1171591)) (node (lf 63225878437907) (lf 954848888547278876) (lf 63225878437907) (lf 63225878437907)) (node (lf 5704818709) (lf 1135012667535753280) (lf 5704818709) (lf 5704818709)) (node (lf 138554908754148) (lf 114358604824588) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10403094675) (lf 116559171977268) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 7896071247040891846696) (lf 1531963) (lf 1531963)) (node (lf 12839492371139302883356) (lf 860285394758287372) (lf 12839492371139302883356) (lf 12839492371139302883356)) (node (lf 2056439) (lf 111060607123476) (lf 2056439) (lf 2056439))) (node (node (lf 10537361549) (lf 774711497837576208) (lf 10537361549) (lf 10537361549)) (node (lf 97926681115941660810297348) (lf 9298023798844391161900) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500754985) (lf 1004413778718703654) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162411) (lf 909828284765110308) (lf 3162411) (lf 3162411))) (node (node (lf 100617059360903) (lf 1135023662652096528) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 9298113871936450363438) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 1044940129259290680) (lf 7584211047) (lf 7584211047)) (node (lf 3162467) (lf 8707908131370195288106) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1138699) (lf 837759151358033948) (lf 8707908139066776682552) (lf 1138699)) (node (lf 64324987412517) (lf 1134992876326813724) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 954873080219074632) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 101164465455116) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182981059645553156100) (lf 102265521111098) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9224227823600260169882) (lf 1134999473396219944) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 105013292859412) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 7453367392674450538516) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 94561490010128) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 7896161321232462676012) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789159081) (lf 1062972119015325738) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473719) (lf 1062960569982205988) (lf 3473719) (lf 3473719))) (node (node (lf 15637881001) (lf 8043537106642709839900) (lf 15637881001) (lf 15637881001)) (node (lf 8191291231262545068174) (lf 963880277192015924) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657386792662171752) (lf 1099000917779185732) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3457393) (lf 129754720993336) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1704024) (lf 1204357)) (node (lf 8633913990596238000266) (lf 7822203199355556839452) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 118211795902611) (lf 1135039055815114804) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255332403) (lf 14966980696) (lf 8255332403) (lf 8255332403))) (node (node (lf 81000834017453136196747268) (lf 963862690173468712) (lf 1044946171204403274) (lf 81000834017453136196747268)) (node (lf 135802102669479) (lf 8855220874082240544808) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900403601495457864) (lf 1135024762163740748) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16846250203) (lf 8707754992490189996044) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 138551552344140) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 8855220876281263800364) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 1099000914557960212) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 801731996492808228) (lf 3244301) (lf 3244301))) (node (node (lf 12953329821) (lf 116553870114832) (lf 12953329821) (lf 12953329821)) (node (lf 128107132035269) (lf 7084369475098456277038) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 15571083368) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293509) (lf 6789203551122010554406) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 107214597963792) (lf 8707691962986127622194) (lf 4630618117)) (node (lf 96218744414351) (lf 864776895462899740) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433491) (lf 900825483691229248) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867061) (lf 1099008064269221996) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 107213927415852) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 7896026211044618059816) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389353557) (lf 981902374564741206) (lf 8389353557) (lf 8389353557)) (node (lf 16980549869) (lf 891794094777729044) (lf 16980549869) (lf 16980549869))) (node (node (lf 12550627475) (lf 131952335061104) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 7600878308063751618604) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 12818513956) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 720932) (lf 3195173) (lf 3195173))) (node (node (lf 30239724216359) (lf 109959216431120) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982089117834) (lf 927837185985052718) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091621) (lf 1062954527366152242) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277139) (lf 134151828045866) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 10939727888) (lf 909828285704781880) (lf 11208351879)) (node (lf 133603213631667) (lf 85769960652828) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 9298140903429819285568) (lf 117112149942421) (lf 117112149942421)) (node (lf 138554908639444) (lf 1098955282677268492) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 9298023796645367906344) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1056857) (lf 1004410478438940684) (lf 1056857) (lf 1056857)) (node (lf 2023663) (lf 127553281785876) (lf 2023663) (lf 2023663))) (node (node (lf 10537312397) (lf 837761893560287248) (lf 10537312397) (lf 10537312397)) (node (lf 1026937276696404162) (lf 7896107278036934131756) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129453998121) (lf 1099000915765919782) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359023) (lf 1098979471933243428) (lf 3359023) (lf 3359023))) (node (node (lf 8486322021408760414342) (lf 1135039055815114768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 43435743043599) (lf 900819985864507444) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194347) (lf 1099000916973879352) (lf 16175194347) (lf 16175194347)) (node (lf 3342691) (lf 115460666966066) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9597722763) (lf 927831143905607708) (lf 8707773037675025088580) (lf 9597722763)) (node (lf 64325255864341) (lf 6862963506918730334248) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 9298122893429356281928) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943320) (lf 9395961868) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537312389) (lf 107215269232704) (lf 10537312389) (lf 10537312389)) (node (lf 12550774941) (lf 954855488033030184) (lf 12550774941) (lf 12550774941)) (node (lf 1892547) (lf 12819005460) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 9002893894868871446548) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 900814488306286608) (lf 1564827) (lf 1564827)) (node (lf 7896134315035445444742) (lf 9298113870836938735660) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1049465172316979368) (lf 12819300408) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359035) (lf 127550328864804) (lf 3359035) (lf 3359035))) (node (node (lf 32438613270539) (lf 6420241642551826022428) (lf 32438613270539) (lf 32438613270539)) (node (lf 132505178595529) (lf 116553870311476) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 1004418178912763974) (lf 132507192107241) (lf 132507192107241)) (node (lf 3391859) (lf 13960249412) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 14093582418) (lf 1204359)) (node (lf 59926403964965) (lf 864776894657495068) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410953375891) (lf 864791189114060854) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 115461539430482) (lf 16846332147) (lf 16846332147))) (node (node (lf 85771370446980) (lf 94568939159596) (lf 127557308317784) (lf 85771370446980)) (node (lf 135801968418967) (lf 900812289283096616) (lf 135801968418967) (lf 135801968418967)) (node (lf 6107521051) (lf 138546787582028) (lf 6107521051) (lf 6107521051)) (node (lf 2072701) (lf 9002920912068589207564) (lf 2072701) (lf 2072701))) (node (node (lf 1319061) (lf 963886881576763476) (lf 1319061) (lf 1319061)) (node (lf 1564847) (lf 864785690750517292) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 1564708) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 11408850980) (lf 3375377) (lf 3375377))) (node (node (lf 319523) (lf 100063611633680) (lf 319523) (lf 319523)) (node (lf 1044949476249747652) (lf 7379535394676855488558) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727060930637) (lf 1004403883919212594) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260743) (lf 8707691956389057855526) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155205) (lf 109962102112272) (lf 1098992670234017842) (lf 1155205)) (node (lf 855780147877691534) (lf 9298023790048298139676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 900825486644019264) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389332) (lf 7231790286609372577804) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1224996691971784716) (lf 981880387217866798) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279119913) (lf 7379535391378320605224) (lf 66524279119913) (lf 66524279119913)) (node (lf 1024085) (lf 122608700391487) (lf 1024085) (lf 1024085)) (node (lf 1007727) (lf 91269397528596) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 774704900767711248) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 819749698234925100) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 134153237332004) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 828760191729549348) (lf 3326245) (lf 3326245))) (node (node (lf 56628540203047) (lf 119852807847952) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167996997) (lf 1080959575597350958) (lf 5167996997) (lf 5167996997)) (node (lf 1135039063399416036) (lf 882810542673657912) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277149) (lf 7748461266753439596586) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13356032135) (lf 756694358065217564) (lf 1044949475108126776) (lf 13356032135)) (node (lf 1089973376620322978) (lf 7896161312436369653788) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 117112082825364) (lf 963880277192048712) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147447) (lf 8560036924712169029644) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1080963977066709046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845856947) (lf 900812292504485928) (lf 16845856947) (lf 16845856947)) (node (lf 876645) (lf 122609506287628) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 7231925398996240449556) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 927833887449874448) (lf 270351) (lf 270351)) (node (lf 1026937276495052932) (lf 9298059827641410191404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807456308923179341512744) (lf 1004400584847409194) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162419) (lf 107758045659172) (lf 3162419) (lf 3162419))) (node (node (lf 57727112241189) (lf 756690502795198492) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405666967755) (lf 900825483422728244) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 122609506746436) (lf 16040943823) (lf 16040943823)) (node (lf 3178861) (lf 134152364916786) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11476787339) (lf 981891931620196380) (lf 945863679793578052) (lf 11476787339)) (node (lf 1499191) (lf 7600833269868454576168) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1135017065582624840) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 7231952416195958210572) (lf 2056315) (lf 2056315))) (node (node (lf 954848892909928580) (lf 1080969474624847936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980123821) (lf 8855419032465845207080) (lf 16980123821) (lf 16980123821)) (node (lf 1925283) (lf 860288693830090772) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 7748542319452104507412) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826967) (lf 1080958476085461008) (lf 1826967) (lf 1826967)) (node (lf 1646665) (lf 8855419034664868462636) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 13289119814) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 1099005860212703268) (lf 3350935) (lf 3350935))) (node (node (lf 90068884478223274941366282) (lf 7084324429206577840156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16107839694) (lf 8053686324) (lf 16107839694) (lf 16107839694)) (node (lf 132507057856721) (lf 1062972120894373958) (lf 132507057856721) (lf 132507057856721)) (node (lf 3309941) (lf 129755526299716) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 129755660517446) (lf 286725)) (node (lf 102815948431499) (lf 7895981168451274506268) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033618214931) (lf 1080980466318344244) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731837136) (lf 122609103208522) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7453250302387237781643) (lf 774711505823563816) (lf 8707908145663846449220) (lf 7453250302387237781643)) (node (lf 93696104730989123407855654) (lf 9297933724652820332584) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401673) (lf 981901273039798348) (lf 5973401673) (lf 5973401673)) (node (lf 8255135803) (lf 9002839847275296391180) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237127) (lf 113260637044812) (lf 1237127) (lf 1237127)) (node (lf 138551351525532) (lf 783720896652492844) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315726437) (lf 1004413777510744084) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 8707809040083765051412) (lf 3260675) (lf 3260675))) (node (node (lf 2214830097) (lf 954858784151683088) (lf 2214830097) (lf 2214830097)) (node (lf 1477237858288345158) (lf 1135001672419835948) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 15906726091) (lf 1704127) (lf 15906726091) (lf 15906726091)) (node (lf 3506497) (lf 107763280150566) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 107212852920336) (lf 15838576728) (lf 1597579)) (node (lf 15906218155) (lf 981870486713958428) (lf 15906218155) (lf 15906218155)) (node (lf 8929206034056095482002) (lf 900819989085880374) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 127550328864831) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 94568939356204) (lf 1062964968028831826) (lf 1171471)) (node (lf 9076653869361651826838) (lf 981877083783725096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868826) (lf 963886876543598676) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14020102025499227619436) (lf 8707908114877520871436) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959660571) (lf 1080981569252753494) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 963864884029063212) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 122607894986788) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 11945787428) (lf 3227925) (lf 3227925))) (node (node (lf 1466531) (lf 954868679756480528) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 864786794020339758) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016382146554406048989228) (lf 909832140035276850) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3260747) (lf 101166478721066) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221666949) (lf 116561319460880) (lf 936856486981173304) (lf 13221666949)) (node (lf 1466419) (lf 900805695434719260) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 981890277923455040) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576213) (lf 882782497342259212) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570207763) (lf 105564055535668) (lf 5570207763) (lf 5570207763)) (node (lf 12416639145) (lf 7379562412976084877352) (lf 12416639145) (lf 12416639145)) (node (lf 8389304397) (lf 860280996711710732) (lf 8389304397) (lf 8389304397)) (node (lf 2105583) (lf 101165002326036) (lf 2105583) (lf 2105583))) (node (node (lf 1946329101) (lf 954848888546885648) (lf 1946329101) (lf 1946329101)) (node (lf 97926681115943860034904130) (lf 7822284272944942678060) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870068535266164902) (lf 1004403883113906214) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424553) (lf 1044932977064558628) (lf 3424553) (lf 3424553))) (node (node (lf 96218610196615) (lf 981901273039798288) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551710733) (lf 8043735274921919152174) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399366828) (lf 1004418177973239864) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3490145) (lf 8707755008982864412714) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13490266245) (lf 878297595318222876) (lf 9002956965054864048184) (lf 13490266245)) (node (lf 31339638579221) (lf 8043744272225569259548) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 927851482454802504) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 936842190377009164) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981059645553156114) (lf 927843788759089210) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 138001260109995) (lf 981877083783921704) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 1062972117002059788) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 7453313349478921994260) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 92367030124560) (lf 1319067) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 1080958476085723180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 945860936517435434) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424565) (lf 1044943972181000228) (lf 3424565) (lf 3424565))) (node (node (lf 12416524455) (lf 756690504405811228) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717255) (lf 1135012667535654964) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 1062957277017636932) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342701) (lf 115461069619256) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 129755928952906) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 9297933718055750565916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020455122562727954) (lf 1135024762163740724) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 1098989372571549770) (lf 7852679251) (lf 7852679251))) (node (node (lf 42334217707533) (lf 864783498371137576) (lf 945864779305205830) (lf 42334217707533)) (node (lf 101717107957911) (lf 7600842277067709333544) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901717) (lf 981902372551442508) (lf 8120901717) (lf 8120901717)) (node (lf 16980598971) (lf 8707745985290935238668) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 131954482479180) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 783720898263105580) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1062954525352886292) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 9003056024455457079316) (lf 3326211) (lf 3326211))) (node (node (lf 270353) (lf 105557411659792) (lf 270353) (lf 270353)) (node (lf 128107132035271) (lf 95662612316206) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846250187) (lf 1564760) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 127554489745446) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 10939170832) (lf 134156257230956) (lf 1089541)) (node (lf 1433647) (lf 819740899189112860) (lf 1433647) (lf 1433647)) (node (lf 64327403610195) (lf 981884782378696758) (lf 64327403610195) (lf 64327403610195)) (node (lf 2007157) (lf 134153237332056) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 981879287706239020) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813353) (lf 7379517376979811090472) (lf 31339772813353) (lf 31339772813353)) (node (lf 745549) (lf 1080980466855444564) (lf 745549) (lf 745549)) (node (lf 141304224719085) (lf 801722100888141844) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361547) (lf 119859854639194) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 122608834625572) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 13556596772) (lf 3473695) (lf 3473695))) (node (node (lf 88255274414891845003001860) (lf 954873077803057168) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416439435) (lf 8043681231726390607918) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091627) (lf 1004418177570586674) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490127) (lf 11409227818) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1237127) (lf 119859854393360) (lf 9002893914660080746552) (lf 1237127)) (node (lf 92487031301390908245950482) (lf 963856087936237596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852433429) (lf 8043735284817523802176) (lf 7852433429) (lf 7852433429)) (node (lf 138554908754132) (lf 76971719819276) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 12013707411) (lf 131952334995508) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 8043645199630836695080) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 1004400582834143244) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 13959856148) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 783718697226534928) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115943859833552900) (lf 900814488574951468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731273269289) (lf 1004418176765280294) (lf 57731273269289) (lf 57731273269289)) (node (lf 3309867) (lf 114361557778468) (lf 3309867) (lf 3309867))) (node (node (lf 6715398561535624495238) (lf 117655797940240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315496973) (lf 9298122879135705120814) (lf 7315496973) (lf 7315496973)) (node (lf 7584211023) (lf 1062954527768805432) (lf 7584211023) (lf 7584211023)) (node (lf 3195235) (lf 101167015591986) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2885787659) (lf 864780749122306076) (lf 9003056044246666379320) (lf 2885787659)) (node (lf 64324987412501) (lf 6420241649148895789096) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104419557713788950) (lf 9298113886230101524552) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528306077753) (lf 107761535320076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 1135009371618508858) (lf 10537312403) (lf 10537312403)) (node (lf 12953542829) (lf 7896161319033439420456) (lf 12953542829) (lf 12953542829)) (node (lf 1876131) (lf 122605478903828) (lf 1876131) (lf 1876131)) (node (lf 1056889) (lf 7748515297854340235284) (lf 1056889) (lf 1056889))) (node (node (lf 1826977) (lf 819749693805658128) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 8043735273822407524396) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461640) (lf 1098983323848310826) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506487) (lf 13959364644) (lf 3506487) (lf 3506487))) (node (node (lf 127555698237606) (lf 8855193845887406506012) (lf 127555698237606) (lf 127555698237606)) (node (lf 8781650092566125297806) (lf 1080973869248479284) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657395039200723052) (lf 909835989198389318) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3482023) (lf 134152767569976) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 15570960488) (lf 1335429)) (node (lf 8633913991695749628042) (lf 8855220867485170778140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361361107) (lf 138546787582004) (lf 133605361361107) (lf 133605361361107)) (node (lf 7718199347) (lf 127557309030504) (lf 7718199347) (lf 7718199347))) (node (node (lf 95118293049483) (lf 1080956280485314600) (lf 1062960569982320714) (lf 95118293049483)) (node (lf 135802102669463) (lf 819747494782468136) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 119854821228620) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 936859782563315724) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237141) (lf 981897979403911246) (lf 1237141) (lf 1237141)) (node (lf 1581247) (lf 783720901215895596) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 122606686879780) (lf 7852564517) (lf 7852564517)) (node (lf 3260685) (lf 91265370996772) (lf 3260685) (lf 3260685))) (node (node (lf 1581217) (lf 8053489680) (lf 1581217) (lf 1581217)) (node (lf 14027399365) (lf 7379517380278345973806) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 15839256684) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 8707664934791293583398) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 102265520603152) (lf 882803389405626418) (lf 2483200005)) (node (lf 131403384971431) (lf 7822284264148849655836) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933397) (lf 7822320312737077985344) (lf 5704933397) (lf 5704933397)) (node (lf 66528306044981) (lf 1099008066416705644) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13892968591) (lf 1135001675037114412) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136297) (lf 819747499211669544) (lf 66524279136297) (lf 66524279136297)) (node (lf 6107602973) (lf 9298140915524447191126) (lf 6107602973) (lf 6107602973)) (node (lf 1153060609606975724) (lf 114359141695508) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111123) (lf 131954482544752) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 7822239236948668891180) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 14965997604) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 15570108452) (lf 3227941) (lf 3227941))) (node (node (lf 30239321546759) (lf 1135017065582231568) (lf 30239321546759) (lf 30239321546759)) (node (lf 1053955576127045770) (lf 954858784151928878) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507057823917) (lf 1062972119552196658) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342675) (lf 6789203553321033809962) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355835527) (lf 13087211536) (lf 8560199078488010473528) (lf 13355835527)) (node (lf 133602945163411) (lf 1134992876326453276) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319253) (lf 1135012667536113728) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 91268860657676) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 100066497495094) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 900812289551695912) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 729121) (lf 1004411577950584844) (lf 729121) (lf 729121)) (node (lf 2023647) (lf 129752305074196) (lf 2023647) (lf 2023647))) (node (node (lf 720662262378037388) (lf 864783491727163408) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 954873085387358340) (lf 8043681230626878980140) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500509225) (lf 12819185706) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408175) (lf 891820483057057828) (lf 3408175) (lf 3408175))) (node (node (lf 8486322024707295297670) (lf 138546787581968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1504262753983479822) (lf 954863182198259764) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16175194343) (lf 1004411581708681284) (lf 16175194343) (lf 16175194343)) (node (lf 3178857) (lf 11946098738) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10403029131) (lf 954870333855924252) (lf 9002920942854914785348) (lf 10403029131)) (node (lf 64324987297813) (lf 7084324435803647606824) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 981894677983346760) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950943288) (lf 127552744914956) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14295474325) (lf 927847087293972544) (lf 14295474325) (lf 14295474325)) (node (lf 16980074669) (lf 9298113868637915480104) (lf 16980074669) (lf 16980074669)) (node (lf 1892515) (lf 14966489108) (lf 1892515) (lf 1892515)) (node (lf 1056833) (lf 891794095985967124) (lf 1056833) (lf 1056833))) (node (node (lf 1826971) (lf 94563100622864) (lf 1826971) (lf 1826971)) (node (lf 8486430125394151096454) (lf 8855401020266358947884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110232232) (lf 14966784056) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3391803) (lf 129749620555812) (lf 3391803) (lf 3391803))) (node (node (lf 58827831877675) (lf 774704901304713244) (lf 58827831877675) (lf 58827831877675)) (node (lf 131955422773448) (lf 117653516156980) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192107217) (lf 122608834773062) (lf 132507192107217) (lf 132507192107217)) (node (lf 3178869) (lf 115461874925636) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 127557442535506) (lf 1335431)) (node (lf 59926403964941) (lf 900805692213329948) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056162730178) (lf 7822284278442500816950) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 122609640079442) (lf 16443662547) (lf 16443662547))) (node (node (lf 94567463469188) (lf 819749701120606252) (lf 129756331606104) (lf 94567463469188)) (node (lf 135801968320663) (lf 92364077432872) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 8043735292514105196622) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615733) (lf 114358605250572) (lf 8389615733) (lf 8389615733))) (node (node (lf 12416458901) (lf 981901280086278228) (lf 12416458901) (lf 12416458901)) (node (lf 1581121) (lf 900814488306352172) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 1826852) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 882798990016725028) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 1135007169977434128) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 7822257252446690033710) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 882810542271004722) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293511) (lf 909818390100131878) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1220741) (lf 109964249595920) (lf 945853784188928050) (lf 1220741)) (node (lf 1071961176664260774) (lf 900805692481929244) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973385285) (lf 9298059838636526469184) (lf 5973385285) (lf 5973385285)) (node (lf 112434676557187077582258228) (lf 747674506507878412) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 149535729000462) (lf 981891932828155950) (lf 149535729000462) (lf 149535729000462)) (node (lf 66524816023593) (lf 837761894768394280) (lf 66524816023593) (lf 66524816023593)) (node (lf 696349) (lf 860268902083624972) (lf 696349) (lf 696349)) (node (lf 974959) (lf 7453232284685629177876) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 783712100156669968) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 7084387488397454164012) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 134155384815652) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 882803388063301668) (lf 3162407) (lf 3162407))) (node (node (lf 88859811084653856798556166) (lf 8053686288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710789) (lf 95665565302830) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167084) (lf 1004410481391730744) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3318163) (lf 828755795830571050) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384583) (lf 774704900767768604) (lf 1062963873617641528) (lf 1384583)) (node (lf 1089971177395601554) (lf 8043735265026314502172) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134154714497172) (lf 981894675969966152) (lf 134154714497172) (lf 134154714497172)) (node (lf 7986667575) (lf 9002758782482003574796) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 100066497855542) (lf 1220629) (lf 1220629)) (node (lf 12550758555) (lf 9298059825442386935848) (lf 12550758555) (lf 12550758555)) (node (lf 942181) (lf 945860934504169484) (lf 942181) (lf 942181)) (node (lf 1827007) (lf 7305712375291212873748) (lf 1827007) (lf 1827007))) (node (node (lf 221207) (lf 954855485616750608) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 927836086473424940) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 882810541734133802) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195187) (lf 1044942872669356068) (lf 3195187) (lf 3195187))) (node (node (lf 57728185999399) (lf 6715371533333206204444) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858300559) (lf 105558217064500) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943791) (lf 945863686705791044) (lf 16040943791) (lf 16040943791)) (node (lf 3195245) (lf 107764488110136) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13624270987) (lf 1080953531236483100) (lf 8707809066472044118084) (lf 13624270987)) (node (lf 31339772796967) (lf 7822194198753371848744) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 954876376337989708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 7453313345080875483148) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 105564055994432) (lf 1237015) (lf 1237015)) (node (lf 16980123805) (lf 9298140890235679752232) (lf 16980123805) (lf 16980123805)) (node (lf 1990851) (lf 882810540257738772) (lf 1990851) (lf 1990851)) (node (lf 141304157569216) (lf 909808494495481876) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1564815) (lf 94566053412880) (lf 1564815) (lf 1564815)) (node (lf 48933166964805) (lf 981879284820557868) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742763) (lf 14966898758) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 1099008059235991588) (lf 3375425) (lf 3375425))) (node (node (lf 90068884532266470469812234) (lf 7379472334386467536924) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131955422773448) (lf 138546787221556) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419347153) (lf 1098987173548294214) (lf 141303419347153) (lf 141303419347153)) (node (lf 3342709) (lf 134153572876356) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 13960298570) (lf 155655)) (node (lf 102816082649227) (lf 8043555121041219354652) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 116556286296116) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731804368) (lf 1044946177043005514) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1155085) (lf 92369915904040) (lf 9003056050843736145988) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 783718697629237288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 1080980466318344268) (lf 8120901719) (lf 8120901719)) (node (lf 16980599027) (lf 7453367388276404027404) (lf 16980599027) (lf 16980599027))) (node (node (lf 1499287) (lf 116561319460940) (lf 1499287) (lf 1499287)) (node (lf 1135012671697289372) (lf 6715398563727063498796) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 7852597349) (lf 1004418175557320724) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 1044916484390453268) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 1080959575597105168) (lf 4362346525) (lf 4362346525)) (node (lf 114912455614661) (lf 819750793317351470) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 1827024) (lf 15906726059) (lf 15906726059)) (node (lf 3522881) (lf 13960003622) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 92369915805712) (lf 16375513176) (lf 1335443)) (node (lf 130303739125901) (lf 1080949679992504348) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 954863182198439990) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 127556167467096) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 107213927055404) (lf 1098993765584666706) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 1080956277062271016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331803290) (lf 8855419056655101018196) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139105067245805) (lf 9003056020057410568204) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959644179) (lf 117658683899990) (lf 3959644179) (lf 3959644179)) (node (lf 12953526433) (lf 981879282806980652) (lf 12953526433) (lf 12953526433)) (node (lf 7449944167) (lf 107764957872164) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 12348489764) (lf 3277077) (lf 3277077))) (node (node (lf 29140078370853) (lf 105561169854480) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291179273090748661770) (lf 900815588086579246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623630434348) (lf 1004413779524010034) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3293515) (lf 107763548586026) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 117658683621392) (lf 7748515317645549535288) (lf 1105927)) (node (lf 32439284441139) (lf 9298059818845317169180) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610133) (lf 1080969471202000960) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461525) (lf 891789696731217932) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570453523) (lf 10939367476) (lf 5570453523) (lf 5570453523)) (node (lf 12953526441) (lf 864783492532666408) (lf 12953526441) (lf 12953526441)) (node (lf 8389304349) (lf 12818939916) (lf 8389304349) (lf 8389304349)) (node (lf 2105567) (lf 107762072190996) (lf 2105567) (lf 2105567))) (node (node (lf 86322065875085) (lf 85769960259600) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 8855301941074556616748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 1004410480183771174) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 882806686598234148) (lf 3457321) (lf 3457321))) (node (node (lf 127005338443943) (lf 1080980466318344208) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315497029) (lf 8855392014166615818286) (lf 7315497029) (lf 7315497029)) (node (lf 1957999) (lf 105015709204536) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 909820589123387434) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646761) (lf 89620667072540) (lf 1062950674377670712) (lf 1646761)) (node (lf 64325255864371) (lf 9298140883638609985564) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 7896161336625625464904) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 8560054939110678544396) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981059645083369476) (lf 963872585778118714) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 138001260109979) (lf 1080956277062467624) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 1098983321835044876) (lf 1925349) (lf 1925349)) (node (lf 1056893) (lf 8560117993903508357140) (lf 1056893) (lf 1056893))) (node (node (lf 1319063) (lf 1134999473395925008) (lf 1319063) (lf 1319063)) (node (lf 118211393167559) (lf 94566053675052) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789388489) (lf 1004418177033715754) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 1062958370958917668) (lf 3359031) (lf 3359031))) (node (node (lf 128105521160359) (lf 7822176177757792567324) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813078204559) (lf 109956263641140) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1062972120760156228) (lf 1974385) (lf 1974385)) (node (lf 3285391) (lf 12348751928) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 134153975529546) (lf 1106053)) (node (lf 8633913991695816810658) (lf 783712100559470620) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120410953392339) (lf 119854821228596) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 1099000918181838922) (lf 7852679219) (lf 7852679219))) (node (node (lf 42334217805837) (lf 92369916100648) (lf 114362766000202) (lf 42334217805837)) (node (lf 135802102669491) (lf 7822203205952626606120) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426865737) (lf 1080981565829988428) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846315739) (lf 9002893890470824935436) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 13087211596) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 7822203208151649861676) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1062972117538930708) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 9003074038853966594068) (lf 3350935) (lf 3350935))) (node (node (lf 532513) (lf 109955995041808) (lf 532513) (lf 532513)) (node (lf 14027399367) (lf 954858784151732270) (lf 14027399367) (lf 14027399367)) (node (lf 16846250155) (lf 15570108479) (lf 16846250155) (lf 16846250155)) (node (lf 3227973) (lf 129753513033766) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 13086654480) (lf 7453313365971596410930) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 837755297698627612) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369429) (lf 900822185156345914) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306159669) (lf 134155384815704) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13892706443) (lf 1080958479508570156) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136309) (lf 819747496258879528) (lf 66524279136309) (lf 66524279136309)) (node (lf 1024091) (lf 9298239993616737894484) (lf 1024091) (lf 1024091)) (node (lf 17249050869) (lf 828743699055018004) (lf 17249050869) (lf 17249050869))) (node (node (lf 12550643867) (lf 1135026963804553306) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 7379517379178834346028) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 122609103093796) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 1703972) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414894044026257412) (lf 963880277192015888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 129206509461643) (lf 900815591039369262) (lf 129206509461643) (lf 129206509461643)) (node (lf 132507057873069) (lf 122607492595762) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162451) (lf 127554758180906) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1368199) (lf 131952334995472) (lf 8707755016679445807160) (lf 1368199)) (node (lf 92487031319405306755432466) (lf 981870486714155036) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 954868682172563520) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615636) (lf 1044912086343516172) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14161191059) (lf 138549404860468) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 8855301938875533361192) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 860288693293219852) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 115458653700116) (lf 2056415) (lf 2056415))) (node (node (lf 10805813397) (lf 92362466721808) (lf 10805813397) (lf 10805813397)) (node (lf 125908377215173) (lf 7600959372857044434988) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642313) (lf 122606687289382) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326251) (lf 1044936275599491108) (lf 3326251) (lf 3326251))) (node (node (lf 8486322024707362447522) (lf 1135024762163740688) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695823) (lf 1135002771931463726) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1062972119954849848) (lf 7584210991) (lf 7584210991)) (node (lf 3260771) (lf 107764085456946) (lf 3260771) (lf 3260771)))) (node (node (node (lf 5033271307) (lf 89620667269148) (lf 9003074058645175894072) (lf 5033271307)) (node (lf 31339638464533) (lf 774711498374479912) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 8043744296414825070664) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305946681) (lf 111060070252556) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14295408787) (lf 900825489529700416) (lf 14295408787) (lf 14295408787)) (node (lf 12953542813) (lf 8043735271623384268840) (lf 12953542813) (lf 12953542813)) (node (lf 1925351) (lf 1004393986301149204) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 882786896731209748) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 837764092583575568) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 8855392013067104190508) (lf 118211393151111) (lf 118211393151111)) (node (lf 1080992019110461608) (lf 12819251250) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522871) (lf 134154378182692) (lf 3522871) (lf 3522871))) (node (node (lf 1400875) (lf 756690507358601244) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 1135017065582231604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657395039200723048) (lf 1004413780866187334) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506545) (lf 108864805060676) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 15839395948) (lf 1597573)) (node (lf 1417261) (lf 9297942725255005323292) (lf 1417261) (lf 1417261)) (node (lf 120410819158163) (lf 7822257256844736544822) (lf 120410819158163) (lf 120410819158163)) (node (lf 111830139851395719213236274) (lf 129757339058284) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 95118293049477) (lf 92369916461096) (lf 1098989367538155594) (lf 95118293049477)) (node (lf 100617327796375) (lf 837761893560385576) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107586635) (lf 1135026961187029068) (lf 6107586635) (lf 6107586635)) (node (lf 16846119099) (lf 909804096448970764) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416376981) (lf 1080977171206242382) (lf 12416376981) (lf 12416376981)) (node (lf 1564859) (lf 9297942734051098345516) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 105014769303588) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 1062940778772611108) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 138546787024912) (lf 1335331) (lf 1335331)) (node (lf 15638012101) (lf 7822239238048180518958) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930667) (lf 16376127604) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162439) (lf 9002812839971183280166) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 107214866432016) (lf 9002893911361545863218) (lf 4630683653)) (node (lf 131403384971407) (lf 8043645193033766928412) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 7896107289032050409536) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305913909) (lf 666609713080860684) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837190347636870) (lf 95668450983982) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 35737953542185) (lf 9297978760649094119464) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389353501) (lf 9298239994716249522262) (lf 8389353501) (lf 8389353501)) (node (lf 1056891) (lf 81369766330388) (lf 1056891) (lf 1056891))) (node (node (lf 12550627467) (lf 1135039058432458864) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 7896026213243641315372) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 127556167467044) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 15838576676) (lf 3260709) (lf 3260709))) (node (node (lf 56628540153895) (lf 116553870311440) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053962173196812426) (lf 963865983540887598) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091565) (lf 1098983324385181746) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424599) (lf 7231952432688632627242) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 138549404860432) (lf 8707773031077955321912) (lf 11208417415)) (node (lf 133603213598867) (lf 7822347314543632957468) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470204565) (lf 927851479636213832) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147507) (lf 6567788564747913576460) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 927841589735833654) (lf 14161240211) (lf 14161240211)) (node (lf 12550824107) (lf 7822320299542938452008) (lf 12550824107) (lf 12550824107)) (node (lf 193522637144096) (lf 909832137485139980) (lf 193522637144096) (lf 193522637144096)) (node (lf 2023615) (lf 134150351650836) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 900812289282998288) (lf 270363) (lf 270363)) (node (lf 1026930679425286276) (lf 8855337969871575646252) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487820872) (lf 14966669354) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457327) (lf 909834881834975268) (lf 3457327) (lf 3457327))) (node (node (lf 1384489) (lf 6346436651858344083484) (lf 1384489) (lf 1384489)) (node (lf 1504262753983447054) (lf 1080963973643681844) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16175194319) (lf 909834889686761540) (lf 16175194319) (lf 16175194319)) (node (lf 3211625) (lf 127555295051826) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11476770955) (lf 963877533110681628) (lf 114362363347012) (lf 11476770955)) (node (lf 11363716797751741530148) (lf 7379472340983537303592) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 999917328870719638) (lf 9298140907827865796680) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950812216) (lf 129751768203276) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14295408773) (lf 981890282822516800) (lf 14295408773) (lf 14295408773)) (node (lf 16980074653) (lf 963862687287787560) (lf 16980074653) (lf 16980074653)) (node (lf 1990891) (lf 860285395295158292) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 9002902902068126203924) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237135) (lf 927836086473162768) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 963864886311043116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992018976014504) (lf 13154902084) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3440955) (lf 134148203937828) (lf 3440955) (lf 3440955))) (node (node (lf 32438747488267) (lf 6715389547731715719196) (lf 32438747488267) (lf 32438747488267)) (node (lf 14027440328) (lf 119852807847988) (lf 14027440328) (lf 14027440328)) (node (lf 132507192074449) (lf 1044943978019749958) (lf 132507192074449) (lf 132507192074449)) (node (lf 3195253) (lf 13154058308) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 129756465823826) (lf 1597575)) (node (lf 59926403915789) (lf 85767007666204) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043744303020015894674) (lf 864791192066850870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 1062972121699680338) (lf 16443662515) (lf 16443662515))) (node (node (lf 94568470126730) (lf 837764099630121004) (lf 134154378182744) (lf 94568470126730)) (node (lf 7010591510958326464662) (lf 927833887449972776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 954876378753957966) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615725) (lf 1062963870664851468) (lf 8389615725) (lf 8389615725))) (node (node (lf 1515669) (lf 116561319755860) (lf 1515669) (lf 1515669)) (node (lf 1441187619047669792) (lf 94563100688428) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16443613413) (lf 105015306240036) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 891806189405683748) (lf 3490065) (lf 3490065))) (node (node (lf 417827) (lf 1135009369000722448) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 7379562416274619760686) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 1004410480989077554) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457353) (lf 945847187119161382) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1613957) (lf 113260637044752) (lf 1098976173398622258) (lf 1613957)) (node (lf 1071961176664260750) (lf 7822320292945868685340) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852466261) (lf 927847081589702720) (lf 7852466261) (lf 7852466261)) (node (lf 112434528969722038816768052) (lf 9395535884) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 149535729000460) (lf 107214061633582) (lf 149535729000460) (lf 149535729000460)) (node (lf 11511308769138242404404) (lf 7896044225443127574568) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1024077) (lf 105012755988492) (lf 1024077) (lf 1024077)) (node (lf 14093889000144529899582) (lf 93468420816916) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1286173) (lf 85765396856848) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 7822257251347178405932) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 12819152934) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 891810587452260388) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120682653817520134) (lf 138546787221520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 1135002771931103278) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218402152620) (lf 1004411580903374904) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3375457) (lf 8707691958588081111082) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1646727) (lf 774708756574732316) (lf 1098992670636671032) (lf 1646727)) (node (lf 1089973376418857106) (lf 8855392004271011168284) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098995421161226388) (lf 1080973869248512072) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880279) (lf 93467883945996) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 107214598504502) (lf 46732801187861) (lf 46732801187861)) (node (lf 16845856939) (lf 927833887450169384) (lf 16845856939) (lf 16845856939)) (node (lf 942183) (lf 1004418175020449804) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 936846588960456724) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 963862685005709328) (lf 221199) (lf 221199)) (node (lf 47834057990151) (lf 954857684640301100) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205487591464) (lf 1004410480452206634) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309875) (lf 1062957271447273508) (lf 3309875) (lf 3309875))) (node (node (lf 57728185999397) (lf 6862945485923151052828) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967751) (lf 954868679756480564) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 1004418178778546244) (lf 16040911055) (lf 16040911055)) (node (lf 3244397) (lf 108863999754296) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11476885643) (lf 107212853674012) (lf 9002956971651933814852) (lf 11476885643)) (node (lf 30239992635415) (lf 7895981175048344272936) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 981897974504865868) (lf 5973401685) (lf 5973401685)) (node (lf 8389615707) (lf 936849886958518284) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175955) (lf 1135012670153392192) (lf 3691175955) (lf 3691175955)) (node (lf 16979959965) (lf 1080956277599633448) (lf 16979959965) (lf 16979959965)) (node (lf 1990819) (lf 1004410478975811604) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 8707773011286746021908) (lf 3162371) (lf 3162371))) (node (node (lf 1826959) (lf 1135001672419213328) (lf 1826959) (lf 1826959)) (node (lf 57729259987013) (lf 9298140892434703007788) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 13557555274) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 93469628776486) (lf 3408193) (lf 3408193))) (node (node (lf 102816082665643) (lf 774704902915325980) (lf 102816082665643) (lf 102816082665643)) (node (lf 16107839688) (lf 954876376337989684) (lf 16107839688) (lf 16107839688)) (node (lf 141303419314385) (lf 1099000917913403462) (lf 141303419314385) (lf 141303419314385)) (node (lf 3252619) (lf 13960265798) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p33772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a28fbc05303a147d625f8bfa847f07340e9853d047d47ce06780faa3e300dc1a551efa2fe0d2a394c7bd0e52039a8f6c51b0ade47ae278864a8e8b201c3a251e9821246d23b4c8070ed1479e0298180a1bf437c12651dfa3be18fa8f2c5d90c01478e31f91e18696477e3c987faa3bb030c8dc51dba30a1fea8ecc053239a07428ebc52106b547562d685b30a01474e09c90e4a3a31b7c11c8180a39f016c2a18378a39b02c4056802a86970cb41a551cb89e6007c0e851c9a39210b422384431dd947268e4843b086e3bba8e4cf03089e41ea210c33b084146de08491b6a38f14642b951c58a7215ca8e1c5d50ba614028e0c319020e0a7a8dfc7c1100b201c40251bd8a7215ba74dc3bd07963a6a8ddc6c30d961ad28dcc32d006e039c8bf834a884318a421051b7899e198c1b5847aa36b133c55a91a90cc611ea8d9cffd1dae10e4810442181b210828d8c3390b2214023a7c77b0e9d46be0678422a35b46948d44f599eb210c42148f5a9eb33dc421e8f58a35734c42148d34a353013c0e951a7899a133c20e51a58a8214f436f424d833e09328d1c33b019e10828a2c6f72289468619d8420a33f041c15250d3834214e40e74753814e0c442e786f122a217bc387d0d30ea5184605382308a5f14bc308828109c606fc38787d2a33b1644041821284830c6c120519b8a1215728ccc23d232f17842ee85008927119c2495195833a01b40fe4e99935628f40448b4c8e9708743a54e879d0e3a641dd8e8c9d330f04743ce99078e3a1a8c9c10908f1464618b861b0c3e0baa8c7c033231146360ce807103f9462e326861d08b54626287834c8e970f2c287857d065a0674036803303fa1d2c1a647938f7a1e4a8c3c0c5006a09d421d90ef21f146163de8728a307069408280d103a613c412e51818a3e1acc325517f8f2a1cae3bd872aa2fb13bc2788698956b150c55a471d814e1f0c3f6871d017945ee2e78313014e08ba8bcc5cf0b3a17b2374c6e9064142be04a90af00a600aa8bbc5110afa0674036911f03f645d68688730a2e7183c22380c301ce0934391c75b0e4545c619b84d1099e0de28b7c07103f51d6e406875aa2db45b428a8511211145b67af850d1ec145ae06c8424850f0c441434325861a0c928b4c33700aa02d41bc516785162ad28b2c0790765458e098812d076545863be915f902e1d4a8aec6f10b9a0f5c2f790d30f55456e34486870a01028e2588b62813f027c00880a283a306840e8515980f20ed255ac1a11569455e80b83bd200d0cae18a832aa2ab146c2b751538b9e17ba8a8c5cf036608c21f6c4d1016a0fb28a7c079076d41e6347841509493a7e8a7907907923a7a8a7c3c7079a3a228a6c5190b0a16fa8a5c7850f8b1f1c3e24325831e0c928a4c68502520b4a8a3c3170d2a45162e986dea287133418b86970dbd45060228356a27f18a406c825ca27b1864327512589c644942d4513b84da113c06180e8a273142c0d651378a6201241b25135873201a2899c5d90c0944c601d809aa25f1a3436f512d8dee1ad2895c7df0e6944a635183cd0b51449e27584e5071e0dd2892c7db101a1f2a891c6a3089a1902890c42701cd447e0cc8031043e06ba88ec19502451c9e0c881228e0f1e44383872701c5446e0a98098a233003c04e511785ba060288ac349222716a4888c78f0fbf1ffc3ef510f82960262883c15101311d2e883874aa21b010404d510b8e0e1fe432051098cce044c1515107901a1e2a882c0c501cd1e863d0880d0e61440e08d8115030144062898037089e0d3287fc5f90be61b7a87ec6270d2e097a87dc43b018a03a287cc51504ea06ba87bc667022611e287ac0e921e71cdc878c7e70e4d43be39b87070e4e039a876c04306ad43ae2eb8604a1d305a40b382410da60a92873c5d90481439634584a4a1b301dc04c45ab867243622d3c53903ce0a4402b81d289b716ac26d85a68c13047408b81808c07180c3628608a1c715ec1e085a8a1b3164404183b4800b001400190d88193032c0648180a1c311cc33450df8eb620343fa43ed8bc60fb286ec31b047d436e26885e307e142be0a3814d012a060406481a1013600ac0a3814d215d42d60d290b4a1b3183c126474389a20fb2387c70f0e85435e3a0879d8f7a1e7286ac6bf0bde2054869c8170fd11e5e40687a08e031c043cb47a7866a1e9a868c80d0e95431e2be90c6a19f04240c047718e1e1dc2866c7d50fea43223d9c7070f65432e29583628faf1574381c7030fad43262ae84df0c75431628e90c48f331c0c3cc50c78fb616a2407c7a1101a1f6a39fc80f0e7d431619a839306ad1e9e291845706b508ee18d823a8e171c2c3d3473d901a1cf22e2c7c302231fb438e410d821a044401545c18b8a139c2e0410b821e042c01550c3820a040c01550c18d1604c425250bf814e02f260fc6050a32181a55ac05b03a50c8e18683228ca7033412e464d8ca613a43264aab95560ae415582b715692aae5558c1f055a2b42555c2af05762aaa7d8ce5f043e3ec285ece3f1e6e087478d50bb834208cc10650b9843e39e24e1c9c9090e270a85bd0b7085210f482350b7a09210c483050b5819a187c12e5043a16a415c1e59042a16b0f141df904a835706640d550b38d921b1c858c053215f015c0c050ad80860d6a855c04101f50d1e1968445068d) (ReplayFast.packedGroup 6 0x1cca942c78525071f1426b52818e161cb293fc033012549f61e483c31fe149ee2c78214a4f3029c05d5277822242fa93ac587041d433e26790cea4e71bec303527183160234926479f8f3e1f0a937c0f301da00aa936c1f105a9488691085eca4d7103c8c952698112497a933c04306a9177611d82410bba084a91ec68b247949960d692638e761e52930c5c509ad497e05381f1017645ec92ed15f0e35496e20b90e4a4b302ac1eb52578df6303a92ac6970951303e0ca8c0ea4a716d42805251820e0a8a913c5cd244d493e053924d86461d4405d42578d2204cc12b82ea9ccb173c732524b83fe4372732d233182b1fc42f64c0f858e0caa603c13b094d2fee0f5860697c7087c7324a2982521a1416a4995982a2fec2608a2905fa2f8c0c7922d095a12e43c28c0f180e1c7c098819101ea055404380bf1329492602781d0a48f086c7bf52458a720742921c52106a549063a88322a47f04c4253523d881e128291dc54306ed48e63598462a46f44ac2d45235832203d40aa5219a43217b290fc71f017943e634090f90b9e07c43f4915f0ee6487c11746b98fde17ba2f8c13b0d2e129a2f5c5f10d7217aa919c18724631bcc191522f817a1d4638f878484430c8c11087510f0548b637a8322a45705147695229820e048a913c0a907a948963f585eea44701e405047f18f0e1fc2910d21b09ad487e0af82d4a43b4764034521b8f8a1fba90cc7210179485e3d5871aa42b176486e52138bc64372908c5d10461483e1bd838307023ca4795920d807e482e0288068a36747248d952098a3a0d4a903c0bd240b1c842f752038f661e428fac0f508c530568fa8c14a4031d3c39751ff9fd63e947ee874b1cd547a60c9832aa3b3012c02681808e131c2439651d18a3215ba8dec195065546d60b187d2a35b02ec2f687218e421fc28cfc519237946661b3847aa31f02a405e51899e52144c79c5187815a08ea8c1c5d9047945e606c862904bd45de007801b01f542be02090aea2e70c6c8e85115865a445288dc0412235432628390c8847f068411f516f834247a28a2c319233d14be0cd852ea2770c6c8cc5139834246b2894c19f22e5433628390cca24706848ec5107834246d287cc6e522f143a62869122a197143489448218796463a40fc689228918461898610903b041c8c146e9861a1ba240dc199230d20661969188902f087c8bb48138afe45ba406c6fb0c09201e0b590e88fff0cbc86547f9806a43e23f6c19922711f1e01d91068f7b00dc89d47ad807644d2117c313045d07f60ce81fc83f706740fd4789831642fa1b0c32f06c10d96197836485130c4414441bf833606fa0dec19b037907060cd81c084630c4c11843a786620e9a142c31105090b4618782d0835b06640d641a9833206a20d7c199035d093e0cf824e86430c34190431f861a0c7a1a4c32d06910d1e01b8346868b0cb41a2434d865a0d32205c33308150d8e1978362880f0ccc2034409866610223c3c7890f0d1de63c487788edf1e243b747498f121d22390c7890e41058e3e381628ef71f1c3d6471f8f8e1c7a006c77b00191cee3bd873a8e331dec38c47098f7a1c2238bc7bd0e2d1fae3f687ea8f3f1fb43cf47578fda1d5a3a8c7ed0ea11d1e3f687468ecb201c3b247b7900e1eda30bc8130c2d1dd640987748ec7204c3b147cf902e1f3a3d5c8170f551dce40b87728ecf205c3b347e78fce1fe23ddc7e70f751ee63f387b88e271ffc38947cb901a1f2a37fc80d0dfd1ebe40687ae8d7f207435f481590421afa3f9c8190d7d1f4e40f86be8fa3206c35f47cf902a1afa30bc7f30c2d138e3e784e28f9b1f3427147cb8f96138a397c7d309c51cb63e884e282c71cbc0b1470d8e5a058a006c70d00191c26384800c8e0b1c1400646ff8dfe0032169c30f05a50b5618782d487530cc41d4440d866610328ebc33523ad474e26691d2a1cb133487251a9834246a2856c3352159464e2679192a363068c8d851af867646ba8b3c54322cd47f637a8324a31b15fc8c651638672458a8b2c33922c945ae314916aa29f0ce48a75101865a440288fc511223d449e0289126a1fb069487e5149861e45228acc33922b144de1979136a2830cd48a050ed866a43b283cc4cd20f1439e18d90e6847b0c6c11e42438636090a1f8c4d107e108360d1820c8423068c108420f8346083a1acc33506b10d5e19a8356894313342504355866a0d521adc33506b50d4e19a835287730ce41dc43b386720eca1d8c3390761194e0d2865287d713441f543e989a20fa21f7c4d107dd0a8618c82a0854b0c6415242a786320a9a20ec33b08390bae18b82ea83a706840e941cf8342073a0eac1a103a9084e0d18212a17701ec85d4259834a096212ec1a504b9109619d8424883f0cec20f41cd834207321bbc33706ed11f6267847c88f7133c23d4479899e11e214fc319053d0a8e18c82a284c30694130425b834a096a12fc1a504bd08560d1821486f30cdc1bc4375866e0dd21b8c33706e10dce19b8372876b0ce41da43b786720eda211c33b084511d6267847488ef133c23b44a9899a12a2252c4cd0949128e26684a2894f133425351cf866e473a8d3c33b234d46760d1919ca1ef133c87b513f834a44fa884c3192211431602190c48b4f06842d347a7808a1e9a8fdc51b0c9547e6061824d0e46)) (q (ReplayFast.packedGroup 6 0x7f2693c4ef0b8533ae9df8ceb1a6e142c2848d269a6f378c28b8d3699d74efc6758d3e9a7713bc2dd4d33a6c21c3c3084d23856230aa68fc7910c1e1f9c31f4ceb9b9a347c67589951a6e36ac69186711a65347e6e68ceb1a3e34ea6cec44f23b934ee6d58dc7132934ae33689949a3f37346758e271b2235ec6bb93c906fe00e428f8319063606b439c87930696109c32784f12781345e27b864a99d737f46758d271b3a098c6d58dba99d737f47138da11a6e34ac68f837f19d636ac6914ceb862e0c5413382651a7633ac3598305060604fc0a98217044a32fc68b83c900660d2495f938e9b430c6418d919b1b42098c6d8804f03aa13c48c04db19ba236ae0f293ca9b4337f47138db71b4236c49e493cd007236ac0d553cd862e0c5410b936a9b570dfc28f87390f260d2c213864f0c3a10c46d553cb86324f1e18a82c8a33737f41358d6e9c534a8c0d64dcd9b9a35bc6fec31706320c6c6fcc25b04b213c400d81d49b430c5c18c8da09bd30c5c18c8de9272636726d0cda1272637f26e6cdcd1b21024603680909b9b346c6bb8e2700724f1c6fc936503ca075c6e682630fda1ccc381919b0ce238a29e3d3c72793075c9b253c78072389c18c831b009e075427793c703561ce43c98d7b06fe0f1c1a453c7862e0c6c10b821b041e35529e2c31706364f0e2c8808304294efe69f831906364efc27293c1809e07529dfd39b1a7e0c6418d93bf00ce07329dfc04f1a7d4ef62bf83a6a777019c1ab53b98dfe1cc40d653b789de0ed2941d2830ed94ed618b8319272538c6283826d1c614ece3d9879aa50f142c94387ec82c702ac0b15383818609a49c14e318c1e4e8a3ffc7010ffd38b630a87ca9c4f0c6418d8dcb8a86016c0ea4dc79b8e372c716866d1c4d372e338866f1c61371e6e38dcb0cd637429d8c585229d4ebe1c58352a75b006404d53ab80de1ce438b8092a75301441bb53a780e215fc1d453a5a1de06ba9d1c66b088e18fa9d0c39724114e7e18b831901b218a4130539d8a3a0e4c9cdc03f06ad4e6618b831b27094e5e18b831b24e94e5607391db0c7d4e4e30f825aa7234a54049538f80da024a9c6c07901351c4e3898734a6ef4ddc0d6538b8c3a4e2628d864ea70f19ac4ca538580ee08329c1c0e721e61fb29c0c52306a54dfe01a937aa3370dfc295919aa6fb1854063840aa6f743bc0d65379835e4dde31f87e70e6d4dd634d813f06094dce01f839706ad4dc6291936f807e0d6a9b6c60f0c7d4dae3598302a6d318748d753678b8a4cf29b2c31906364d8e02781cca6c3173c2f6535f861e1a043e7535d8202197412382ab050e1ba43b3877ca6b71bcc926c18b24994d6601c834526af498c0d553558346068411e528d8c4e4a329a9c65b048e0abc14252cd8056473496653518a4643b29a7c6450c8e465a947c0ab251d138e3d984e2a69b464c9a5c6c30da618029a4c38323354d1e09d869709494d163a88320a687049434082d2a6831994153533f8dea4cf2859c6c521660902954c18d25514cf60c684d6a6771974080828888db196423653398eea1fca99bc51706954cd62578c94a6673cdc0ef9028a663043423d532f8cb60a22996ce75043e3cd2995ce6b043e3c9a5bfd32b16fe12c4506532b895e130c50353299e66409410f8e72a64f196433b40d381ae034c0c04ea3a12a3a8c1df9080a64b167c2cd8b84a64712fc26084ad14cd4c862078474a63f0e5495b531d873215d298dc4bf098212e45315319862e04bc0c052af8166175c95753178d821a4434a8c1f0a014c562f180b507dd4c4e10c8d1aa5b7040496d4a2983e228a2987c2d5261e0c8a916c1f10d0a04a4916931185aa4c3e3ba877ea61b161c108530ba2c208ba984c18f2459266e155899aa60f187c3275305831645ec379915f0efa0c82968c0891c7d4a6e34292d08aef1f3c94d45758aea13942bb53038b8a02ea980c1010cba058c3b68286839702c40e58240a5ff03bc07b802a8e1b1c3405d52fd8076026297dc40f08f14bb6976813504b14be603c92a4a5ef147c32552df8bc64b7a97ac23b25e705dc15352eda27e4bb412d52f18b1e084a977c4c3097e294a976c62709494bae14f866104bd4ba61239148a5cf033412c52e5822611ea971d1cd04814b8619d833909454b7e05a8240a5a307c48bd92d105a94b7630f9180a5b7197414352d987da467490952d78272129a94ec5cd0e361c7c3d587ef25394b5609a8180a42f485c05e52d385820cac964c6c30d8a4b22968c7750ea9436602090d8a59f010404c52cd84024372965c10923314b1e0e1823d04761b4c963528187ae0f54295928107514b260e18241258f05dc15252c5881e43da961c12705a5484e05a9212a583024495fc7190f294af6381878ca577010c8eb52b9807a476401552b7807e0d5295ac53f06ed4ace2db8604a2af455c7f952b189ce13dc3274c07842208342c88c06a55f0da41f752ad8d12084a955c5c524f14aa605480baa54f01dc952c03b01394a8e931834aa54304ac096802aa53f042423d529d87ae0e042f7470d82221c3294dc7e90bd94a662a99206a52f03d409152898b9e029c3df87c322be04443f5917b251202ea94ac7190fc939be73683bb1cdd4a4e32f86dea5230e7c947c5d107a94a3631186dea51717441175289843a17b2943c55d0e06) (ReplayFast.packedGroup 6 0x45aa9f1c2750359330e66a91cf19854f8626684d127bf16141d853dd80a20dca9edca63095e29729ecc229013d49f62bd91058a1e4412737d27d1cdd4f5e71c8ecb077e3b1a9eac1a103d948ee02d923aa7a70fcc1f753d1a37e19da9e7c45106a544be37b912ea7930b1415247238186183c13680e70e46093a9e2d2bd0ab54ee61c18509274719c40ee855ca6d7141c9d141bd809206f26f1c06f0786378a901c21f0ff1477629b8374a24343c438a511f85ae4672877c00706c938262008e089c431a2c2504e098942125c1e18c849bcb125c6424db78b0e08942e14db389e2074a6d2c5850769366610b914c9adb18ec2cd85569abb084427781d09ab316441db4d11879e33c2686c2d704bd342617b825e99e301bc2bd8cf09a0715f410e919499f70a2c0e94cf7a7661022678c3c5074d3386145825c8f6b37443da4cdda1de447a66bc10908ed333e27384e507b20dd4662c019076932f60288378982f00e40d74b97804202820ddcccb0376098c08f8cce8493480c1a641bb8a2e00e4675824908aa337430a80c7023e333c13e81d9037509261248cd71b4a10f467042498da205cc1ce84a726d233742188e2083eb07ac09141b99aee06e468d8261172e331c0fa8c170a2e00e42138cc50e7246143c9834d04921b4418b86c9062a342435a8305027e03a406183c71b65092660b8cc50e72461401c8317062a08a467991dd060107d628b8039084e0c5c18a8cbd03ea09246ae8cf08493145c01c8427198a1ce43c9834d049234241dd93c51a05092666282491add331628b80391ada33aa124c0c30072092265ec42719d6332c65e8ccf018609a46f24b97998e346c6bb81b904c233141148b9708c5305e60b8cf704ea36da662c1f5084e3314678ccf11a1a09a46d94cf18a2e00e41e3834d0f2a1cec6888cf719e2086c67d4d1184d234446ac4cc58a2e00e42138cc50e7246143c9834d1a1244840618d591b66344610d8d989a130f1c6864cc586320c540d681d705912e5e18b831526d5092621390ee837306e46bb41f7804202720f9c5150c1e06ee0d6824d0eb61cc20dccd1b04c207cc65e93c904c2332c0dc8cc5018609a428b8039065a33ac18b831906362f545ec8b8f049206cc0d687310e7606ea0dcc0c304d24f24675831706320c6c5ea8bd903722e3a0f9c1f3089607da0fcc4451b1907de21e8d0883e707cc6aa81f584464e620f9cd6f03f233cc60b81f303f2365a0f9c0c30a2e00e41968ceb03360c5c18d860f03ee1fe40d68217172e06d40db81b3173a07cc0fa870883ef030c87741b983ee06e260bc26b04d234420fcc51700720c5c18a81f9182e33dc1dd834d0f2a1cec67d821704360c0c3598d0c9b4b4f4418b831b17b22e3c0f88b22982f01c4675831b1b4a382413480c327a22e5c5c781b98a2e00e4196819b036606e49dc4b97862e0c6418d8c17172e07c459a4e09862e0c546ae8db29b4b145c01c821b077a0d343ca873b035e09a46cc41f9a79e145c01c832d1b4a340c13493d31c12086c0fc53d3862e0c546ae53cfa79e4f146ca53d18a2e00e4196821703f14f16359822927894f3e28b803904364f3c67b8cfb0e721e4c1e3834ca79b031c9e64cfb8a2e00e418c8315035e06ac13181d7059233ea9e7c21b0a2e00e41968d9904d207e60d781f90e61366628b803906320c541e3834d0f2a1cec0d781ab04de075c1648d98a79b185420641f999d6066c18b831906362f545ec8b8f049207e2397c3bd0af616a20ddcceb03360c5c18d81bb03721cbc37f857900d608529e4c44519c14f1628f93c18b0a170a9dfc32126f71e1c40550cb8fce1f82710c497180537a61e388189ba31cac0734d5d8d6608a418142619a36091413085170a2a37a2130cd771bae09846638cf31aba36426d8c57d0b4935769cf8d5d0872113c9da8e209abb00e48658d5d1b6209d40d68739230a37448eec13f01d5466e00c809c9ba30c5c18c8ddd04b136c66ae80391b624dec18b831904de37426aecd5d19d544161a691110b49432e18c831503d60b22719c34b2406102a6d8c0c11b6137469c98dd09a6f146469b4e1b80420962706c0c1237137960ec937a9baf0c5c18c92e683f306ec0fc87ca9adb06b46aec1d91ae5098618b831925ce098267ec66d0c7d09866798cfd007233ac0ed939f1bae1fb439c91850f260984227834b0706441470d4261862e0c64130939319cd098601c8ceb03b61fb439c91851aba098418b8319063601dc10a8d6589ee096a130d39f062e0c646b28d6d018a10e430f80e904c204fc6eec0130042026a6aec03919d6076c3f6939f062e0c646ae93931c413576675852d062e0c64062843904b6182c30f8d5c9baf0c5c18c827504b6187c6cb4d5d865a33ac0cd87310f5e1f2c206857d0afe125471993b11c1933f61228317063235749738de904ea33f26aed39f1bba0ccc6688ceb0a5a076c122819b062e0c6418d825925ce096c6f480c1004233f430584f7006a10ec10a87ed1aba1cc43d787cb081a15f42bf84951bca4ec46eb4e27843e06aa6fec57d2195378e24b83a89b9b06a46e3d12b0b4936ee04984b721c5335e66293c519ad36863a68717271d34fe30e91a099d734fc6d08cea9b63031418b8319273e098430f8e209b5709c40d64da186320c6c0f490d29a6f17ec2b641fda1a2))) (q (q (ReplayFast.packedGroup 6 0x21c0b68175001a0e94682815518c932a626784d10a5a14ac67791cf1a0131961e18d131b26342c3358d531a950e9600683a518ca32ec1e19415099a351c6ad8d5f092e10a46544d5f9c4610fc6444d5b9a9603d46a9c4b114a5352e2668c949a8f0f0c2668e1d092e325265dc00d1b26047c65d866d0cd6372265dce2f0ce2374a632cd931c1e31943358e0498cb383ca0a8e030866364c70294151c0638046328cbb070250746f74cbb899a31d463584b101ea2912632c4cf099a0e1c6f78467196612b46484c2d8d46322a3d4c4cf09a214b42958d4b239e37ba37fc40506be1bfa382c0a90dab0634305d2610179135626784d10a5a14ac6a391cf1ba90f4e198874d018e1c121d2c00d1b26133c26887a91bb237ac6f0843f0cd60f4c6a384d5092e0e946ef837b0702357c6ea84f106e113566a3817b099e1b542668ca9125a11648b58d9f054e047c616827d1b790e96296819b0cd6141c19884971bbe4fac6af83a50c161f34381855d03b634a21e9cdeb1bc219ac21f8507066232ec26784cd09a2473c6ea852b07020f4c26a84971bbe0cec8b593eb1abe367c1d2860b033e1f2c3fa863f04d634a226ac17b099e1b542668ca9125a11648b58d5f09e2047c03382a32351134e24d849923690f4e26784cd09a2319463a8c7107a60f4426a84d309361264235846923691ea60068d931b761ea4336866b023e37223d4c0330a12356c9fe878d0e06354c3d44d4f899e13446a791cf1be936ee6c98dbb0a5a14ac52c4dbb9b2638bc01985091ab64ff43c687030f5219c408f8dd29ab7112421e8e2e9aa700cc28484cd09be14b42958a591aa6112422c93fd19521e4425794069aa700cc26784cd09a20cec8b593eb084e4ff43c887e70c7e354c8e78da304d634b26a9cd4304d6345252cc4cf09a2354c8e78dfe8f530f240198509065a133c26687a91c1e38bc21e93fd0f161e5c6ad8dbb067645ac9f58db9033e1f2c64a83a589a20e9425880f514b136ee26684591c46125c6544d5f899e13349f74d5b899e1334270860b1bc64fbc71147a980661424266844927fa1e2c3c887e70f52116465484af096218ec6588a610c16183c30682f71ac636b23d4c4490a120cb426784cd067645ac06784250c1613dc274863b0c7e1a6c35187a9033209ac3e58db51b4e36bc2bf83831ab6155c11293ec8f5314241968d2f1a7234d46908383033e155c3e585e70afe16f41128d188e9f01148eb400d9b2600343a787a71abe1b3c9e685091c121ea49f4843d1c391ea61e193e90f5236ec70f4e09886238229e6c3c327d21b3c2668ddf092e382425d84bd192e293c35982ff1bce2d8c10f8d289abf4fa47018dd9079210c46af8e0b1b77133464284af0d66322a6afd3e91c06376421883c9099a50c46428b5f095e12c464582ff14951d3e9f4808702da05d42668d0502aa341c24b874f14ba10a4685474f9a0a4fa468386cf097a3822006c00d19e91d3624b93cc810b1c0c2ab400d884e021c6c9817f02ea115c22a942d010a357c3a7942f043a15f40068d67059646543a5874d1bbe37643858de2801b15f4282806d033a115422b8427079a36ec7018dd91b4e1854019834d0f161e543d7800c9b771ea46ef84971bc61e943d993cd1b3d1ea61e68033069a1e2c3ca878f0f2e1c643ef8dba8e9f364c213845708aa50b46af806d033a021c0ba817f010a1d3c7018e051bb2142401983c9069a1e2c3ca87af0f52138400692dd1b4d003622a8e030666381421380c70816003423380471bde45c419b84f525fd1ea63d790d1066601b40ce87a91ace369c0638615081600343e58467008e14948b88dee8f530b2c8ca82191a5d1d3e2bf941b1bbe125c6f187a90f4a1d3c3d993cd1b3e359c1659195043234a2a0dc57f07861424019834d0f161e5c6f18d8a9acf187c6b1c0cd04bd357e6af8d631ace142401983bf092e506c3c587950f1e1e5c3d787190fbe4f346dd8d5b25ba35aaa16c45508ae109c26784cd285650bca198de11bbe376424b83c3285950ce19688210f1e1f7c3ca87190f161e5c1e580331b2614146dd8d80a863087c6974dbb80de15ec6f183a91b76087c6984dbb80de36eaa17c4cf099a382c7158e1f1bce0efc24b942d991a121c64a542b8a3e1acc6db4c178a2e305a686c61f1a1950a626684d122c91f4633988050fa10d8638087af0816102426f839f06c10d8e024853106c543ee30691db21f51c163d98704a84f46fc33c542580a245c2a11c45127d1507626784d12839508688587909a4f1394693541f943e12c45fb541d80a20e2c1b9541b877e0d32a0cc521282f0e549cd541588a64faaa09c34d24c6305a6fec21d1bf9504626784cd09a20ecc1d8802109ee10926e8cdd10f29503e26684d1010616441dc540d8c3e097aa05c02f018a0ccc21c87071041502626684d107660ec400884e706b5501e3f3863aa80b0b5c1815403899e13349f2540185ae0c029ffc03926ae0d329fec3c90699476e8ed8640a51702ac94553fb899e133464684af19254c2e37a83250156174498553f98a424e6a9fbc6d90d8e18029fac6f30b9a062c912d2250641486e90d85eea6731a1499c92e8a7e71bcc1925225a44a1e0a9f8c42708564fac66f53ef819e10929f6c5e70b794fae26784cd27cd4fa630e91a6a7cf033c20f53e58676) (ReplayFast.packedGroup 6 0xef48b28e04999b15e42bd8d6b1c09138e63a8547047e33d46dd800d1af2142431f870909c6333466f8cc127e218540638467007238ca271cc750a8e08fc67a8dbb0c7e1c241af8d790a120cbc202942909c6066401c8d490f161e343d78703023e353c0ef8dc51b82366c6e7857b1c59353e6dd8405269212343388dc51b821d346cd44e3865e34846988d391a5e067c2338615018e10ac2bd84e29a9b119c9be4d49887a0d2a6a0c15300ee088c9674cbba57a4d2263ac63f06ba151c11f8cf50e120d7c6dd8d41216a0a2c63a839b0db21b1c26885470c020fea63ac70918ea384c2a38d5e98eb151c6af84cf1b8619c463884671c2108fe65d8c751af2142431f8709047e36bc06191b904d234d211fcd411af231d431f87090a12500c70e8d35018a46e4137823f1b91350e0618269237133f61618122997735e463a863f0e12142401b834b0f2a1cac06e8d4102f6133c0b684cd0246350c6a6833b22d6352406091b901c632ec6ee8cfc9a9b350463a8d79006e18fc384850906961e543958d430f161ebc06e84cf08b6362c23380c5081212c452d4aed890e2bb26a1c13f01c6030406280c31a92350c6d64d49899e13346a2c61d0849350e30f8ce09a57187c3254d1d806a43d40d64cfd828a3302661c26f035932ee1348d7089c7138c2054ca98186183c86f8e308dbb06643fc9175102508fe02781e5051633ec278825b05161b740bf823e98eb31d46548cbb1bd6111c6f04cbb889e11147174ca9995231d421393e91bbe111470e4ca998ea10e42178de098eb31d421384e9234e00fc1aa83951c2610bc7084c75884e0d4c1ca8e13088e10bc70893e91c3131be26784d11975319606680fa94b3148c856475f85160b2231fc63f1af908fe16b823e8c7f134426791cf1a8115361398d2a8a9700ec03b809a89ab10ec31f44058a4a14b429594250a9633d42028c6f1986047c6a244058a4a14b429594250a9631d467a84d918ca35142a681df0ebe296421384570c3e359c6a784d523020b5c1c184051ac20f1c10d935898cb5094654454b8a5a14ac2a585251a9231d4134826f18de31946a24cc38a96098c63a4c6f899e13446a1475f8a9614ac2968547001a33d46618c7504c631bc6d1454d8a9609c463a454b8a5614b43af8d4e8a93136426f854923c60d2c2a592648a93136426f85490a9a4dda654cd4918cb07943d4c04f19f51d7e296852b0ebe36f452c475f98ca14ac29684d9099e13343af8d4d1b764fa4228861d1952135421283831c191d7e67e8c650f5214ac29684df0a4a50746a48d5b03ca013c67d827b1b4631d4063824d0ebe46146da803501cd33f626a838318ca1ea468e84d9018a46e2632c52b0a5a10fc52c84270a5614b49f484291a991ea6295852d1a9e31946a684290a5a14ac6328d4d1a8a151c6df8c7503be33d40068cc30082353c33884d909be374c26a94290f52375452c8cfd0fea1ff43d7873b035a000c24b840c9bab148c22b835900ce2bca6e9c039070638a2632cdbf18ea33d4296852b1a8a353c33884d909be36eca0a93eb14b21354213803918c936fe0bd816d01ba048a6a1cda3239e350a6a6c4cf09a235348e78df299fb136426f8cfc9b7b14ac2968dbc9a8b133c2688dbf239e35126ded3871a9d330e26784d11985356e0f291a89a3b047c67a4cef89ee13a42e14cbd807238a263ac4cf09a233ba1afc35f1a39302e03b821086bf302c67a800d199231d41af84cd2762360263acdbb023e371413192dd1b5931be066836182a642aa1afcdb506be125c6c9850b19ea1344637838f07f6179c6ad8dbd092e364c63a83bb09aa37846ea855b08ce1f541b0870121dd31d6266806715c931be26784cd18de31741dd8de1090e31d21afc497001a36d466484cf099a0d7c6378cbd1c26119c6f84cbd899e13449ee435f899e13441cd8cbd09de147c36c86c70d6608a41af4dbd886210a46f04d9f88620eec6f24cb388ce32ca605cd9f1b26142c67a8dbb001a13344ca8db519924ec46058039035a1ce43c9834906960eec2188e02981713349d88dbb099e37646ef84971816121c6f04dbb88aa4faa6dac7a719e9367e67a8d5b1b2535d629090ec9ad7133426880790771357e36c86c709a218041fa470987020dfc6f0440384ba0baa1afc6070b79003600693e106be33b4201835f001a503c6c98d191abe34a4a0a8d311a6a46ac6b587091a7935ae282866b0c1a37f48658d569abf34d401983cd0afa08740368505070644541a487950e32130c04945578b2e155a6abc6a30c75342e165874a8e13115ca0444039a720d7e0068d931abe355c1af8d0f080a100ca088e1e880b133c268852d0a56342a201c405281e35ac2858199099a1344201857907611016a078d6b0062142c39881ab03be047c6e74403866643443e591950c2a18341658db51ace38d21afcd570afa01b4006940f1abe35ac0188d930a160664043822b099a1344a0883b30762362c00c84ef22e235f429583cd0666133c26684d116c62d745b0840506be100c3844d57801a503c6ab4d6b843e08646b54d5fa7c200326adc1df023e35d26a8d2bd0695352e95f8092810b02143c64d4788ce31c2696c4d107f5345628581aa9a1737ec8e78d509a03161c1094cef8a5a14ac65dcd15239e34b2632c38323c50e9695f8348801b)) (q (ReplayFast.packedGroup 6 0x117aa2fc1a3034a23dc9b488e0a8bb12fc2578bf6a8b7162c10745dd803202c42ee54598b3a167c5fe52f5834606840d292f4a8af06cc99d54558d661942315c4190c550a8627884f70bc9043e15182a1021e07425b2c4c116c910462088478a8a705bc87254518c8a1ad2a27c4c1163d5136299856ea89714cc2b654498b0216fa6afc5df1abd3c16782842b1de112062408b5316b2120c5a85447882a3722a22c50128870cec19b8474a5a7069419d86290a010b0616092d30386201aa20c8b111661402a1fc2b914dd50f61368f42891f12442428b768903123c244848116e1123e5b5848f16ed37fe1348dfea877153c2aa8a80a87318743275437871e4a7aa1ac411232550ce05b81809007091c32d827710061d840ae9432900709dc3b087630ee6200c16986b70ce950ce3b38286a86318dc3198af4a85f12e425d8b68a85b01ec108542998f631b431b8beea84f326c31b8bfca84b18e44ca541b8d020b42a09c66d21354ce616b820ea49f0fdc3014f6f8dda135a7a2c08b13f93d06010801b016d3c1e08982a69d6b493c2ee4eb386224ce257fc6ed15fd33466688eb31e0e3dea6d1cda31ede3ad41368f409e0f09b413a8f449d130eec7444ef59dde3bd41bf8f06a80f124484d53fd894e128409a91a09d731bc426b4eb399a23ae26cdcd9b1d654fc69488180a7df14ac94353ed80720d329e9c6db0db21b4c15382e30301410e5b984bf16bd39f606a81809cf7410c7418e7b077a39f29e8c13b0266108a9e7c11305494f3601c81aca6071bb498153c98d8a303a389c0390e254c0e0c684912606135a0dec53103790a263b38288a5bb035496e4713a6ae3812048c03101221c4c0d547a18f420ea29e2c08b14f14ee613a844f1a9126661ba80b1047526364cc82af13193da602b81d29e7f04640c04eb39ed23acc1368f3ea76301e404e5383a2f20a9a7b5c12d026e0c22728cf5f1ca20efc7b553778dda46529b9c59d0b3e318a647cc99090e323a9b4c13b05d531e663c85a118bd4d9602d81d0a6b316742cf8aeaa49f02b492753178c664f4426b529182e24a4411d52e5827604c418452dd85b2097a96ac6e30c6619da967c5a7030149f693e8b3b05562d22966c2d71a413c4e1368f12a57f054c04f52af858e15d23ced11110311d063a0879d226d478e0c791e2a21f01d4887479f8f3e135a948c2dd00fe1772942c2dd042549f615782b916594996595859b163d49860c79194a49f01dc11d512985e2097a1edc3db0b5644a2901c18f0922478e37a928523f9475e2f183faa3572c8c5b9863316e1469e0698424a32b12448c3d42709ad45ae0e18e2ca2c3196c33c5151872201448ee5139a37e135a7abca850b3629e25a5cb471696166c5a14e499c923d5c1e28e449c930f2c1de8e48a13318e431b8b849d53422484c83bf1d5144be03b809ca25317948c383b4a22b034412e50fb95022b9c2d08b009b3b09b46ce50f580a20dd2127c75b049d43be9e28348a1bf08d410750cb8256036a857c1a1215d0f4e0cf83d29b9b14446e64cdd80623372860d355259942ce3669316a15b16241db50ab8a1e44526dac18b1b6906ee13081ba8a9300e42a44d578a1a355a6e9c5091ba507ce13581f2a1270ef493e5041806a4e0a699c5cf1a6540ee99690289ccb1bcc73250398316493a786d36522713c0613691289afb03546be4d498a2e3522713c0311c4d330e01a8cc2995309b46544ef7862e44ba0ccc19924053b8e29693b89dbf00cc9fe472f8a1e1cba0b1c31302c53b7605890b29c6b02ac9484e3386264542702c5171c0938be37d832a9c5b041c9e44e298a464f3a410c5d727a50cb619688209027067440947f983321fe270ec45526d138361f992ae9c1313348604e0580720d22701c303061604bc1754dff8a2e112c6a446ff88761bfa6fec57d03f537d62ee820c9be7032407d4def8cce4b926f5c5330a6a1b7a6f2c51d26e5378628e90ec850f196c1434ddf80ee01cc86e4dd5881e37226e7d093092e428a6e4c1310949371636986cd0c56470a6e0c4f309d615b21b9c05906e536fe0b7816702a90ee62c483b89b7b14ec1ba4dbb80aa06026dac31f22c218426d7c0c31a39368e6d1826904ea40ea6d1cf0104d63b7a6cdcd9b04d609a477b4d9b9dba09d481c4cd199a2410413a8ee299a309ac1348f0c837706ec6684d8ba34a42c40e94d7d82ea05cc6b8d28d04bd35ae0d083370a86456a384c4870e1135a612382789ac302a49174d5f8bb614026a7c0a90b9a0f5a6a4c0392825348603b8212999b1b1436686b4996b133496a47098dda4c9a37fc03504ea43ea31fc60f0499138e13a826d1a4108fe31f832f02da05d426684d10a8e08fca1184e30e12338c70e800d005e03740aa814514ca32d4702940f07664f846b4806b1c56067410e83cd0126293c52486ff0e2132d624b83c3149d1c2631f84e3047e05b40ba870908ce1e9c0aa8c8d94ca31d626784cd098212c46464a65899e133452684ad14c91c2611f94230a4631d2271c23f2846148c31f84e30e1231d6a0b8e108e13148ca1484cf099a119ca0b8e01092e32341e084bf1c2e1acc65a44e3847e148ca0b8e12847f18fc1978405099a13442a387091af2142411f800d19ea0d7c6dd8c7509c6338c69a8e2b1c3a36bc0cc80390c2a33343e5878b0692) (q (ReplayFast.packedGroup 6 0x173c0539298aa7b409c21e8ffca13f427ca88d51103be0774788553b8b9a03aa3bfc3710efe54e629f86dea86337ac2b64639a86218e2a9bc52106b1548e07980ed063647340c0812d24dd2d3e5a08b5916ae29dc4b99523169d54d69aa802b239a013c1204639932a2bcc31c8b02aa67153c55355318342090aa97c015003a01a2a96c18b29e92b6656c8adc9a8b118c6a2845a8647062c191552b8b9e17b43878230a1e74d1405d40e1a1e60382a94c61d0839549e92080beaa4b13c4a3a55238aa24fd2a90c4e509de16f256ccad915355436034804b00a20fba84fcfe92a1a3c9a56ccad915b6255c84f8ac480ab0ddc02a8742aa3f01141aa551d8d9a1b0430054b78ac6159c8ad53838dd652da987c1131bde43dc638938285ab041c153415f83e21bcc2e782d5045e056c0af930e85ab1d548af87750efa0b540ab9230aa374a2c947877b0eb130562b2856922b508fe11f8d9281d71bcc60a832481cb00fc034400381d6000c07255198a6e0e442b855178a3213bc2b7522ba45639d2a8ac2351cb9544e22792a2a9f339d410c8faea9c73fe473a83bf20151bfe28a86fea45b063c91654c98a2e538aa40c5952991104632f8410a88f17cca4052598ba2496286fc58b21bd389e2888e26a86b1a3ca2353cf8d1648fa9b2c65f28693c7633393ce98e3150c9b24729818a1ca2633cfe91fba0dfc7ef4c2998ce3c7423f8c70856353e4158951318910ac615882bd1851544e15a8c1aa97b52f475c55119f1a076479a54cda8de5332a87c3df1b7914ce2f98532aa1b076c7c1550b9fd63f741e58e6a9cff417473f83cb20890d168888344aa13354c64a50bda95a19bc338902a9f6342f4a7b8fb1043239daa83c1db1f1d3c762468c6798d6121c6334e618886111476b4e459c8a087c10e8f1c9c8b398410d8e44a0ef07843a287809f9716241d84ea59ef23f2c7524e9da0ee0f2474e55059e5e4a8c7f955039e66408c0ed8f8a9d4f14642df46dd9e663eb48138ed11ce61b7480443e58a760f9487a4e5d809e5382729ce5d1ca6076c75355018a2600dc22791e10c85395673a81db1ca953fe1e48ff2a9fb53f476b84491d8d53f6226844b1ff91b7610c86dca9f73cbc80a81db1f0d2ac61598ab0a96314f40e752018afe48044094f21a96252d2725c57b0afa3ee25f1ce4b04362f8a725ce4b043a3c82a7ccae9158e0acc55754f7a17a086c7d84cdd81863372a7ad4b1246153ce8f18a74a9631fc4a5853bd80e24ef2a78d1d31b4953be71f81451d5553b62909448a547305c28b803925453dee2898f7aa9d7086c7d154e9818a10e48dc54e7982e498c70254e58a2a40b2a71c50f0a123de2842c50b0a22145c84254e18a7a0742a6fc1db250d46268c485150a2e3ff2a6ec60f0c81536e10d8ebea9b33eb410d9024a9af409c2278ed0a9ab1e2c3cb83a8972f004c5cb54d38c1a1902a68d01704363eaa299c533299f14642b854cd95b6121c56c546f892251ba56bcadb091a2b5aa65c5550aa632627e5c2191f9539f60d28e7ca46f087c91b41ad8a2206b2a64c50f22d93ede7db821b1e8d531e797821f1ce15316a6294c720060df47fc54c787020e0c7f754c5a0023fdc1bf9022a9873cd47d7821b205153067d3821b1e513ea6795821b1f5152fe7f98fff06fe4052a5ec6f1243552ee2588c84a973034c20f54b79d72153c90d54b58de60c82389c5170e2552ce73a866d1cf152c637985eca95f3fdc8048d9f203552b67f390230cda409a910c6f1244152ae0c786f509ae452c98454458fe248c2048c21901214c5e06c845e8bcb1794a5351398a3e34aa40ad43528891e7e37693168ef31bb424391390e111dbe36d86d90b1608543cf807b03010c3e187865b055e091c40a876f0ef20576143815d05a541ce09892349d0f3a1c1e183cd079241caa54d37b25a92e6612c80211731504e02481be9733096400d8b988fb31cac3ec476b8eae1daa84fc6330dc6062c15c86e920bf4dec993505ba0b619ac82f5059a0b2504c84f54a78b0216ea610cbe5055e3082a52c18f09ad426e1ff909aa94716e42804e7d9cfa00aaa34c1ed00ba07528f3c6db0db251a48f381d4a30f1bb432c8487230d2e6605b8e7c934f0d9c6f7499b85720acc5c3498d85562e624c5c98b131a269a4c5c99b05720acc4c5499b93362652a50d47508f9527e3198637139552760c69376a4c31bbc930549b802e009404d508fa0ee42741de908ea933033c22c5497a2f2359c22d5495802a008c04d53ad801e4eb2a49cddd04bd514636686c528a152462b485b50c05523e28f85ba9cfb1b6c36c80d11cf91e7e03f9442870b1e7c1c24b919722166c5c6548d8a9e3342a45c4b11889522629d8378a90f187c12e546980ae51a2a21c58b042931a625884bd18d11dfe29d83708bcb13942f247638ec61dfa998d4432661521611582f30429518630f9460a907068c1154c25857230925d5c491090e2eaaa40c5192895179627385e4a8ff191c66654698db61b3436c86c528d151f61758304a8f716241da547980ea01cc0c053f18db61b6411a823727e1445e36d86d928b650b488b547781aa0b6412c547580aa0dd2a39c24725b551c62608ae0a8df121457b546d80fe0602a35c53b21e951a68d281d4a8cf097c15354658b124562a31c45b08c618743255461a5a6) (ReplayFast.packedGroup 6 0x570616191c082b3196c0ac55bf8d8645121c2c6f10a9e12441c255bd93be27c407f89dc95772aec07f8adc94bb12b426084b914b956ee2c782df042956e625f84b915e93a862eb946a9b433a846d054338b02160c36f5357a8f250ca69dc4e51a753b8628b93569d6f3c2c75b826b1dc156de361832aab6b465c280858721b956ce4de848d136d345e2738d16ab633c1cad7c0d921ed41461de9050ab43019c638556b84de111465e54c98c3a108a842c0af2b413d7e84294c91ebe14147ae535780724d5c1a550a98322548c091504d82d2048a823d2df0b552bde246847f15ed3c3e823842d20993c268548f0908863c3a854c445089e42a2960c1a300a20cdc01d956aa3c30cb401992c08c83478432055a38b0e568aad6c2252619080e27b8202ab57123462055a9890e310aad3cddf013942761de909cab4b1874aba47298d861b4c303442f885e1ca2ad1cd01041e01ec12055a1875e1d0a65ec5171979567e80990150cd64062a44c5d72911567680c901308863fca113c587044e3482acdc2b517a13dbe0c68f6eab331bdc8f253a3820e3da28f7d1ef00053c1e3338f069e8b0e540344ef39fb609a476b4da19de63d826b6cda11a05080e101913a92e714b49d147d59e8a25ca3e6c3d921611e666ac92130765155e03e83dd0765102e27884e90ad9002e233852b065e19ac216860d0816002c00383650f361c043cc87e70faa1f342ab863a8f63333c1ec8357001e00449db837488171834295850d08ce19ac20587b10f5e1c0c3fa8d6cab23139ca0b555983860902a93c18b0112549a3a8c751017154c62739590a317462c325546d88923b7a6e8c0371ba1509e27884e90ae54a4e2679292a72b13a42dd52238c1a03149ca4135826a105c251415b8a460d6a05fc03d244502e605c815b017d4d0e2209325887e3b5a988c0a926b548ce919812526214b561368f38841b33b42718d3c821f08341078021021d08be2e3822ea513083403d946ca4d30af48fe46118366029c2e786112437497405e51958d9a1b643628deb22a9446e378921b277d42963789289277d41f60c29268821f13bc27b825f021d0936aac8631284d031e063824ca06f1b4c72e82a4997f16141db41bb837632fa7e1c1a31f622292400c80129053bce750903704d23bca7bdc5091ef53c1606784789d1b14646e385ba9c8b4c945c085a11971371e27784e70add35f627984eb0add204627a84ed0add200627d84ed0b751f6627c84eb0b751dde0d195308ec3087c14347259bde31c478e43898a3a14dc1c485728d4b470c30045e99c8a3f0c7af82191d1916a61ec91508ab714446e38e26861f2cc45a182b316cd0b46296855a851308949cb4287850e3c24840843921490a1e7828445085e41f2142c10706321b7c15382e71af9056624886ed0aaa0ad40d99161232a20040ac828884ef15f42d4415d9496130c645412780ee446a07fc2af048e196c34086e30c6605743b08801102235a413b92d50cea1a9401a84410a0a03fc3bb934305a60b44093857d04360c3c2f480e30e4a1f7c25f85a481ff18cc34086e3048e0abc0ae88110d4a196c40086750a0a1d846b492d504ee00d43b48285050e076c29680ff061e17a43ec511d858e44723ecc4410986124407187d90ab51d9e37d860082bb1d9c3b9815ca2974efc8a594b4ab2f470c30355958a6e0dc2ac9c03d01f5561609c9584aadb00ecab6559189ee1942ac7c13103220552254c3e909521d0aac6c68f0a020eac253536fa6de0e6a9bdd37b0ce955d619c851f2ae9562e1b38820a3331b143619198ab130d9c96586d307d1561e022835aab0b04d4015544b8bae512aac1c537275112a60b883e70951495609d92548d1f1a3c3498500ab03175c3a1557f845218521acc04506b155f604083b6aaf714d432f8500aaf31bdc302538d80864e32abbc5830b0a1282abac5850a0155ce27785be9b57077c6d5461580821852ab8c44f04ea000aab7c03b27191ed601a87b4aadb01e4015556b80ee00aaab4c07300f21d0aab3c1df1985488e067802a8c2b054c911424d8c2a0932900c4311a910ea62bd83a8833b067490052538b5e494aab1c5870b854a6637992989ab3020c6ac50b180b6558a0fbc01303ed3b6e00a802301393ac685881d49d433ac413a826b1db53a467458e9106fe3a82ab2d56512d6023c49f5565811602344fa4f45811a3d12ab1c54306e9366e66883811b3555865ad8b1d0c662d62978c66308f53cf616f92f09d633ac41368f3caaa7176487395530479557e27784e70ae550a6946825a98d750a43188be90c6631aa9bcc51526f14b3e96790e6a84b3bc41dd8efe8c6318c4a12555d8b5655541da46258c4a188436f555b8cbe1b7c312847caab3322c5f986331911555e2908356aaab02b486e5553815a084a9d2c0c304d24e92a3ad1dd0a6e51d402d90e6aaa317646ef92a4aa9f14e40e9554d8c36186436f554b8706409a82fc18b0dde417c19055498d1a0baa908c0ab2421551e2e881b30c21551628c856ca94716c4a51534583164d12987c667261d46661b3919902ee0fba9a2d34501794efe378933c8e131bb415c93bf0e11550e1d683f09c67154437580a722a61c3c7195541871e482a339c6eb267a1f043e188050fd619cc35e85eeaa7f11441ad51db8a261ef430791daa533))))) (q (q (q (ReplayFast.packedGroup 6 0xc8a42ac02910a921a60c68f6f011a4aaa42ac4ab2ba113f648780290972247a014c4fd10aa21ec43488f309fa12cc45f833b0052495c17d8935123622ca014c4fd10d212cc45f80a710f606344ca95d9125200a490f876c90d30ceca5548658566480a412c555056a527227ec33b0dda209499e87c90f0e1f0c08884fd10f64b84434886505fa4c244794869831a022493c8869261212ca434c4b11179219619d86ed104a4cf43e18111031a13f4434887112460234259927910c9209643d92e1109a373c2588824925b175c30049238676571a384c18f0e1124767d28f2704363faa48dc18d2149237e15c91fc91333e9479382191cd521feadb9144908b026c11540a181421d7610b801e89fb007c19dd5d90eba211427e84eb066a0cec23f8487123e21fc22c864b25c212c4496402991e612cc45f84fd005222648e5887711be041c1619129053d21de15694568ebb211443b875d12360cec19a845909fa13ac32592e10962248a422cdcf123a2112745c5cd29e9373e19a833b1b9d3a262148eec9c9b3f747f083bd1fd5389678784430856419269bc16f0245247623f8487123d23e611582ed0429232637985ee908b246c3aec48d125107f603783bf0062145c10c857f069a07f43c543d387a63cca39fd4d91e650f4e7d682191ce50d0e0ba86de849300e428b8248868310d4225907a84930eec124874c866f145c9e640c784fa031c3ae873f10a1007e00f83351fed007e00b884506f6007c03481d7066a0cdc19d83d31eb210c4224844b06820d0c84690a71e063a240d5837f0e62428c39e81e91f3e012429881bf04f609f485a903c87a7005c422837b003e01a40eb833906760f4c8488f71077613ca1e9c3392012005c422837b003e01a40eb83bb07a613ce28b93fe87a70dec00f801700d2075c27983371ec60dfc7b68f7303d23c544648e4d07a6143c69b8f749193125c464833b066a116c07a949a87a70cdc7b18531009213f4014803300de3b7c1e9878b1e861cf412e827b037d232648e92e12baa23e44904845908a2324aea8335067612b425c891d1b9f03d422d48c9919221126becea31b9e41c41e28e8a9193009419a80170672026c453ce2520e20f0c74548459e6613f401483350676229c4648f0b10e221146be845b01ba130c08f891305f60bd435988f304be3a526bec871097a241a422cf0b11920cd419d8d7d108a047c22f48458052005c48380fb10893c2e45382ff122612bcaea89089d2b0cd474a904904c640d274ac7131c0a0adc3c78e9520ce1f7c3974d7d89fa00a419a83391e1609c4131903f212e420c12f8e0505960b5c3c58d7d1f913c2e27e8029066a0ce47de904904be381416582d70f1643447854fbda06209ac8344f0ba0a646347de4e97a1fa1282744c33b1d113a5619c9053023e3bf2744d061023e3c0a6e7c3bd1b9d38961dd83c91d2d373e1e58e969b8315ec1de85a49afb43448c6490d8a2e06aa448cff7077a402242cc497274d21462989412909301c42bf94d4908b0cd419d91c921063c2c21c90a69083023405c483d8b2a53da41bc39907f920ce08f8cd0905f02647d848298dd602a42e68551240d203614981d28fb3065416181072b6e0a8a3e8c6f9237912ce47984b30fa2572c3ec82fd25c22094258884c8fb3216442a833906761f6492a82ef2bbd1f66419883701fe20ba3e8c83d0fa2019c6be47d190aa20f442887d10aa2019c41447d190aa1f443ec88448fa3214437595db1082173419a833b08b218b43e895d910911f4619c833b090e19646e78e250fa22034426483dabb621546e08851107a153c1fe94068fb312f425588252baa2132259c8f30fb20bf4259887b89fa13ac19a833b0c961162259c2f92baa0bf4275802509f20cd400b8339013a170cae98e87121212cc48947d991e6009400b809b0fb1203633d84a08fb3243440695db066a0ce444887d925c257741fd887b01163a2474a55dd8df216dc35582f10052007c01284f909e6554c109813d03a648540b4817f02ee0cac1499172a5c30ce419d8e208fb313ac27c85c30fb208942609215110605c497095dc912321c4af088c910e2203444882fb114e579604481a71c7d243619a83391d0e20344388891121a0cd419c8e8710e20becaf0c4c31225243645392d1034e2322406d5db066a0ce4af0880d121a13ac01284f90b7e170c17882132aa648540b481e51c5d2436af082fb121a495c3ec490dabb60cd419c880d9d0e24342ec86fb101a47942b583f6abc30cd419c95e12bca579c74382fb1225579eaf285e705f61f6243dc871095a21eaaf2c5e709d613e42df833506723a1c48995e38df2303aaf0c69b0bce0cd419c87d91d0e130c43855df89865776257887a91f3130c43ac4bb10e923ce4798025002e577404d95d5095a23e2aeec335067239ba9c1c4912705576e2f18337067202d41f855d9866e0cec66b55d78bae0fa2aeac13125c1574e19a83391d0e241a92ed2a924ba4a2aae8c4ad120d436e05a90daab9f50348bc80d521c94c9e1369326a87f499ca8f8154a63329d4a1f8a829ca3064498c4e499c923942ae6c03b2415572e0ca86fb05860caa56bcad70922122c57953dd8922122c62752e5a4764b7c9ee517d844a3a1a170d2e505c245f2ae4c4912b8f0ae48f155c5854a570e29f86672751) (ReplayFast.packedGroup 6 0x5612838c0172b2d41ae00b9534a0d3005c9504c15802e3052833c0172a45419600b94b6a0c3005c9294e7d802e39f26afc0171abd371600b8dc4a0bf005c9a75053802e4302824c01724dd40f600b92fea06b005c8cb5031802e42ca7e4c01725713f0e00b91229f7b005c8ea4f9f802e470a7cdc01722753e5e00b90ae9e27005c8ad410b802e042a654c0172185043600b810c8057005c0154501802e140246bc5ab0f323f2caaa4845849e21140d0909f1e72540c22388d6849f093c43848d7823e3aaa438c1a1213e21c408f8f9690e3068484f811f1d75093e0d095031196211408081a5049e06cc43881a51e6a3c946548f3890e300d40ed8fd71e0240aa127c101034a06840d18f111f1a3e047bf8f91006a183c0618e310cd621c43fa81f1049d232e06e8845034a3c4c66881db117b4b5479248458342427c0eb810103463dec35786b32a0622f478d8f110366211416482f105f623440f8889c908b04640d281a1054e1b4c3008845042e22da422c0230346005446b82ff108922f60d0909f2a06047c45e84271f36232c7cb48bd8342427c08f8f7b0d66069445e85111f3e3f0c7c08fbd1d753f0e0d0909f023e06940ed8f971fae3ef601a93a49f3f06840d194c30436076c7bf48a38922228a465c1a503b6232c7eb4f9b834a06847c08f111d76232e134844111953e5e75581db1da53dee27684ff0c953dd617a82ff10d53c6601a88718c1e21c2789c1a503423c4c78c82691f2d3c4e0d281a104ea3c4a7b8c1a5034247044694927890e52aa481d0e5060924064938903090e2402493c491090a249a7b6c6cd0c0d396672c81db1d010d0e0b98342922b13a448a4921857a2482124c431049123262e788c8904b196c4124f45807e3d127acc6db23293d0e34586b49e2b063c8a54dab8a1636aa787c18b253123c69f888f0926b04cc49a490d80722432776c6f529493a6e2ec95589ac3144ca3649378a2e3dea499c6fb226524ae2859566924b062ca5a44b380ee12ca2edc5db21091ec61c387b0922f005c116810123992456278946090070abc401490b855242f2478c58b222d0c4618893008a7b14f48f348d9a9a23cba46bc1a503423c1c45584ff09da13ec27a84872881230e08088c303e2226a094c12925352296046859f2359222e04588a4910f1e0c190487d811a21ba387c5cf0de245ec38785ec90c7196ca4e484d897e23c2417c033271d1dde44d88b101fe227a32ec1a503425702269c0871d350f5e01184fb076a242c25684c1097e24ac43e93cf126d0c3637885cd240a4aa2166c2170046068c00a882e84ff11a442341018202218c3bb8f0f07f504067768863020206940d081a326aa460c11d88270da6171c36286cd109e02940b8817725ea0bac60781a31072063c13f882b1f563cbc10d94f484ff20e40c7883510620b3442b884d095e12ec13f42cd831e0c4417f882d10460aac1238125260212f4258884704ff210c97d884a82033bb443181a50342068c9aa823b0da61b340b892f505d604044458889059a221a080c86302024d5436992f50d8a09fc60788d2859f11ec46c427f90c64d540d081a3020209fc0d286cd047605c417588e1118a0b361238fd084ff4f249aa4101831a218c3bb81a103460b3408093091ac24d5411d86d30b8e029497a827f11ad04061678f0f015206340d081a326aa08ec36985c70d9a05c40bb92f511b60404159893282031bd418691fd0f0a1dec1eb83d506ba0e7423d84a7124a24ac32e810109a50b361668862859f1ddc0d081a32306245a166c18d0eee4c246b088e510aa245425884af10e60bdc48c42818e3e463a13fc311034a06840d186f303163f447d58f87059a0b3c13f828123693c3e0d081a323053bb643181a10346460c7764f0baa920c02776c1a103ae2044a7d4edf81524d12754cf9b20d6076c7a844f9831613e2751c0a915d93a2e15e855109f923060c58e8a8eef02d42f187769177520c7e148b9871e11ea45bc4fb09da16fc0d18edb1f61218e45b88c1098212e42568863117241cc45d48c191823b6a74dc5952905373e2db9495290523064608dcf05fe218a460c8c1097e22da74ac08701713a3e408909e9b9f130445b485582762152576c6ef268924862a88920805300a499f493584a20baa498c6ed22c124a64b2848712bd248e29c81e9235124860c785cd09f9247e03c910c922717d42fe954c921f12345764909a476570c8a249078a5a142c0ed855c91e7145c2848f348e0f00dc38348bd917a3b5245fd3431da122f68148f8f1e6e3f64459c1db2081220e01b80c50e0f1c1c1a5487ba00e0eec7f948758dea4d12438c26b26f121a621f843d085241fa42ac1a503461a5c175484d906220e44168857106a4d74423475d802e05dc05780b3017e048a27ec6f3244913e66b094b489d7144c1a544b384463cf219dc08d01750ce6054860a866b02240f88e5e8143183421b9378805317143c4401f8c6e0ae482f4017802e12fc00f40259d523a6c83a83c51d1d005e00f8017005221d4aea8029120e12ac484401f803e005c44195d5003e24c401484ab1241005e09f801f0676009419a8017067212cc27580a11d0d13ae19d84eb09f21d742e144b38052244c25d8906803f4b8427e833b10aa007c48486ed067621340c6886909ae22f43e484b30f0e)) (q (ReplayFast.packedGroup 6 0x5403485d707e6055a141cf7b0d660a0c16694951176520c260885e85070bfc3598283116e22ba141c2ff05fa0b3c37881010b9e3b6c45b88bb05062282167c2ff07ad0a0ea9683cd207109fe47e88ef0a9e23ea0cbc191246a03d469b40bb831a02ea0b1c6f10bdd055e27f84ed230255e432540fd9f023c441358f908003040413f807123860002038c18d014e485a000c15709a609fc32b818d02021bc42e792271a9e01c471a830d0002488424c849b059d0006080846b031a12c424c84ab09360004954819702221f0c75c4001831a040405386f106720d7437881010b9e0c4c0d281a1000217bc86a87ef0fd21954234816322be03f414182308003151c282852b0702093c87187db0fc61f7438087170e064e3c2ae8001090e0d92235c18d014e486c8bd430d84fe06340ab86f10bce04040d1891b093212ac24d8197010e0b3c1fd8be2859f0d7408085cf062606940d08d330bda15dc3f7865508d2058c07e828385060a9c1674197831a040405386f10b9e0c4c954830d0e1a1c6c94e854708d6457c3e7824f04620a0c2b0407184fe055c26986571a9e489c08080a70de2173c2cc87590fde45ec11893610bde14b42a3850500e20f049d3852f0f4a1e8c48d821b0f761c0c1c08845099612342ae40718202029c2e787590462353c024917b244e01c437887ef26c217bc2828331032e1304297c277101e4e9a0cbc13f0202173c37887ef0bde14142a3857d0eb208c418981a50046065c00a82170982087410d80992502390442286130a5e1f4a32bc101123223d417d82fd05e222a4439907d11c91666080818d014e487a13fc4d302ae040441f885704fe20e417e82fb05e2208c4158835031204940f8928b0eb21f143bd81631d7212c425e925901fa11ac425884306ba211c2cbc40f08ed09fe2698857107e04040ab85cf2612063ca7a87850efa1e0c3bd915f0fd64a3c94588c9073a0f0428288f7104609fc2588835274e07c43cb90c689a7055c37881010b9e0c4c2cb883f09a652ac984818f29ea12ec257869f0f0a1df4421884b0f9e1dec32a925906ba11a4990884689a720e426984c31045165e0ab86f10202173c053818d23924864261859d0202173c05386f10d7e1d5435c8101014e063490b8101014e1d54080875922f6489c03883311a9e029c2e782310a5a151c2cb8599031a12fc3788313032e0ce41c084bb095e1a7c12793a725021f4c3d186570fad1d560c6921e8d7f21cc47a82f911511ade0c68685814e48ba340d4951001134e08082f905de43e441543d7916e20aa140c101014e173c14043359dae3b0c1358eaa850354b4269935a84ff04fc08080230346005442b82f505e202644158839107a39920abc15704fe0a0419a84c3098212c4471885505ea24ba19ac86b1eea2154340428182020a04053827f02ae0f5c19a885f10da1bd4938886e866b063408084b1066a022493c81110f06130c98488ff11c21a34a2f43d782ae09fc1eb886b10aa0bc4340c879095e22021ebc4b109860f5c26088e287af2154178892e866b227c42a88ac850309fc0ab8823106a2154258884a84ff09fc0ab828105f60cd444084bf10dd0cd626184c112210a061658157060a09fc0ab8dcf07ad09fe13f81570202208c41f882b031204940f8951b25160e743ac87550f8a1dec0b1877524b249b435b867b0d0a135c42584bd08d61284421840f108d09fe0118157002a02641eb827f0202068c4398335115109fe1658301020209fc42f82810eb2484492b8885036619fe32e889c85031c7c44592a884ff04040f8925d011221f20abc101109a0be417782fd02ae215c45a88ed123207c492e808d1221055e42682ef05f2008c080822d003a02dc0ab82fd05de0be40c98315034a068413f88e50d02239c78388d10cfe0a0432d88ea8cff19fc4748131219d1a0617782f905fa09fc472802309f61a04140867b0cfe23a41da923e8d031964475428182021744373818d06261f3c38d918e84ff09fc25f890484ff1a043738101062606940d085d104fe1d643e9928b03e20a044558f070eed0a0627f84ed09f613d432c944084ff0634140415782020c4c0d281a1107e20ac41a882d0ba21b9c34081f125161d643aa87570f8a1dec3ba86bf24b2506c936824702ae20c426b8f0704fd2136080884d107e20e42e886f529564c243c2877d0ef64a3c92c839d11ee215c25d84af1086212c0988855094620d4207827f26bd23de08082f705fe4f3c41a882b245a212a426c84d2392040447a88ff05ee0bfc47088a103e2546c945839d0eaa4f3c3ba8a2911ed47268e18100909b040442691c3a35a4c223bbc8b50eee22728dac08b1ce10c8e19191ad8f0a1c7c3c4519784e2265287cd0f91069465628f9454a31b146c328515b882e03c422d4dbb80b236ea8a5c645082a116289dc2b9031613f2894cfc902a9448e8348154a22f020c2c88210a21b0a4c33450c3816600aa860c2eb030208cc8fb50bd881e514c97d50b388aa4e2a854c04301391036062840c8e83140440f856c8ac31d04428455f8c3a11448d044d98ac213642af453b8a7654e2374c2b929521ba200bc017215142be00b95b4a14b005ca5150a3802e4b8a101c017040502fe00b80bea11b005cab65085802e5632347c0170d1d41fe00b957a8d4b005c3525075802e) (q (ReplayFast.packedGroup 6 0x133c0b684d1001a055467a916503ee107c32b827527ee1acc24c87bb880a383a3d1c69f02f61ddc2df400d81ba00340a98cc88ef705b40ba92bb0e9e05523bac69f02f616fc3ba877780ce1b6436384d107ee2fec6e147758d3e05d43abd2350eae1d6601d919b00d11d5e0ba923501ea13342df86d90d8e133c0fb8d451bca0e543034755a66a326a35ccc45095e312a32ecaeb095e2b920bdc17b02da0aa435c82fd252e1972386c01900d11ae600584cd0d721afc38684ab18820ae4644470d899a311415c8c948d7f2fdc2558bf28d730aa40bd816d252d1a7e33f85bf0016294c34f86b914660ae426546b98016495c26582bb13c91a7e33f8a65001616fc3098a530cb21bb42668a4f13fe1a7c5199257099627940d382f1145e3acc51682c31a491a7e532800b14a61a0624391e28cff002c26684b118ea19fc6228c95099a121cae38bf68cff133400584b116c604fc63a85bf24ae132c64a8ae5090e069c69a465d801613343204657899a34c46948d9f1a5d190632084bb0956325a320cc8b095e3212309c00b099a17be2cc8a55095e293a2dfcd2d1b0d166625884c3192d138e00584cd09a751745fe44cb80161334a0f44999c4609d46984405892e10d464243f5899a34146838d9f19fd0e8e1d18d1319da09ac67c43a389c636e41348d3c8743002c266835f86be12f4a5d435f949e12ac525423f89ee13a42df419f801613342688c7f09622922005c4d10932002c0cf823f106e380211fc00b093213441e183bb047e0fd42cc84ca847f0eec0cf8de50732376a0cfc00b093236041dd819f1a5a376a0cfc499033e08fca0e8df0847f134411f419f89a6002c6c0849909a2067c11fc39507e9067e1e183311b26101426684d119b635d495d837b084e384c11f8e190a0e19ac1af8e11282a500c67a8da9033e183c71887f50f960e841d18ca286bf133c26685ee847f08fc1af94231c22125c062846719ee44da2f7c4971965134e269800b899a13449f0800b0761134e24c8d2d0995126e29085be8933126424d84d1099a0ec46c0449989a2133424d83b107860f041dd84d30bde184c2fd84991bc2379a309c6d90d8e18142ccc5991bb517be26983bb07861b64363860109a216641fb8dda8b3313446ba83f719b5134e26983bb072a35e2269c3bb0db21b1c2cc8dda89371b64363849b09a617bc1e183bb1bb6336c2cc8d748bdf126c2c284d31c0116661cb860689a7126c2c284d31b0113ee007919a89a756441dd8d7889371b1c00584990996126c2698e0b0776379a269c3c707823762265ce170782380224dc4e709f613dc86286a48933126467283c31c1512661e683c119b1002e27384ef099a1344a08916507661264008801906ae50248b8837b0936132c1e68cd519d2336c66f850d0726364c0058ce2899712646728e170726003406e845c893712640b6817508ae055424d8e2b1a1e387c6728dfb08ce0514532449b879a505c66d44998932379c1e68cd289330f1c1e48ce488d752447cf90710c0a159483043d78dee4aca189c07f02423cfa166c3150df6189213fcc711bdd093e05780b32079055e28b8039086e190207ec51308920f1c35194211031008e1de88491c09005628d8d2a8003000441680fd0002008c0d1801502ae226c467824f118a0bc417e88c310ce02640448e5e849f1bd444d8101014e49c44634157800203f44678157119a0bec46282ff10ce09fc463415785fe373a07ec001097e231a000c24f2a5e055c00080fd07e60f5a127c06701fa495c1278101059a23f442980a710e90b3e1e68ffa859b03f492b82cd1072572441d42cd81fa495c1278101031a1bb416684910e3a135a166c101014e4d14477424f81fa06940d082a924ae4704166824f0572234a166c27b055e093a140c2751db109fe3798101011640e2127c8dd055623f207ec15701fa213c429824f04fe209c40882cc84ff093c07e884f10a6055c0d2827f00ce047ca46883a84ff07ac127c0fd09da13d412793d500ce15b2127c1a11d1e209a07ec1a5034203f412788dd23820b1444b8811119621c2127c28102ae06940d0827f1e0e47041628811059e06941278845023e18dc77942cf911a249c44942cd834a1544419427f8502055c13f428181fa040405382810cfe197446d85cf0dd6063445288d485030bec17c868081fb0a040ab810101fa06cc18982cf059a0b1c44742cf81fa06941674313850209ec0ab846b06260234045849910be0bec400449985fa0be4177877688d7008c00a8edb05f2026a1ebc1a506733f4480c826b1e5d0a060ab827b04ff0a04033827e86270694186ce3f1cd209ac73c428185922aac166427f82ae03f414084f509da15b408080a702ae08b40d294690552047c668887504fd0b3e13e8fdb04e23c92140c101014e0c340d988d311b6062c16785cf05024c14790935b043a2272186c101014e223444a818b059e173c14093051e424d6c10e888481fb06940d080fc859f0adc1558888859b0694141cfed1e4e09ac7e6415780020a0c2eb84ff059a4604276864b0d5e18040ab83f3059e151c0f58c0f1ee220e447e88ef055e218a167c6f5295600042eb810109fe068c8c0815707e60c3481c808729063ec4167430d83420694a5589011e0e0c74429883b1316480a167c8a311610b361418001003a) (ReplayFast.packedGroup 6 0x3ba266cc7cf213d33563e981d299a71b7c3e98a6503a5334614986de9993160c348c6910a01293e0078a4e99834a4c33185009967130c50f479f8cb60abc3cf4ca599a236841c188a39d6e228ca1e8f76994713dc1094c97992e3d541c08f5c992f0e0c1be8f648d2b095c17586950a0118ae347862a94cb19943308500840f08b4080831b040e0b745324c958d521b7a646c68f190b41d4253458d8b1a1b7a63fc383265131e6134903298eb3c248404c739e8e3d3c1bf8f4898df44fc66b4c699ee63d6c1bf8f62988b568c11e4c198dbe0bac40086689803527c4c94bfb85ba0c025fbc2dd00fe34025f5c2dd03012f9635586b10dbd2f8e96f83f697c330641578c3a88e701642394b538b861a1c2804af798d228fa4a0c08f011a2502568c0811b4920362a0880c959706c46758801053221242804a659952060252dc1d320d2042c0c04a4f803641aa517cad1090e2b2a514c26f26fd24be0c890ce91ef16cc37b884f0d4e23da482c52b1209249e356883292370fc41fd4919a15251246ef4913808644ba488c1e52491241628490ee9203048408c883491ff048408c818091fb4c34189c07b062523ee41a809c91ef1f4c28048f5a0d20602467c0cd005522f646788bc91df3c4c35a48ed84de09cc79c48eb84de3cba474cca90e4d239e79c90b92059239693e8b1916360acc4ca48e392e225b4159897c91c3531c80b48dda0ea129246dd29f091d235e36186d30c092356101850091a70b7411548d18da2129a467c2751de523367d490049197145401a93e2918f4cac7f548c5a68e4f0a461c21f0af6156a45dc6e913291e862bd87a0916f020403e8826916b39c479782191f5522c6400825c913f227c4588e9304323f12458c21b043e398a457d0770641024e0378145005e024c8908002915b1a3c253413d8d1604f2455cf331da209a47ea46e989221ba2454c77708b9229609b802a91473adc13a8269207d228672181451d5d227e7238f67043a3c7a247c48f16b2121c5a9489d898612bc521489b826e04cc015447388e64ad2444c041022a046c41a88890136051c3f14897a8d652fa44ad23b22d25682449c319020e0602447c0af07f9223683f933091170b5c8bc4889800220d402090490135221608481229103145c9f6487d922e090a02bc05700a6060243cc0d90c523382439c5171a8521c601f85232a7d21be28991f08f7b113c3de917f09d521661dd885890db02d4410486b80fe0602433c2752a25218e9b98c7890bf0ed41d9858d094908d611a944290af2aac54a899505662a62005c00b21810b3600582cc90ab002c6dd453b801614ea189c00b0625214e00591288e83002c3a0484f8016244a426c00b2851212e00593569093002ca1948478016394200bc00b002d21160059288850b002c1424843801652e241fc00b2ab520f60058d709077002ca1848398016419a41bc00b259d20d600594788c4b002c3124833801655323bfc00b0efd20c60058eb0905b002c90e482b801637ca413c00b2205208e0058d8a903f002c6f5481180163bda400c00b2519034e00580d28fe7002c7e447e3801647623edc00b22e51f5e005881e8fa7002c8d247cf80163c323e5c00b1f2d1eee00590fe8f53002c8a3460980161822064c00b01911b7e00586de8303002c0c047a395ee2bca3bdc1911b7e048a3bbc00b0c4a469a3bac00b1b760dd22f7d3230bdd1d5e02781e924891d5601f852127751ba62438bea8db3121465245318a621f2a0abc60d02ad1b3e2438c008d8f13a42b746bf890e265234fc5131b3919fe278864e8caf087c1e58712899b147c266461788563b820f3c1e70a721ea2309c021042515c61c085708ba32f842578be481cf030c13280e68b7f086c13b457188ce133c9d9937c866f145c137833689c714e42b844d1806e47ba267c467226d13362c386b3044a16f2265c03126f1126628a826b29b9107e248848718e50cde9f69263066d101613691da87eb153c2a989ee87a3142401b834c8747374488043a1866e145c93193ec841b0af4691419f94b6121c530417f806a537a0bdc51323be4fb2006c18f090e1964374400b801a002c266817f0c260bec0b69509099605ec646417f801a002c26682f905fe1ae49fd84e30eaa05ee24395c682eb185c3f9416da91628ca006c17502da05ec3ab817b001a19fc00586d902fe1334268819f13fe27942e88a110996235c12081a7036234bc1e88c6e82f7003433f85bf041a05ec3bb420da4ae002c36c817f099a067c5328a4f146617446a98a11090e3a6c1208a2d03620acc99d876d0f8a3bb20b6c5bf074205ec3bb84cd00161afc32084d107ea05b4694820d0cae34c49f0940f22ca10c469c8d19198208745af420d899e13349f594032a5208320b6c3a100161b3c36384cd02d9003600586cf0d8e133434f87750c821afc3d183f5001a05b6a04877b1a5e1ad49f487a71a621014676400d899a002c3ba81750d3e1afc3d183f502da00341d1815527d6195c6948d311982503c2188d1927c22d7c10e8d3887eb0fd42558b63034e2b921facb5f034e2b821d1c4cd09a245940a984cf099a12641d1841f27ca0fd224cc00b099a4fa432b83f504d24e2430f8dad080a369a20fc00b099e13341d193e50cae126413a87ba801b1334005877502ea1a7c32086bf0b7e)))) (q (q (ReplayFast.packedGroup 6 0x154462f41cb8396414a90fca510aa2294a90ecf2f29ce3fca90dcf8503b63ca290cc7bd1e49485e6448ae10aa2321a908c4e52ae5483627b9394868b15ec1a252079da63cd41348fd6810b1424042834a9107041ca33401f8906007a21cc43911051d760b4875ca15f00048574839832220e2877d45924c9438629f90e0a00b1b0c8024d9f8446367a68cc1791a3122562a188948f7b00dc3de45bf8a2216fa2ccc4c10b31428e9aa90a28407139c1014405889e101248ac4f712293e6e0008f9a9f8b43bc6b946278c4e3f12902c039266d47de1c5920c97ef08945fb51f18722560a6b6c00100551f4e2d985ad000214022f6c1b10fa510ee21d92228ab71bc42f6421d843a35b2198c21f0ab50676198819ca3df3aac75f82191c7136d60d98db4a3cf478c5a1417f8a5a05fa8efc5b5000241847cf8544877f3fcc80383bf1ce1476e7948ffb043e39b28ecceab1daa087c71c4b6196ce121c5b0505d9e66539c7fb5051a0a241728eacec71e5209a47e74d8180023602106c20d183a0ad462751cdab5231228e5c07b00fe209a8e4cff71da23ccc4339026a3873ff479482751d8d1d2e8128ff71f5a1d2c73948879ffa3f3c7948f191d8d1d1e3a38886a34f00ec04d870d80221c3281fc61f207d46967a184550941466e2fb85ff068545ee62584c3146545ce37686e718a937466e881a1053d354e6a98572a2e345c48b982b91eb62ba28b9cac7057631228b8ca9d1eb62f728b2c22b2252085287fd0ff186528e67ad8a1b057628e28a3c01903a144a616b822a9e9b3d347709044984b0bd48bc845a97c32f841558c24a243189423c51198a46505a558caf315622b22881c2f5042943fe2488c489e1b3c340c050f981aa0602877cceb03b2346a3d4c7a9060943566ca83cb198d100e01081370805431e54e8aeb155e2af407f8ae89d6f042494f86d71d6d366e6cd88a28dc71b8c3198674a1830e0c7eb50b9a7ba30ec2468c349b8b1b6c6e25081821a11e26c0cf9f1b0141f625d8c4aa0d701fc10a415da6360572614cc290db3122c24886d894ab1dbc115415d82ba12ec25e8a54947712fc2608a3aa0cf12fc25c8c5096832d045ac82b916392cbe5ac8b4105662cba826cc150dbd3ef62d986f71f7a3c4c9494e139c263c72660ccc10dbd410e0848596917b037445e503f8c3a036a81cc5d9296140160d086cb14ca1f3a7e4c2bb1eb62d227e2c2db04b53ea66f782c8876702041d94f9780ae07427beceab03b63aea7bdcff71a923cca7bbc2db10793dd60d98b189ee720cc9c44f499e92122c2468b589eb70adc15e89949eab1bbc1924d298d9634a25bbcf551eb611fc5bb4f559eaa2dc27b8c89325ba4702785cf0b06150d1628783450b493db65328544860f41a41834f67879a3a127a7d47f1e9d3d960d881cf0fa733ac3e94f638d7e2c927adc48d1eab121c5b54f4fa8a23e7a7a4cb5109222dc279fd1e3163522a618c88a904ff09fc7834f3ba85e410a791cadd0986278a78fd075094523460b988d093d712b426089ea837706ec0dc4f0da0ea55f277bc0211b4929760d9921086bf29741af4ee99dd2279425c89e69dd312f4a384edb88c630a2324c8330c913b6662d848718c138561c18e149d6f20fc97885009c6f00dc71b4e598cc61512721ce591c853ace2ec8e5c9cfb3f747f08fcd1fca09247934dc59cfa00ac0698dc49d6339e4757cf3904323eca72ace551c7d3a4e7978ff320263b347f18e672ad53a3e7ff8ff306fa404a733cf2f1f0e07647f14aab862e060242bcaab10ad398e7368f2904323e9a533c4ab14cd39469238f109c8f086c10f8e66860f226c1834e4184e232f2085c10d0216381a71acca9005603240914e2b8b1e083a56fcac715be4c2c5454e238a460d5a70fce4f043a3c8a70cd4ab158d385e6638d95043e346a174c3190226199c0c082e90dbd384e8588dee90af215c4ca82bd2b35384663184c31479383ea608ffa9c1735546ca821b1a35381e29a86689c0b516c3b34df1842e4e5c6f84e018b5a16cc7898ce49bf71aac2c185c29be731745d38c33245a30ba6f8cd552626331a6f6c5090a0a3fea6f5cfa51fd608747354de7806e3aaa6edc51129c937668f18c329ba329941514dcf832a38ba6e1ca6524a136ee0bb904c906f0c6c0318121122e20da6dcc1770b4e09026d6c03b00d136a603f92849b4f4bcc8734da187fe4c526cfc2d704b613dc6904d9d84120b5c6c9ca65054d362e1f890cf2b050e8e22783a29b0f064c7174d818b2614026bcc41308ed35c640f9154999333243d4828f05d5354e8e293408cf31bac33c4d4f8a26145ca408f7c9a87146c419864a9a7b01e41f84d399066189422f4d358a325514a9086b10d5620ea605cc0b11b134c6ad791089a5f14dc97847a9862e1b7c348c7a90d2134b636b817908f534a62c9907e97d72fac4224d258776381a691c3bb1bd933fe2c78cfe9a33034445846978d2e4da2689c6f70c01194628f884f0ca1343e28f8d170b79341e41992f69a0b052c41a9119109533fe16f820e99f330f45ed8633187533de3608f6c921f20cc32784e50cd11e8e48787a299eb015c0e648318fa620c2676c85f1d0d33a62d686f70b661aac672ca650dbd338e18d823d21ba014c66a4cdf80a6074a527c019149d336e7a98f3b04da3aba63ccf5118f2) (ReplayFast.packedGroup 6 0x31344608ca6a6b328fc2618c6ca2ef06c40e68ceb26b245daa18c91721b950be7708f2ea853464c36b941aa84701f46d24dd99db23762173c28d051e0b9c1a18180a21b3da4886541598e20734a58805307e1495685a913f08b51b9e37686e70de232e2861c0af21853bde1f780af197d2b8e2438ae28a8b1b142a242d585aa0b2272cd4f127bd2a361b68e58883b10748d08ef727f9271e2e785cd151903ae2e780ea9383503c23c49a5934a271ca9d89c0a3a3207c8e84ca193262f7c5c78c0503165052173c18105ce4d3a64fcca10c66313c65689c91182327a843c9370a2a142c8434ca198a232bc65088c113950a8612c884d04b631a41f182a0a1fb006c67d5083a1fa37227e4cc09095e300a434c869210611247e4508390d249548415421895612ec608541da1ee0b22a0dc10908f234ce3618d32a82b173c79054138aa217aaa08c55122a541f625c907ca1af478c5644d338d961b4c6604bd597aa2e3c5508c05132606cc3788d3294af022c05c44f9946a297c4a284f914ad214686b8850a81f1b2c36986d7198138566bb8e151b194c662c2957c95572aac12e511186360fec78690da9f9310cc83d4f0d8b0a0f747864c55976a26dc6138c89190e38cc5704c2b9f924c62610d1110b4904f60e785ed0d1a04f2558c4e509de13c46b18dc2827b06c467581cf039a33d42f68019003604f2496c92d0c052156558885505720aac6154c1d98423152558c855183a0abc627420d841a2ac2496c92d07ed50266198c6105722f9aa03c0191a01500e9a59144a7f7451442b53a7a7f626f29b4d3a714ed21564ca8bdf05662f521d1c0c307451dd642a81810eea02bc0154c5b984630cc1598c6097c329948a2479d90ae35ca00fcc3318b226ac6308c5b003e2f9a26dc79d09b52f4e5f08bd290d701ec4354bd3932a2f4c1598bda95472c7c5b382b916850ad65519369132a0ad458c53ffa85a2faa74cc0cd10791f563ea8e98998b13bc66253fb8112294a4a0c3c91cd51f564a087d4a7ef56541bb8019016632fc3a153f1982a44b29f6cfdd1e4e247438953eb9f3e18129f4c01b016e31a29b0d36113ca02244ac4d3d80e634f29f1c57d220944468888348a7c301f40c049df924e1a9c29d87d293b327640f889dea7bb0f241e38e82a7ab1a3418053cd93f6022c4b853c98c8a191c2805121906a026a697c89310ad325e64b8fdc939b34bc280907f2241270e4e689c2a6f317640e5489191224092828c5d921452b169bc8ac515360ae456d405580aa56524e6c48d08fe2732367c995091a1b3a822d0512089154e2a98b809eaf3d5c54053bb8cde465a9dbd3b7011e02344a253b7949602244db53b38a3a0d6a806c3bb20194e9e4ab808913c54e962f68f9686e342c41b8539598d20972579d25315e54e2e4f784c115d14dfe0229536840f081c18451a58d164692978c1091bde4bc40e94aa3950629c41578a6e8d7f1afc55153799eb630ec15d8bda9f933d6c7e48b1aa6e74bcc180536985760ab459d46cf8d9e26521b9c81f0a010dc678e837106e614fc1525361811e023449c463d8bc618f2321c6b30b8518f605a824289bb190c26e863ca6bf09c4799535d81821c1a9acc14900ad3da687b8ab508ea11dc2a08f68a6af16742f552218b9e48829aac2671e494d3e634825ea1f74d6487d533f893a1172533c4bd0976299a744c43d08823a22777ceef08623c0a61ccc3d095e30e22b0c4670ac14cde335817ea66b1ab43538ce49e331bf44244e519ca23e3a34acf19202504ce0998694a64705440a58180a6434c2c98dd245132947ae27291eaa1f3097c150883c992f3b847934c6981a243e255dc6cb1ba92ab65568abb15b52fbe64b8c6896b32fbc2618a1c96af29dc5ac855116ad4aae955822aa62f478c54c53138be245e2555c0d501a22aac12d530d9da2409c13a8f32a61723b47938ec504ea3fb25f6c99526162a6c2a88beca6171554a995223a446532c573854f15d14c062c483b6a5ff4a3497dcf111e5601240e04e779e563cc46a68f24838314b40e042cf9cee0b3c7364e77878e0f2473b52f58b563a1a979c2d71f614b8e7f38fdd25c31114762458d9e4e3b141348fcc8b1316242c65259842e4962913d227006e00cc71c52d59a2e523a476c8ed1d564b3e1388ed691d723ac76652b9a06a40da45ec8bd1e694ad67f98f2f2032219c76652b383b63e42955c1ff06094a861c19014a53b033498b529b87d60fa498a816902ee1dba94cd12904bd4a4e766827520314a360ed8ebb04d23e02945cf330e263fda944c275270d22f676982752055221e8c48887066b22f419a5285a4da445a923ce710786401a7cad2472029347e01c8d1e9caf395c1e68f94a5031304523527d87b24edc87a4ce58632339293cd1a1236549c67fb8e7307964092937d213233a436a912c039244949b698a85aa9c7712f425d8a469c6f00cc71b4d1f806200d471d4887910e35241a68f391a3e3c9278ccecd1e5e40647e884471e314996766844d2031498ea838f36a4bb248c55a839aa4b3445c7d846c789e21b1a92ac431214d494ea9e843f08923fda923cf871ffe3f442b89010a43737c45f24ea7aa2e3a9a534d21b1ff10fd61fa8a690aaa27b2922c90b295a3fa43358feca45f357c1f752279cda00bc7635225806638fa911cad518c2)) (q (ReplayFast.packedGroup 6 0xb2449a811f00be018c015813705d60a2c12991df07164ad2a0fc001284249cc2eb8195062a33dc08c805f00c617bc83a941f190950862fa85fd0b5e16d40009421060a0b245329143a28617baa10c11f284126fe26184c1137d5086a0c85fd0bea0c5417682c3109a085c1bd9498a83f508c0c053e185f61acc1e14c53928612fc4a445458d861512608c6b9095a314a269c4d328ba12b460853c7909e4bda30dc51f23f617e42f9861b278e350a427c61b0a3e17f42fa884f278f33949e353db897e13044f850f3831643ca706c4a511ba12840408e0d076929ae97784c114d54e5e5658dc28f9703b43e5527da36e20528e5d1cb207948be9178bf309762ff2917c4b9097e30228d1c07d245d28de2568a369f93142c68e4f77a8423f227acd06901b5380618c8e0091ef16b447b48159ac2205270bc38f24f92a363608f768267009c099405380a63d621b5c66306d5177e2ef8a8c9be337c470b42038002080a2c5c58b27c1233e0d288ce98330c5c60c4a5b8342296a487c6c3121d002e18b800a9a531b4c6944e018dee38026cec1a31b3923f69cb88fc91ef068447b49198a42246244bc37b112d2b2e0d28aca9eef1b347bb4a6794ce4f6a7aec7e709b90da67ae84e9234503e61b489a481e303e4078802a82af055c797541593f6282478a893aa81f022c4bc4f119e223e429fec089163d4f9e046893ea08f411c88b53d3a7a64d3a9f0c23728594c6698c93e1197d4f5e08c806311f54d0e1b390daa66f245c99ad03521b942be48b90ae8f9706c467587caa143018c02f802a9ac31b0ca074d4b9f4a39ac7f68fdd1ac201b41e480331a95416e1c683f0a0b3416482d866f0ce242824e0d081021a270223acc6904b10dae1b58474944b2894a0f52a1a8b22ba25fac48717e9289625684c114491bfe37f9010917f013c0724755a68622fc226902687871d5408f83db27f20e5ca0c805f06f60b249508d3b078607447b052a187b6148401f835b27f250641cb811f042e0bd422e91790d290e1e1c383fea53b27bc24389e8a4472ad486d94148eab1d541ed5111a8320f6a843d0c31abe1d0a2ddd2dd02a90f0e29085bb0b0e529c18c823d05260f0a7b0cf6120253c4675d82751e213d8676690191e5e40547c38275266d3c668bc845c8d2b567c34a43c39e3216ea049c3c301253d769f3813128793d6611981cc923707148294387870e246a0ead05303a9327e80c843320210f6e1ed81eb193e0bec7464c9f80020f6c28c81eb193e3d641648dc7266a47b264fc3db03d61464a8c8c9f06f60ffc7474c9f993e047c10b83ff2569327e1ed811f193d35ee6758d7b099e362264fc21707324ad21edcc9f07b53286a2082c88b730c6416443db87b650bc2dc8ca09ca733842788cfa9943047ca6294fd08c6514c62c4af1a9fa17948e4945f24464a8c5784c9f8b724b5249bc14f02921f8a2f2d087126e3d842838f5c8b0306343bc44f983ca39721f1c00100560c4c11d43db89f2160436d86cd0da60004a1785b91a764834a478c9f0bca244408f81190242017c031929f08c60e6c1ed83e327fa0604834835e993f50bc1cd806300be048408c8001222101260248f2a95e3134475542db851e0b6c36f49a5a1860fba27cc5b9241a0dec10b811f25ee13e418a82c306520bb4426949889f316e4906837b1a76047c08c812100be019c031822525ee50bc1cd8001042e0aa416494a3047a53f48e492a125ba224c27c929d21860fea27cc217241a4bdca7e91c92542462418c82290002165465091c3117a485c9eb825105e6430c27c8af1134a327c0458e52a7af0004182825f027e03040108707016e3c349eb54a399f65266a7e9498a93b3fcc2798f2ea9370c5c12c5499a5424722a4ac051071e543a4e0c6c3138150be02885b9285e525497b91eb0c9a4d941bb5495a91a085c48a9498a85f16e496a837b023e523410b92b4a5430cd495089950cd63ff49518f38a5433fe4769902b0d3e3f5a650d4fd1941488e7fc8ffd1e524cdc7634df787060df46fb4dd99aee36341c18d908b7316e41bd83ff122b404c9508ff28b7308a42dc92230da6526c15482fb253e0ffc6268dd88b73000491186db293616e41cd83fb07c6178c2ef8d5f023e0464033812105f6018c02f818120ea41a448892230da60d7c48a82d4a447525410b83ff20263fcc80a811f1d9a1114a17922304523132a4ac0012929526ea4d83ff202a0ffc7f98051042e404c21e942f00d2488c01d8c4ca85f075ca17549b871e085c3599499823e4ad2a4ac5b10b720bec35586b119ca524603382c8a91b0e3c1ff54839332372a653c45928f210924ccd213194e42c4272899895e32a3c57889e712ba2b242e781851e41055e80c8ff302ae404283fd07f253d4a6e9e1929aa8ff0da481e5479a932118aa38cd771dc2346aa36d047278551aeade89ee8477245c11d54679606130c4f75461994e31c2a2fcf1125463e12a2cc9ef011625928b4d1690481515e9098d5921b55156744901b08623fdaa29c4bf18d9320e64484871905514604a80970055510e7fb8ee11e6545ee1458df8947728ec8bd4a43895a1304521544194ca0b52a1ed1a327ce13c44565433a3c62f7a7facf390e263ff2653d21321623e6ca92823a993b3cbc3898ff2989b53fc73849c588523fd2460cc9d138a) (q (ReplayFast.packedGroup 6 0xfc41a1c08119460d0a786d4ab159118c631890991655353e6a7916c992b1abc64a4e498b3a27c2487c90f0dbd0d662918358876b02041da4ca3893e0eda33fc4e50cfd0b8e03f82e319464d3a6f9d2e528ad32ce6f98b4c8c470b0c8e091450c463dc25fecbfd097e3c325feccb317f92d5e1e384f294ef247464b429f853e0a8c2a09248804b35f473d8025277639222a9ca7716ae50ec2a94f6da6663faa0acc9f313ae27f4505815913ed3d6651e84b118b938661ed822a95c72ba45718e189dcf32a481e81229d033b9c0a28e8092074d1c4814e8d8a0e3a327a6cddb1e6e141479a4f0d898228aa752c6bf262d1a4e9a3919d04261a4c2504d65a25235948b24e47950629fc24394f294ef2a0ca1d8a769c3f3a9470f8e471d493a36335863a91673ccc7ea88b31da1383619a88ba946f148c9cd416d82da130451b47bd9ff640b47ec87bd1da9380e7fd8cbd1e6d36de4ac89630b36259a6d3c11f08c51dde3bb8f4108492fd65fa89949a1f235c94f4cf7a5ea3ec266fc1210232332601d912084af3fcc12b9012997f23cc794850b1ff131be80191371f19307ea7c8f3498230084209908097ab37bc6374b7380ce0a8259acf1105a222f251cc5b30b5a3db470049c3866a16c247ed211047e51243348be484db38e473c826d1cd122c6833907d18811ae635c84bf18211ca6000802b1eb202622dcd49b116116c62d88f291d8e36bc7e745b1997a16c479c43b9a01e125c81042cda42a337c11e42a185421acc1dc42a1859a094c75383b905421a6c08f837b20323fcc7979013202a3b3433592932a010ee65ea82cd859a094c359835f8a3e33bc32542cd85420dec16685f31d660bae08f8f60859b094c17585ad0dee0a8400086070ac64194090811f00be018c1dc87d31c02448c23182c9059a38341af42eb85d6094c000806300be0c1c693830305921ca428c85f90be616e2394c2eb0232094c1858303108e0b241508729138623f416b82331b4d270e150800104a6349c175830320620b2408f837b19ee380a175c253062a0c9c9eb82a105860464193811f05d525de59a8b7116e62c8c07f8b3e926b522430342eba4ba018c02f86fb062a094c1bd8cef05d604fc177825b12ee0e44a7e860711e224d24bbc25319de096c1bd839b0a3236dca7e8935926a398c8f79189066a134249ac3352a090bae1298cef1a4e0004184903105d644fca3b82d7272a460c2019347016e32fc2eb958918310bae6938309206233bc49a8567183e0e6c39488f12912464c175846327a124d66db8133080600aa427cb7723911dee05380ab12ed16e66db8cc885431dec35982a10592041c18c85b90ef6047c231806300be0484129800107f60ee43558f0d224632141af45b98ef617d41508001059216e4674477b823e0a8412980010242017c03183b922460c2a36ec8a3262d0ee6090808703724f5a150c25300020a8435992f71a2e213c68742a186520c9c18a82c30ef63a3417e82f10d56047c129925323a2027c2318a390da604643e788b911e224d412c82a125da0084116921307721b744e187a29d1b094c3bd85c0938739540cf89c301122dda3bdc2c304a60ca41938315000217d42fd8e8d05fa16b42d982f10d56027c660884d0ef64d8c93a811f126b118c49a87a311460f4c5374e8d823e094c19383150002017c03193d72246118c0ae4bd584a6170251cc5950ef6213419a8bd48ef70c6c6718c4517ee208a2d8ccbd24323aaa12bc4451d99094e033825304ae1dec2db82fb0b621ac43558519000251348e88ce50f391dee12b839107320e5c28c8253042e0dec0008e8d0b5e158c2fc85f31b9e41fc3bd8af310ae28e43d18fe695e74e5c5f04a39884e215c7a6477b800214047e288011b86248c733425784a608a4112825715e60bfc35982f5263628e490983fb20b234ec3bd8ae89473000451c930b1a96427a8a1ce6b1e4e3e947f081fd1fb92bce8a18af304ae094c96a905923232c0c25f8ae8a287094c5798d3ba02a3cbc0ef8fe295e734ec1ca825704a608a496a8a39248a065c5794d3b80be094c84f8257044a34ea6a5d24915624d8a69dcd3b07f6484c0e84a39a48a4e2a3bdd24528b239c212bc253045216dc12b8a390ef603d43264a3984ae064402f82f30b5e16d412980011a96041c51c8be09a97095c129822504520be409f821710ae1dec07a874f1a9528e6091801715624922452c177002d095e2db8253044a00046e7830500be018c51c918104ae22948c84a3984a6450c2db8a3920b2519a8dac8571fc528e611482530b6e373c8a1920d1fc645c48da8a38a41b49144ea84bf1379450e2db82531b9e0c1418b85af0b6a08a400085fd0bea48349e3914314ca215c92292a11cd5450e8a18304a78f0c1484f9005228548362fa85fd1a0d29ae9778a6b1935444625285ee84a7094c1148695823e477a30dc0012221094e12986951d1a094c34a80010b5e186c1298695023e05741cb8462a3bf00040c8911084a7047c34a825303220004114911180c6017c8914cf785163d8234ac5b727c1094e12992d504a61a5249ad503066a1b3a34ad11107860b0c1768217241a047c12d869484a7094c8c0861d000216bc49a806319ee38342f749b9890e26e249ac2530b5e00049e34253844a085c1bd800128421ca467b941f060a) (ReplayFast.packedGroup 6 0x16ec0fb825e93f730ac590899512d63a8c58d48ef89de139c95888ee93e734844f949f9a84a0f1c1e08eea938753f44e149f7807620b24f9cda902a92326464834c93af0cd490989659646264c5c78c03180a04a45ec496180624eac91b495f9e7a162c36f495ba71e4a5413b49578df64792387d40f16bd04de290813716e61c3a49dc03d024504de09b870f81aa0ffa09bc0d5026e0feca4694570e1e147c28c92448e1f04dc06a83fb0636147c05a870f0a4213b4929893b007a209c02f90749277118c53084c11911249e2138926826f03542e085950a32147c29080d50e1e04dc49d86b1237924ee92992451792313c6568e6514c104de28f852101aa0fec276845908c624ec18b803d0eba046c02f813692771c3c35891bd0601249e8d088688e1f0354290870f11bf2dcc1ff485d8da6570c1f8470f8a3e14643878521248a494c8fa8b708e1f217428f851901aa0bdc1fd85210b2a5234922925324de4c8407a89c9195a30c45e481f183e21c3a42ec0d50b8104de41381371c6915262a492251cd9035628c80d50b66148428f885d248a494c65884bf191121de08a883890bb217407a80d50b66373c185485d8a32035428f932087470c246c3830281ab047c28f852108c6035428f85210b6653f419a8c09097e2fca06ac5190a3e14842fa85fd16e60e8c0f284e909ca217412e825b0042006c06a831702420b9c31382d72306306405b83e117a9217628c851f0a4217d42fe8b73058a0e8e2f384e910ba0e8c908825d04be0b6e18c82da8747047c3ac85e7244e53f419a85490746218643b8b1c874753144308ccf1ff240ac7eb8ed329c60e8a43bcbe7011a263a430c5551329152673a8e6d1ce60e0c2a4485d8242047c3ac885d29fa0cd4537894f153a02347348e751c72410471f485d8dc6047c2748503244e53f442e94c51bb2449c1f082e785ce2aaa42eca9b166a35448e146e389d2139487e8ce086e71bdc28d86a70b5a17cc49383728b9744fc9a392ec8b934b7ca3a44a1872a4e02156c38f2475090e9a78f4104bd05660ac82ad140505664fa84a11416090c0ac89fb11be28242e485510a9e21dc4eb45c985723fa2250ca0b02b227ec46f8a090de624ec0c5886110ba151c4fa82b9227652d44ab86bd0b92172c3c08783100a1fac37186750bd62834316862f0a1a16548928f4312b5090e505893b02b227ec46f8a0905521bcc12184a11dbe28144fe8a0102120d9c2cb89ff12b712b450349578d8605644fd88df14121bcc49d824309423b7c50289fd2596280246fc93b02b227ec0c586f5248224ec8c780bd014a280450584a1048627f4ac58a0490ef019c4fe4243890e090a250c49104850ab6121848d1415090e2508a09055a090cae589fa855b27dc43b89d713ea0ab48f189fb02b3282c0ac89fe90ef1284504925720cd090e8f1824314151e7e18d86f70dbe204478981c72aa5128650585e7094227ec121941489431e7caf184a08f3f128434d8a0b1276063475c87c90f0e1f0c3f5886110ba275c93494130aa227eca5e867302b217242e5850d224a18bc4fa44a1941624ec0c68eb90f921e1c506879f13ee27d431988df13f6128416089d70aa219ca250c93b031a3ae43e1811109411e7e5068a0b127606343cf89f4894342fc4f94243857227d20acc95b0486282437d893b032a257c25c84ad1406281c345887702b21764671895705e246747b784a1090e103c5024877895a281c25c8a030486282449d818d0dda4b14502848712ae135a0acc9f313ea24ec0c689d70dda27dc09e8159036625845028487250621da4b0c9f713ea027c9b2840f236e4d1c3e989f904b6091c72b4243927606344af89d70aa212fc50689f5097212b415d8a03140e461c3458a05081e4b1485e9347094a12847b489f70da605c48ce8753048627ca4afcc0f0df2256e25f8a0c92af1efc3b987c10ed227d417889f924ae373cae589d7055227dca3992e926a6281450384b9036206cc3458a0313e6103c94884a492a31bc457f438d871a4772309cfb125e6184c12c494d960a3dd453743a580660e9493f48c99a3e38da3f8d44511911eae46487f126111dae7ee84f31e4d0e7660588e0845f3f747938fed089213ca05cc5c5017102ae4b280ab12be180c9a5929f045e0e741cfd4950ecd0e764aa838f2406255a117c2a91b9e08bc4aa40ab88ca24a43b589670dee02ac30091e512aa175c4a68eed12b61efc3d5928f12b20e741cf8961279e130449c476b897e2562117c2b9129d02ae3b38dcf055217644a685d712b602ac17d95cb05e2253c4a5895112a607c4a39876b045d44d600c80112269273608489cca5eb112c1e383a0a5ab1b7c147884ca54315ac6145237806206aa90cc1a31952084c1088917108d4846009801b00d148362fa8fbc960f2c1c596802912d947be02580b6a1f70db423d48b39f1622cc81145499cf238fc73a8e6d1ce619ac2a480849eaf015c4064cd1a1f63d5a2f1d2df0bc633428e8d2a31e6946fe20785eea2db1bb48b6458f8b1e08428b6c6f11701426635e9376a10314841ed507d99fe23c436f5067a95627ea64cce451936167464c452f8a0a14ba29fc46f0a7e18843345065a092048a82ccc051812166c5f950218a2248dc713500f870647521bbc53b06ed0de6783934106f13dc68df86789947)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdec1fb83092b960c5492b8dcf032a1804115955f0b4e51b496f906b042a01ec6c545a786f6557ca1383f70b4e14e48698a0b00a6488c55a886b0f3212748868ca293570edc8d183b0851340647978ff31fc609c41d041878b0e089414493fe80db019c0c3806d1d4d061e12989ab18660bfc51e85b718be16540c394f51cca1aec2e68ba705ea315c617921303de48ca653c05524e5303e02a8606935726ac17d82f91c2126ae5a689ab18c633bc6078ad517ce069c8c08f390c663182607c9ab24ae17024d5c9ab0df20bf451e809f181e2f9c5a695e515a930c60c89122981714849e04721817a1c840b14b538dda1bd461d4b2fa6ce02ea50ec98f011228724e6c42724f12716881822a874b55a49524349805e0d243ca872b074a002407147a18b8208fc0fb8d09013d0f1683c908480df0f140378e270f4215ec1e2821f12c212dc810495f84c63f6a3e9c4bf250111ce03384730b664e6a3cec1ed0bda51a2239c473023e48e2239c6ab0f3a17d403385b30b5a1bdc02a800103da06c42f68ceb0fa64f2431284728f3b1bdc02a879d11a3181c2eb88968f3b1e740338fe30b661bdc2db8055000241c43228c4d18c252cc3ea82fd281122261e98c1f0cd63ac23cec0671aea48e42db80f5013d18ae32f862a8db709d41d040a382b21304051443782e205a40aa4431878e40321ddc3bb138a3fda1ddc431087a406a1c3c0fd111105ce6cb84371b1103f6043838704c235dc0b986c91a3600e46cb8d6f089209ac30783a101fa0eec6ca957f1afd1b2608f8fc4870f054c36486db02fa4e341c38d848d931b243ce811f19d606c40f6479da7961e72364c11f0db61b2446880550c0a36340208c0b073234b47e294cc91a323449cc81d702e61b6c36480411862382c30290c51aee346c6a7890d0e6a02743ef807912bd23460eb8c31042e05cc36d86c90c0a43146bb8d1b1a9e243439a87df11a2257e2f38d7f1b823652468c153123d05ce0b9879d063242d467581b10dae0c5416a417391a20c6485a8172924f4aec5b94173a73205cc18a81531e1523460eb821700ce0d646bb8d1b11a2109c49384f31b1a0e0c4af8e151bee349403c8e1692bf085c03383591aee346c0eb88d1084e13cc6c6892706fa11540bc86d708f203d48f8956f1a45234608f8ceb036207b402e800100ce1b6c0be86d711a2257cab483ef017e27324afcd8d0dae257a468cd8d00ba2d4c4688b2f1c3a0ff48a88cd725412d4e000891f01da4232597c6db02fa1b5c46883f11c3a27368c991f092bf454494f8c2886b3115c1ac4927884e115ca3846838be249ec91f424b8d06092c961490383922f82074c03701d245fc1a6489f846e08aa3f9c44b087a3b423ddc07b12bd0e6e1f3839a8f3f0e547b0465d895a1972334c06f2721192600087f287d701ec8f743e987d2162c1f5437f9c3e227c1bf85e88c43161c435821285cf2004173449b8b0a126a305ca9d097e2aa22fcc6c3051e16e226ac60d09a9176e37684910c1512a60bb846b807623ea0e3c31b0b5a16cc00085f50f3e34cc97292df1be649bc0e3813b05ee1f4c17886211205055e87a94be80ab01b40f5806d186217ec2fc85f30a32000402a85af08d61894a0d815688e711648a0845c82af17e42fd806d0002015423585f3186218944198de508b24a848094055939a01b42b2856b186217ec2fc85f30a3200045a989270f7611cc33480550c4a20044198cef0d363794747833902ad11ce61880010a3201b42b289270f7627342b585fb1a66161c23992571bca248c6568e8f165e3f8a239cc31000214640368565124e1eec69985f90be63ef45a989cd0ad617ec239853f1bca454402887430952176c0528169194e192443494af10f63d24ad98c59191207d482493b72605329e61885f90be6341c22c4b5380da15942b58c310bf617e42f98519000216145a9919d222e40c466092e525092d4e28c806d0ad630c42f985f9000215942c285010c4a20cc5a985fb124e170c6608ca72296382404f92a107a621a474e8b5e994f4fdc77b93de96a7450422e9242939b2d4c4e680010be601b42b28e010ad630c42fd8519124e170c3dd85850b0e199c02a86670ad6329c14c8de5195a123c8094cad916a3a3c95f8e92994f07a48e04b53939a01b42b285f90be6146400085af15e52736162806d80da27346e78b530bf646d25a9c06d0ac6094c61885fb0bf217cc28c800119d22d4c1cb839100be373c57981070b0a0c2caeb8017032234141df91711fc52d4e03689cd872e2dca493c58316a501b64e689271bca16dc10b85fb044a08a47388f2f1fe63eac28b806d189a318c26183a4939b30c449385af1bca17ec2fc85f30a32000474789cd23e1313e4d98487135d249e2fd85192abe170c6188c4f0be600048e385370d0e1b2c34583731bca17e42e1800124221c343ac8eb726020efc90d8ca7124e2d7a627c5f90a32207c2b9479d862a0c643ce4c318bf6361260cd10104e63d743c8486f889e21ba28ec51d2b0d302e1c8920a97b307646614b3583d22bfe0278dac8f8f00ec887870d0f8e20b2506c6c30df60b52505c0572a9d0b36277858705991d463a8892494133b9481782691e95281e82d8742940b03b48654a039e960ef47a84a01a422097a04bc097012a23a24ffc0010026006c0fb912293fb) (ReplayFast.packedGroup 6 0x7948b38ec91d9a14ac19e88870a8e18b47558039240a02143ca87910bce1cec3dc8dab1d8a3b442498ecf07fe2dcc76a846b042e305c43c8334910f19ac768446b9da6013c2358ec71e8a3b32235ceab1dae165419e8039240a1e543c8873b0f7236ac7628ed10cd611ac71c91d90796221c8b3887913ea3b22235d2051dae00e43ca873b1b563b14090811919e611aa4fac4931d9d1eee1e0900a885f1ce401a8275085d01be288806e82fb05f43dd49df8a1e3702311c6d71ead181e0ca862281f3004c608401d803a03e227fc4ff0c0d163e2c78c068bf31b4c2fc4103820628124a6c66321f524ce05795428da31b4454648518b6a4202411c1d309e20684272933503991b6610b93728d4b143c610462ba4363ec207cc00f01f1182e000933689eb13d4558460789e218aa2e9c6f713bd169e7448eee8b0321441b145498c0e015430244039baa26c21cfc6f712590e762eb83f6871303d447440d5aa3a000437b86b50c8a1a9204cc0d50132180c1c483950ece175c927438981aa02643b38dcf0232047c1c495cb24ae40e42eb934b0df647940ca8315073e15241ce907d1f622ddca818402873b065404c80d50df647943b385d71b9e04641ce8549862a15221cfc7670bae1bec8f28315073e152641a803b23de4c8c04d439f884e180c3b3949520724d2c37d91e505520c542f3839d20fa53149138fb11b4e18b41cf80ab14fe1604541439f9ebe3ec45348e552a060d2c3c787df073e15240d98b15090e2c422a4cb3b090e2cda1cfcf7f1f1e0f2c6d8439d85da29521c9c48715662be407f8abe8713035404c934b253e035404c839f0c0502661c482f90726026418a81950313042466440999b9e02642a4838905f2151c1548995073a06242618a22831326548c38189031a24fa1ceca2b132e30340c2918687270e2417c82ed0a92026406a86fb072617dc1ce85a716b10e761cc839381aa1bec30285d322660e246e7831504560c4c47c438981aa495c37d8dcf032a0c541c48393073a18143e38fb1023223c21ced25707260c543e385f71b9e035492b8393284e0e24aaf86fb2b96065418a8fb11b52083c16f86df1c0e042486793ff016a0fda0ccc7950e461cec7928fd9033239a21c9c0d50df60e641c48393073a18121c9c0d5073224ca1c4c549013203546e786fb062a2cac30584bb16460e2449985d90726350c6d343898c1602642a48b2b09760dec06a92572b96434c4a6945f1f160e4c1c48d0f1ec5182e04c89952b962c644b592570c1629ba2a4c09905f60bf42a48621a89e27d2305c8251639152617d80d524ae1bec18a85490d52146c40f857307321814899839d8ba60e722a4cdcf05f60bc417e80d524ae1bec0ca85492abe188417882fd062a17dc305820f841e084c6dc886a8a930bec17882fd01aa1bec2a483930c41152606a8dcf05f60bc417e80990df6369c2a486218c0a44cca2d860b813e3ec22a4c3f3013e4ca44738cf723b6110c5f940999b9e047c04c440394f212e453e40b78366091c7c040999b9e02dc17d82f105fa035492b86fb2b960c5400084030d52146c9c9881f0ae60e64302913311ae174ca2d8f9f279218748c9806311562ddc7d889010131100e05b86fb05e2572c18a819501aa100c2fb884d0669100e302913321d62e6419a42cd819e335a05bcdcf023e0c5437d82cd0bee495cae58dcf032a152442686270b720b9c40082d70806006c67180b707e648422a4c3150df60b342fb8d4306690b3692b95cb1b9e047c1669427242247ec12e8da2859b035446b86fb21d6454494f8de51b9e046408f8195062a159c031805f23160dec87591330c0a369c166890110d608ac7d8884e859b00048f78dc48543011422991f281ab015430582a11b9e495c37d95cb032a0c542f386d90c0e341c56d811f0232506490885b9066a265441187c729fa152431082ef01aa061c9b18a0b0aaa287458e40d581aa0b32310c5e7283253f42a480d50612188409f8a9b059b0b342e14a9ba9fa4d8c4598a0b0aaa19ac7578af09417307c4a68f8c9047373cae592570c161b6415086fb0c0e0c54683811f15b648442dc833505da0be4505460b8542495c37d95cb1b9e0c5441185fb0db2341c3058adb155a2a6a56dd41916e52ab656d8add155a18cc17782ed013e4da473c460b8c160a8418a86fb104617ec36c8d071b9e495cae5837b0f322e9e90885b88c17208c2fd86d924ae182a411cca70543373c92b85f310461b64150825327f2572c92b85f310461b646e782a105da094c55685d70bea17540ab4aad955a2a6a150c5f50ba617cc37d85c30a42147c15088d115362b6c56e86332031208eae59257207217d4a7d46d9a4ae1becae581950d5616dc2d682fd05e24f64411813d24ea1b642fa94fb116a30bc73846d985e21aac37d86b30b66373c18a860725aa1b645d34c57a6c230be0ac93c512952e9e92b8dcf023e505c23183350eaa2a8236cc6fb0b661aac00085ad062a3304303925705fa572c0ca85b705e2208c09e86b31b9e047ca0b950308c60a8436c8eda9047495c37d95cb032a0c542ec8ce32aa636a44114a0b8612282c1298b5894170c2412993f924ae1c346e7811f132a08a411285b5042e155448a8a0b1c2e51845348ed329c640ac9dc8f3494170c2412993f929891e6608f83348b4f)) (q (ReplayFast.packedGroup 6 0x1b7c4198203033e050408f864d0c96140c2918a6908b60bac18592fd0586050c29f94c485d7001c0b8813f02aa00ec3e3891706f64d72101c00711e209045f541c1807e124c25084511ced050e96f8143036b02641fd94fa833f05042209502828701240da8e55028200bc11681d7213e540c08c811f05920b5413d8f0726821b0c3698661230245a430081432146018c01f8a69197e11141a5878b0e7a067c81d920723a1067e0eb92ff17d9050e0eb8049036a427c16a86d3149e0b247838119268245a4330827b1caa0504017822d2a06047c06081431b3a140c2918a69088a0d2c8dc878b240e4a3439e92fa828703040098e550282427ca81811f0002050c618814508820c040cf8203279106d6003909f0242187c16b825b269e097c161828f046e030464a81438282192c182864d0a06148c09f84270e0e29a2024c1d7213e540c08c811f009248440a185f9111611e497288bb117a3c440ed8f391e563cc43358d468287012472a909f023e0cd40a181b5042e3d840eb921125be070401f905107f1070684f811f293106d60eb898f0282427c08c8121023e177458e88f12b4603940448f4d14d253f4268414383fe2182024d09f023e017c03183e30182012416b83351ec20e542f281b48093001c84f806300be0f8c06083130232048408f804911e2568c1098f3d1e9a13dc0a183350f3e06d60a0909f023e29a4a7e91b88287001c96a83290b765002024c007213e018c02f83e30282048408f821704a6012444f8c690f3e52620a0d09f023e3df4769404983ae085c84f811f00920e2caa092b48093395401782531e9a0904052909f00be0f8c060822d023e05040a18a6929fa0d2c8dc878b117a3c4439e81c103b601220a0c2531e9a030484f814102870e541754141805e427c08f951114d253f41a591b90e0e1e2c45e8f11066a05040a1870103b614b40da82451e560c441b24047808e3b4a1f4c2bd2405011e0238ed687c7001c1f1439d800e23ea1a4c0c1224204fc383431b81320b2218cc3c9028a0d2218bc42b19790c566e590f7239d0b4698a911707d109f600393fe84ef00c4288895a84c34edc3878158845f001c021912083f340547f190190a9a3b320ddd0150a563ffa0dcc5110a1640a20c3c0a7017505e62ec91d682e70e741ff40fd89064102074c56b2411024612993f8800f03a46798d1b012235cc07e8d97276a35bc13480070a4605e418c86d7062a05cc6c682c90f72019c23c86e882e703a46798d1b01fa365c9da8d6f04d2265207ecd8d02e6346c0748cf304ea00d467581db0fda1cdc21787e71b1238c49cf8d6e81d303a40c38d9681d3346c36480fd1be2331c01880e91b2234543988701000e148c1ac87b91b1a0dec1c58d7a830f346c07e8df101d236446638dd71ade09ac3078d8d0cd610fc2654091812205ce6c880e99bca001a048c317063202446b79393012235bc6eb8cf3273e36246cb85070cda09cc26a87fd0e7624ac68d409199d609f40ee8547055206c418c8d1b03da098c54a400799d602440748d7303ba001c6bb8033010e024467580e91ae6077468d8df11a2a1ccc381826081d305cc08f80e882e735dc0c38df11b0a05cc2f388df21a9061e04384c682e733ac0488d770a12151c68d81db121a1ccc3818dd905a105ae02e806100550246048816b04ee06e20b5c09101d306e40438cf301d235bc0b58d7681d335dc18b8315273e4ed46c481731b2e031428991010f221f9c0c380e926ea534a0c3c2751a3505ae68d8df104d207e46a440919aee05e40b5831b01fa331c0198d1b1be21b2428b81ab0e721c5c0dd8d95030e355413b8091105e06141174277879235da117cd91063605ac0bc81bb1b2a061c6aa80fd198e35dc68d85170d9200cc6f881ab0e721c5c417813f00aa375c6b78317062a0c0418287f107b61acc11741bb9aee346c28b86c901fa331c0198df103561cd43ef831706360c541e581bb1aaa4f0c6bf896126ea1cba0ddc517006606ac39c8793065a1cd43ef871704ed001e0dc80fd0376346c003827119cd09867718d8c800f33ac2968d7704c206ec68d81b900721fb407e873119ce332c39e827d000d06ee0dd84c781fa06e213bc3cb105e131c13b47f199d609f413187f08fff15f435247f186320c6c18a8b8717a21fc45eb47e1893620846d247dd84ce4db23dcc45128711d1e2ff85f71a8502ae05589628b47183c8fc44358882113421a90a68abb298451a89e7128a28fc2aa86ef031615720fcc1f91aed15763a381e28ab3030401545318df61522249c051071601a2197c32f0a6108c61488cf483e7570c15341bf8b9e08c2042c38725c501be5278068800f07cc00381be808f3b4433580471d8e110c1c185031d5648143c8878d0fce1c0c4838ebb010a18b4761833526d9011e02383951d99011e2908ed50a463b5c75584930d461d54768866b09da139c03783cd078238e47668ecb0086499c03c914f22b2333c22e8417079e3b240158381008e1ffc866449383ae076c45f8eba80df3b3403785e707fd01be76685231dae01bc6678ec91da219ac1c08c6080df148476a85231dae1a8c75585031d9615ec03785a31c721f843ee92670fce1c0c2138ed10cd63a3426f855888d714ac1c0855c810b3aac01c833d0c5a53f47688383240a1e5439d8dab1d8a) (q (ReplayFast.packedGroup 6 0x7740ec81df1f4106260c481d903be396a0eecf7903ba3c5a0c4ce4f03ba38f2003c007031108c60038230841f001c1074747800e1d1a422c00711fd192600386489087001c480483f800e22da41ec007126d20ee003886a8953001c2544835800e27da1b9c00706e520ce003920c9063001c96a4377800e0dda173c00705cd178e00385e2905f001c48742e3800e0b8a23ac00708e920b60038f969057001c47e4777800e1dda413c00719d1207e00391ca9037001c98c4801800e3a623f8c0071ee5174e00385d28eeb001c3ba47e3800e4e923efc007269d1f5e00393228b13001c2c447c7800e2f92328c0070ca11e7e0038cc08f1f001c71a477f800e34e23b7c0071a0d1d060038d348e6b001c418472f800e3352396c00719e91c8e00388f68e33001c4974057800e015a38bc00714b514ee003853a8627001c1894715800e214a388c0070e811c3e003884c8e17001c42546e9800e2122372c00710891b7e00388428daf001c41f46c9800e20f2348c007107519f600388348c4b001c3124629800e20ca304c0070efd17e6003882c8bcb001c65a45dd800e20aa2e6c007219d157600388268ab3001c40f454d800e2002069c00701a514fe00387e28a57001c3eb4513800e1822064c0070191141600386de8303001c0c044d5800e334a265c007000244b43eb93c8898f299c25884bd098632aa250c00721f200849f4449382ee5282241c00710d6085223ccb51096a2d52234c03d18c910ee1c1956a885f2b7425f8ad487f31b2c34843e3800e337a1e4c2c706520f2404c80071ae21aa48f643c9823e379404c92af263a0dec95a4379a706153c84c43658b2e515a1b1c587069304dc2e14333800e21ac71a432f800e064447a42eb800e018471a42439236428a117caeb155e2af407f8a9c843b041c00b4209926600aa101c0070b6e1bdc826860083ff2c8c25e84ab02b2382459341c1878e35220dcc5d70a9106d64cc8dee83370684672831a82eb224c41141438092075c45f404983ae427c08f8121005e050c81480490f7653ec0a083c714d10506003803f072a505c98f870d105a139c291933f076d01260038049005e050c79a81b9298605040eb909f2a060464090811f000206d453484452772352481592070c3e4b743f18175045600ec480882d00560dec1a4417583ae00bc0248143298606d45348f352a0605042228d4927723ebc81481b9006a0d343c787df0b7e1e2c13493e30afa07041bd806302ea5504a7d41758dca1c047c6819b1b1e31bc801846708d20cbc1b1867d0b9a05d20e0c007028200bc79a80490286530c0da8a6903ae427ca8184451a92047c90393b9205640a47d792110f8e50346858e54836b06d40248203005e050ca61909f023e4e6c29188bd163d06d600381d7213e048401f8203105a050c02481190456052c1174143805e050c0ff8ff88287427c0eb833d16e6067c72a83c90285067e00382290f8d050e479909f2a060504222802f1e6a00d41a687950e3201247d7811f1caa307c915882e805f075c017909f2a06050402481b51caa067c5348cbf03822dcc1c181430242047ca888145063210e4383821704323cc40618f25227e18a416185bb061648e42ae41c187063ec418c402f833e05040da8e55005e01240a181d7213e540c08f814503fe3ec493194fb0a0a0f3410e839512b64e3c16592110d461c4438a83330f5e43c4a068003251a07020dac1412a061104003909f007604640909121000e075c84f820902324c8c02581b48413001c84f890100760504a818119000229a465f8383041204fc991870700961562104c00719be427a0a1cf7f03b63c6a024c007009200ec84f83130411012600381411caa00bc84f950302860ccc223831305d6090cad68225009234041bd82cb27f21c8c8608a688487540c0a081430666111c12193871e6a40a466e8fd686673ce4959902a862302949a242eb800e427c189888b05ae0bac1128d0085d7050472a802f0486050ca818f4d06220bac815901d2076206a175c1db1f220bac7c443119e6a3ce479882eb8cd610ea121c0070286075c84f83132a06048408f88bd1e220cd40ed852d241e066c44582d71e723cc428383330c1a0bac72a80492b5a4f0c10a92631e5a15e427b872d04861c2c68842eb80760826111809c84070e54a7d41ffa83253ea0f9c007046e4f4a0dacf4529f5050e0eb8203044607cc96f81ff02860dec908940d036a00fc82883fd29f506d60eb909f023253140288379036a0b220f9c0070406088c72a8225042e427c0cf81d70626050408c80010412345c47c916505923284281852314d20c641bd81f3298908260038203044639540a08145213e0c4cadd8225042e067c08c8121023e1abc17a82ff27861dbc30092d50412481c049900a8407001c84f83130282046409082032b5a084442284e72562345c17b80d525fa39540a281592076082693183cd243d080e003909f024204641018313033e4b7c1758209062206d41804311800e05c40a081d7213e048408f813f02aa00ec3e3891706f642a40608a69197e1c1a175c007213e075c189821305ae0c4417586c306520b52188c00703ae427c189821305ae4b7c09081190406012c00082f105ee0b2465092fd06f2148ca62814285d7001c0eb909f0232048447883131e7a) (ReplayFast.packedGroup 6 0x12409485050c5636fc344821306260a8a094c2990d9214143158021255900160be893b05ee0bfc17e8151029604a40cf80050a9a27f20cfc05729c208e44494005800a0bf417f82f7127605f40a88129029600040cf86ab044e209c3e387e30c46484c1fd8d3a833f24ec0be82ff05fa0bdc0a8812902be1d5404386b50c021a2c259819f13ae21220cfd32108c60a4433e90a8800b24ec0be82ff05fa0bdc0a8812902be021c13d869b027e2a6454b818f0dea4c243be8773033e07c43aa82211dae3aac76984990fea1ff43ad873b000a1fb2110c0c3044240ac7e48f388443030c307863f0b461d6c01a87f521d208820f8cfdb1d863c9428a844d1196347439b824b2215067e17b8a97048a45e48a48e091549057e19a828b261504a60438049033e333435a86010cf61a2c259823d03e20cd498588ed048a0b9c052815f12aa2ae45678acd02522a220afc15f15f62b049168a9282bf4fcc3be877302be4d6c4a9415f82be452454841f195322a5c553815f150d067e0248087000216540cf8a99129e2a5c2ad818f188a209c543925f154d067e19a930b051a19f48548b73033d05f617e817d0d9a07c42ca895b010e05440a5872f0092156c164930a8ab7171c54c894f26121e143c1871f0fd64aa42ad8a9f0bae2a9a4adc17d0d9a1f3c49d82f705fe0bf4024819102aa04c4a3b929113e907c6666817d92760bdc17f800105fa1c3c4ad81f113261a2c34489df009205f411e89f5866a2a6454b8aa5245a2a1a0bec6cb19fe05f412049df92760bdc17f89df13cf3ec40c889f293bf0bfc17b893b02a2052c690872d24260fec46c499385fe0bdc49d82fd00021c3c4ad81f10d69261602b81d283e31c3c2ca86ab0f8e0cd44c28049188a253c5538a9703e22a1a4c2cf650a82074ca038ce292b7180435587c70b5a16cc19a8d6110ae0b2466c8ea4927724ec4ad82f7086645e419a495b85fa0bfc17b895b168a3c6419a893a92b70bfc49d93090efa1dcc4ad833505ee2cfc1229179229238245b6495b92760bdc78c833492770bfc00082fd163629bc98487850f061f143f58c2b127646ec4b1895b1645258e25c8b1e92b726546158b1b1dda480c7b18b1d08c60e2c94f493b932a2c6c2ca9413165216b42d98b1f09723bb49018b231ec649f458e49379076084a37fcf2f1d9a1bfc80c4935820e0cba2f9c35902a90aae5a182ab166113fe35982ff05ee08fc19cc3391e5e358c94943b593222fe4a968bdc876317d436284ff0bae51ec00c80110b0a45641da83b10be617543668001094a569449d8dbd126a16d48308357189a41e42eb947b002224da49ac93b1269251644c8945183d24ee00085d50d9a16142eb83b1076a1294ad291590b5617cc1298c0b16e6313445a893a928b19b475794b2927749145b349358b0a175c8ac85ab0be6302c6268897116a2d3227fc585000216cc3598c0f0bae17542f98f9f076251ec1da91591cb24b4c27f90790022006449a835b189a24de44b835b26de494c62c46438a3e190a41ac7d31c211dd671d9358846308c402b870a8c53064441a414d8a3618a4280405980b2006c0208147029a1dd2499c67103be4d22497caff0091246e6b38c6505ee1932487c4550c3a4652483c51b0bfe15642b9490187b20fda47fc3830a120d2a47ec4532a3d23ee2fd88f6901f33c440789de91f3228ca1948f787320ffa47ac06300be412447448f39bca012246fd0ef16522fe42d08c12916f109c0c88001256e00fc1ca805f06b6448c0ad84e901da108c64f48138cfa4a92070c26f01c10cee1de88131d81038601a80e1035d0806000891704020cea430c00101e604541974841832200040bb804b015e41923dfc00100c2017419744c980020f84028832e883703d4a8f433b99520602104c109032224ec1974125841204945d14209930a062c1048bc923fa1e1438f8bb5097e478c5e584c1095a121c5098bc5178604c438c80a505fe0cec5874209979204944308ba2824b02645e48209174621845da8bc704122e8c4c289250f0a1c7c4208125176a12fc17f8bca824b2f1c20d8a13024a094c5e487bf151e154445b84c9179522de4c28bc704122e8c9fa8bc1124a1e0c3f58781100a062c5e486eb024a058c8c386bd178619d444fd2cb110f18b48dd44c989922ed220dc209174621845e44209978e04945e48985031a1efc5478551110e0aa48c38bc308362f0496586d30411106e0c688288413017c1b38cd70cbe0404031841b0412108a20dc41b178a12c42578a1305fa2f2a443cbc9178e1efc5478551130a06340ca812502022e3c15d918717860424091805f10522f0496583670da6335c35d886b907e02fa3dfc067024b2ea45e4812501322e8c248886a824b2f245d4849102491aee08484770eba0fc2092cbc7110e2f245d48125161e0bec17c8bcb0986284a092c54f130a1bb499e87c30fd61efc3b9818d26ae52f4339837917961aec17882fd171e2e7450982670249221e5d1886b90c2478a420c98510822c3a430c2b9171d00be2a3802e8e5f015c39748538c6641b2426c6f70fe115c67e68fe71fca3fa47ef85711f0510d69ea86b4886710cc21a932485a733942dc428199b63bcc1358280824b04941694433886a3b5c2198f02909720ec79e4849932630145ef931117fd06260c48e4283bb)))) (q (q (ReplayFast.packedGroup 6 0x6d48dd82f701e2053c8bc9250829f00140da806d038a0004666828d26160bdc704843308ba2592078c1c500020014666828d05ee06d40788df904b607b4033840a81e301b40008005199a0a340eb813f00ce0ffc122406d81e201b40a981b505fa07e41fd90171fc639c447083cd154503c641e8149000203c42ae406d838a07e40da800503521ac40a48153029e1aac03681ed0e6a08643e38291026e512210cc05700020a740c080f1815e4122036c1f90e8214640fc944906f6054c0d481f90002453450380b3015e03c43a78e6f00d906a617b81c524ea07e400281d70d3608fc1fd90190432109c6b183391e5e3f4428a84990ffa1cec0d48153116908660fc83fb038a0bf493a8fab203208fc3a78ff308920ce4797884904322c8a0fcc001000a082c17b81c505fa03d407681f9199a0ec42fa85d70b66561c1b093cf077e225c0338cb2841701549f841f98dee00142a481b500ce04541fb88410f7d071600282ff03f2082c14a80ed01e6414448b81c510c1082e17f955103f30bdc0da8005000207e4666820b047a43740e288a4841700140da82f7032246749e782e713e613bc27384f70416019c442856d084a07b485d80d2841700140da82f7233a0b9c14a819113e6082c1518d9f044e0bf423091b305a5089e000804311d107e611382e303f20b9e0a480ed01e6245c2ae41f9844e484c0da800503ae0bf409f8295010e24640fc930b29fa45e4230884883f32464985918929fa16c41bd944707fa07e2171c191000a000462290dd038a05c40bb883902aa08e6030839c844f06442c38227047236a42ae815485a7215473e42a3832206d40028001020e4b1c8b586610cca20ec8dd82f7214a34020dac1b5023e001414acdbf032205540b887be85231f1c2e382fd05fe1654a7684ff189a0ed2146d3f11a2506d617b81b505fe00140fb82c504b106d6148807305fe42a40da4245866a3cbc7e88ecd24ca376c6d741b5823e0cd412281b5000a075c09f828d06f60ffc7978ecd1fe64bd480b429182962112146cd4f1385091635881b505fa0f0c08f869b027e1aac0a8828d0a0a091429090a90cfa0a54084882a851b06d417e83c329da06d417e83c3023e1a6c09f824596e60912125d0191d9a3fcc36d8f2e848b0ffc3d082219fa2406476684051fe506d608f82a9000a000417e86f7036a16dc2d985ad08e601540fb892725760bdc35582210bea17641d888d1279e21ec65942218f3e0b4c70694fd11f106d6002800127e21bdc666860082fb03cc197410fa48e22d480c8f2f1ce2401c28a8960800b001408f81b505fa0bfc61582ff021e0884002817d036a0bf47f6800101da03cc07a90c30e9e508c7378fdd23ce110c5af417d82fa0886002883d10c106d600281490aba0bdc002810f02a6088417f8239113203b40da423980f634020dac2f7036a001408786b110021aac0a4814f04420bf407989170fc6470442b41b5821e088417f800505fa0bdc0a9814f029208e40c081070002215c44c8d01036a49d211cc0050292053c0a986cd0d8a1b4c11082ff05fa05dc2c5823111320a9442b42318fb61f8a110c11f000907c62469026821f001408f800502a60bfc17e869b027e0bdc0878c2b1e4e3fb47f58e6b006214541e682771f4a46747f0866921c506d600c8876821f00148dd8149029e0bdc0a982ff00020bf47d888c710ae041c449810f016220e2002c2ff05fa0bdc49d8005036a07c48dd82210dee371c363823113cd08860f882ff12761ad411082ff127606d40f886b50d121a1c8dd82f705fa08c60a88d21033e36ec3ef42219b7e3ec40c8884a83e3001435886ab0a3215642b78055000906d617e800105ee00140da81f103220bfc49d82c92abe041c49b87591f6107c635886ab0a3214ccaaf8831238a32820dac005036a379423141b5836a064417f800512760bdc0aa93a1025a2dcc7d88f3d13e644b46e341b583220bf40a5817d11260b220bec2ff032212a2094c15f0d9d001649d82ff05fa001436186f70d6204a40438151029605f40da8335033e0b2408388930cfa08840f880b50eaa21220f8c2ff0252001437b82fd12761b0c358817d298606d419a8bed033e054416481070cfa088416a814b046220b496584f103e227fc8d04221a152118a0f8c12902a20bf4002893b0d861ac417f817d036a067c16481070cfa052c16a80570dee530c19a8bed00c61ca20cfc19f123906d699082fd1276001436286b105fe0bdc094817d22f206d40a8869b027e0b24146917b04f61f5c33e80491ca247bc3ac83cf06f6160446683e10dfd06d611e875f264105f6094814b02a20bf417f82f7000a1b0c8ce93851a424f3c76e84ef09ee05f48bc825b0fbe10cc0bb823300920a94154845d23261e8c86b417d866a05f4154819fa4a2215a0bec07702a2067c11981d302fa1f5c00980430522044c2128e7c833f265416a924482fb08cc38b4129800a1ac449d82ff0d861b1437b862b207606440aa817105c60cd48ef8bec800b00140be82ff0322041c425819e800b04a4002817d12760bdc8ef83d3299a06d49874129800a05f449d82f705fe0004024815f0252437c60f804f1d6630c40318bec825324ec0be804902be001417f81290d960a4c14e8995032225140cfc2f71076340435a412985fe0bdc49d817d000a) (ReplayFast.packedGroup 6 0x38400280eb2b8a11a461484211fce07fc994847902b107fe5f78e911dea09bc0a28a210ec20562070c61f25ba07440cf864708424394291851b0a06007c0da828f0d5e1aa410b82ff05ea359c12f80c100360ddc0758c291fce038457b83410b4d03865f78e911dea0514070419f8d6604ac359861f0c9e525c16b82cb03f2109c0e880eb25e6123c3a5401f83a21abc35986a90c3e0694075812b003e07fc7cf86910c9e357c0fc94970c120b5c178819f25e653145a741ff8d6604ac0758647041a187c500401f8d6604ac075800503a2187c96e86af0d5207fc28d8647084243941068d6704be008400d80d1215a0ddc743821905f6531400f4219a23a0c02106c2f505ae0b2c21092f309020eec3a541ff83ae1acc09580eb03a21abc354861f034a3e7c348864f1abe109c30481f9292e0bc497994c5059e2d04162876a83f30bd46b38c2483a3199c0da8def21ee45e430f80d903a2108c1f285f083a3187c35786a91bde14ec33381b5034a191c6af90f4833f30ac1bf8ac4828f05645b184b516bd04ae30f812b04b6051c0da82990d5e1aa441891791bca09ec12f801b002601240f68f4523ee01a47ff90131f0e40441bd8560828f148c30f812b04be004c0a381a51abe0d5c81a86af0942096c068812100ce4ae20a3c61f0256097c29186af034a3e7c0098357072e1802095c00505ea03ac16b8fb10a46187c96e87b921ca028a075c00501d60bd404f40eb8c3e0014a4940d58bda074205bc5c5277d01c611681012069001600286a9032201c407a82f7000a1914213820b03f20bfc17e80eb025606d406a80b7246a065c2dd91df025a0b241498df50cce22cc098cfb1091d035600280eb0256064403880f505ee06d435781f905fa082c32380d50c8a109c17f8001029600ec098810702124a9c08c8ca921c2346497c872f10ae08f42b88d3d279e1dda098c191029614fc01d8087000219f409187d700560aa416488310c460294ad880491166254449490f3145d04ae038820b000a191c06a8645032207e417f800105fa1b1417b905f1abe516c25086d301ea064472e804905aa49440cf888510ae391a075c071041607e4002812b0ab203ac8aa86d3099504ae357800481d700140388647041607e42ac850522aa15cc1cc88d680e303ac17f800500e20bdc0fb940c80e303ac17f800505ee051c09580eb00e2082c17f800514b204c43f991d48263258c3f98e0e82570bdc075819103f2001417e812b0c3a07fc09882c92712041c35786a902960834333829300921e8c786420d84620b520ffc00505fe051e9588d20826301c410581f905fe0bf4098820d0b1a2474591413180e20644914412b85fe0bf417b80eb00e2082c0fc80051c12040c0958131041a49448e0866525621b4c01d92491a4250c2098cfe50b1a2c8c601891d092e46747f0412b82060bf407580870322082c0fc80050592041c3eb80a502e204ac31186c30da61fc4300804912ba2b244a8924c825719fc16a803b1f8503ae038819104160bfc002862d05fa36fc05b8181026204aca6480eb036a23c47d881ff028e2d145b8870923262daa0a3c00500e236fc0c880b7030204ac09894c9028d07fe17f820b032200140388dbf016e0604075812b036a23c47d8813129922c8c0a3c8b728a903ae0c880050c3201c46df80b7108e1f7c0fc82ff0d86082c36987f10c02060409581312992051c7d880ea828f4ac44f940eb83fe481c8ef8552816f05c40aa4071822a03cc0768191000a051c48d807105ee037410581f905fe0014316800105fa1abc35481b5029208c42e388f1030208ec1538fb1218630ac075821916362c2c59e80b7165908668fe877d22be08644b58b051642551c58c4219a3fa1e043b282790432091c5848db512dd086637a8b331dbe25b2075cc2b14de29d45388a7323fa1d8c6b4407181e600140a382f705fe07e408a80ed0322082c00082fd0d361b0c36586d30fe218040a48181014a245c86187e30dca01247d8894b14fa29d45408a6d14f630ac25c87ab0956271c03880eb260a14bc1ea420b8d6600120fcc0050d6603c20e2cfd91e6e09a476a41b58d5e1aa428241a982a63ec20abc1532651041639f9455288503c607882ff020a053e08c819104710416078814b000a1aa435782ff032200040a7850502ae1f5c449810500ee01e46ef85930f3a14d40a64105820a0baa0bcc1791bce3ca20bcc039006a3b1a0a7c0f105fe053c0abc07300c202720a7c2ff01e2052c0a980050d521abc17b819105fa224c0a78eb502f2437c7f188d911c9053e2e688930a7a1e7403391f11bca05cc7478e92828f051c07681910c92045433e40f1852a047c078410f832220ec90c40f1800a03d417b819105fe1abc0a480f11f62043c3f8811511e1043e0f690bb0ab903c60a480050d521abc07680f50322075c00080f10da61fc40f68d130bda019c2f987150aba20fc44780af02ae3a1c64e40f18292001407980f5123603b40c882ff00020bf492880670be61c5441f82cf279e2c7c5af82ab1c3a42da036d017078e3fca002c2ff036a0014000806d01e2082c99040f1838a03c417b9275000a075c09f814f0936019c6ba83ff021d053e03681b5038a4c2c17b94fd029e45e4704846112c9053e0369189000a075c34d813f13860dec1ff822081e3)) (q (ReplayFast.packedGroup 6 0x42c2b4805503ae495c0638011084e37947fb8f3309e60e8410b94d9008222aca0080f128c5038607a8294802315a42b583530022031c92b810b03ae3ccc7688ff701c2310419b91e281c303a42eb801101c253f2074c10b0ad60fdc07440c7821615ac06380fb9db212142488c90818f042c00892570ad604240fa818302d207cc0f581e91e3a439c62d90ff09224c245de8685137902ce18291290615004600881e9021615a42b580550aca075c00081eb275203ec8128f331f163f9c80080b30af6402441f805d007a233c05f8fd52036098c06340fb8ad6015400092a1022a017408d881f207a19f411581308167179c8128f3300823f9c6e6827104c6409c7ea8059803e34aa008c10b0ad215ac02a81d70002179c00890251e66144402080591b9a16943f281eb0e763f9c48682711fee0d6481340598af215ec2be90091f5a020c01e888d1382014405f404182564ca2008c56b008201640598011003200848ee80af021203ec213856b0ad245040f4810b00aa075c00081eb070e207c0cf8d2903a103ee000817d01f502ce02c80410ad215ac02a8001021202cc8c988d71a520fdc1b783e103d6018408d83328167016400080b300a24122059c5650ad615a402c810d019e000405980be821b11bc08480010822103c07a87110bdd016608480590ad60154106847a8167003c07d4059808200042eb83f102ee02bc05980bf08ed01062b580550002055c0208079021a016499888d7123e0a341fb405982ae01e40008041021a015402c83d906de235c782802a80b3055c00085650ad60dd402c891e82af07a42b4856b00aa159400081570b9249640d2822b1e9220541228019075e4772122c00100ba40f2106c3f711ad06962b485650002020c8d88591285210641db41578ad200040ab859120fd055e2b5805500023ec41158f4901ea042466b90b30b2e4fc45bf410b8ad215ac02a81a502164504167410b841a069412e85690ad601542b280011bca018402e81571d3e3a1c2ff85f707ee24043bf8501236216241d7822b021600ac6bc848e841b069412e85690ad601542b2920925423a7c74381090bfe17dc10681570489069612e85690ad601542b2800121da069413c92a124ae0a4404f956f0446455c69485ff04061ea2148c25d04f24a840848191070e07d2146c3dd0fad09e692b856b04ba00040f583870076055c13c819111d2221404a848e84f315ac1c3856921da069402a85650002027cab7822322ae17fc3bf8d8107f23054182425d8ad215ac02a825d21da3fdc1e3902484bb015481283cd1ce509465018f46848b08ac7a4423f836a462a0d2c0550d8a17dc2eb81a4847b40b410d8fb28477001404f4239827e0c2a11ac5b905b61b22113c9bf18a5088623e83e10925086602587d6841b16a436b91b083ff0f748f741f984de4b3a0abcde503d207ac2b5805503ae179c10b81f9118e3ec48ec91db208e055c6f28e87088a0cdc71f8f2d1e6e0cb43c5879719e20f3c8a881ff1e5604fc1be87d483ff0cb43ca872b28163cc4001826511163c920fcc2171bca15a402a8565000200ec97c809f09f607dc897809d0e7e41a40398719191a351495041f39bca07ac02a81d703e6085c48e92a7118d07ce971876a83a3495c1c38e2d1f6208ac18740e980aa075c79780e903d63f8c0e8803d03e6527410b94d1225e23820f9c1d701d207ac7f181d11fe6404cace842b216640420e8cff31e5e23ac12b83a081d3015480b8f2f0ad215ac2b281d70002179c6f0914101d239c476684270662389c27085790af615f43988501200e3eac3d78d59092a10542069010834b1814a329156833f231c3b541579afa39cc7999025118640220a3d07b077a4242095c21702ae436439f410591c23ec479e890681d725ac582818d09221c747b740e1909a1932068c995090e288a038c02104a2085200fc0d1084e007c35980eb025649540fc949705960b5c17892f300e20a3c0338c2b23fd01c603886b3003e03ac068812b292e191c0fc92f305e2495430f92dd034a06d47cf8067289a30ac0249145108a25444a5831114e901c6038801f0d5e1aa42f68067249101c606886b30256525c16b92550c8e187c0388f9b053206d2068c61f034a1abc35988ef27120384068801f000a041407582cf033e172c3098146833f11a4369819f228a0a5c03381232a2a06547d8830118560b2c97191fe833f0a2c02482c3059e0dec18092f325160b14541848d14f90416359861f27121abc0da8005034a23bc33f80e101a2007c1bd92dd0d5211a4075819f020a44549c9825d227e20bc30991a905ae0bc4010847706ce5074615804919da4fb2082c28f0cce0a6c14c84210246012440387a3267204120cfc067003d0386359812a81a3187c17a825f01a2008412d8d670d5e1acc35481a501c206d441888ef053203ac4e288070245038630f82f504be0344010825b0d661b4c98384e701d608ac4e2823503e60484152401f8d66187c00f93930b960bdc17a80e1033e193c29180eb24e24ca40a3419f803e1acc0cf40e1803e187c35980e10c9e067e095925481c3007c9c982f50c3e097401082d70b9644fc85a86b309ce146c323852301d63a247a485e91c3e0edc1c18e8718b1007e30f92dd0d66074400f81b5051e0a6c14c819f0a36191c291842121ca) (q (ReplayFast.packedGroup 6 0x354c28d80db03620cd4a7e899508c62f7c55086ef20ee0c9206dc055015a02d406b85d9149e414c01d801100c6509c94c8a0d17c644ca06bc0b50022026405680012422159c2b180d703ce041446a40d7802248441cc80b50bb20f5c056837b042e02645278de5023e36e4000801301ae083c95a40138026036c081889b0609041612a82c8816b00442ec8a4f1bca02b408f8055016a47c4082913311ae3a3c37b814d033e08e403180990bb2293c08f8db900020c1c10788368473369c427420fa07e47ea0cfc1052026004402a85d9149e02b405a810511ae47c40a680631bca3a3cad3806322661bdc6f2811f02f202642ec8a4f00023a7c8ed91d9060e11141a388370f2a0304395823901c505366f291f11b5a3a7c0a680fb2651053646d9012820b02d48f880ad002202642ec8a4f023e015400085ff226a0e643d6955f041e0414109955324de3ec429c89fb029a057a082c0ad041e0e6405a8099023e0aa41208995020a2c7459284891e7d041608280ad041e00442ec8a4f0f5a44d42ff80551f623cf42f185aa820b02b4008811f01320e6410782410bb2293c3d69135016a47c46f2805521b63a1c4fd91db020a067c6a7819884830044aaf85ff0bb209043a382db066909062ff80110bb20004408828d051e0cd2107c011063602b205ac0ad0022026412083992abe02d47d44199859605e497991db23b2239c0cc834c816b0e642ff801102421764527838d0b5226642e480b524460ba41074241815a02642ec8db900aa44cc46b86f708f6454496c80b5108e0c2a056c2410bfe3f8c12086f70df61b0c00885d90002293c9fd8923015a087418540ad8bb2293c12086c30002248c928821d055602b46dd903d08d10aae2ec8a4f0002248c10e82410dee1bec92583048483015489980110bb209041cc803d00dd090615580552266379412080111b9e0e64a1392111b76439c4919109139a118c61488a31fce2f7c7ad8aa08483015489980110bb2146c1cc91c51b760902155c2ab00aa44cc00885d907322e9a155c5d900aa44cc008839900de041c908803d024605a440392150532141417286c8835b019c1fb4197831a1c82049c09322323fb2049c62d05564c7c7f6845d282e3f9c276931f084e37941ca803f2832065c0d68ca902460fdc0b981690582024c1f881d723ed0b06a0c8de5072a05cc1ff8d132696505c7f384ed09ce4c7c01f87b1076e4a7c20b802b009e017484f946f085d06b698f842728320e544638de51d8a1c340eb80930f62020c115815911423a040d681a50702413a049c8c71d8a3c9c13a81ad1d06024c82b41ad9d8a09d401a81ad0e721cdc8c287e700063a0433586a309b90aae8629320847708ec2e042a78d5a1412152c00109ca13bc481429da5a6374214dc011120d0a360a689070a721a34aa9413d827a2ad4146926e827b0a44002813c852f189ca3b872e851b488c178828d24260a460e7872d05c23d92146c5911b520b7c397425d8dea45ca122c0110c05086610c82a50132091210cc219149a121c529424584322934529848714a609744f2921f14a2091410c8a4d0cb219e440487c5052e250a12ec29b1466091452982190d022932122c2451466294c14d89e50576287a10cc25d146609145298219147a124412e91e3146509764a1821914a60a3412e8a2d043228f4529818d06f2572c528425d84ba0a7410c8a3d10ca294a12ec21914a6196c51e8a510522153c51982b324c1086612e8218854b52ac51942a38dea3b7a14ec09914650a6e529925700ce0a4214bc487277d0a361468a3c852328f41468a3d14a2250c0c68378851b065415489430dda124499e87c30fd638bc528854f22a6284450f82bb055e27941608a2c848b09145294219843228ca13cc6550bd619d42ca888684bb294c0ca806713ca250c02f80630002063404c8a51243e20a45248367134e4bc45168753142202d486d863d0b9a41d46ac421980ce279410c82bd14a508664a1805f00ce086452492cb06ce294c36992f11286062c10c8a490dea0c843c2871f0212478c43a8789091a02945088a4b07e218f42cb8d58848b0ae450f421981522bb4529420d9ff60f047f8420b82ca34da0facc83091a11fc64841f388423c7489f4017802e07448d489230cfe4c8200bc04f023e045400081f3002e0bbc6a541f3823e0454027846903e60a7c0e641f3809e00f408f8195000207cc05f878f02e20cac36086f9094a131a0f9c469022a013c0ca883b015a1f6441141f185de13d20e8c195020e33f20d2c66b006a09d446592870e6e137c3f3936a833f3984a6b417da3f6146c37b837327d504c60ca832b0df2067c9858d170c9a109c098817d290e34ac89c82cb05da0bbc16b8b970a4647fc30982b48263065419586f901324c2c8f6819f23d646a4024858d240e22ac338813128cd067e0ca922882fb36ec23a415790460122098c2ef032a0cac37c813115522b0c0ab8ab70256091c7e692e727264c2a0abc19506561be40988aa91606055c57a864d0c7207c20abc107032a4a5a098c2ef032a0cac37c86c10d8612ec25784bf218e494408391791b924a5c577412b96062adc1578aa8817302e47b7404da75a013410c410d90864a92085c389226103c637790f281d316dc105809e818f1fcc76384411fed010602583f08023) (ReplayFast.packedGroup 6 0x2a720a3c09f22621c34129807300ea15741f1956f05c503f604f91310e1a094c03980750aba01dc03582172ade4eb46ee803b05ca1eec07e814704de27e20a3c1df121a1ccc38187310e0243441bd8ee1084e0ef428882e71dfa423c7e394e910ce55042be81fb028e425c845822d1a7e11946f79363226e3e72173c42703be55ac18b8e6112e63be475e8efb2a824bc469f40fda262027c38682532ade03f41c7915681fb55bc3dd81df013e44c4386825306f601cc03a855d07c60b8c0bc889101fa3fba172c7ad22ad008e1bd809f042e55bc76280351c963e947f08fdd077a008c10c84b721550b8e098826f13f245c2170ced504de3faa155c50905550b5e16b899b131a265216bcb9317120abc5d242d385722fca141c283020a4d5479c42bfa53213dc8b2408198ea3c247788447211100ae861802b01021d0a144c39507fd095e2ec85d50bae451ca3d4081810206020e5cab5039631c2127c0b50ead056e213815b0ea9092e55d926a81af000407b903d01de035a124c631235509062c494e1068506ee1ca80a082f701741464103a8320282028c51b020501060288040826b093c6dd4127826a3a5a050c0a1024e40640bd817f8a46016207ec67127dd02867e880a1024e40649b8817a814302847668f2f04d2030c062817b024e4064809842708a240448fb8fff0f6a3532062c241202a049c80c817b0a460284766901303ae03140dd8f871e5e00d41a993af06f63ffc1248fd104d21fb40bf87310e0203f489b4249818a05ec09390190a464c1a0ddcf2f01423b3401a80c503ae090480a8127203205ec291901306a64ebc0f2837b03763f8c338826f250d03160508ecd024e40640bd84512022031421381d704824054124837b071600041258f2f03ca142c5148fe28497404c093901902f611448088fff08ce028476680c5084e09042918f871f2a133c30f879b0f66102424a8497200e26ac00f8d168493049c80c8a3702f509066f2817b9e5e05ec09390190a36028412b8ff31d9a090443982e084830dec16b8e8e82f7245405082571fe63b34797817b10e63f420bdc0a105a63cbc7f98257122a049c80c861f02f6012477082172302007c46c88e11a2e4b320bdc1e50516338492e9210824f09240bd81271fe63cbc28a80a11d9a09d4120891500921a7ca748fd110f24042120c17b024e3fcc797851501423b3413a9013088e18b412092b509a2085c09f809f1ce20ba45b987d4848309240eb81271fe63cbc0508ecd06f63a3c29b95cd04824ee48e388e0849305ec0938ff301423b3479782752026111c316824b197a0b941bd8e8f03d65734120ce9f00aa15d20bdc1271fe63cbc0508ecd2026111c316817b0512232c39c9185098255c20bdc0a11d9a3f8c7979013088e19bc0938ff304ea0b4c0eb8e6712461d5c13d80b502f61e543b88f5b057d05ee29c920511020dec59a94cf1d3d049e8098de5202a19ac0508ecd1e5e09d44ca40a18142049c797811f2026405480c866b232e3f8a093c7a7014209240bd8f2f1fe6245477082170482236409388e084833fcc0bd8f2f01422454902878d0e061e443f38039049240548098d830b2a090480c82e30cd6149c29490c909b21a8434e85768483047c28f817b1e5e3fcc0508915049232f4902878d0e0600e480a850b20263f8c15586711266098c183803d1f0e136429281bb1fa206842f380cd0c3e1334aba82408493047c69d417ba02605ec21e8ff282f7109c8098045087e056c80c40a1a0260bac8088429023e3f8c050851b1bca0bac8088f2f202600f40bd82631fa2033430f90b51a1a182c13d90f70eae47c47c38e671ffe3a3c2b0417b807a37947f982eb20223cbc124817b11c2350446c417b80aa36640bd424985ce48020bdc0a10a3637947f982eb20223cbc803887b04920e847e88e67019a187c29c90af0ead02867978de51fe60bac80890132032183408f8fe304e219bc050817b042e313430a887a85d73cbc80982eb202e047c7f1830f2166406421f866f0d4613743fd879306220bdc7f94311807237a2187c27104c640647e884550c3a007c8c642eb823e0bac17bc4530a390bae7f180551e5e404c7f9843d05d60dec17b830703ae467a183ce41121e406217bcf2f1cce0c3a175d0131fe610f402a85191e5e0bdc18382eb061f3f8c7208cbd2032098c22a81f31fa10c1e28c805503d2138a17bc1d709c6399a175c0011d1e01448a8944b0eba21ac3a142e99e5e3fcc74f88e129cd0b967f990151d9a406494982e5297e32f2173c38718990b4e69d82d31d990b8e3168ff32026567417188fe85cb151c7f982e503ca459c48a869f1fa10b962a380491f0e3fcc2968915202621bc171c66b19750b867e88015803e005216bc53702050b4e7f18f2f1fe6405421d90128583109ca7e91af10d10a9e35382a6814300e405042ab870625cc95e88fe851b20fc81e425580be018c44d4241a10e182c18a408d811602340ac423984324f9c0ac420f8342013c7a281e901260e1c463839511fa00fc1aa8fe7103e08ac1ff934d091d079e27784e70205067e2ac810281ab0354024414d8cba2b9425f8afc820b09c44af41038ae600442b640dba62a4a6a06bc83b286102d602a80ad016a035c2ec8a4f20a600ec0088063284e4a6404c8de5023e36e415485470592))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec257815916de092c5bd41f396ca05620f8c2392aca0c1a0cfc281061e09c413341939c8a0bda0b7c2bd0aa23a2c19086bd26f50406116810120be06d20abc157000a05bcadc4175866a0d7c0e2416f897e055c0a6943502de064c554805705f20bbc17180990b8233440e2416f95a6092c57c94ab090e0baa0abd3db1dd227ac26082eb02de05d40ab81f313c5055e175893910b6055c129840f18ae4a7405c417582de27ac2608ee910b616dc62b809f02ea278c0ab840f253a39ca0bac16f0b6e315c4f584c11dd224e417586ed031a124459784d703e205843e08401081e1edc23689e882df27ac2608ee90d1605d437b912d0c8e276c0b7819f125905be31682eb02de103c20b855f253a27a49388709013e0bec4f0417593d61304774868b0402278c0b7840f082e4a740ba855f24e255bc448420189820bac1bd81f389220fd42ba909a83e3388472c934723a616dc0748c5702b21a4c90989d91cbd05d635a86f9295627820b7c68b10b6055c0b786b523761be493589e1253a52aa0b7c85b1c421a2c252816502de06a4154934705d624e40c6862d0c8e573c4ed817507561de44f4941d01320b9a0d4c12300be0a320bac939031a216ca1489e90ef20aa41578dc313b9055e34584a502e238848e98e592aee094c321825308b21174a3f87e082a738e473c844f1cd905260eb8156821f23146ac40f587f6269c1ff40f3a48a0baa076c3c10751015e08782f9021e0524112819101e603b412e81a901ea047c02b8171122e3f0c27a872c8293043c07a87cb04ba03b40798191045605240f9864880af09740c8814900ae05d207ac25d01e6064407a81490bf103d607a810f04a6054c11540f5821e03b4079819101ea052410040f58352043c07a80f30322054c0a48225000a09241ad93b309ce01242418215022e097407a81911076041c08481f0849306a49e18e870322092427b8115090509260d493c301da03d40c8800104920da4211810910761a0a124c4a30c8107ce100883b020e1cb20f8c7a310ae3f9a0d4c2f3021f097407680f501e6000408a810f023e00140f88847122e430c17781f307d606a20f9c64d049230ac7f641f1821e045407680f3032205240c089170dca06a40768115023e03cc0c881490302245c002830303e20b040a986e5021e03d409f81f30c9a09244bb8fc120de3a147a98f67097609da160d2eb228907ce07680f304ba04540c881490302245c08f8005060607c48f495bf0569043e08f82c1000a043c2de81370141043e12e80ed01e604540c881490302245c002810f1a4e20b2087c0f5021e09740768115032200141d1864d1b0e0b040a98001068a07cc841836110ae30ac5f08eb10a42206c737824c86c3226479d43458c9a1a5c1418f7683e3052412e80f5032245dc0f8882c858303d43a7836101ea03b40798115032205240c089170002001408f84ef0b0a139c456953109ee0b041a282ef1ac60a0c4b2434581ea03b407981150322043c0a4818109ee0004277858509ce22b4002953105820d84861811f02a6165418188c10596450c257834486c303d412e810f02920004002811f09de161427388ad2a6213dc0a98d8707460b2c3a782c11cde45c48a1410f822a03b40798587021d097608f825d24ae03b40c881490c92019c2ae888f01410d166048cb10572314216bd0c307ed097603380f50686001402e800110c2045441c80ed01e6430c12e83711bde30a47f3864d204e242c9af899484bb0294326825d18d62f4c7f6425d85ae3f9c85c848b04ba12449a289c885af262c42a82d7091600a425d8c1c8687019c050801107fd0d062ec887c867721a49bf8432867355847fa423d847a3ce2199c18d0bb50cc6375941081f3077c21d4027804e03e200ec01b00390a9616282a4865b085c3094325823e352a18bc33d11910c561de834483bb07747544311889e306214fc169095109ce083829e8347068c40f426784ce09cc756430f9dae3f6c13282808343068427881d309ee187c6e14307a7fa2642047c08d0c6e5592046c08d12fa023c4a342f799322d9a175cae905d613044f742eb800a46420bbc17702d2035c6dd42e987ee0282173c3fb01410b961ff80a085c7358c4fe428795d605342618dc9043103f66f280a1050e0e541c38359248a4504274951f06b2040c20d80ef01fa265414192990db22d9a143c3952736051e291932081fb02641ff40c5937226f2042c303000a0c02011d56f000e075c011809f042e051c07e81eb018a02143b540c583d63f747f083bd018a23ec7f540fd804603f48984147a262379407ec07500e621147f4402381fa008c898807300ea21147f383831fb903f6011800703ae027c898821700e601d41c388451fba02061708ee08047001c898807300ea03141c388450125001e898800703761c32003c09f22621c34129837b00e601d42ae8077042e0f8cab78ddd0076008c07e814729ce4a8c60b842701020a1c3988d3f21a2001c0ca82e105c6111477f833b045a1c9442b42e3a12a4274aa08def10ad0b869708fe6828f027c898870d0046094c7fd40fd84a60b82011c3e3226201dc07e870d00e601d42ae802281fb027c898870d04a601cc03a855d07c655bc9d680fd028e1eb4171837b042e48720a3c0fd013e44c4386837b042e051ca738ff903be) (ReplayFast.packedGroup 6 0xb442fe85f500aa0b8c3e386e9071e0a7402d90f7044a0d22171c6630002197c83088330692161c00c80550cce0e3ca4181ec85a317f42fa9541007a0b442e9876e85a3015400c9320853b006402a81ec80b711bc2388055000200642a1805b2162175c3e382d10a620a743ae820906150a7600c85b5044a16bc14e42d18bae00042fe86250dd241841a44225803207b41129482854f3f7c7f489051fb90a6e7a280a0828304840a0428985120282102cd650456081470d427b98523f9a130c4bf0431069679b902d2052069476a415da37e0572108d2df0421093e34788dc81b70f9c16882f301b5072e21381ca849b0f2c8f0423592823f720f8c11b007a047c000883f07ba1e3a0e5c6df086506be3298dbb1555043e936810e8337411403c8e7e832f173c053819682fb0b8ca864015802a0a320baca6b01f612443e94015802a004428d80990592041c0ba80011a2e093c6c941758a36026400882c9020e000437b81750fe24ac42ec87571b2505d604c80110592146c0838d53000219141cc817c82a7536c75541038a7200449d140f7a2f20b5205ad12b035d00c6050803106f6001400891a680630dec9ce80b5015a040c0f385fb0022179c34d870d138a02641088fb118563f9c7f58e6b2a163f747938fed0062110c26d40b580220c6c1bd8103273a17dca1385fb016a0bd40a991bb059e494c12680fb28f2118c6f780f70396220a0a9c5fb016a0dec0818217273a179c34d927102a63fda05ac37b02064e742fd85e70d3602d49388ff72652054e812811f244a53f426d40b586f6079c2fd81531f6202d408c812104f9054e008831b000a17dc247866710220f24180414fa4e24ca47bd41038d520a6a06fc185063e1e1438f8a56812309e425f8caf04f213040028a5e80cb06d4182401981420194002801906c6024408193f881230194002801904f6165404880df014217f42fa814f00ae05d40fb8234829f066c13d8065003200146778b7325ee024406f814f002232fc2f381d71cc6307c758922518d6109c1a5878d0e06222426c409180ca001400c8cef25ee2dcc0cd827b012200140eb814f2ac22d6c19c8ffd1e721314770414f8022047c075c8bd23860e0c986409180322dcc0488b1d01d6265206fc99500ca001400c8cef25ee066c13d8011029e2222048c01900ca001413d82f72306161c1a480a0811f094c17440198452066c032801900ae00040308c308033006c00c800102d6066a032c11f04f601942db808f10a2518c0488064811f019413d85b702b9019608f80a104f60c1c2d9819b08e60194921809f0bea0a9c008808f04c239d473c82851c7e4a2471c408f84f60c1c2d9819b08e60194921809f0bea0a9c0a987d503e2023c76b80df04320cfc7fe408f83e2023c31b830fa74e2d9a183c19b058e0c2a032c19b058e019418542f783ca066a032cb7304f614840cd847300ca0d6a153d13d054d0b4e2f8923f06010a8602b82a0850b027ca7e82611ce5066e0cd827b81422b6c1ff419b8336040e0818b7283370ba40cd80990bae09ec05081370bfa0a146fd8504850b066c050813705a600041648a650526199c2d68049299a2b6213dc5d703364fe404c82d30142531409b85fd07b20f8442282c910ba0a1437485051ad6170a0cdc2d3042e094c42885b70b5e02840b985fd023e0bdc024819b27f2484457f92270da21dbc18d827b293232944ca85551fae40ac7698f0120450bde08f80a10bfa214400085af04a605cc18d8ce50b6e1dbc04c82a927f24844368846315ae1b72169c0551d4e37941ed427984f23164033813c84f30934133c37b05c9093609e9257188232241699202827b2b84644813d049a31644db86ed031a124426b87c90f0e099a126c0a107320932133c09924d23102126cc89027a028437683f318fa26dc5708049009e0e3c38292f103e906fe0d888ae827b02846448c870dd6485c57089b707fe0fec0c6813d1882099c78a892502de07d43c08783259620143f5941304f230b209ec0a107f609340ca81bf0656322c16182fb18aa04f496f424d85ee09340df86f919150bde37d8c4104ce32249018c590d8602848f1943703e909363618c4104ce322437789b703160c843c287c5190e485c9fa8c7d1ede480c0fa92cb18b106fe4db8ae1190e322412681251c660cc40538c270fd2457c0df81b1032a0b0c43f424d81420ffc90b80a1136e321c1fd92df049a07d407a91b723510936644869b049a19ca03dc07b01060fc2171c03d1b760fba160d321248a358c141899480071cac2258002856b015c14a428d91ee0282140c0572b250836218820c84ef09dc58084bf15cd09de00289ed09822b9a133cae1057a322212ec0051469092602b8c648473210c97e4215963626549018b1c84030bac1c986be83e7055c54e41e1800a05620e1cb29042a25ec1008b75170245b424381c3058e0b0c5408b3903c207cc3b641e184022dd4243897b03c220240f9c7c51edd0786154933b036200bc8b041c384022dd45c0848722da08540f9897b031a08e499e87c10f861d143b488050222092459c80bd014a029c3038b130362070c540855305760782124c2af1d8a4c9c96d423980ce074415a8fe6842b25ec1008b75168e4c243c287c51702121c7b741f380ae07ca100c201000a07ca100cb830986)) (q (ReplayFast.packedGroup 6 0x66e7aa831f031626ca0ccc5230c9505d625f8c32826b048c92b8cf9187a30ec4d081130022015425d818d186a54742618779146230dc6ea8c3882470154008839e820701549a540e585864844a43407fa762083203dc5f10b1e38ac96b407580aa08ea012c05500224d2c122800f000600040b9820300f603f4a628e10801f00447508075001e009203ac01100c30154689400f85d2015400783d90489003e174836d001e00447508061028e000402a807506aa04d43a1807f041e07b203fc35524ae004402a934b28d2009c12188e480eb0ba41b6806100ba000c03a82190022000402a951d190a166203ac00f00223a84030805d00060154743809f1bba07540f6400f85d2004475092570006000402a89091a2609eca8e83d91a6205ac185800f094e17ba007c07500fe08aa001c0030022019c00780a105d2018403384c90212009691d81ec801f000c03382e90006018402b80010bae0b02001c19100aa000c0ba800f025e14fc0128dad01ca542a012c1750006000402a8025072a23d4a85805500f23932012c1750006000402a829d033623d2007c1750006015401282e90bae003ca8682a7007e39fa007c17500ae024c00180250e1a05d402b800100aa040c00788e8820736b4a85402583323acc02f800100c641a4001819100ae01546dd88f50246224c9d1810326c62ad4436827b072a180427780550dee47ac6ef955d0049066600081750006015447a8199053a066a0ccc00102ea3f9c04e82090732001402482008007000c0bac199013b064402b9228812f478c04c8bde8007015c00191df0322015c1058dbb03e1000e00180570002025a001c0fd00ae3b140c8813f000201540ba803b0eb213ec04e81f725f201dc039837b041241a403588931fce2d841098445068e0a9409e878b0f2a44fc6a28797000631e4504849501d905d60c88e2f02ea29e414382d78322015c30d42d180aa46648754225831a00a45838f6f05661f0c93b8b0a8413015c02f8208842701547db904a84234b7c1744147828e084411281998132215a0a3c147033207b2108c14703320154a0140b9892202e20a3c199044a085c0278147007636b492b8113042244bc02a94c31c1e0e0c39f42118332013c0a38dad04f600ec10b80011226499c87682e9013e07dc0b99431026a139449a9468828f013c0cc8055042200fc7d883552736068c0a34211844a066402a80992076476c63f8112833301540088de50e1a0b440f38211009e14e48e2806900a2140c01e82171f62476c8ec88e7059e084c227819884230b440f380110e1a085c02a82e904223ec2168c011042e1d62112c21702ea4afc02a82d100ba0ba497c82a71fce08940498e4d01f50b4610b875902e900ce633803283e3173407d8fe682eb0154463407b85d2175c02a82450002017403d838703e20fc47438135256d01ee02a801126964a7c03082e90bae00046dd83f1058201ec1aa817480f70ba42eb8dbb07e2000403082c12ade0154008934b253e05d49cd822b0a4601ec6ac845d082e05aa160c2b51a7a23a20bac05505d2175c689956f02ea49c2156c00111d10a9e01d85d700aa0914a8642a588b63a2413c429d9bca09ea014cb4912fa00a458a4287969a2d0c1f48b6684f70154301422180aa091210ec0550b81071e4da84bb1359044e5e982a900aa2b1408981c700224b248f24137948a29042438eec822704dc0538b530226087461d8c37090e1b5210ec13716a60c8a0e4c01123c9071e5cf8baf05722e2a09bc1371341044e1548bd3158a02840008113002201546f790f71c260f7c689815c82273c740e481130cce442403087bf0142088406c82d6835b015c393413793660ae44c7413389862912074c05500225662047ceb71851016e02b958e806739ac7ee8033054d015602a808f0bae1f1c04785ad014217f402d80010b6601542eb8eb707e64fe400280e90bf616dc09b9005009253340994137811e16b42d9800114ca1b2c05085fd00aa0fcc2fd80190b6e071c3ce4133a98a1f54739408f80aa175c02d808f07e202bc05083f30002006435d88410eba04d489893f90ca20cec13c8c29114d023e02a80a107e617ec02d93f9298a015405083f30b0a0d242da8019000204cc04785fd0bf6175c3b7924518f6130c52282f9053904ce02a858501420d242da82170032000404781d707e617f42fd85d700b6018475b955704f6319c2138c96811f0154050858507e617f42fd85d700b6000400c93f9069216d475b808f18ce3f9c21780fb00922bfc11a408f80320154050808f041602641ee8133032234ba099c0a100b601541f993f90bf6531402a80a107e620d2047c585014201541f9870d076e0f742fd855d03e2127c24e804f00920a1a02ac0a1011e06b42fe8137283217d402d800107ee018c02f80550b0a2b449ef8da5107e0d2475b868b094a189491c841c80ab026409b94190bfa17d402a8001003204cc2d680e91cde087480284d50e46204434382c0843b03a400285f500b6000400c80491472315c1588e6a826717f404c81370bea015400083491a4e160c646813300920532099cd272ac600643e7924915960874a18813306090a1e0ab8286853f00045f0429d97a600641528af2841336ec10442258002027c14f820880b7028402a805b05a2006415681ec80b7) (q (ReplayFast.packedGroup 6 0xc3a06dc0df00ce036c10e86b300aa0a3400c80db01c203cc00c8049248a4c8400c87d1023604544ca82830d621aac04282d9052e0a6411840e181b6087206fc05505c9036e02a825305c901ee88b807a819701544ab40afa626049a018c0550062344a00ec3f30039006e12c825b003636ca043c475046e1c3a015c989000a24f200ec2d10196021c06d827b0bae02bc1bd801d010e018c0158de5002a369c142402b8bae0464090802b0182015409f8603204a3b446f2801529023fdca7e87068197021c06580db9b7620841c8827a81970a7405785d7074a01543018e9f002a369c0fa40af853a021c13d8391104236ec00a8da70bae018c1128055048a02bc6ee8e9f29fa04f2057c08704f60e444108dbb2bae015401380db0455021e01e808703721bec37b86c10bae007406580af2b02175c00e81b90d821bdc37d8087107e032e02b88cf1ada032ca3e408780aa175c00e8603022a046c1c8883b2bae02fc087406d842e0bf403680570132237c1468cd10262012416191eb1ab501b62ca821705de0d0c02689571c0a3ec2026c06705c9010e03680871016267402189d50cb61bb4070848d0922121c4e589b5139e019c4b3810d0cea01344cb80990c5a019c0849107023e012498e839117aa368a026c06712ce04249b28195133a06a4442805f220e194c0d189970c5e18d406f8217009a3e4c8178fb5036606dc0ce410d80ce259c2a8809913a50386498809913a615444b382c71fcd01b64d4899d008627540369203136901b60368191044d01b64ea80e1091a272c24389cf26ca524444281af00ae017c0d1894900da0c12070c9a913aa1bbc043880b133a010c32d86771fce265c164949f044e009c0704087933a010c3c3808723fa26a2043c08705f2089a043c99d0086021c4ea40df932e25fc4b381a71e4d021e4cb897f010e3f9c1638967034e3cca043c997032a25fc3a4848d0922121c4e589b5139e021c163809912ce274c0d3855103c5021e9b28109110a06bc02b80ef00022524184883b00db12c434b89d0809b0bb44cb8247133d010e4ea82af132d009e021804d04f6037c1f9838f00320dec9a5802707c600140a5805702a2021c04c929f00be00ec422811900ce1c2c1ce80a50592479410b82230dc2460c145810d0c9a01b409488ab20b904a6062924d239904361bd8da70252472206fc043009a09ec01383e30296034c42294c507c20ba2069c0df026e0c6a026c2e505ce01341f18005004e010c0ad80d300ae118c050838f21b604340eb804909f2203448884e5047d04361f1815b00da021c106830105f20432180c2a900ce25643a88ac6841b019c13b40d387c6015c231845b02a2083418380d306020e6a106cd1722b101b61f18057004e116c0a88019041a01b41838301a2b6155c069415b87c60014326801907c6009c02b80c704f2083403c837b0296056c42f8301060f01341004301800a04fc06c87bd066a41620adc019004e0f8c036820d02960f744224043851a0f8c0218011029618a2021c3e300ae009c00a94fd0032369c13c839900d9009e6f281bb004e010c1f1814b02a204dc2fc402787c6015c021815b0296054400c837b287e4d4422e85f9009a079408c82c5073a0b94160934b004e44fc19a88bb11650bde2229024816b05e47948fa723aa02d2179c099255d000600090a0811f0004047424f8002093a0b5c00102d506a600081a882f700040bd402b800200aa009c0010025042e000810a84ab000412a42e380024ae2160c00128a10ae60008934856b000447a42a780020cba143c001078909fe0008ee68487000478f423b80020c92112c0011349086e00090c2842700049e442098002370a101c001224502fe00080be8403000484641f78002357a0f8c001207902d610d80b50b7d07562cf82788393089447140e3806e038c878879107a2206481441c7801a003ca62419b9ffa552c815417588aa033e0678280826f003417241358f5a028206ac0552a3a0352099c2b705720baa074c0551259037e06f809901d200140ba8c3c81d3026406f8a31098230ca06fc13323c6037c0068055000203a400281350bb233347a7801f04fe30a209ac6f70a0a1a2c0ea40e9831e1bd409983210f0a1f148f180df0cce03ec26080e882670c7408940df8266037c154809c81bf037c25f91e301f604cc06f84af097e015c0068def2b9a563c62e413381be130c18e800d158a04cc8f184870eea22749628a4081bf037c4da40ff9bde0c6a074c005026d037e06f8c77095a318a06fc0df18f6003418e8ac523c6123420f824b18d9037e631800d063a2b1406f8a46801b03fc074883500aa03fc0e486c301d204d418e8113001a31ec8f1841f091a4a7c8c98c6d056a266420992c0801b003425f8c60801b015407f81c90d821b8409a831d022600340c583210f021da40cd80a502c2439c74d81b1265e12fc611419b826a015407f81c90dc20c740899344801b263c34d800d038e12bc20189ae81ff07c409a831d022603fc0cd91e3189e064408488130569066e0f88135063a044c0cd87850e3e3a5415a40ff83e204d418e81130336004402a82f305fe54748f180ff235a313c0e389b51baa12bc4d840ff975e2e2c5d58bb11736123425780ff024a2eb49628b9483e3004402a892d0dee20d20eaca431eb1) (ReplayFast.packedGroup 6 0x3a437b94c51e45004e00680992416003c02a8de50026014400a85d505d205f401182cf22e1004e00781e71bca0034034804b0e1a015417485d700820edc009855d093a116405e4013801e015423194fd0139003e006803b001e1c340d0809a8023016c001400f81a6009c001837b001a01542f3827b072a0e1cab78007013e152c10b8f2902f23cdc7968f1b077a1ffa006c00d0022000a006c0bf06f60044007800c8023009c006400f804a027a006c067001a003c0f28210801f003c00881c6801f0884007800d072a004409780cb00060094185400f8022003409780cb044201541ca805b255600a2006c013001e024c033800d24ae004402d94c51d420186030830a812700440078067038d003e009800f0053019c92b805b02460c2a007c0670026495c00881030442003c0a388db012600a40e4924502fe4942009c067004a0584033800d00ba01540ad822b002204a4030810304420aa402d81190242047c41d80b3060a05ac16e8013108a38a47a083e108f6366c05d88bb23c50586033800d00aa056c115801102520184110802500b60464090883b060a05ac16e88451e820f84a62415b8bae019c17440bf80ce0032047c2170439008e1a1802280f301542f380791ea2424c7a5407980aa179c27981dd212604e2037c06f000601542f3803b2a82008c088833d000e027cab783871ea23d2c639821705c20c52037c111067a008c06d8f5f07fe0fec1bd83cf070e3b14170803706961e2c3cb806f2262001cab7854b00d63d447a582511c960e9a037c111067a00ec1fd83ff070e36ec170805f06f6036c01182b5057201dc03c9223009229da011c39902220cf406d802300de4c7446385e70bee17fc17483cf1cd6542c7f5880f04f23f8405f83d903ce146c0478fe6817f044405f8fec80df0a341cc870d000644c2011c06f00463c9a037cf27263a026400185e701b6231c2138111067a00e4037950b1fd6136c34d830a80df4c742fb839903ce036c115815b007a045408d806f0906234c2fc415b81b6044428b8399284e109c9088ec502b61ce43c993dd062d056e4638c1704d24a647e64023851a000c01141119fba03f604980a081c308b4165823a812703f40708de503da37941ca80e11fce024c1c391f7022104e67cc8f4b03b64152088c8fd19ae03eca6683cd031103f606d8fea817f110c7f3408b932a02ec4c582b30116286205ec869013b0b3c13c403198921bb405e8031013a007461f89a3014202fc1c78705239a04246f785970592000c0b640bf98921bb4018809d003a30fc4d195ab0e0902f60338030813b02fc018c9a31866312424886ed017a2b1c41287050272306c61f85d70062086402d809c806300c42618c4a817b268c6198c4909223dbc3e181110f821da40c680bd014a05840538ba102723a6c8738c1b036203f4154932e81fb004407e800f298904e64d18c3309223dbc3e18111031a02f40538ba10dda1c1461f815b188d02fe05f81390416059c00082b5035e086209cc19702e2018c0008139108a086c1734139827205b20b8c219023204840b885e5291505c610c8171035f12f451d816d24b609e20cbc02705ad059e05080bf1b76019c5638c47134606341fd838f032e059c0c881af21b60fc45d090370c22306a0d7c3ad02d9065e05f8dbb0416019c44985cd239a0ac47f340bf9346063405f8c470de206cc17280670002065c41f87051d7230fc38e8ba121b652341f640bf807a045408d89a3031a06bc62181b700be007403380a1187e2b1c45c838f231e199c23b82cd25e21c6c60d80bf22be297441d8341174106de01e811f1866051c5a18c490142009424895411fce37bc15841af807a047c4d181af1866051c2428b4318923f9c01282b124224de419980a7174106be02b8219035e015c10c84c318961bdc000883f0502036c8d2816c832f2b1c17281b3032e47320d9c057043206be07784bd04f1065e6238001107e31244d1818d0aa220a40cb8c3f26862e820cec36702120d920ccc3672085054688d8eb90d7a3dc205dc0bb02a2286a05dc0bb17b606640ce8095004e0ad20cec0bb17b6066403193b1033906860138002833b001418185f10ba1066605d82d717b502ee05d800304cd056e1c2835d1b4105462608bdc829f14ac109414b83ee0b9a007c067001d04f602b82ac826f01f40ff412f80aa5662096c055225904a602a8766824f01548f2410f80aa1802085c03b02150436225831881ef13a40d040f3842e3262070d419041d037e22784d0812f025c069c3990141021e1158087040902ee1bd809785ca016e02b8027052a0384013805b05fe037c05d80570132036c1649211012e1b0c11580d301ee109c079828b117e0434269900f240d0436455814e81ef016c02b864d01ee53f409e8d5922f903de90888bf06a613a4441409780ae026416480bb01b6037c07091e5261e484417f8191086e016c04b8d45117e03cc369828f0cc2066445440f385aa03dca06845c812f016c02b84370322026416480bb01b6037c07091e5261e1c3490882ff0552193461481cb012e0afc45140e18176026404240df802202ec04c8085004e0c6c02b819102aa04b402d8437000a004405d80db03ce509c34c948521ce0ba41db82932336560205dc057032204bc0138154816f02dc05d408d811a)))) (q (q (ReplayFast.packedGroup 6 0x1cc13683cd00f3028c10c84b1011226ea039d3e517aa0d9c011406fa7ca44fc07a80a080c3036c7a186f9010a04ec030806f02d21572037cf430df2021409d868b05a601cc20a841700c201bc34b8653112601f432440738d164d1c252808502ca1be419580191e8501be345806f094e0b4c5fb86f91e8501be030800500f6447c2c88083233a0a0c6d482f1003210d408e8edd03e101860378061238501be00183352616172c057801905163d0c01186f9010a0b9409d834f01420a1c9ce87b10a89018619e846280b70dec0758003261607ac2ba4055803a3ff4006930b033600640008f3900b6012402a405ba616016c090804a80b74c2c79c800d205600747fe954b03ae006400080558cae009c73c4051a252006a025c15f066a0b241948296806f05e405a80370afa3c6c75f8dff1f4500de063800e805b009c016401b8516006a016c02d006e0e1c9854037844600b401b82fb0452109c10b86470c8a1abc354801f009601449d18aff00be49248d482e302ee4372028d1c110ae013603780a0809713bc2f682090092215c793800116ae044201bc003006e1abc354855922a900de17a8037033e3794612403780061b1c6b18282805b000c01689950c8a191c114800105f602ec213821703e60af401b82c9002a0124149814b036900de79381c1022100ce00182e4805b0e1c0018027051a4c82014c0030099008e00182e68023000c1fd400f8a1e444c40c40018006409400082891ff500060008011205a003c2158175203d003e001828d00463fac008902d1e6e00e4000803d20523db415583831ba63e3c7708263009e085c7ec801f119e003c0398f6b0ab9008e08f800080230004008811f1fd5004600180231f1e110c79b80390021008e2218001007a013c011837b070601a40f490288047000c79b8001023e3fac0148e4080230aac008400fa5e6359a000d02500060a3476a801d1ff61114011800f06f600dc8148ded11fe1e5439d8f37034a380c4958ee1038a3fac10b801f0002407c21c813f04724bcc184400181b245e4000884325e5008e007805f00ce007476a8023001a012479b8ffb204a11148148ded06f621cc7ec8cfb09ca00b402c902c805b19ac13a80df09865402011c0030051003e8128003001e008c014c28d1ed9008e001800f003a3fec76a828d088a075c9088f37205201241c1804f10e6394c7ec400f9e6e00747fd8ed5204a11140118feb001a40a46e98383038a0694770800f042e1d6407292f30109008e00180f9002100760018288802737940a14011851a40a2007cf371daa003c701826f038a3fac00f864d058a4952007ced505ee3fea006c28d00070044069802904f600441ca8013001e015411581ef1d0e004400e800d00be026400182a90046049c06a8ade804702640188011001a017c03180030242007408f800f0dee080c011402984f600440018119020622e41ca801d0242026408f82a90026003c02a8e87006201449948fb123b6476418988f1088a000408780c10dc20314a9380e2804b025c18540038142004c007805500220e54743800d002202841cc805f013200741c783950006003c2f3803100461bdc09780d522e200ca011c2190986008c57582bd1935008e10c84c3044e0a8c6404013802600442d5800f00aa08ac0258029005a0e54011800f00aa0094a858051806225d41518b5c804b008c014804b005a0e5402880d3019604dc02480cb0df60034924804f004a1504120855d03a100b6011800d005a02646154051801e003411a8a788097034c13d402d8b560154007822a805300a48b1800f0322015c0aa40298b5602640148fcb07660154007822b001a0c2c0428f0b06361bdc16d4029813201542d5800f045600a400a830b0d1604b2014c099001a01542d5800f04560aa401185e700c2176412b8049015629b462b8a7505d61dec0784025839e33140e640238046003c02a8fb0804716ac009c01d0023003c02a8011002600fc01180252a1602640128023028e0044009803f001a1c340898029005a2d244b893cd017100b6050802d001e003402a8e87045616448b2827310ad00b600780551d0e385c05694c4805300340898133132a1244a554025804a00a404c8030805303eca554025802208640118013007a003c0128ec5028a39aa012c0251bde00340254025804a0044009803d007e118ca7e8278804b0044009803d004608640a3802d001e01542f380250af200a40888ec5097a44140a28e82805300340088013007a008c6dd820b004a13bc9d485cd032a45c2012c02305d20094006802909ca150c2ef829f01f63f9c025c099056100a6011800d0022004c01e8dbb04164ea42e68195006200a456a82eb22e2480a014c00d0022004c01e80231b76082c9d485cd032a1c34012827b1c2e00a48b8804185c20442014c00d0022004c01e80231b76082c2e681950062060c0a3802d04f2084c708917102223f9c1c180790dea06fa012c53700a1008e012800d0046026401882a923c603fc07d40258132008c018801104320ba408c82a9002600fc01e91e3097a03ec1528279129a11bc0ae814f08c5008e0088013007e003c02a82ce80270034034804f2416004c13d804900460ba4074817300821bdc1758f23298a491408f81408047004c0068069009e482c7118049001a) (ReplayFast.packedGroup 6 0x52ac2488067163900e6009802512d60c7461591fd14de1e1438f8789160a478c01a8b23132a08547b18921033a2c8201ac4b9097a109c10c8005245d009601a8025013500d600980e9006a0bfc0514035898201f2012c4bf00f9003e1bd8111004a003c7628f27240a1e5439d80130ff24a8c02a8f27001e0dec006802501b60444009808100923b140eb92a3026209a47e6881d003e06b402680b2801f00f4012811101b60dec033805f022a046c009800f1ea2481477092a30f16434401a906f04d640cc12488cf03520074035867d20ae00347df8e8303ba15fc0fe80e103f500d61bd80250222036c0078f51240a1e2c3cb8115023605d483180350352007482b88591f7d00d606d800f06f60444012811b1ea205d483192050f161ebc0098ee100ae00f47f384690bba40cc6a6937d209e11941c8889503b9003e79381110236045402b805f007a009419e80db06f600e401a827f0352007433e8e7b1bd6392ca7387130d4a003c020800d25de15444294041804a046c08a805f007a00d413f867d02220cf406d81a91cf600e400e8deb1c96003c1bd871300d648143c587af0f2e434402b806702ea003410c804101ee010c0c082551ac608ec1168dfd1f723ed43a68fba80871a6c0778067007a47ac7e14041827212dc0764035870e0094088833d046a09e2012c111067a3f9c2138041004a033c7124025808204447f3842b02ea3f92010c3ab0021007602f81a2802b03a4009c01d004a085c0098075000200ec27d8035004235b403b8153123a1cfc0bc80151c1e1114287834d0f2a1cac07380430d36011411e801f01e9011633783108087085c0098075000200ec27d8035004235b403b8e0f0a1e00940bc80150e7e054c222834d0f1a1c0c3ca873b0f161e5c48e82011b76010c022805303ae019c19b80bf1e363cb41c1837d277a530c46680a1079e0e32029c0010a1e085c27d88231ca22f6477181351e6901160e8830a8087004c01d821709f600d40108d6d00ee00946dd807500020ae4019800d0292019c06c4021804204f45cb4035804e004a012c3870025005610b807e802700d404780350002039401281950086004c8ed9225002a239c99484431f62000401a82170cde4cac16382c305e602f41bd8da9065a13ac07c87910d3e1f9c8ec8057022e144c478827d0162035c60080030b3a03ec9688a62804b010c00a88e72652000401a8217008a19bc012932a808b010c00991db244a00544739329088600042868fb1006a085c05c834d0f221f9c02288c70fba501407c4045806a085c0124043802a239c9948001006a4cb433580e4802700544738fb12652000401a8217008606546f2932d002619ac16382c30652265417580490096014c1488057008a081a021cde5002a239c7d89329000200d410b932d0cd62654185940500ae0cd201ac00d002a036c47393290002085c996866b006a03cc0308994806b00544739329088600748ed401581fa085c06d8085002a047c06191d900024cb47d8864d1a2e109c6d48043043e00d40908119108a0124119827c80873ec410b8d171b5219348f580011c7e010c91a8015042e0c2c1638195058626140248e4901e1010e8f58015042e04fc044830b058e06541618985008601242ce80f081874764000932d003e024407c8441018601748ed838301c621cca77408581b6021407f8091118e00cc033917081ff015c7d882170fa2065419583090c9a1b0416e84552221021607e80db118e00048ec800d265a19c404287d101fd02160008217010a4bcc07c8265132903fe00088c7265a19c407240fda65250ac1e940fb843e126473440f99e4a087c73440f5a9d63c92079c1d50005024600e82ce8007000c04840f1800609da075c003032503a600181c281cb000c07940df8006386206ec00320b103660018cd081ab000c2a940d3800636da065c0030dcd031600191ec817f000c43140bd8006371a05cc0031c8902d60018c8e815f000c98e40ad800615d2055c0030df9028e0018a26813b000c4c3409b8006304a04cc0031429024e00183fe8107000c5dd407d80062fe203dc003196d01ce0018cb880db00641674035803200047398e3f006a4104734805d1cda23fc3ca873b121a006410b92f3003e0214036830880bb06ec51b4047807e004c02e81bb070e011c1ab40138026017606e9320802706ec92280fd00e6004c175807b256e017401f80db08a605ec0d18243132a3ec41158b7d04e20ee203dc047273501ce0508f351e7201ec7988f33264210b4793866d0c1a036c0008d570fee1c0c3518507072a004c1c382eb08d607b471f8f2b0f9a01cc796407b85424c82039c60d0af6125c6f187a50fce1ecc31d8487080d01be001806101b601bc00082e5037601cc0c9802700f618cc08f805480f70b3c5b4407980062d2a039c07300de036c013932880e7000c03782e500c2036c00080a107f601cc1b38bd50f3101ce00180730326121c65b859f192501ce001859d0b42323a037c00300c2036c000807303250186030811f00dd018606d8005013e018403c807b011a01f447380a280fb09c43378f3280f739e41388e3e80f3027c735808d00e7000c146924480df028400182e526160e54002809f08be000c00c800100c200140398453059e01bc03c830c80e7000c1728061000a)) (q (ReplayFast.packedGroup 6 0x24060824d05820042017c0a107c6094c1bd8217023e0e547af8011003e043400c400381ae000a003c00729dd00b6116823a8057001c4014021800e3cd200fc0071e5100760038f328033001c7554015800e3c9a008c0071c7d002e0998030800f001c0dd80070016004419e802306b2047c0828110802300fc12484571bca047c023400b800e06ec0038a3700460cd400381bb0016009c0058007007e036c0118355273601bc27384e9225208ac12f825b242201c4147916a8017001c011833d022201740fc40078022047c008800b00660dec011800f04c604140ba8013000e3f3c7ea86171fa50046005803306f6004c0118007003a4752005c03306f6004c0118007001600f412484271dc200447fe8271023e003a008c007002600cc1bd800b007a09242138ee1019a036c0008d671a1a0b2c7d38011070e39b2008c5110026001c91b91751a05002e019837b0026001c00587f31dc1002e011803301b600042888013000e05e40d587390f26006400a87310e7a02841c7805900ce0044371822d00150056019837b0026001c00a801d818e3b8200cc17900b6470ca7e834a802b008c088826f1d8d002e7f781bd1f09001e00581d7003a00c4009802b000e036c00a837b001e077c15b8001001a3fe403594e6802b075c0218015009e002c00e8031242201a401e8023056e4c2c686858c802b036c00581d7003a00c4009802b000e08ac000800d01d200b47d78fe91ff239d403582b7057a539c40b8f0f12f9002e0218007002a007c00e8023024204640eb9515009e203408f801900161a54019401980320142005c019066a01940da88d305be47ac0054015809e075c00f8313003a357400a823317f6211200fc11f0032075c00e80130056001c06f80010a22014c021802100da0c2c34d801f006d008608f81210096008a00ec023034e06540eb801d03be00bc0278021001e047c161880d00964d8c6ad867f020247aa010c04f01aa01a401e80210261007601181d7003a48440568049009e01a401e81311ca6481a00ec00d0046069c00381d70092007401a811f002a48ac0ac403583ae001c0118049003a39d4098800f00ae0aec046401d832a036c17c82ed04560084098823b003a564c11980c8805b075c0ef800f01a900ae0eb88f3009e0a6a00ac0050242047c011805305860052010c121023e0b0c17d8023002b356c8f5804a800f001c00a8027001d00560eb8aff0085001e0eb800d125e075c02f800d03be07647c682a9007600549b181d30bc2377c09e8006802b041c0eb82a9035a001a008c02104a6000400880d301e2000c00a804d0061004600a8021000a3ba4129802d01420014048821909622b940088ae28043004c015800502b2019c010402b80ce036c022401581b60054033800101b2004c00281590043130453c401580ce0be417d801504c227c200ac2fb09861304575401181b6103c0088093217a0dac10991ba8023008491e4003800600a4039400383ae000c008802b0982026417c80148057075c00880db0056004c000859b0982078458b402b8022000c17c84c1097e0bec50b4011806601cc4c18011043206145de8035024a020c2a88039230e2edc8db810900562ecc4d381cf008500d604185511306123401c81508057260c04180a922ba12c41ae859717710046001801305f22c32001c03100e63d6c00880830062130425c91e300060262008c0db000200c403a818b00e61bcc008859b177a1a8c0b74011802200cc5e78bbf006201d40c580730aa20af40159187098204945e68035142d004601886f30066036c03a818b00e601040508011177a154415e918702de227c5db4041800a036c25c8041024901d6009809d12d2260c03a898104a600042cd8989000a130449e407586f600ca015c2bd091a12ec78a84bd005501ce0ab8a8a80d73fe41e58e7480a7014c019806b012e003a035c03300a6003c00980e901b6000400280250062004c0c780e900a613f42e380050156015c011830305920b6c9034053806204cc011404581b2000201ac0570322092c08491b700be22140318097054e011402480050299000e01980f1000600d402b8191021246dc02f888500c6025c1538049008b3da42098fc2806b004c07482ff016a12fc039848700f500c60188035097222c4260825c806b00d401880db000a0106048802d013d00d635c8035008228ea01ac0db0069010e006804880730aec0114035802601e4000402581d6154406c40238046010c002893f09822642011c053000a26540118025007202ec0228035031a289403a85cf270601ac5f88be7295606645fa406b804a00e405d8045132a01d403580a70b9e063437884c1079a54ac9108f21036203441548f1d011501d650784c1171901ae37885cf014e061c87980b70e3e19c43f7816280470f3c011405381b6011400080251722009401c80bb009b063435b9230806b00940228035024a173c0c6804d132a4e0c0338be8809b00940228035024a173c01c80bb031a2a847458994808b011401cc03905f200e417d8bfc808b00d406d80bb0142010c0198011242601140488279295606745fa4045800a152a021cbfd01b6000401a80dd0072134c020d073012a009c0854039808600e405d801305fa0102021c0130c41010659584bf163d00e64ca80390026) (q (ReplayFast.packedGroup 4 0xb0c0c6802301b60004010800f000a00c40138006801f006400980a1001e007c2a89187002e45bc05780488043006434d8033018a009401040338d3601543198034802b047c34d863300aa031401040118026000c01480230fa204c402b80150062130c008402f8c5a00da00cc0130065004600782bb003d000e0148013005e005408f8019000600c41f181450021000e0018052804b000c01240378006018201ac00301d500ce00180e88063000c0ac402f800630aa016c0031295007e0018a84803b000c4bc401b800625fa00bc00316f1003e0018b84801b000c4be400b800625b2004c96f000700cc006800b00ae006c0078023001600240ca82fb00ce017c19582ed0d86000c02491450256130ca354003832a0cac3628115005a000c00b401b823e002e00580230012019c098400b80120b1c004800b05da008c17d864d00aa0cd431c801b0091002e005800905f20f8a005c25304560024194832705da0bec005802305860b1c02f8087066a47ac0e9804905d651b4743822e8017009c1a8834f004600241298329064e0bb417c82fb0586017c043833510e247ac12785ee8013002401180670015002603380a10062094c007802f000a032c02b805f072a018c08c8f5f054e029409f825306f6085c000801d003e00649a284450e0e) (ReplayFast.packedGroup 1 0x4009800300320034014802d0aa2008c00882c30016005400d800505e200c400484bd005600bc00e40018002047c00840018026000c01480110552)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33772 : (runProg 6 (evenMask 217) (s33772,get4 s33772 0) p33772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h46 h48 h68 h72 h76 h82 h88 h90 h94 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u1 Z3 1)⟩,⟨Z1052,Z5080,Z1052,Z1052⟩,⟨Z2083,(R Z5566 u90 90),Z2083,Z2083⟩,⟨(R Z2907 u88 88),(R Z6604 u40 40),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z238 65),Z4186,(R Z7761 u108 108),(R u65 Z238 65)⟩,⟨Z1356,Z5205,Z1356,Z1356⟩,⟨Z2244,(R Z5795 u102 102),Z2244,Z2244⟩,⟨(R u63 Z3128 63),Z6979,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4566,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z5311,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u113 Z2540 113),Z6136,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R Z7157 u40 40),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z757 79),(R Z4803 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1826,(R Z5415 u124 124),Z1826,Z1826⟩,⟨(R u113 Z2727 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3616,(R (R Z7307 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R (R Z7556 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5108 u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2133,Z5607,Z2133,Z2133⟩,⟨(R u113 Z2952 113),Z6670,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4270,(R Z7831 u40 40),(R Z298 u102 102)⟩,⟨Z1389,(R Z5228 u90 90),Z1389,Z1389⟩,⟨(R Z2342 u110 110),Z5822,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u46 Z3189 46),(R Z7028 u108 108),(R u46 Z3189 46),(R u46 Z3189 46)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4672,(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨(R Z1629 u30 30),(R Z5332 u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2573 113),(R Z6184 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3399,(R (R Z7195 u40 40) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4849 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1874,(R Z5455 u102 102),Z1874,Z1874⟩,⟨Z2773,Z6414,Z2773,Z2773⟩,⟨Z3661,Z7395,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4020 u72 72),Z7631,(R u65 Z66 65)⟩,⟨(R Z1180 u88 88),Z5151,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u46 Z2149 46),(R Z5718 u102 102),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2990,(R Z6904 u82 82),Z2990,Z2990⟩⟩,⟨⟨Z406,Z4366,Z406,Z406⟩,⟨Z1425,Z5255,Z1425,Z1425⟩,⟨(R u48 (R u46 Z2363 46) 48),(R Z6036 u82 82),(R u48 (R u46 Z2363 46) 48),(R u48 (R u46 Z2363 46) 48)⟩,⟨(R u127 Z3248 127),Z7080,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z676,(R Z4758 u72 72),Z676,Z676⟩,⟨Z1726,Z5363,Z1726,Z1726⟩,⟨(R u113 Z2635 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,(R (R Z7220 u40 40) u82 82),Z3505,Z3505⟩⟩,⟨⟨Z943,(R Z4876 u72 72),Z943,Z943⟩,⟨(R u46 Z1932 46),Z5481,(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨(R Z2803 u102 102),Z6464,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3760,Z7433,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z4127,(R Z7673 u108 108),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1287,(R Z5176 u124 124),Z1287,Z1287⟩,⟨(R Z2187 u110 110),(R (R Z5759 u102 102) u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3057 127),Z6936,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4470,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u94 Z1483 94),(R Z5278 u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2518 49),(R Z6082 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R Z7102 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z735 15),(R Z4779 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1786,(R Z5384 u102 102),Z1786,Z1786⟩,⟨Z2673,Z6316,Z2673,Z2673⟩,⟨Z3563,(R Z7256 u82 82),Z3563,Z3563⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z5062,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z2010,(R Z5537 u90 90),Z2010,Z2010⟩,⟨(R u127 Z2850 127),(R Z6552 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3814,(R (R Z7504 u24 24) u88 88),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u1 Z12 1)⟩,⟨Z1064,Z5085,Z1064,Z1064⟩,⟨Z2105,(R Z5571 u90 90),Z2105,Z2105⟩,⟨(R Z2911 u88 88),Z6622,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z261,Z4202,Z7768,Z261⟩,⟨Z1366,Z5211,Z1366,Z1366⟩,⟨Z2250,(R (R Z5800 u102 102) u124 124),Z2250,Z2250⟩,⟨(R u127 Z3152 127),(R Z6994 u40 40),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4604 u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5315,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u49 Z2544 49),(R Z6150 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z7165 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4812 u72 72),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1847,(R Z5420 u90 90),Z1847,Z1847⟩,⟨(R u113 Z2738 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R (R Z7314 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3984 u72 72),(R (R Z7564 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u94 Z1122 94),(R (R Z5113 u90 90) u124 124),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u46 Z2137 46),(R (R Z5623 u102 102) u124 124),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u113 Z2958 113),(R Z6682 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4282,(R Z7848 u108 108),(R u15 Z309 15)⟩,⟨Z1394,(R Z5234 u90 90),Z1394,Z1394⟩,⟨Z2347,(R Z5845 u124 124),Z2347,Z2347⟩,⟨(R u94 Z3210 94),Z7036,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4688 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1645 94),(R Z5337 u90 90),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2596 49),(R Z6196 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z886,(R Z4858 u72 72),Z886,Z886⟩,⟨Z1896,Z5466,Z1896,Z1896⟩,⟨Z2778,(R Z6424 u40 40),Z2778,Z2778⟩,⟨Z3670,(R (R Z7402 u24 24) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4028 u72 72),(R Z7647 u108 108),(R u1 Z104 1)⟩,⟨Z1248,(R Z5157 u102 102),Z1248,Z1248⟩,⟨(R u46 Z2153 46),(R (R Z5723 u102 102) u124 124),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R Z3012 u124 124),(R Z6909 u82 82),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4388 u90 90) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5261,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u46 Z2368 46),(R (R Z6048 u24 24) u88 88),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u127 Z3252 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4767 u72 72),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1735,(R Z5371 u124 124),Z1735,Z1735⟩,⟨Z2655,Z6260,Z2655,Z2655⟩,⟨Z3515,(R Z7229 u82 82),Z3515,Z3515⟩⟩,⟨⟨Z952,(R (R Z4887 u72 72) u124 124),Z952,Z952⟩,⟨(R u46 Z1942 46),(R Z5492 u124 124),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u63 Z2808 63),(R Z6476 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3764,(R Z7482 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R Z4136 u90 90),(R Z7681 u108 108),(R (R u68 Z190 68) u72 72)⟩,⟨Z1296,(R Z5190 u124 124),Z1296,Z1296⟩,⟨Z2197,Z5769,Z2197,Z2197⟩,⟨(R Z3068 u124 124),(R (R Z6946 u24 24) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z484,Z4494,Z484,Z484⟩,⟨Z1493,(R (R Z5283 u102 102) u124 124),Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6100,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z7116,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4784 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,(R Z5389 u102 102),Z1798,Z1798⟩,⟨Z2686,(R Z6332 u108 108),Z2686,Z2686⟩,⟨Z3575,(R Z7264 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z1006 68),Z5067,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2024,(R Z5544 u90 90),Z2024,Z2024⟩,⟨Z2860,Z6566,Z2860,Z2860⟩,⟨Z3826,(R (R Z7509 u24 24) u88 88),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R (R (R Z7546 u24 24) u40 40) u88 88),(R u65 Z20 65)⟩,⟨Z1072,(R Z5093 u102 102),Z1072,Z1072⟩,⟨Z2112,(R Z5580 u90 90),Z2112,Z2112⟩,⟨(R u49 Z2927 49),(R Z6632 u40 40),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z270,(R Z4220 u102 102),(R Z7803 u108 108),Z270⟩,⟨Z1375,Z5217,Z1375,Z1375⟩,⟨(R u48 Z2259 48),(R (R Z5805 u102 102) u124 124),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3163 127),(R Z7004 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4618 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5321,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6166,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u68 Z1854 68),(R Z5430 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2745 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3637,(R (R Z7319 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3998 u72 72),(R Z7573 u108 108),(R u1 Z41 1)⟩,⟨(R Z1154 u24 24),Z5138,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u46 Z2141 46),(R Z5691 u124 124),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2977,Z6706,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z343 79),(R Z4306 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1399,Z5240,Z1399,Z1399⟩,⟨(R u48 (R u46 Z2352 46) 48),(R Z5852 u124 124),(R u48 (R u46 Z2352 46) 48),(R u48 (R u46 Z2352 46) 48)⟩,⟨(R u94 Z3218 94),(R Z7043 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z648 79),Z4708,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5343 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6212 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z917,(R Z4863 u72 72),Z917,Z917⟩,⟨(R Z1918 u102 102),Z5472,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2788,Z6438,Z2788,Z2788⟩,⟨Z3699,(R (R Z7409 u24 24) u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4040 u72 72),(R Z7660 u40 40),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1273,(R Z5162 u102 102),Z1273,Z1273⟩,⟨Z2170,Z5737,Z2170,Z2170⟩,⟨(R Z3016 u90 90),(R Z6915 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1469 u30 30),(R Z5266 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6062,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4771 u72 72),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1753,Z5375,Z1753,Z1753⟩,⟨Z2665,Z6288,Z2665,Z2665⟩,⟨Z3531,(R Z7236 u82 82),Z3531,Z3531⟩⟩,⟨⟨Z966,(R Z4897 u72 72),Z966,Z966⟩,⟨Z1989,(R Z5510 u90 90),Z1989,Z1989⟩,⟨(R u63 Z2826 63),Z6490,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3773,(R (R (R Z7494 u24 24) u40 40) u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4156 u102 102),(R Z7743 u108 108),(R u1 Z213 1)⟩,⟨Z1303,Z5195,Z1303,Z1303⟩,⟨Z2230,(R Z5777 u124 124),Z2230,Z2230⟩,⟨Z3091,(R (R (R Z6952 u24 24) u40 40) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z492,(R Z4518 u102 102),Z492,Z492⟩,⟨(R u94 Z1530 94),Z5295,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2531 113),Z6110,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7135,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4788 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1812,(R Z5401 u124 124),Z1812,Z1812⟩,⟨Z2696,(R (R Z6352 u24 24) u88 88),Z2696,Z2696⟩,⟨Z3587,(R (R Z7278 u82 82) u108 108),Z3587,Z3587⟩⟩,⟨⟨Z1025,Z5072,Z1025,Z1025⟩,⟨Z2029,(R (R Z5551 u90 90) u102 102),Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6576 u40 40),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3832,(R (R Z7523 u24 24) u88 88),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R (R (R Z7551 u24 24) u40 40) u88 88),(R u65 Z24 65)⟩,⟨Z1082,(R Z5102 u90 90),Z1082,Z1082⟩,⟨Z2121,Z5598,Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R Z6652 u40 40),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4248 u124 124),Z7817,(R Z294 u72 72)⟩,⟨Z1382,(R Z5224 u90 90),Z1382,Z1382⟩,⟨(R u46 Z2303 46),(R (R Z5814 u102 102) u124 124),(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨Z3175,Z7014,Z3175,Z3175⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4646,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5327 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6176 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3380,(R Z7187 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4827 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u68 Z1863 68),(R Z5441 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2764,Z6402,Z2764,Z2764⟩,⟨Z3644,Z7335,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4006 u72 72),Z7604,(R u1 Z45 1)⟩,⟨Z1174,(R Z5146 u124 124),Z1174,Z1174⟩,⟨Z2145,Z5712,Z2145,Z2145⟩,⟨Z2984,(R (R Z6887 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z4342,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1407,Z5247,Z1407,Z1407⟩,⟨(R u48 (R u46 Z2359 46) 48),(R Z5872 u124 124),(R u48 (R u46 Z2359 46) 48),(R u48 (R u46 Z2359 46) 48)⟩,⟨(R u63 Z3234 63),(R Z7050 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4751 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5349,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6228 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z934,(R (R Z4870 u72 72) u102 102),Z934,Z934⟩,⟨Z1923,(R Z5476 u102 102),Z1923,Z1923⟩,⟨Z2797,Z6448,Z2797,Z2797⟩,⟨Z3729,Z7426,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4048 u72 72),(R (R Z7668 u40 40) u108 108),(R u65 Z129 65)⟩,⟨(R Z1282 u90 90),(R Z5170 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5754 u102 102),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u63 Z3024 63),Z6920,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4446,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1479 94),Z5271,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2509 49),Z6072,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z7095,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4775 u72 72) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1762,(R Z5380 u124 124),Z1762,Z1762⟩,⟨Z2669,Z6298,Z2669,Z2669⟩,⟨Z3542,(R Z7251 u82 82),Z3542,Z3542⟩⟩,⟨⟨Z972,Z5058,Z972,Z972⟩,⟨Z2004,(R Z5525 u90 90),Z2004,Z2004⟩,⟨(R u127 Z2841 127),Z6540,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3800,(R (R Z7499 u24 24) u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4170,(R Z7752 u40 40),(R u65 Z227 65)⟩,⟨(R Z1311 u30 30),(R Z5199 u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2238 u108 108),Z5787,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3096,(R (R Z6958 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z503,Z4536,Z503,Z503⟩,⟨(R u94 Z1540 94),Z5302,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2535 113),Z6120,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R Z7145 u40 40),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4792 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,Z5407,Z1817,Z1817⟩,⟨Z2700,(R (R Z6364 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3596,(R Z7290 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z1038,Z5076,Z1038,Z1038⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z5556 u90 90) u102 102),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2896,Z6594,Z2896,Z2896⟩,⟨Z3847,(R (R Z7528 u24 24) u88 88),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R (R Z7536 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z1053,Z5081,Z1053,Z1053⟩,⟨Z2095,(R Z5567 u90 90),Z2095,Z2095⟩,⟨(R Z2908 u88 88),Z6608,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),Z4188,(R Z7762 u108 108),(R u65 Z239 65)⟩,⟨Z1361,(R Z5206 u124 124),Z1361,Z1361⟩,⟨Z2245,(R Z5796 u102 102),Z2245,Z2245⟩,⟨(R u63 Z3137 63),Z6980,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4582 u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R Z5312 u124 124),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨Z2541,Z6138,Z2541,Z2541⟩,⟨Z3320,(R Z7158 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z758,(R (R Z4804 u72 72) u102 102),Z758,Z758⟩,⟨Z1832,Z5416,Z1832,Z1832⟩,⟨(R u113 Z2731 113),(R (R (R Z6373 u24 24) u40 40) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3617,(R (R Z7308 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3978 u72 72),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z29 65)⟩,⟨(R u94 Z1110 94),(R Z5109 u90 90),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2134,(R Z5608 u102 102),Z2134,Z2134⟩,⟨(R u113 Z2953 113),Z6672,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4274,(R Z7834 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨Z1390,(R Z5229 u90 90),Z1390,Z1390⟩,⟨(R Z2343 u110 110),(R Z5830 u124 124),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u46 Z3194 46),(R Z7029 u108 108),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4676,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5333 u90 90),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),(R Z6186 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,(R Z7199 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4850 u72 72) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1879,Z5457,Z1879,Z1879⟩,⟨Z2774,Z6416,Z2774,Z2774⟩,⟨Z3663,(R (R Z7398 u24 24) u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4022 u72 72),Z7644,(R u65 Z68 65)⟩,⟨Z1181,Z5152,Z1181,Z1181⟩,⟨Z2150,(R Z5719 u102 102),Z2150,Z2150⟩,⟨Z2991,(R Z6905 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z414 1),(R Z4374 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1426 76),Z5257,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 (R u46 Z2364 46) 48),Z6040,(R u48 (R u46 Z2364 46) 48),(R u48 (R u46 Z2364 46) 48)⟩,⟨(R u127 Z3249 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z682,(R (R Z4759 u72 72) u102 102),Z682,Z682⟩,⟨Z1727,(R Z5364 u102 102),Z1727,Z1727⟩,⟨(R u113 Z2636 113),Z6244,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,(R (R Z7222 u82 82) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z948,(R Z4883 u72 72),Z948,Z948⟩,⟨(R u46 Z1933 46),Z5488,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R Z2804 u102 102),(R Z6468 u40 40),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3761,Z7451,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z4130,Z7676,(R u76 (R u68 Z182 68) 76)⟩,⟨Z1290,Z5177,Z1290,Z1290⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z5760 u102 102),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u127 Z3061 127),Z6937,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4478 u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1490,(R Z5279 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R Z6084 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z7104,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4781 u72 72),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1788,(R Z5385 u102 102),Z1788,Z1788⟩,⟨Z2679,Z6320,Z2679,Z2679⟩,⟨Z3564,(R (R Z7260 u82 82) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R (R Z996 u4 4) u24 24),Z5063,(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z2013,(R (R Z5540 u90 90) u124 124),Z2013,Z2013⟩,⟨(R u127 Z2852 127),Z6558,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3816,(R (R (R Z7505 u24 24) u40 40) u88 88),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R (R Z7543 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z1065,(R Z5086 u124 124),Z1065,Z1065⟩,⟨Z2107,(R Z5572 u90 90),Z2107,Z2107⟩,⟨Z2912,Z6624,Z2912,Z2912⟩⟩,⟨⟨Z262,Z4206,(R Z7771 u108 108),Z262⟩,⟨Z1369,(R Z5213 u102 102),Z1369,Z1369⟩,⟨(R u48 Z2253 48),(R Z5801 u102 102),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3153 127),(R Z6996 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4610 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R Z1552 u90 90) 94),Z5316,(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u49 Z2545 49),(R Z6152 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R Z7166 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4813 u72 72) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u68 Z1848 68),(R Z5421 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2739 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3986 u72 72),(R (R Z7565 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5114 u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2138,(R Z5636 u124 124),Z2138,Z2138⟩,⟨Z2961,(R Z6684 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),Z4290,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1395,Z5236,Z1395,Z1395⟩,⟨(R u48 (R u46 Z2349 46) 48),Z5846,(R u48 (R u46 Z2349 46) 48),(R u48 (R u46 Z2349 46) 48)⟩,⟨(R u94 Z3212 94),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z645 79),Z4698,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1657 u88 88),(R Z5339 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2597 49),(R Z6198 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3420,Z3420⟩⟩,⟨⟨Z887,(R (R Z4859 u72 72) u102 102),Z887,Z887⟩,⟨Z1911,Z5467,Z1911,Z1911⟩,⟨Z2779,Z6426,Z2779,Z2779⟩,⟨Z3680,(R (R (R Z7404 u24 24) u40 40) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4030 u72 72),Z7650,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1254,(R Z5158 u102 102),Z1254,Z1254⟩,⟨(R u46 Z2154 46),(R Z5724 u102 102),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6910 u40 40) u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4394 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,Z5262,Z1447,Z1447⟩,⟨(R u46 Z2373 46),Z6050,(R u46 Z2373 46),(R u46 Z2373 46)⟩,⟨(R u127 Z3253 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4768 u72 72),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1736,Z5372,Z1736,Z1736⟩,⟨Z2656,Z6264,Z2656,Z2656⟩,⟨Z3517,(R Z7230 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z960,(R Z4888 u72 72),Z960,Z960⟩,⟨Z1943,Z5493,Z1943,Z1943⟩,⟨(R u63 Z2811 63),Z6482,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3765,Z7486,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z194,Z4142,Z7685,Z194⟩,⟨Z1297,(R Z5192 u124 124),Z1297,Z1297⟩,⟨Z2198,(R Z5772 u124 124),Z2198,Z2198⟩,⟨Z3085,(R (R Z6947 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R Z485 u12 12),(R Z4506 u124 124),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1499,(R Z5284 u102 102),Z1499,Z1499⟩,⟨(R u113 Z2528 113),(R Z6102 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z7129,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4785 u72 72) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,Z5397,Z1799,Z1799⟩,⟨Z2692,Z6344,Z2692,Z2692⟩,⟨Z3577,(R Z7270 u82 82),Z3577,Z3577⟩⟩,⟨⟨(R u68 Z1016 68),Z5068,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2025,(R Z5545 u90 90),Z2025,Z2025⟩,⟨(R (R Z2882 u24 24) u40 40),Z6568,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3829,(R (R Z7510 u24 24) u88 88),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R (R (R (R Z7547 u24 24) u40 40) u88 88) u108 108),(R u65 Z21 65)⟩,⟨Z1074,Z5095,Z1074,Z1074⟩,⟨Z2113,(R Z5585 u90 90),Z2113,Z2113⟩,⟨(R u49 Z2930 49),(R (R Z6636 u40 40) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z272,Z4230,(R Z7809 u108 108),Z272⟩,⟨Z1376,Z5219,Z1376,Z1376⟩,⟨(R Z2266 u12 12),(R Z5806 u102 102),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3164 127),Z7007,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4620 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5324,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6168,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R Z7175 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4819 u72 72) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1856,Z5432,Z1856,Z1856⟩,⟨Z2750,(R (R Z6392 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3639,Z7320,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4000 u72 72),Z7576,(R u1 Z42 1)⟩,⟨Z1167,(R Z5139 u102 102),Z1167,Z1167⟩,⟨(R u46 Z2142 46),(R Z5708 u102 102),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨Z2978,Z6710,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),(R Z4308 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1401,Z5241,Z1401,Z1401⟩,⟨(R u46 Z2354 46),(R Z5855 u124 124),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u94 Z3221 94),(R Z7044 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4722 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5344,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6214 u82 82) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z922,(R (R Z4866 u72 72) u124 124),Z922,Z922⟩,⟨(R Z1919 u102 102),(R Z5473 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2790,Z6442,Z2790,Z2790⟩,⟨Z3703,(R (R Z7410 u24 24) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4042 u72 72) u124 124),(R Z7662 u108 108),(R u65 Z126 65)⟩,⟨Z1274,(R (R Z5163 u102 102) u124 124),Z1274,Z1274⟩,⟨Z2171,Z5746,Z2171,Z2171⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6916 u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1470 u30 30),Z5267,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 (R u46 Z2466 46) 48),Z6064,(R u48 (R u46 Z2466 46) 48),(R u48 (R u46 Z2466 46) 48)⟩,⟨(R u127 Z3257 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4772 u72 72),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1759 u102 102),Z5376,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2666,Z6292,Z2666,Z2666⟩,⟨Z3536,(R Z7237 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z967,(R Z4902 u72 72),Z967,Z967⟩,⟨Z1990,(R Z5511 u90 90),Z1990,Z1990⟩,⟨(R u127 Z2834 127),Z6492,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3774,(R (R Z7495 u24 24) u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4158,Z7746,(R u65 Z221 65)⟩,⟨Z1304,Z5196,Z1304,Z1304⟩,⟨Z2235,Z5778,Z2235,Z2235⟩,⟨Z3092,(R (R (R Z6954 u24 24) u88 88) u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z496 76),(R Z4520 u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 Z1534 94),(R Z5296 u124 124),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2532 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),Z7136,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4789 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1813,Z5402,Z1813,Z1813⟩,⟨(R Z2697 u124 124),(R (R Z6354 u24 24) u88 88),(R Z2697 u124 124),(R Z2697 u124 124)⟩,⟨Z3589,(R (R Z7284 u82 82) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z1031,Z5073,Z1031,Z1031⟩,⟨Z2062,(R (R Z5552 u90 90) u102 102),Z2062,Z2062⟩,⟨Z2886,Z6580,Z2886,Z2886⟩,⟨Z3835,(R (R (R Z7524 u24 24) u40 40) u88 88),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u65 Z25 65)⟩,⟨Z1083,(R Z5104 u90 90),Z1083,Z1083⟩,⟨Z2122,(R Z5599 u102 102),Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R Z6654 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4258 u90 90),(R (R Z7824 u40 40) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1383,(R Z5225 u90 90),Z1383,Z1383⟩,⟨(R u46 Z2304 46),(R (R Z5816 u102 102) u124 124),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3177,Z7015,Z3177,Z3177⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4652,(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5329 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4836 u72 72) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1865 u108 108),Z5444,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2767,Z6404,Z2767,Z2767⟩,⟨Z3647,Z7341,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4010 u72 72),(R Z7617 u40 40),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1176 u88 88),Z5147,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2146,(R Z5715 u124 124),Z2146,Z2146⟩,⟨Z2986,Z6891,Z2986,Z2986⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4350,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1409,Z5248,Z1409,Z1409⟩,⟨(R u48 (R u46 Z2360 46) 48),Z5914,(R u48 (R u46 Z2360 46) 48),(R u48 (R u46 Z2360 46) 48)⟩,⟨(R u63 Z3238 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4752 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5350 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6230 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R Z7215 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z935,(R (R Z4871 u72 72) u102 102),Z935,Z935⟩,⟨(R u46 Z1929 46),(R Z5478 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2800 u102 102),Z6454,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3746,Z7428,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R Z7670 u40 40),(R u65 Z130 65)⟩,⟨(R Z1283 u90 90),Z5172,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z5755 u102 102),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨(R u63 Z3025 63),Z6929,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,Z4458,Z455,Z455⟩,⟨(R u94 Z1480 94),(R Z5275 u124 124),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2510 49),(R Z6076 u40 40),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),Z7097,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4776 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1763 u102 102),Z5381,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2670,Z6300,Z2670,Z2670⟩,⟨Z3553,(R (R Z7252 u82 82) u108 108),Z3553,Z3553⟩⟩,⟨⟨Z974,(R Z5059 u90 90),Z974,Z974⟩,⟨Z2006,(R Z5532 u90 90),Z2006,Z2006⟩,⟨(R u127 Z2846 127),(R Z6544 u40 40),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3810,(R (R Z7500 u24 24) u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4172,(R Z7754 u108 108),(R u65 Z232 65)⟩,⟨Z1341,Z5200,Z1341,Z1341⟩,⟨(R Z2240 u108 108),(R Z5788 u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,Z6972,Z3124,Z3124⟩⟩,⟨⟨(R Z510 u90 90),Z4542,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u94 Z1541 94),Z5304,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2536 113),Z6122,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),Z7146,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4796 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1818,Z5409,Z1818,Z1818⟩,⟨(R u49 Z2706 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,(R Z7291 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z1046,Z5077,Z1046,Z1046⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z5557 u90 90) u102 102) u124 124),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2897,Z6596,Z2897,Z2897⟩,⟨Z3848,(R (R Z7529 u24 24) u88 88),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R (R Z7537 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z1057,Z5082,Z1057,Z1057⟩,⟨Z2096,(R Z5569 u90 90),Z2096,Z2096⟩,⟨(R Z2909 u88 88),(R Z6612 u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z244,Z4190,Z7766,Z244⟩,⟨Z1363,Z5207,Z1363,Z1363⟩,⟨(R u48 Z2247 48),(R Z5797 u102 102),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3140 63),Z6981,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4590 u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5313 u90 90),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2542 49),Z6140,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,Z7161,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z760 15),(R Z4806 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1843 u4 4) u40 40),(R Z5417 u124 124),(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨(R u113 Z2732 113),(R (R (R Z6374 u24 24) u40 40) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3618,(R (R Z7310 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3980 u72 72),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u65 Z30 65)⟩,⟨(R u94 Z1111 94),(R Z5110 u90 90),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2135,(R Z5615 u124 124),Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R Z6677 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,(R Z4278 u102 102),(R Z7835 u108 108),Z300⟩,⟨Z1392,(R Z5230 u90 90),Z1392,Z1392⟩,⟨(R Z2344 u110 110),(R Z5841 u124 124),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3199 u30 30),Z7034,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),Z4682,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),(R Z5334 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,(R Z6188 u82 82),Z2594,Z2594⟩,⟨Z3415,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4852 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z5462 u124 124),Z1885,Z1885⟩,⟨Z2776,Z6418,Z2776,Z2776⟩,⟨Z3666,(R (R Z7399 u24 24) u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4024 u72 72),(R Z7645 u40 40),(R u65 Z70 65)⟩,⟨Z1235,(R Z5155 u124 124),Z1235,Z1235⟩,⟨Z2151,(R Z5720 u102 102),Z2151,Z2151⟩,⟨Z2997,(R Z6907 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z415 1),(R Z4378 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1428 76),Z5258,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u46 Z2365 46),Z6042,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u127 Z3250 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u46 Z689 46),(R Z4761 u72 72),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1733,Z5366,Z1733,Z1733⟩,⟨Z2645,Z6248,Z2645,Z2645⟩,⟨Z3510,(R Z7224 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z949,(R Z4884 u72 72),Z949,Z949⟩,⟨Z1934,Z5489,Z1934,Z1934⟩,⟨(R Z2805 u102 102),Z6472,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3762,Z7459,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4132,Z7677,(R u68 Z183 68)⟩,⟨Z1291,Z5178,Z1291,Z1291⟩,⟨Z2189,(R Z5766 u124 124),Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z6939 u40 40),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4482,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1491,(R Z5280 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6096,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z7110,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4782 u72 72) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,(R Z5387 u102 102),Z1789,Z1789⟩,⟨Z2680,Z6326,Z2680,Z2680⟩,⟨Z3566,(R Z7262 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5064 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2015,(R Z5541 u90 90),Z2015,Z2015⟩,⟨Z2855,Z6562,Z2855,Z2855⟩,⟨Z3817,(R (R Z7506 u24 24) u88 88),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R (R Z7544 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z1070,Z5087,Z1070,Z1070⟩,⟨Z2108,(R Z5576 u90 90),Z2108,Z2108⟩,⟨(R u49 Z2920 49),Z6626,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z263,Z4210,(R Z7782 u108 108),Z263⟩,⟨Z1370,Z5214,Z1370,Z1370⟩,⟨(R u48 Z2254 48),(R Z5802 u102 102),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3154 127),Z6999,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4612 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5318 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6162,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,Z7171,Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z4815 u72 72) u90 90),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1850,(R (R Z5422 u90 90) u102 102),Z1850,Z1850⟩,⟨(R u113 Z2743 113),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,(R (R Z7317 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3994 u72 72) u90 90),(R (R Z7566 u24 24) u88 88),Z35⟩,⟨Z1129,(R Z5118 u102 102),Z1129,Z1129⟩,⟨Z2139,(R Z5645 u124 124),Z2139,Z2139⟩,⟨Z2965,(R Z6686 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z4294,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1396,Z5237,Z1396,Z1396⟩,⟨(R u48 (R u46 Z2350 46) 48),(R Z5850 u124 124),(R u48 (R u46 Z2350 46) 48),(R u48 (R u46 Z2350 46) 48)⟩,⟨Z3214,(R Z7040 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z646 79),(R Z4704 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5341,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6200 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z888,(R Z4861 u72 72),Z888,Z888⟩,⟨Z1912,Z5468,Z1912,Z1912⟩,⟨Z2781,Z6428,Z2781,Z2781⟩,⟨Z3686,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4032 u72 72),Z7651,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1259,(R Z5159 u102 102),Z1259,Z1259⟩,⟨(R u46 Z2155 46),Z5733,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z6912 u82 82) u108 108),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4410 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1464,Z5263,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6052,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R (R (R Z7088 u24 24) u40 40) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,(R Z4769 u72 72),Z708,Z708⟩,⟨Z1737,(R Z5373 u102 102),Z1737,Z1737⟩,⟨Z2657,Z6272,Z2657,Z2657⟩,⟨Z3524,(R (R Z7231 u40 40) u82 82),Z3524,Z3524⟩⟩,⟨⟨Z964,(R (R Z4892 u72 72) u124 124),Z964,Z964⟩,⟨(R u46 Z1944 46),Z5498,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u63 Z2814 63),Z6486,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3767,(R (R Z7489 u24 24) u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4146,Z7686,(R u1 Z200 1)⟩,⟨Z1298,Z5193,Z1298,Z1298⟩,⟨(R Z2212 u47 47),Z5773,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3086,(R (R Z6949 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z486 76),Z4510,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u94 Z1528 94),Z5292,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2529 113),(R Z6104 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7131,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4786 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,Z5398,Z1808,Z1808⟩,⟨(R Z2694 u124 124),Z6346,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3578,(R (R (R Z7273 u40 40) u82 82) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z5070,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2027,(R Z5548 u90 90),Z2027,Z2027⟩,⟨(R (R Z2883 u24 24) u40 40),Z6570,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3830,(R (R Z7511 u24 24) u88 88),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R (R (R Z7549 u24 24) u40 40) u88 88),(R u65 Z22 65)⟩,⟨Z1075,Z5099,Z1075,Z1075⟩,⟨Z2115,(R (R Z5586 u90 90) u124 124),Z2115,Z2115⟩,⟨(R u49 Z2932 49),(R Z6642 u40 40),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z281,Z4242,(R Z7810 u108 108),Z281⟩,⟨Z1377,(R Z5222 u90 90),Z1377,Z1377⟩,⟨Z2295,(R (R Z5809 u102 102) u124 124),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R Z7009 u40 40),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4630,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5325 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6172 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3376,(R (R Z7183 u82 82) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z4824 u72 72) u90 90) u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u68 Z1857 68),Z5433,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,(R (R Z6394 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3641,Z7330,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4002 u72 72),(R Z7592 u108 108),(R u1 Z43 1)⟩,⟨Z1168,Z5141,Z1168,Z1168⟩,⟨(R u46 Z2143 46),Z5710,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2980,Z6712,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z346 79),Z4310,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1403,(R Z5245 u124 124),Z1403,Z1403⟩,⟨(R u46 Z2355 46),Z5856,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R Z3224 u110 110),(R (R Z7046 u40 40) u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4724 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5345,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z925,(R Z4867 u72 72),Z925,Z925⟩,⟨(R Z1920 u102 102),(R Z5474 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2792,Z6444,Z2792,Z2792⟩,⟨Z3706,Z7411,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4044 u72 72) u124 124),Z7664,(R u65 Z127 65)⟩,⟨Z1277,(R Z5164 u102 102),Z1277,Z1277⟩,⟨Z2172,(R Z5752 u124 124),Z2172,Z2172⟩,⟨Z3018,(R (R Z6918 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4434 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1471 u30 30),(R Z5268 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 (R u46 Z2467 46) 48),Z6068,(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩,⟨(R u127 Z3258 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4773 u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1760 u102 102),Z5377,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2667,(R (R Z6294 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3538,(R Z7248 u82 82),Z3538,Z3538⟩⟩,⟨⟨Z969,(R (R Z4903 u72 72) u124 124),Z969,Z969⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5514 u90 90),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u127 Z2837 127),Z6536,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3793,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4164,Z7747,(R u65 Z225 65)⟩,⟨Z1308,Z5197,Z1308,Z1308⟩,⟨(R Z2236 u108 108),(R Z5781 u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3093,(R (R Z6956 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z498 76),Z4522,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u94 Z1535 94),Z5297,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2533 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7140 u108 108),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4790 u72 72) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1814,Z5405,Z1814,Z1814⟩,⟨(R Z2698 u124 124),(R (R Z6356 u24 24) u88 88),(R Z2698 u124 124),(R Z2698 u124 124)⟩,⟨Z3591,(R (R Z7285 u82 82) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z1032,(R Z5074 u90 90),Z1032,Z1032⟩,⟨(R (R Z2077 u102 102) u112 112),(R (R Z5553 u90 90) u102 102),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2888,(R Z6584 u108 108),Z2888,Z2888⟩,⟨Z3842,(R (R Z7525 u24 24) u88 88),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R (R Z7554 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z1086,(R Z5105 u90 90),Z1086,Z1086⟩,⟨Z2130,Z5601,Z2130,Z2130⟩,⟨(R u113 Z2946 113),(R Z6656 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4262,(R (R Z7825 u40 40) u108 108),(R (R Z296 u72 72) u102 102)⟩,⟨Z1387,(R (R Z5226 u90 90) u102 102),Z1387,Z1387⟩,⟨Z2339,Z5818,Z2339,Z2339⟩,⟨(R u46 Z3183 46),(R (R Z7017 u40 40) u108 108),(R u46 Z3183 46),(R u46 Z3183 46)⟩⟩,⟨⟨(R u76 Z603 76),Z4656,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1606,(R Z5330 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2570 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,(R Z7192 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4837 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5447,Z1871,Z1871⟩,⟨Z2768,Z6410,Z2768,Z2768⟩,⟨Z3649,(R Z7372 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4012 u72 72),(R Z7618 u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1177 u88 88),(R Z5148 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u46 Z2147 46),Z5716,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2988,(R Z6901 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4352,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1412,(R Z5249 u102 102),Z1412,Z1412⟩,⟨(R u48 (R u46 Z2361 46) 48),Z6030,(R u48 (R u46 Z2361 46) 48),(R u48 (R u46 Z2361 46) 48)⟩,⟨(R u63 Z3241 63),Z7060,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,(R Z4753 u72 72),Z669,Z669⟩,⟨Z1712,Z5352,Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z6232 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,(R Z7217 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z940,(R (R (R Z4874 u72 72) u102 102) u124 124),Z940,Z940⟩,⟨Z1930,(R (R Z5479 u102 102) u124 124),Z1930,Z1930⟩,⟨Z2801,Z6456,Z2801,Z2801⟩,⟨Z3756,(R Z7429 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z4125,(R Z7671 u40 40),(R u76 (R u68 Z175 68) 76)⟩,⟨(R Z1285 u90 90),Z5173,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z5756 u102 102),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u63 Z3037 63),Z6931,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,(R Z4462 u124 124),Z459,Z459⟩,⟨(R u94 Z1481 94),Z5276,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2511 49),Z6078,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3262 127),Z7098,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4777 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z5382 u102 102),Z1765,Z1765⟩,⟨Z2671,Z6310,Z2671,Z2671⟩,⟨Z3555,(R Z7254 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z979,Z5060,Z979,Z979⟩,⟨Z2007,(R (R Z5533 u90 90) u102 102),Z2007,Z2007⟩,⟨(R u127 Z2847 127),Z6546,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3811,(R (R Z7502 u24 24) u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4178,Z7757,(R u65 Z233 65)⟩,⟨Z1343,Z5201,Z1343,Z1343⟩,⟨Z2241,(R Z5789 u102 102),Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z6974,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,(R Z4546 u124 124),Z512,Z512⟩,⟨(R u94 Z1542 94),Z5306,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2537 113),Z6130,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7147 u108 108),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4797 u72 72) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1820,(R Z5410 u124 124),Z1820,Z1820⟩,⟨(R u49 Z2707 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,(R Z7292 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z1048,Z5078,Z1048,Z1048⟩,⟨(R (R Z2081 u72 72) u112 112),(R (R Z5558 u90 90) u102 102),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨Z2899,Z6598,Z2899,Z2899⟩,⟨Z3849,(R (R Z7530 u24 24) u88 88),Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R (R (R Z7539 u24 24) u40 40) u88 88),(R u1 Z9 1)⟩,⟨Z1063,Z5083,Z1063,Z1063⟩,⟨Z2104,(R (R Z5570 u90 90) u124 124),Z2104,Z2104⟩,⟨(R Z2910 u88 88),Z6618,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z247,(R Z4198 u90 90),Z7767,Z247⟩,⟨Z1364,(R Z5208 u90 90),Z1364,Z1364⟩,⟨(R u48 Z2248 48),(R Z5799 u102 102),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3151 127),Z6993,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4596 u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1550 94),Z5314,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2543 49),Z6148,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z7164 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z761 15),(R Z4810 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1845,(R Z5418 u90 90),Z1845,Z1845⟩,⟨(R u113 Z2733 113),(R (R (R Z6376 u24 24) u40 40) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3619,(R (R (R Z7313 u24 24) u40 40) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3982 u72 72),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u65 Z31 65)⟩,⟨Z1112,(R Z5112 u90 90),Z1112,Z1112⟩,⟨Z2136,(R Z5618 u102 102),Z2136,Z2136⟩,⟨(R u113 Z2956 113),(R Z6678 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4280 u102 102),(R Z7836 u108 108),(R u15 Z308 15)⟩,⟨Z1393,(R Z5232 u90 90),Z1393,Z1393⟩,⟨(R Z2345 u110 110),Z5844,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3208,Z7035,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z630 15),(R Z4686 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1644 94),(R Z5335 u90 90),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2595 49),(R Z6194 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z875,(R (R Z4857 u72 72) u124 124),Z875,Z875⟩,⟨Z1894,(R Z5464 u102 102),Z1894,Z1894⟩,⟨Z2777,Z6420,Z2777,Z2777⟩,⟨Z3668,(R (R Z7401 u24 24) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,(R Z4026 u72 72),Z7646,Z88⟩,⟨Z1236,Z5156,Z1236,Z1236⟩,⟨Z2152,(R Z5722 u102 102),Z2152,Z2152⟩,⟨Z3008,(R Z6908 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4386 u90 90) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1437 76),(R Z5259 u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u46 Z2367 46),(R (R Z6046 u24 24) u88 88),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u127 Z3251 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z702,(R (R Z4766 u72 72) u124 124),Z702,Z702⟩,⟨Z1734,Z5370,Z1734,Z1734⟩,⟨Z2647,Z6256,Z2647,Z2647⟩,⟨Z3512,(R Z7228 u82 82),Z3512,Z3512⟩⟩,⟨⟨Z950,(R Z4886 u72 72),Z950,Z950⟩,⟨(R u46 Z1941 46),Z5491,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨Z2806,(R Z6474 u108 108),Z2806,Z2806⟩,⟨Z3763,(R Z7463 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R Z4134 u90 90),(R Z7680 u108 108),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1292,Z5186,Z1292,Z1292⟩,⟨Z2191,Z5768,Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z6943,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4490,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1492,(R Z5282 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z6098,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7115,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4783 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1796,(R (R Z5388 u102 102) u124 124),Z1796,Z1796⟩,⟨Z2685,Z6328,Z2685,Z2685⟩,⟨Z3572,(R Z7263 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z1005,Z5066,Z1005,Z1005⟩,⟨Z2016,(R (R Z5542 u90 90) u102 102),Z2016,Z2016⟩,⟨Z2859,Z6564,Z2859,Z2859⟩,⟨Z3823,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R (R Z7545 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z1071,(R Z5088 u90 90),Z1071,Z1071⟩,⟨Z2110,(R (R Z5579 u90 90) u124 124),Z2110,Z2110⟩,⟨(R u49 Z2921 49),Z6628,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z267,(R Z4218 u102 102),(R (R Z7798 u40 40) u108 108),Z267⟩,⟨Z1371,Z5215,Z1371,Z1371⟩,⟨Z2256,(R Z5804 u102 102),Z2256,Z2256⟩,⟨(R u127 Z3162 127),Z7000,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4616 u102 102) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5320,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6164,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,Z7172,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z4816 u72 72) u90 90),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u68 Z1851 68),(R Z5424 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2744 113),(R (R Z6389 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3635,(R (R Z7318 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3996 u72 72) u90 90),Z7570,(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),(R Z5129 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2140,(R Z5663 u102 102),Z2140,Z2140⟩,⟨Z2969,(R Z6688 u108 108),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z341 79),Z4302,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1398,(R Z5238 u102 102),Z1398,Z1398⟩,⟨(R u48 (R u46 Z2351 46) 48),Z5851,(R u48 (R u46 Z2351 46) 48),(R u48 (R u46 Z2351 46) 48)⟩,⟨(R u94 Z3216 94),(R Z7041 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4706,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5342,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),(R Z6204 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,(R (R (R (R Z7208 u24 24) u40 40) u82 82) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z889,(R Z4862 u72 72),Z889,Z889⟩,⟨Z1913,(R Z5471 u124 124),Z1913,Z1913⟩,⟨Z2783,(R Z6432 u108 108),Z2783,Z2783⟩,⟨Z3697,(R (R Z7408 u24 24) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4038 u72 72),Z7658,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1260,(R Z5160 u102 102),Z1260,Z1260⟩,⟨Z2156,(R Z5736 u124 124),Z2156,Z2156⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6914 u82 82),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4418 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,Z5265,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6054,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4770 u72 72) u90 90),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1752,Z5374,Z1752,Z1752⟩,⟨Z2664,(R Z6276 u108 108),Z2664,Z2664⟩,⟨Z3525,(R Z7235 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z965,(R Z4893 u72 72),Z965,Z965⟩,⟨Z1977,(R Z5508 u124 124),Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6488,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3771,(R (R Z7491 u24 24) u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4154 u102 102),Z7687,(R u1 Z201 1)⟩,⟨Z1302,(R Z5194 u90 90),Z1302,Z1302⟩,⟨Z2229,Z5774,Z2229,Z2229⟩,⟨Z3087,(R (R Z6951 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z489 76),Z4514,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u94 Z1529 94),Z5293,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2530 113),Z6108,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R Z7132 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4787 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,Z5400,Z1809,Z1809⟩,⟨(R Z2695 u124 124),(R (R Z6350 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3579,(R (R Z7277 u40 40) u82 82),Z3579,Z3579⟩⟩,⟨⟨Z1023,(R Z5071 u124 124),Z1023,Z1023⟩,⟨Z2028,(R Z5550 u90 90),Z2028,Z2028⟩,⟨(R (R Z2884 u24 24) u40 40),Z6572,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3831,(R (R Z7522 u24 24) u88 88),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R (R (R Z7550 u24 24) u40 40) u88 88),(R u65 Z23 65)⟩,⟨Z1076,Z5101,Z1076,Z1076⟩,⟨Z2116,Z5591,Z2116,Z2116⟩,⟨Z2935,(R Z6648 u40 40),Z2935,Z2935⟩⟩,⟨⟨Z290,(R Z4246 u124 124),(R Z7811 u108 108),Z290⟩,⟨Z1381,(R Z5223 u90 90),Z1381,Z1381⟩,⟨(R u46 Z2300 46),(R Z5810 u102 102),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u127 Z3166 127),(R Z7011 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4638,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5326,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6174 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,(R Z7186 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z811,(R (R Z4825 u72 72) u90 90),Z811,Z811⟩,⟨(R u68 Z1860 68),Z5436,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2755,(R (R Z6398 u24 24) u88 88),Z2755,Z2755⟩,⟨Z3642,Z7331,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4004 u72 72),Z7596,(R u1 Z44 1)⟩,⟨Z1171,Z5143,Z1171,Z1171⟩,⟨Z2144,Z5711,Z2144,Z2144⟩,⟨Z2981,(R Z6884 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R Z349 u72 72),(R Z4334 u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1405,Z5246,Z1405,Z1405⟩,⟨(R u46 Z2358 46),Z5861,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3232 63),(R (R Z7048 u82 82) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4726,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5346,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6222 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z926,(R (R Z4869 u72 72) u102 102),Z926,Z926⟩,⟨(R Z1922 u102 102),(R Z5475 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2794,Z6446,Z2794,Z2794⟩,⟨Z3719,Z7424,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4046 u72 72),Z7665,(R u65 Z128 65)⟩,⟨Z1280,Z5165,Z1280,Z1280⟩,⟨Z2182,(R Z5753 u102 102),Z2182,Z2182⟩,⟨(R u63 Z3019 63),Z6919,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4438,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1478 94),Z5270,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6070,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u127 Z3259 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4774 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1761 u102 102),Z5379,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2668,(R (R Z6296 u24 24) u88 88),Z2668,Z2668⟩,⟨Z3540,(R Z7249 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z970,Z5057,Z970,Z970⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5518 u90 90),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u127 Z2840 127),Z6538,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3794,(R (R Z7498 u24 24) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4168,(R (R Z7749 u40 40) u108 108),(R u65 Z226 65)⟩,⟨(R Z1310 u30 30),Z5198,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2237 u108 108),Z5782,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3094,(R (R Z6957 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z500 76),Z4534,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u94 Z1536 94),(R Z5301 u124 124),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2534 113),Z6118,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z7144,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4791 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,(R Z5406 u124 124),Z1815,Z1815⟩,⟨(R Z2699 u124 124),(R (R Z6362 u24 24) u88 88),(R Z2699 u124 124),(R Z2699 u124 124)⟩,⟨Z3593,(R (R Z7286 u82 82) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z1037,Z5075,Z1037,Z1037⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R Z5554 u90 90) u102 102),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨Z2891,Z6590,Z2891,Z2891⟩,⟨Z3843,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R (R Z7555 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z1095,(R (R Z5106 u90 90) u102 102),Z1095,Z1095⟩,⟨Z2131,(R Z5606 u124 124),Z2131,Z2131⟩,⟨(R u113 Z2947 113),Z6668,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4266,(R (R Z7826 u40 40) u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨Z1388,(R Z5227 u90 90),Z1388,Z1388⟩,⟨Z2341,(R Z5821 u124 124),Z2341,Z2341⟩,⟨(R u46 Z3185 46),(R Z7020 u40 40),(R u46 Z3185 46),(R u46 Z3185 46)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4668 u124 124),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5331 u90 90) u102 102),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2572 113),(R Z6182 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R Z7193 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4848 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,Z5454,Z1873,Z1873⟩,⟨Z2769,Z6412,Z2769,Z2769⟩,⟨Z3656,(R Z7383 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4018 u72 72),(R Z7626 u108 108),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1179 u88 88),Z5150,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u46 Z2148 46),(R Z5717 u102 102),(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨Z2989,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R Z4364 u124 124),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R Z1417 u12 12),Z5252,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u48 (R u46 Z2362 46) 48),(R Z6034 u82 82),(R u48 (R u46 Z2362 46) 48),(R u48 (R u46 Z2362 46) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7068 u24 24) u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z671,(R (R Z4754 u72 72) u90 90),Z671,Z671⟩,⟨Z1723,Z5356,Z1723,Z1723⟩,⟨(R u113 Z2634 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R Z7218 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z941,(R (R Z4875 u72 72) u102 102),Z941,Z941⟩,⟨Z1931,(R Z5480 u102 102),Z1931,Z1931⟩,⟨(R Z2802 u102 102),Z6460,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3758,Z7432,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z4126,(R Z7672 u40 40),(R u76 (R u68 Z176 68) 76)⟩,⟨(R Z1286 u90 90),Z5175,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2186 u108 108),(R Z5758 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z478,(R Z4464 u124 124),Z478,Z478⟩,⟨(R u94 Z1482 94),(R Z5277 u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2515 49),Z6080,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R Z7100 u40 40),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4778 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1783,(R Z5383 u102 102),Z1783,Z1783⟩,⟨Z2672,Z6312,Z2672,Z2672⟩,⟨Z3560,(R Z7255 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z985,Z5061,Z985,Z985⟩,⟨Z2009,(R Z5535 u90 90),Z2009,Z2009⟩,⟨(R u127 Z2849 127),Z6548,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3813,(R (R Z7503 u24 24) u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4184 u124 124),Z7758,(R u65 Z237 65)⟩,⟨Z1355,Z5202,Z1355,Z1355⟩,⟨(R u48 Z2243 48),(R Z5791 u102 102),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3127 63),(R Z6975 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4550,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1546 94),(R Z5310 u124 124),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2538 113),Z6132,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z7150,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z755 79),(R Z4798 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1821,Z5411,Z1821,Z1821⟩,⟨(R u49 Z2719 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,(R (R Z7293 u24 24) u88 88),Z3615,Z3615⟩⟩,⟨⟨Z1051,(R Z5079 u102 102),Z1051,Z1051⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z5559 u90 90),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨Z2902,Z6600,Z2902,Z2902⟩,⟨Z3854,(R (R (R Z7532 u24 24) u40 40) u88 88),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33772 ok33772)
