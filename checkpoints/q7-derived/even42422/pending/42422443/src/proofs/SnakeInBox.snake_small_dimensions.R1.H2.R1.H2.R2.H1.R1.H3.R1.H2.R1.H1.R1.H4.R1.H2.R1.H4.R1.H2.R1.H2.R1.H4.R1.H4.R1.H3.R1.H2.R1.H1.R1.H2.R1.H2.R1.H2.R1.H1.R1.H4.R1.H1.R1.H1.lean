import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s32526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 6509830169) (lf 119852807847990) (lf 6509830169) (lf 6509830169)) (node (lf 8043744303020015894674) (lf 1062970471157170268) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248952553) (lf 15570108464) (lf 17248952553) (lf 17248952553))) (node (node (lf 11342520455) (lf 3342709) (lf 11342520455) (lf 11342520455)) (node (lf 26941189316623) (lf 9298167936022699835476) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332555817037) (lf 9395535884) (lf 53332555817037) (lf 53332555817037)) (node (lf 113643749955258445950943288) (lf 127556503011396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956877) (lf 756688309945827344) (lf 9731956877) (lf 9731956877)) (node (lf 8389107771) (lf 990873288258060308) (lf 8389107771) (lf 8389107771)) (node (lf 1925315) (lf 8707773011286746021908) (lf 1925315) (lf 1925315)) (lf 1056879)) (node (node (lf 101715094462613) (lf 1008889885857775640) (lf 101715094462613) (lf 101715094462613)) (node (lf 120410416439435) (lf 115461539381308) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 801731996492890150) (lf 1925227) (lf 1925227)) (lf 3424537))) (node (node (node (lf 1335443) (lf 3277139) (lf 1335443) (lf 1335443)) (node (lf 1315106069256880132) (lf 14630469708) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 121510330785989) (lf 8117233999950018412552) (lf 121510330785989) (lf 121510330785989)) (node (lf 16309182643) (lf 882806686598266936) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033287691) (lf 3383707) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 122604673597448) (lf 1466419) (lf 1466419)) (node (lf 8389369941) (lf 8707691942095406694412) (lf 8389369941) (lf 8389369941)) (node (lf 1153058410315186360) (lf 8117513259410799607882) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013723795) (lf 8855220860888101011472) (lf 12013723795) (lf 12013723795)) (node (lf 1728707) (lf 115461539381284) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 93462515236900) (lf 6778560549) (lf 6778560549)) (lf 2056383)) (node (node (lf 3959644179) (lf 1376332) (lf 3959644179) (lf 3959644179)) (node (lf 59929625468941) (lf 1098986074036666436) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941613) (lf 8117477210822571278374) (lf 1941613) (lf 1941613)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3293533) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160359) (lf 131956025983066) (lf 128105521160359) (lf 128105521160359)) (node (lf 1761367) (lf 7453313342881852227592) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 129754720993336) (lf 16443662549) (lf 16443662549))) (node (node (lf 1140957189) (lf 123158389915744) (lf 1140957189) (lf 1140957189)) (node (lf 16376070322) (lf 14966390792) (lf 16376070322) (lf 16376070322)) (node (lf 778319) (lf 129751768203276) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 134156257230956) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876933) (lf 981863889644388368) (lf 10268876933) (lf 10268876933)) (node (lf 12027736550504384708614) (lf 882810541734133802) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 990893079265738788) (lf 15638257863) (lf 15638257863)) (lf 17249050865)) (node (node (lf 10478164998020239933452) (lf 1008922876038611028) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 16040714383) (lf 14966931530) (lf 16040714383) (lf 16040714383)) (node (lf 7584211051) (lf 129753781469226) (lf 7584211051) (lf 7584211051)) (lf 3506479))) (node (node (node (lf 11208417415) (lf 3228009) (lf 11208417415) (lf 11208417415)) (node (lf 15772016811) (lf 1135023662652096588) (lf 15772016811) (lf 15772016811)) (node (lf 104576584825608357357961290) (lf 9002956938666584981512) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986896983) (lf 14093533244) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892722831) (lf 1597516) (lf 13892722831) (lf 13892722831)) (node (lf 136901614182553) (lf 9396019212) (lf 136901614182553) (lf 136901614182553)) (node (lf 876647) (lf 882786895388868628) (lf 876647) (lf 876647)) (lf 114852565098911132447113276)) (node (node (lf 10268893319) (lf 95667712540696) (lf 10268893319) (lf 10268893319)) (node (lf 1908933) (lf 120952655151152) (lf 1908933) (lf 1908933)) (node (lf 16175145191) (lf 13556596772) (lf 16175145191) (lf 16175145191)) (lf 3211529)) (node (node (lf 1826977) (lf 123156980039726) (lf 1826977) (lf 1826977)) (node (lf 102158438020456222141603906) (lf 1099000918718709842) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 120952453562416) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3440955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 113262180548666) (lf 15100813457) (lf 15100813457)) (node (lf 1744981) (lf 1099005865245966440) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 1099008059235991600) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268778629) (lf 3449251) (lf 10268778629) (lf 10268778629)) (node (lf 91277957943849737030778894) (lf 9298167939321234718810) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241869909) (lf 91268860657676) (lf 6241869909) (lf 6241869909)) (node (lf 13872528070710125199416) (lf 8707854102468317904964) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10805715081) (lf 7600743184681767469072) (lf 10805715081) (lf 10805715081)) (node (lf 516151) (lf 105014769303588) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 120956211920916) (lf 1597603) (lf 1597603)) (lf 1007711)) (node (node (lf 101715094446217) (lf 9298167903037351002136) (lf 101715094446217) (lf 101715094446217)) (node (lf 1053955576127045770) (lf 891820491177246788) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255266859) (lf 891803990382477350) (lf 8255266859) (lf 8255266859)) (lf 3391773))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 16912449612) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117112149942421) (lf 74770817515528) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306159701) (lf 1098979471933276216) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 860285394489851912) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103322218715) (lf 107761535320076) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615723) (lf 134153975529546) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161436819) (lf 837748700628860944) (lf 14161436819) (lf 14161436819)) (node (lf 11953940561512599404548) (lf 778276) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443613413) (lf 4026925092) (lf 16443613413) (lf 16443613413)) (lf 1958111)) (node (node (lf 12550627467) (lf 14631108698) (lf 12550627467) (lf 12550627467)) (node (lf 12249124504285601153036) (lf 13289119814) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722662989) (lf 127554489745446) (lf 62129722662989) (lf 62129722662989)) (lf 3326245))) (node (node (node (lf 882786900221427845) (lf 3440993) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 127555698237606) (lf 136354475212896) (lf 127555698237606) (lf 127555698237606)) (node (lf 118211661586583) (lf 882780298319200264) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205973) (lf 891820483057057852) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731940491) (lf 11677491246) (lf 9731940491) (lf 9731940491)) (node (lf 16376070292) (lf 1044909887320743944) (lf 16376070292) (lf 16376070292)) (node (lf 1827023) (lf 9003001976861882023948) (lf 1827023) (lf 1827023)) (lf 68727732084797)) (node (node (lf 954846693886673028) (lf 8265069165716397735952) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13893165191) (lf 12819185706) (lf 13893165191) (lf 13893165191)) (node (lf 16577781959) (lf 108856349261860) (lf 16577781959) (lf 16577781959)) (lf 17248952545)) (node (node (lf 270359) (lf 1117012565630582874) (lf 270359) (lf 270359)) (node (lf 1695889) (lf 1062960569982378058) (lf 1695889) (lf 1695889)) (node (lf 7449960527) (lf 882806686598234160) (lf 7449960527) (lf 7449960527)) (lf 3326257))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 1135026961187029068) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003542139091) (lf 134149546344456) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986667575) (lf 15838576700) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 14362894422) (lf 13892706439) (lf 13892706439)) (node (lf 67624059232307) (lf 105013292957716) (lf 67624059232307) (lf 67624059232307)) (node (lf 942115) (lf 101165002326036) (lf 942115) (lf 942115)) (lf 141304224719085)) (node (node (lf 963853893275631750) (lf 7896044216647034552344) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 127556637982856) (lf 12819251250) (lf 127556637982856) (lf 127556637982856)) (node (lf 15638257833) (lf 14093533220) (lf 15638257833) (lf 15638257833)) (lf 3293453)) (node (node (lf 1826971) (lf 1135002771931103278) (lf 1826971) (lf 1826971)) (node (lf 102158438020456222074355730) (lf 14967079004) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722695729) (lf 909834881834975280) (lf 62129722695729) (lf 62129722695729)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 131953878499386) (lf 352291) (lf 352291)) (node (lf 64327135158341) (lf 6789032397843495747592) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 8707746006181656166450) (lf 16577896691) (lf 16577896691))) (node (node (lf 11342585993) (lf 3219847) (lf 11342585993) (lf 11342585993)) (node (lf 855780147877691534) (lf 108864469721158) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555767885) (lf 909804095509233676) (lf 53332555767885) (lf 53332555767885)) (node (lf 141303956283625) (lf 9003074065242245660740) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570207763) (lf 11275468816) (lf 5570207763) (lf 5570207763)) (node (lf 1597507) (lf 122607492284452) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 8707854076080038838292) (lf 7852597349) (lf 7852597349)) (lf 2105595)) (node (node (lf 828750302635278484) (lf 1116988376374771758) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 59928551710789) (lf 13153894463) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 8117369124431514189862) (lf 15906726091) (lf 15906726091)) (lf 3522845))) (node (node (node (lf 1409392645) (lf 3473751) (lf 1409392645) (lf 1409392645)) (node (lf 127004935774343) (lf 138552290541646) (lf 127004935774343) (lf 127004935774343)) (node (lf 134705007206549) (lf 1098953083654012936) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724918087124272316500) (lf 8707746009480191049784) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13624270987) (lf 13087408144) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 891817738707189768) (lf 16308920467) (lf 16308920467)) (node (lf 123160135155924) (lf 108861046964236) (lf 123160135155924) (lf 123160135155924)) (node (lf 8255135803) (lf 129756465823826) (lf 8255135803) (lf 8255135803))) (node (node (lf 46730922074131) (lf 117657408552976) (lf 46730922074131) (lf 46730922074131)) (node (lf 14295801989) (lf 127556167467044) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 120952453464100) (lf 1892455) (lf 1892455)) (lf 2105473)) (node (node (lf 1812111373) (lf 16912810108) (lf 1812111373) (lf 1812111373)) (node (lf 12322848423038629232654) (lf 1044943972181205062) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13429788191944845590604) (lf 97867943788586) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3260711))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 127555698237576) (lf 138555109113976) (lf 127555698237576) (lf 127555698237576)) (node (lf 999917328870719638) (lf 7453367386077380771848) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549861) (lf 990899676335603772) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973579) (lf 1335350) (lf 1140973579) (lf 1140973579)) (node (lf 93694038668630720082395158) (lf 105012755988492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12987084341976450695200) (lf 9932406804) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 68727329366109)) (node (node (lf 3691192343) (lf 9298140877041540218896) (lf 3691192343) (lf 3691192343)) (node (lf 127008023109831) (lf 12818284592) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 129749620326436) (lf 1908841) (lf 1908841)) (lf 3195139)) (node (node (lf 221199) (lf 11677384750) (lf 221199) (lf 221199)) (node (lf 1843345) (lf 14966997074) (lf 1843345) (lf 1843345)) (node (lf 16175194343) (lf 990893079265738800) (lf 16175194343) (lf 16175194343)) (lf 3309875))) (node (node (node (lf 1188959098322862084) (lf 3375473) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1392780) (lf 1135039055815114828) (lf 1392780) (lf 1392780)) (node (lf 138003407855819) (lf 7453151215494289850380) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577880279) (lf 1062977062656868412) (lf 16577880279) (lf 16577880279))) (node (node (lf 26939175854093) (lf 15033983072) (lf 26939175854093) (lf 26939175854093)) (node (lf 94905178124557991190806554) (lf 882810540257738772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990885) (lf 7748515297854340235284) (lf 1990885) (lf 1990885)) (lf 9445872513900345131228)) (node (node (lf 31337759285257) (lf 116558433779736) (lf 31337759285257) (lf 31337759285257)) (node (lf 43435877294091) (lf 1062954527366152242) (lf 43435877294091) (lf 43435877294091)) (node (lf 16712016101) (lf 16375513124) (lf 16712016101) (lf 16712016101)) (lf 3457297)) (node (node (lf 1564815) (lf 622646) (lf 1564815) (lf 1564815)) (node (lf 133605361361107) (lf 15571083368) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323209264) (lf 1098986069003108400) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3490127) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 9150593969139103825978) (lf 1466531) (lf 1466531)) (node (lf 51132995510293) (lf 7231790284410349322248) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 120958225186866) (lf 16577880275) (lf 16577880275))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 860268901815189512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510321741) (lf 7231952416195958210572) (lf 6510321741) (lf 6510321741)) (node (lf 1153058410315284712) (lf 127556637229126) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659219) (lf 1116985076229275664) (lf 10134659219) (lf 10134659219)) (node (lf 680003) (lf 108864469516324) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 91263491948580) (lf 7315693637) (lf 7315693637)) (lf 2105535)) (node (node (lf 1269787) (lf 12483625018) (lf 1269787) (lf 1269787)) (node (lf 59928551710733) (lf 1044942878508122180) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 7748515307749944885286) (lf 16846250187) (lf 16846250187)) (lf 3473695))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 136353669906516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1098999269653364884) (lf 9127198728) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641320661) (lf 8707773031077955321912) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7453250302387237781643) (lf 1376419) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443187379) (lf 945830694914506760) (lf 16443187379) (lf 16443187379)) (node (lf 1826911) (lf 115458116829196) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 129757136912476) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981044251920580612) (lf 136349106503696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 56630687883271) (lf 134155384815652) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449927751) (lf 101159096746020) (lf 7449927751) (lf 7449927751)) (lf 8658034801)) (node (node (lf 6241624085) (lf 138549740404812) (lf 6241624085) (lf 6241624085)) (node (lf 16040714443) (lf 1004418179181199434) (lf 16040714443) (lf 16040714443)) (node (lf 16980517101) (lf 882798990016872490) (lf 16980517101) (lf 16980517101)) (lf 3260715))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 1008919572671742028) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1794139) (lf 9002893888271801679880) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 990900775847247932) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 1135009369000796218) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136281) (lf 1004410478438940684) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101304993) (lf 7748380189865518874644) (lf 15101304993) (lf 15101304993)) (lf 114852675792889672658419804)) (node (node (lf 3691175943) (lf 927833892416241688) (lf 3691175943) (lf 3691175943)) (node (lf 13356277897) (lf 1564720) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860044900) (lf 1044942872669356068) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3285391)) (node (node (lf 1319067) (lf 113261375242286) (lf 1319067) (lf 1319067)) (node (lf 1728595) (lf 1044950575089516626) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 107756703416368) (lf 16040943791) (lf 16040943791)) (lf 3506487))) (node (node (node (lf 92918464454791) (lf 3506545) (lf 92918464454791) (lf 92918464454791)) (node (lf 15839084684) (lf 8265123242996786741326) (lf 15839084684) (lf 15839084684)) (node (lf 9224371956933029675162) (lf 828739301008506892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440393833) (lf 115461874925636) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10035244958226898321416) (lf 16644595832) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1126004372998078634) (lf 945860935041040404) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 9002893894868871446548) (lf 1990887) (lf 1990887)) (lf 1139548161054703836)) (node (node (lf 10330428896601853558792) (lf 131951596797976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 99740291179273090748661770) (lf 12348809272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803241) (lf 1099005860212703268) (lf 136905372803241) (lf 136905372803241)) (lf 3293461)) (node (node (lf 270361) (lf 16107044918) (lf 270361) (lf 270361)) (node (lf 120410953375891) (lf 15839518828) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194345) (lf 1062960569982206000) (lf 16175194345) (lf 16175194345)) (lf 3162439))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 90117) (lf 90117)) (node (lf 6509830161) (lf 123151745384502) (lf 6509830161) (lf 6509830161)) (node (lf 8929188018558074372242) (lf 1062970465587028060) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731837160) (lf 15838576688) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 92918464454789) (lf 3252619) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060967) (lf 8265123247394833252438) (lf 61026184060967) (lf 61026184060967)) (node (lf 68725987057755) (lf 990868890009763852) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710259515448) (lf 129755526299716) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956873) (lf 6420151563962208682000) (lf 9731956873) (lf 9731956873)) (node (lf 173731159187514) (lf 1044940126843371540) (lf 173731159187514) (lf 173731159187514)) (node (lf 1925283) (lf 115458653700116) (lf 1925283) (lf 1925283)) (lf 1056863)) (node (node (lf 101715094462601) (lf 8265069170114444247064) (lf 101715094462601) (lf 101715094462601)) (node (lf 129207314768011) (lf 1564732) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742795) (lf 828753594659766310) (lf 7315742795) (lf 7315742795)) (lf 3473689))) (node (node (node (lf 1597587) (lf 3293523) (lf 1597587) (lf 1597587)) (node (lf 1315106069256880132) (lf 15033172044) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 134705007206611) (lf 9002677715489687502856) (lf 134705007206611) (lf 134705007206611)) (node (lf 9224480056519836713138) (lf 945857082320977976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033385995) (lf 3408255) (lf 5033385995) (lf 5033385995)) (node (lf 63225878437907) (lf 860280996443275272) (lf 63225878437907) (lf 63225878437907)) (node (lf 8389369933) (lf 882782497342455820) (lf 8389369933) (lf 8389369933)) (node (lf 1153058410180968632) (lf 120959835799626) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161207443) (lf 9664118800) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 122609640030244) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 11408850980) (lf 15906709733) (lf 15906709733)) (lf 2023663)) (node (node (lf 6107389979) (lf 13825802318) (lf 6107389979) (lf 6107389979)) (node (lf 12249124504285601153092) (lf 1099000917779185732) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722712141) (lf 115459861659686) (lf 62129722712141) (lf 62129722712141)) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 136354072559706) (lf 128104447402121) (lf 128104447402121)) (node (lf 12618104422856248672278) (lf 101164197019656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028069) (lf 134152767569976) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 42332338626565) (lf 131954482937968) (lf 42332338626565) (lf 42332338626565)) (node (lf 134152768077972) (lf 990896930509520904) (lf 134152768077972) (lf 134152768077972)) (node (lf 1843423) (lf 134149814779916) (lf 1843423) (lf 1843423)) (lf 16846119099)) (node (node (lf 117108257235077) (lf 1008885487811264528) (lf 117108257235077) (lf 117108257235077)) (node (lf 98531217821735768159698950) (lf 1004410480452206634) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 1062950674377408548) (lf 15638257831) (lf 15638257831)) (lf 17249050849)) (node (node (lf 10478164998019837231116) (lf 1135023665605214292) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 8781650092016033906830) (lf 990902981514461258) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 882803388063301680) (lf 7584211047) (lf 7584211047)) (lf 3211569))) (node (node (node (lf 13355901063) (lf 3260777) (lf 13355901063) (lf 13355901063)) (node (lf 12550758539) (lf 1008923970718318668) (lf 12550758539) (lf 12550758539)) (node (lf 104576584825608357357961242) (lf 120955406614536) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986896951) (lf 990907372917112892) (lf 7986896951) (lf 7986896951))) (node (node (lf 11745222795) (lf 13825761358) (lf 11745222795) (lf 11745222795)) (node (lf 136351858360472) (lf 14966423564) (lf 136351858360472) (lf 136351858360472)) (node (lf 942183) (lf 9932505108) (lf 942183) (lf 942183)) (lf 139105067245805)) (node (node (lf 14429659287) (lf 7600842268271616311320) (lf 14429659287) (lf 14429659287)) (node (lf 1613961) (lf 882810542271004722) (lf 1613961) (lf 1613961)) (node (lf 132506789404841) (lf 990902974870536228) (lf 132506789404841) (lf 132506789404841)) (lf 3227913)) (node (node (lf 1269911) (lf 131953073193006) (lf 1269911) (lf 1269911)) (node (lf 102157552558725185994768402) (lf 14764703807) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 127550328635440) (lf 1974385) (lf 1974385)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 123156108083344) (lf 116560715481146) (lf 123156108083344) (lf 123156108083344)) (node (lf 51132995625029) (lf 1099008064269221996) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332435) (lf 101167015591986) (lf 8255332435) (lf 8255332435))) (node (node (lf 11342520453) (lf 3473785) (lf 11342520453) (lf 11342520453)) (node (lf 96218744414351) (lf 9298276025712291807322) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605901) (lf 828739301008605196) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775554793) (lf 9003002007648207601732) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 720655664502898824) (lf 8043465042451602014224) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516143) (lf 12818186276) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 127553281785876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 974959)) (node (node (lf 101715631349897) (lf 11678318638) (lf 101715631349897) (lf 101715631349897)) (node (lf 1053962173196812426) (lf 909834889686761540) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 909818389160394790) (lf 7181262891) (lf 7181262891)) (lf 3440925))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 116562057658446) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 134704470319253) (lf 882780298319003656) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 7453367412465659838520) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 828737104602660872) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 139103053766869) (lf 8117450174931155845132) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615707) (lf 8560280153176907939914) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 9664299024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953940565910645915652) (lf 1826852) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676933) (lf 107756703318052) (lf 15906676933) (lf 15906676933)) (lf 1958079)) (node (node (lf 14698111115) (lf 15033761888) (lf 14698111115) (lf 14698111115)) (node (lf 12249124504285601103884) (lf 13288333382) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930637) (lf 134151559610406) (lf 68727060930637) (lf 68727060930637)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (node (lf 127554691580040) (lf 138553498501216) (lf 127554691580040) (lf 127554691580040)) (node (lf 135804116164759) (lf 9127297032) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712114405) (lf 909834881834975292) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731940485) (lf 13087653934) (lf 9731940485) (lf 9731940485)) (node (lf 31339772796967) (lf 1062954524547579912) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 81367081975828) (lf 1843297) (lf 1843297)) (lf 68727732019293)) (node (node (lf 1237015) (lf 8265096187314162008080) (lf 1237015) (lf 1237015)) (node (lf 15503909063) (lf 11409285162) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 491556) (lf 16577781927) (lf 16577781927)) (lf 1157563659344281824)) (node (node (lf 270351) (lf 1080987067146436704) (lf 270351) (lf 270351)) (node (lf 16175079631) (lf 1062972121162809418) (lf 16175079631) (lf 16175079631)) (node (lf 7449927727) (lf 891813885987192880) (lf 7449927727) (lf 7449927727)) (lf 3162419))) (node (node (node (lf 13745036271623) (lf 3195245) (lf 13745036271623) (lf 13745036271623)) (node (lf 129205167055019) (lf 1080987063388209228) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510733439131) (lf 666609713080860684) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130803) (lf 16375513148) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 14631067738) (lf 13892968591) (lf 13892968591)) (node (lf 94902964506261946789871642) (lf 81370236190740) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106994141370981130044981282) (lf 9932603412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224719069)) (node (node (lf 1253401) (lf 9150422813661565763608) (lf 1253401) (lf 1253401)) (node (lf 1663051) (lf 11946156082) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 14764703780) (lf 136905372803301) (lf 136905372803301)) (lf 3326221)) (node (node (lf 1237135) (lf 9150512897748741242926) (lf 1237135) (lf 1237135)) (node (lf 120410953392339) (lf 15570108479) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323242088) (lf 13153894448) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 136351925076026) (lf 417827) (lf 417827)) (node (lf 46734814781461) (lf 7231754255613330292744) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 108863597101106) (lf 16846332147) (lf 16846332147))) (node (node (lf 11342651529) (lf 3375485) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176664260774) (lf 1826879) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057749) (lf 9395634188) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283577) (lf 111063962566726) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422740499) (lf 954855489643642896) (lf 3422740499) (lf 3422740499)) (node (lf 565315) (lf 12818284580) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 9003001981259928535060) (lf 7047258181) (lf 7047258181)) (lf 2105591)) (node (node (lf 828746454143238280) (lf 1376310) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 42336231399437) (lf 13154902084) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 101166210285606) (lf 15906726059) (lf 15906726059)) (lf 3359007))) (node (node (node (lf 2483134469) (lf 3490135) (lf 2483134469) (lf 2483134469)) (node (lf 127005338427527) (lf 119860995244116) (lf 127005338427527) (lf 127005338427527)) (node (lf 134704470204565) (lf 7231889363602151653384) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101522781798484) (lf 108863999754296) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476885643) (lf 10939990040) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 891787499385962504) (lf 133603213598867) (lf 133603213598867)) (node (lf 138553499295962) (lf 111060070252556) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980599027) (lf 134154512400466) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677893637) (lf 119856431841296) (lf 1677893637) (lf 1677893637)) (node (lf 1026937276495052932) (lf 129755190755364) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 127550328537124) (lf 7986815079) (lf 7986815079)) (lf 8658067577)) (node (node (lf 4093861909) (lf 116559507521612) (lf 4093861909) (lf 4093861909)) (node (lf 12322920488879339945998) (lf 1062958376529264710) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177963) (lf 8117369126630537445418) (lf 16175177963) (lf 16175177963)) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3162467) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 954876376337989708) (lf 1400875) (lf 1400875)) (node (lf 1108007568553951382) (lf 7748515291257270468616) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549845) (lf 1044942872669356092) (lf 16980549845) (lf 16980549845))) (node (node (lf 1140973575) (lf 1597494) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 122604942032908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 990873288056274964) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 68727329366077)) (node (node (lf 5838675991) (lf 9298167898639304491024) (lf 5838675991) (lf 5838675991)) (node (lf 8486466157489704943750) (lf 107764957872176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 909834881834975268) (lf 66528037642343) (lf 66528037642343)) (lf 3219847)) (node (node (lf 778267) (lf 102266258800686) (lf 778267) (lf 778267)) (node (lf 1974417) (lf 990907379560972370) (lf 1974417) (lf 1974417)) (node (lf 16175194319) (lf 1044936275599491120) (lf 16175194319) (lf 16175194319)) (lf 3326259))) (node (node (node (lf 1188963496369373188) (lf 3441009) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1933482) (lf 1135043453861691468) (lf 1933482) (lf 1933482)) (node (lf 120410684874907) (lf 81373255860236) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781975) (lf 108864805060676) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175854089) (lf 16107462768) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816351084699) (lf 891817739512496148) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 107762072190996) (lf 1876163) (lf 1876163)) (lf 1153060609606975724)) (node (node (lf 84626873552489231146975240) (lf 117657945423896) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 50032947060747) (lf 882810542673657912) (lf 50032947060747) (lf 50032947060747)) (node (lf 136904835899561) (lf 1044956066809085988) (lf 136904835899561) (lf 136904835899561)) (lf 3490065)) (node (node (lf 1826959) (lf 13825065014) (lf 1826959) (lf 1826959)) (node (lf 120410819158163) (lf 15838576703) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132188991536) (lf 13288128560) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3260741)))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 1204363) (lf 1204363)) (node (lf 160531180961796) (lf 13825065036) (lf 160531180961796) (lf 160531180961796)) (node (lf 64327672045589) (lf 7453151213295266594824) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 127555295051826) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812045835) (lf 3506557) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688721) (lf 666607518017028104) (lf 62125695688721) (lf 62125695688721)) (node (lf 8389402717) (lf 7453313345080875483148) (lf 8389402717) (lf 8389402717)) (node (lf 9445854497302812360888) (lf 129755660517446) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403094675) (lf 1134999474738790416) (lf 10403094675) (lf 10403094675)) (node (lf 1614019) (lf 111063492804644) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 11140382756) (lf 7315693605) (lf 7315693605)) (lf 2056439)) (node (node (lf 221203) (lf 102265856294970) (lf 221203) (lf 221203)) (node (lf 59929625468997) (lf 1062957277017636932) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 107763280150566) (lf 16846250155) (lf 16846250155)) (lf 3490079))) (node (node (node (lf 4630814725) (lf 3473755) (lf 4630814725) (lf 4630814725)) (node (lf 1035920284480454790) (lf 138552693194836) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1098995421161226388) (lf 97865662087176) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114419) (lf 115461069619256) (lf 16712114419) (lf 16712114419))) (node (node (lf 1155085) (lf 1376323) (lf 1155085) (lf 1155085)) (node (lf 16443138197) (lf 1004418174752014344) (lf 16443138197) (lf 16443138197)) (node (lf 794719) (lf 8117513225325939146764) (lf 794719) (lf 794719)) (node (lf 16846315739) (lf 134155183489116) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268876947) (lf 138548129792016) (lf 10268876947) (lf 10268876947)) (node (lf 12027736550504854511682) (lf 12819152934) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6912794663) (lf 882806686598234148) (lf 6912794663) (lf 6912794663)) (lf 8658034785)) (node (node (lf 6241624077) (lf 1008919577503727694) (lf 6241624077) (lf 6241624077)) (node (lf 13893197967) (lf 13556596799) (lf 13893197967) (lf 13893197967)) (node (lf 16980484325) (lf 107763548586026) (lf 16980484325) (lf 16980484325)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 1135020364117164108) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133398278219) (lf 108860778528776) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147507) (lf 13556596796) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956875) (lf 622627) (lf 9731956875) (lf 9731956875)) (node (lf 12416524441) (lf 891817738975625228) (lf 12416524441) (lf 12416524441)) (node (lf 1153045214564941984) (lf 91269397528596) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 114852675792889672658419772)) (node (node (lf 5838659591) (lf 954855490180513816) (lf 5838659591) (lf 5838659591)) (node (lf 1908935) (lf 778288) (lf 1908935) (lf 1908935)) (node (lf 1621357445551800420) (lf 1062957271447273508) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293443)) (node (node (lf 1319063) (lf 116559910174766) (lf 1319063) (lf 1319063)) (node (lf 50033618231379) (lf 1044950569250971730) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 111055640952880) (lf 16040911055) (lf 16040911055)) (lf 3522871))) (node (node (node (lf 9731907719) (lf 3539313) (lf 9731907719) (lf 9731907719)) (node (lf 1933452) (lf 9150593980134220103758) (lf 1933452) (lf 1933452)) (node (lf 9224371956933029609626) (lf 76969840771084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926621122665) (lf 8117513256112264724548) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10035244966473436872716) (lf 16912769148) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1126004372998078618) (lf 12819005460) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 108861583835156) (lf 1892547) (lf 1892547)) (lf 1153060609204256988)) (node (node (lf 10330428900450345598984) (lf 136349643374616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 99740291233316286277107722) (lf 14966784056) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175145129) (lf 1099008059235991588) (lf 16175145129) (lf 16175145129)) (lf 3326229)) (node (node (lf 270353) (lf 16643981366) (lf 270353) (lf 270353)) (node (lf 133605092909203) (lf 16376127604) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303419347177) (lf 14093533232) (lf 141303419347177) (lf 141303419347177)) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (node (lf 10805780625) (lf 136347495530550) (lf 10805780625) (lf 10805780625)) (node (lf 8929206032956583854226) (lf 1099000919389798492) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1990771) (lf 16375513136) (lf 1990771) (lf 1990771))) (node (node (lf 9731907717) (lf 3375481) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943850287122169870) (lf 8855446081551400173658) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510321755) (lf 1044912086343516172) (lf 6510321755) (lf 6510321755)) (node (lf 13872496543863466164280) (lf 134153572876356) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731940489) (lf 83572547584016) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 1062954525352886292) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 8117513229723985657876) (lf 1990851) (lf 1990851)) (lf 1007735)) (node (node (lf 88520954912905) (lf 8265123213309972791320) (lf 88520954912905) (lf 88520954912905)) (node (lf 1053962173398212802) (lf 778300) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 91263492030502) (lf 7315742763) (lf 7315742763)) (lf 3490073))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 16107044940) (lf 1368103) (lf 1368103)) (node (lf 121510330785941) (lf 74770012209160) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 12348522552) (lf 2007157) (lf 2007157))) (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (node (lf 11289668611578869858322) (lf 105012487651336) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 105181121531399715726983244) (lf 9395732492) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056315) (lf 127556905664586) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 79169937915920) (lf 12013756563) (lf 12013756563)) (node (lf 11953940565911115702338) (lf 516132) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443580645) (lf 1098971775351734308) (lf 16443580645) (lf 16443580645)) (lf 2023647)) (node (node (lf 12550627475) (lf 14228455508) (lf 12550627475) (lf 12550627475)) (node (lf 12249052438445024641036) (lf 909835989198389318) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792478797) (lf 9002956955159259398182) (lf 68726792478797) (lf 68726792478797)) (lf 3260709))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 138553095848026) (lf 128105521160329) (lf 128105521160329)) (node (lf 12618104422856248573974) (lf 8117396129536604045320) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028053) (lf 8707854095871248138296) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5167521805) (lf 11677319203) (lf 5167521805) (lf 5167521805)) (node (lf 134152768077972) (lf 990866691188293640) (lf 134152768077972) (lf 134152768077972)) (node (lf 1827035) (lf 8560280119092047478796) (lf 1827035) (lf 1827035)) (lf 9298289549712696230074)) (node (node (lf 14295441557) (lf 1134986279256686608) (lf 14295441557) (lf 14295441557)) (node (lf 14430101703) (lf 891817740988891178) (lf 14430101703) (lf 14430101703)) (node (lf 16040911047) (lf 1098979471933243428) (lf 16040911047) (lf 16040911047)) (lf 17249018097)) (node (node (lf 10478164998020239884300) (lf 1080981569588297814) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1843407) (lf 1004423676739420234) (lf 1843407) (lf 1843407)) (node (lf 7584211023) (lf 909824986230177840) (lf 7584211023) (lf 7584211023)) (lf 3244337))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 15772115115) (lf 1008926169741606988) (lf 15772115115) (lf 15772115115)) (node (lf 104576584825608357357895706) (lf 127552476479496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986798679) (lf 14764703804) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892706443) (lf 13826023502) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 105013292859412) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 990873288056373268) (lf 942187) (lf 942187)) (lf 139105067245789)) (node (node (lf 14429642899) (lf 10200989720) (lf 14429642899) (lf 14429642899)) (node (lf 15637979273) (lf 891817741525762098) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 1044946171204288548) (lf 16712016103) (lf 16712016103)) (lf 3293449)) (node (node (lf 1269903) (lf 136351119769646) (lf 1269903) (lf 1269903)) (node (lf 102158438002440724053245970) (lf 14765514844) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 129749620326448) (lf 62129856946281) (lf 62129856946281)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 119859250413626) (lf 303139) (lf 303139)) (node (lf 64327672045651) (lf 5460866824533992112136) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332403) (lf 7748515314347014651954) (lf 8255332403) (lf 8255332403))) (node (node (lf 92919001391241) (lf 3506553) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403384971431) (lf 9298276029010826690656) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241869901) (lf 76969840869388) (lf 6241869901) (lf 6241869901)) (node (lf 136905775554745) (lf 8707908145663846449220) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1204243) (lf 8264825971336519286800) (lf 1204243) (lf 1204243)) (node (lf 1564859) (lf 14965669924) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 129752305074196) (lf 1876069) (lf 1876069)) (lf 974943)) (node (node (lf 6789122479188201341064) (lf 1008901985317683246) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8634058124478159274122) (lf 1004413780731969604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 11140464678) (lf 16040960235) (lf 16040960235)) (lf 3473693))) (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196615) (lf 123159127523406) (lf 96218610196615) (lf 96218610196615)) (node (lf 134705007206597) (lf 9127100424) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306045013) (lf 107764488110136) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13624254603) (lf 1597475) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 882810539452432392) (lf 12550824083) (lf 12550824083)) (node (lf 139103322218709) (lf 8560172032700990390284) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 120960372670546) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 113259361976336) (lf 1220629) (lf 1220629)) (node (lf 97926681115943859833552900) (lf 120959097602084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 111055640854564) (lf 16443547845) (lf 16443547845)) (lf 1827007)) (node (node (lf 14698373275) (lf 16107503728) (lf 14698373275) (lf 14698373275)) (node (lf 1695823) (lf 14966898758) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 882798990016774186) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (node (lf 1044936279962468488) (lf 136355548954736) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 135804116066455) (lf 990866690986704904) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114389) (lf 945863679390810172) (lf 16712114389) (lf 16712114389))) (node (node (lf 79174300680324) (lf 1080959575597105187) (lf 79174300680324) (lf 79174300680324)) (node (lf 65424767508531) (lf 1098983321566609416) (lf 65424767508531) (lf 65424767508531)) (node (lf 1585337444088922204) (lf 882786895388770324) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 68727732019261)) (node (node (lf 1677910035) (lf 8265105194513416765456) (lf 1677910035) (lf 1677910035)) (node (lf 14430036103) (lf 14966669354) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 120952453562404) (lf 15503777959) (lf 15503777959)) (lf 3162371)) (node (node (lf 778273) (lf 1117015864165466208) (lf 778273) (lf 778273)) (node (lf 16174932113) (lf 14094426194) (lf 16174932113) (lf 16174932113)) (node (lf 7449731119) (lf 945857082320945200) (lf 7449731119) (lf 7449731119)) (lf 3227955))) (node (node (node (lf 13745036271621) (lf 3244397) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 1117015860944044108) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003542139083) (lf 666609713886167052) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130791) (lf 1044956066809086012) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 14631329882) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 860285395295158292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 990873288056471572) (lf 1892581) (lf 1892581)) (lf 141304224653533)) (node (node (lf 13745439023113) (lf 10201169944) (lf 13745439023113) (lf 13745439023113)) (node (lf 50033081294923) (lf 14966734898) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145189) (lf 15570108452) (lf 16175145189) (lf 16175145189)) (lf 3375377)) (node (node (lf 1564823) (lf 9150593962542034059310) (lf 1564823) (lf 1564823)) (node (lf 133605092925651) (lf 15570821224) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577312605488510992432) (lf 990899676335603760) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 138550948364346) (lf 1368227) (lf 1368227)) (node (lf 64327135158293) (lf 76974940848136) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 111062620389426) (lf 16443662547) (lf 16443662547))) (node (node (lf 6198790635083801870468) (lf 3391869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176664260750) (lf 1564767) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510321749) (lf 990868890009862156) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 115462009143366) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570256915) (lf 1008898685172187152) (lf 5570256915) (lf 5570256915)) (node (lf 581699) (lf 107764957872164) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 8707908119275567382548) (lf 7047258149) (lf 7047258149)) (lf 2105583)) (node (node (lf 828750302635278472) (lf 117659019165750) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 59929625469003) (lf 13154115652) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943819) (lf 882796790993616934) (lf 16040943819) (lf 16040943819)) (lf 3408159))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 783718705347707014) (lf 123159530176596) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1098999269653364932) (lf 828737101985349640) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936103172250566740) (lf 111063023042616) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624369291) (lf 13087473688) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376418857106) (lf 909832137216704520) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138553297944788) (lf 8117477196528920117260) (lf 138553297944788) (lf 138553297944788)) (node (lf 16980599019) (lf 9003002015344788996178) (lf 16980599019) (lf 16980599019))) (node (node (lf 5704458261) (lf 123154966773776) (lf 5704458261) (lf 5704458261)) (node (lf 1630279) (lf 129749620613156) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 134148203610148) (lf 7047274567) (lf 7047274567)) (lf 8658067569)) (node (node (lf 4093812749) (lf 123156577386572) (lf 4093812749) (lf 4093812749)) (node (lf 12322920488879339913230) (lf 1062958370959122502) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980484331) (lf 101166478721066) (lf 16980484331) (lf 16980484331)) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 10994520702000933650442) (lf 963883575726948428) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1108007568553853078) (lf 107761266884616) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547861) (lf 1062957271447273532) (lf 16443547861) (lf 16443547861))) (node (node (lf 3154255887) (lf 12483584058) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 105012756086796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337444088922144) (lf 1062930883167944724) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 68727329235005)) (node (node (lf 3691175955) (lf 11275534360) (lf 3691175955) (lf 3691175955)) (node (lf 1630405) (lf 111063492804656) (lf 1630405) (lf 1630405)) (node (lf 66528037642341) (lf 13153894436) (lf 66528037642341) (lf 66528037642341)) (lf 3252619)) (node (node (lf 188431) (lf 837765193303277614) (lf 188431) (lf 188431)) (node (lf 16175079569) (lf 990907373118521426) (lf 16175079569) (lf 16175079569)) (node (lf 16175194287) (lf 1062950674377408560) (lf 16175194287) (lf 16175194287)) (lf 3359031))) (node (node (node (lf 1188963496839159812) (lf 3457393) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15839084684) (lf 8265096221399022469198) (lf 15839084684) (lf 15839084684)) (node (lf 9224371956933029675210) (lf 8707529812508821061644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1117028513516142806) (lf 111063828348996) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 26939175837705) (lf 16107724912) (lf 26939175837705) (lf 26939175837705)) (node (lf 138001260109995) (lf 909832138022010900) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 8117450179329202356244) (lf 1876131) (lf 1876131)) (lf 1153060609606975708)) (node (node (lf 10330320810210796666888) (lf 119856968712216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 99740291233317385855918146) (lf 12348547128) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638241449) (lf 1062970465587003428) (lf 15638241449) (lf 15638241449)) (lf 3522833)) (node (node (lf 8191210140627507527822) (lf 14227767350) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133604958691475) (lf 15839256684) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507192107241) (lf 13556596784) (lf 132507192107241) (lf 132507192107241)) (lf 3293509)))) (node (node (node (node (lf 1335435) (lf 3162451) (lf 1335435) (lf 1335435)) (node (lf 160535408844834) (lf 14227767372) (lf 160535408844834) (lf 160535408844834)) (node (lf 64327135043605) (lf 7748299118475156291592) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 129754318340146) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 167129056133136) (lf 105012487553032) (lf 167129056133136) (lf 167129056133136)) (node (lf 68725718556749) (lf 101164465455116) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153058410315284664) (lf 134153707094086) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 95667175669776) (lf 12013707411) (lf 12013707411)) (node (lf 1630403) (lf 111057050353700) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 990883183660941348) (lf 7852564549) (lf 7852564549)) (lf 2056431)) (node (node (lf 483355) (lf 954865386858905658) (lf 483355) (lf 483355)) (node (lf 51132458639373) (lf 1062957271447494724) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 9002893904764476096550) (lf 15772246187) (lf 15772246187)) (lf 3522847))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 131955757547606) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002017000365523092) (lf 828737102253850632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 120958627840056) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1140957195) (lf 116559507521571) (lf 1140957195) (lf 1140957195)) (node (lf 16443187349) (lf 12818907144) (lf 16443187349) (lf 16443187349)) (node (lf 778331) (lf 120955675049996) (lf 778331) (lf 778331)) (node (lf 16846315707) (lf 129757942218856) (lf 16846315707) (lf 16846315707))) (node (node (lf 117108257235091) (lf 954842291477512208) (lf 117108257235091) (lf 117108257235091)) (node (lf 12027664488512300269574) (lf 14966636582) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040927463) (lf 909828284765110308) (lf 16040927463) (lf 16040927463)) (lf 8657969249)) (node (node (lf 10478164982626674442252) (lf 1080977171541786702) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 16040714439) (lf 13557555274) (lf 16040714439) (lf 16040714439)) (node (lf 1135039063399416036) (lf 120957688315946) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 12550791339) (lf 981901273039798348) (lf 12550791339) (lf 12550791339)) (node (lf 67626206978131) (lf 111059801817096) (lf 67626206978131) (lf 67626206978131)) (node (lf 8121147479) (lf 990902974870536252) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956871) (lf 1335372) (lf 9731956871) (lf 9731956871)) (node (lf 16711622825) (lf 9395757068) (lf 16711622825) (lf 16711622825)) (node (lf 876645) (lf 9002758786880050085908) (lf 876645) (lf 876645)) (lf 114852675792889672658288700)) (node (node (lf 5838921751) (lf 981877087944785944) (lf 5838921751) (lf 5838921751)) (node (lf 1630345) (lf 1826864) (lf 1630345) (lf 1630345)) (node (lf 1621361843598311524) (lf 1098986069003108388) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3318163)) (node (node (lf 1319055) (lf 117659421818926) (lf 1319055) (lf 1319055)) (node (lf 63227757764691) (lf 1062964973599031378) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911023) (lf 115454224334896) (lf 16040911023) (lf 16040911023)) (lf 3359035))) (node (node (node (lf 92919001325703) (lf 3277173) (lf 92919001325703) (lf 92919001325703)) (node (lf 1433647) (lf 8265123246295321624660) (lf 1433647) (lf 1433647)) (node (lf 9224371956382669815962) (lf 882782497342259212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528306077753) (lf 9002956971651933814852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035244966473436872712) (lf 16913031292) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1126004372998013082) (lf 9932890132) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892515) (lf 111060607123476) (lf 1892515) (lf 1892515)) (lf 1056891)) (node (node (lf 10330428900450345582600) (lf 138548666662936) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 99740291233317385788735498) (lf 1062954527768805432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016041) (lf 765703199339659302) (lf 16712016041) (lf 16712016041)) (lf 3375385)) (node (node (lf 794657) (lf 16912449590) (lf 794657) (lf 794657)) (node (lf 133605361344659) (lf 16375513183) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175177961) (lf 990907372917112880) (lf 16175177961) (lf 16175177961)) (lf 3227975))))) (node (node (node (node (node (lf 155659) (lf 3244363) (lf 155659) (lf 155659)) (node (lf 15100813465) (lf 12482871354) (lf 15100813465) (lf 15100813465)) (node (lf 8929206034056095482002) (lf 1062977062656868447) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 1062970465587003440) (lf 7852679251) (lf 7852679251))) (node (node (lf 92919001325701) (lf 3424633) (lf 92919001325701) (lf 92919001325701)) (node (lf 91277957943850287122137102) (lf 9150593986731289870426) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133398294605) (lf 7231871351402665394188) (lf 51133398294605) (lf 51133398294605)) (node (lf 13872528070710259417144) (lf 8560280149878373056580) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10805715085) (lf 684626313297985552) (lf 10805715085) (lf 10805715085)) (node (lf 516155) (lf 1062930883168428052) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 9002956945263654748180) (lf 1990819) (lf 1990819)) (lf 1007727)) (node (node (lf 101715631349909) (lf 9298140881439586730008) (lf 101715631349909) (lf 101715631349909)) (node (lf 981897982089117834) (lf 120959097602108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255266891) (lf 882796790993518630) (lf 8255266891) (lf 8255266891)) (lf 3375389))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 16643981388) (lf 30239724199943) (lf 30239724199943)) (node (lf 134704470319301) (lf 828737101985251336) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867123) (lf 990893079265771576) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357227327522) (lf 122604673695752) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709890978005) (lf 7453367388276404027404) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615731) (lf 129755928952906) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161240211) (lf 102264245534736) (lf 14161240211) (lf 14161240211)) (node (lf 11953868503918561476612) (lf 1564708) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638241477) (lf 101158828245028) (lf 15638241477) (lf 15638241477)) (lf 2023615)) (node (node (lf 14698111123) (lf 14362673238) (lf 14698111123) (lf 14698111123)) (node (lf 12249124496039062568972) (lf 945864786217418822) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930661) (lf 120957419880486) (lf 68727060930661) (lf 68727060930661)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 101166412513416) (lf 131956428636256) (lf 101166412513416) (lf 101166412513416)) (node (lf 135804116164807) (lf 8707691939896383438856) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980582645) (lf 9003074058645175894072) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887797105876965343236) (lf 11678277678) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16376021140) (lf 1044940126038065160) (lf 16376021140) (lf 16376021140)) (node (lf 1827031) (lf 8707854071681992327180) (lf 1827031) (lf 1827031)) (lf 2072701)) (node (node (lf 14295408773) (lf 7896134284241535614992) (lf 14295408773) (lf 14295408773)) (node (lf 15503843527) (lf 11409023018) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 107756703416356) (lf 16040911015) (lf 16040911015)) (lf 17249018081)) (node (node (lf 270363) (lf 1008926174573494362) (lf 270363) (lf 270363)) (node (lf 1974479) (lf 1062960575552520266) (lf 1974479) (lf 1974479)) (node (lf 7584210991) (lf 11945787440) (lf 7584210991) (lf 7584210991)) (lf 3309873))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15771984011) (lf 1080983764853276748) (lf 15771984011) (lf 15771984011)) (node (lf 121510733439179) (lf 129751499767816) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986798647) (lf 15570108476) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222791) (lf 14228676692) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487979) (lf 860280997248581652) (lf 33539064487979) (lf 33539064487979)) (node (lf 942147) (lf 97866467393556) (lf 942147) (lf 942147)) (lf 139105067180253)) (node (node (lf 14429642887) (lf 102264782405656) (lf 14429642887) (lf 14429642887)) (node (lf 1908873) (lf 945860937054306354) (lf 1908873) (lf 1908873)) (node (lf 136904835915945) (lf 1062960569982205988) (lf 136904835915945) (lf 136904835915945)) (lf 3326217)) (node (node (lf 1564827) (lf 138550143057966) (lf 1564827) (lf 1564827)) (node (lf 102158438020455122562727954) (lf 14764728412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129856913457) (lf 134148203708464) (lf 62129856913457) (lf 62129856913457)) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 123157785346106) (lf 319523) (lf 319523)) (node (lf 51132995624981) (lf 630578717038575624) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 107764085456946) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268844169) (lf 3187075) (lf 10268844169) (lf 10268844169)) (node (lf 131403384971407) (lf 12818571300) (lf 131403384971407) (lf 131403384971407)) (node (lf 8389369947) (lf 882782497342357516) (lf 8389369947) (lf 8389369947)) (node (lf 136905775456441) (lf 9003056050843736145988) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3422724115) (lf 92368640851984) (lf 3422724115) (lf 3422724115)) (node (lf 1564847) (lf 105015306240036) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 134150351650836) (lf 7315726437) (lf 7315726437)) (lf 115457138689183988937637950)) (node (node (lf 720660063086346376) (lf 1080959579355742254) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 51132458688581) (lf 1004418178778546244) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846266603) (lf 990883183661023270) (lf 16846266603) (lf 16846266603)) (lf 3490077))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 136353267253326) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510330671253) (lf 990866690986508296) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936103172250681444) (lf 8117450199120411656248) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476787339) (lf 10939924496) (lf 11476787339) (lf 11476787339)) (node (lf 16308986035) (lf 1004410478170505224) (lf 16308986035) (lf 16308986035)) (node (lf 1135030266232520916) (lf 8707745985290935238668) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8255332411) (lf 127557442535506) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677893651) (lf 116557896908816) (lf 1677893651) (lf 1677893651)) (node (lf 15369674949) (lf 122610311200804) (lf 15369674949) (lf 15369674949)) (node (lf 1099008067021611204) (lf 393252) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 9445859000902036996286)) (node (node (lf 981886983751221386) (lf 16644374648) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 43435743043599) (lf 990900782491205702) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429734148749317144652) (lf 11408900138) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 138554572243056) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1108007568553951430) (lf 1062924286098374664) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461525) (lf 13153894460) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1171471) (lf 1080959575597277230) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 1099000913752653832) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585320401457348640) (lf 909808493555646484) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 70926889558077)) (node (node (lf 1677910023) (lf 8265123208911926280208) (lf 1677910023) (lf 1677910023)) (node (lf 15503777927) (lf 105015306240048) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 127550328635428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3187075)) (node (node (lf 221207) (lf 1117024660258488432) (lf 221207) (lf 221207)) (node (lf 1974497) (lf 14093639762) (lf 1974497) (lf 1974497)) (node (lf 16175194347) (lf 12348489776) (lf 16175194347) (lf 16175194347)) (lf 3277107))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15906201741) (lf 1135030259721961548) (lf 15906201741) (lf 15906201741)) (node (lf 121510733373595) (lf 7231790286609372577804) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130775) (lf 1062970465587003452) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 105013293056020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 7453367392674450538516) (lf 1925349) (lf 1925349)) (lf 139104664527069)) (node (node (lf 18143619751945) (lf 113259898847256) (lf 18143619751945) (lf 18143619751945)) (node (lf 58829174317131) (lf 1044940128856637490) (lf 58829174317131) (lf 58829174317131)) (node (lf 132506789388457) (lf 15838576676) (lf 132506789388457) (lf 132506789388457)) (lf 3408145)) (node (node (lf 1826967) (lf 12482723894) (lf 1826967) (lf 1826967)) (node (lf 118211795902611) (lf 15570108511) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323242032) (lf 1062957271447273520) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 927843783054819386) (lf 1400995) (lf 1400995)) (node (lf 64327672045637) (lf 666607514057605128) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 115460666966066) (lf 16443662515) (lf 16443662515))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 860264503768612872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057741) (lf 7231925394598193938444) (lf 68725987057741) (lf 68725987057741)) (node (lf 141303956185273) (lf 120959567364166) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570453523) (lf 1080956279210246160) (lf 5570453523) (lf 5570453523)) (node (lf 614467) (lf 122608700391460) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 91262686642212) (lf 7852630117) (lf 7852630117)) (lf 2105567)) (node (node (lf 828750302635262088) (lf 131952670539830) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 51132458688525) (lf 14966882372) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943787) (lf 990883183661121574) (lf 16040943787) (lf 16040943787)) (lf 3440927))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583082487970) (lf 131955623329876) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 990909030104334484) (lf 882780298319101960) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028083) (lf 8117477220718175928376) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624500363) (lf 1376291) (lf 13624500363) (lf 13624500363)) (node (lf 12416606357) (lf 945860934235734024) (lf 12416606357) (lf 12416606357)) (node (lf 138553499295956) (lf 8707773006888699510796) (lf 138553499295956) (lf 138553499295956)) (node (lf 16980599003) (lf 127558113624156) (lf 16980599003) (lf 16980599003))) (node (node (lf 5704425477) (lf 131951059927056) (lf 5704425477) (lf 5704425477)) (node (lf 56630687948871) (lf 134153237332004) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274535) (lf 11945787428) (lf 7047274535) (lf 7047274535)) (lf 8658067553)) (node (node (lf 6241296397) (lf 136350717116492) (lf 6241296397) (lf 6241296397)) (node (lf 13893198023) (lf 1098987173548294214) (lf 13893198023) (lf 13893198023)) (node (lf 16175177957) (lf 8117396148228301717546) (lf 16175177957) (lf 16175177957)) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3228003) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380318601250) (lf 981897974504865868) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 9076798001593970114710) (lf 8117450172732132589576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513108) (lf 1098986069003108412) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5301739535) (lf 13087752250) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 882810539720867852) (lf 1515577) (lf 1515577)) (node (lf 17248821469) (lf 7231871355800711905300) (lf 17248821469) (lf 17248821469)) (lf 68726792364093)) (node (node (lf 5838659603) (lf 92369177903128) (lf 5838659603) (lf 5838659603)) (node (lf 15637995717) (lf 115461539381296) (lf 15637995717) (lf 15637995717)) (node (lf 13282196226605860044900) (lf 990899676335603748) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260675)) (node (node (lf 86441664369572614215221262) (lf 11677564974) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131956429406352) (lf 1004423677276291154) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943823) (lf 1098979471933243440) (lf 16040943823) (lf 16040943823)) (lf 3424567))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 84122371432583) (lf 84122371432583)) (node (lf 15839084684) (lf 8265105228598277226574) (lf 15839084684) (lf 15839084684)) (node (lf 8191345281055680184474) (lf 76969035464716) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2039929) (lf 8560199085085080240196) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 16644333688) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 855786745484361882) (lf 909808494965243924) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 8707745989688981749780) (lf 1925351) (lf 1925351)) (lf 1153060609606910172)) (node (node (lf 10330428900450345598996) (lf 123155503644696) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 99739700883462732043010058) (lf 12819300408) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712081641) (lf 1062977062656868388) (lf 16712081641) (lf 16712081641)) (lf 3277077)) (node (node (lf 1318945) (lf 15033172022) (lf 1318945) (lf 1318945)) (node (lf 133605361377491) (lf 15838576735) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194349) (lf 990902974870536240) (lf 16175194349) (lf 16175194349)) (lf 3342661)))) (node (node (node (node (lf 1597579) (lf 3195219) (lf 1597579) (lf 1597579)) (node (lf 1315106069256880132) (lf 14362001484) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12544308438262509764628) (lf 81372987424776) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846315699) (lf 134152364916786) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033271307) (lf 3359103) (lf 5033271307) (lf 5033271307)) (node (lf 167133284016174) (lf 74773166325768) (lf 167133284016174) (lf 167133284016174)) (node (lf 6241820749) (lf 8117396131735627300876) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521933496) (lf 115462277578826) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161191059) (lf 783705505100316688) (lf 14161191059) (lf 14161191059)) (node (lf 1663171) (lf 122609103093796) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 93461709930532) (lf 7852564517) (lf 7852564517)) (lf 2056415)) (node (node (lf 745499) (lf 1008908582387449914) (lf 745499) (lf 745499)) (node (lf 59928551661581) (lf 1062972120760156228) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 8117459196424061763622) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3277149) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 123159932829786) (lf 101716168335497) (lf 101716168335497)) (node (lf 1098999269653250196) (lf 7231952413996934955016) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549875) (lf 127555697705016) (lf 16980549875) (lf 16980549875))) (node (node (lf 42332338626571) (lf 116559507521603) (lf 42332338626571) (lf 42332338626571)) (node (lf 12349489300) (lf 9127583752) (lf 12349489300) (lf 12349489300)) (node (lf 778327) (lf 127552744914956) (lf 778327) (lf 778327)) (node (lf 16846250203) (lf 134155988795496) (lf 16846250203) (lf 16846250203))) (node (node (lf 14295408787) (lf 963849490866470928) (lf 14295408787) (lf 14295408787)) (node (lf 12027736546106338197510) (lf 105014769352746) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577798375) (lf 12348489764) (lf 16577798375) (lf 16577798375)) (lf 17249050873)) (node (node (lf 10478164998020239933460) (lf 1117005968560816206) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 13893165199) (lf 13556768842) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 127554758180906) (lf 1957999) (lf 1957999)) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 11745452171) (lf 1008922871206674508) (lf 11745452171) (lf 11745452171)) (node (lf 67626072694859) (lf 115457848393736) (lf 67626072694859) (lf 67626072694859)) (node (lf 8121147447) (lf 1062960569982206012) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 622659) (lf 11745239183) (lf 11745239183)) (node (lf 16711622809) (lf 12818939916) (lf 16711622809) (lf 16711622809)) (node (lf 942181) (lf 81367887380500) (lf 942181) (lf 942181)) (lf 114852675792889672121417788)) (node (node (lf 10268893331) (lf 1080956279747117080) (lf 10268893331) (lf 10268893331)) (node (lf 15637995657) (lf 120959097602096) (lf 15637995657) (lf 15637995657)) (node (lf 136905372803303) (lf 13288128548) (lf 136905372803303) (lf 136905372803303)) (lf 3178761)) (node (node (lf 1564833) (lf 119858445107246) (lf 1564833) (lf 1564833)) (node (lf 63228026216531) (lf 1062964968028889170) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040714415) (lf 491568) (lf 16040714415) (lf 16040714415)) (lf 3391803))) (node (node (node (lf 10268778631) (lf 3309941) (lf 10268778631) (lf 10268778631)) (node (lf 26941189349415) (lf 9298140914424935563348) (lf 26941189349415) (lf 26941189349415)) (node (lf 1810525) (lf 909804095509135372) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259515496) (lf 120959433146436) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10035244966473436856328) (lf 123156241842252) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 9224227823600260169882) (lf 14966489108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 8117477200926966628372) (lf 1990891) (lf 1990891)) (lf 1056887)) (node (node (lf 84122774184073) (lf 981868287690899480) (lf 84122774184073) (lf 84122774184073)) (node (lf 129207314800843) (lf 108864469516348) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579048063144) (lf 8117333095634495160358) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408153)) (node (node (lf 2214797329) (lf 117653516156982) (lf 2214797329) (lf 2214797329)) (node (lf 8929206034056162730178) (lf 16376389748) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17248952557) (lf 14764703792) (lf 17248952557) (lf 17248952557)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p32526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x390c28687a70eba1fd4194832b07260e3c204841d08221fe464e8e3d19d238ec0218f3f089205240ca82070b7612da3d5c05b188638b4795874f09ce38d418b8e430a1a13cc27887ab0f4e1d743fa832b081210742088ce91c763cfc20147ab80b6310c69f820d0e9e1eaa705c20d0f3e08823fcc05b0d4715441b4469f8d461c4c34f474f805a34fa273c4e709e613bc3a783151c660edc1c4474f89ce016c621850d09e613bc69f8389043e1e7c3a787f91e59201679d87a28ea7107420b841119d238f471d811f1e4d139e02d8c431e56390c286801b015a327401484e71c5a0c4c3a98f1b06563cbc7938e3c8ea7016c62180ad193a00a428687f50eba1e9c7a344e780b6310c0568c9d005202dc6da821100363cac721850d0a5634fc7208585043e1e7c3d1874f0eaa214c43684e71c7a1d4c71d83190c0e13ac29a83551c651d4e27984f108423c92273c6d1074216c202dcf3709ce38f402d8f2f06463d0c7a244e79e56390c79e86071c76016c00d84f309e21d4c71a80ad1e4e119c64e8407006a11047958e430c0e38ec23384e709c6143427984ef070a0eb41db8e3306560cec3daceed0fd91d4e7958e431e7a182470584e909ca016c04b801b0a1a13d42788f41193a02ac6da8805072239043a98d3f043e1e7c3a787b504b60b9415a480580b63cac7218f3d0c0e38ec27384e5012e006c28684f309e23c6c3f687f50e9e1d7440287a706f61164202842519d200e47a3c21f1a7d3d1679585510a5d3d061918f2b0aa20e4c7a1852e9e7b016c79e8e410a5638b47a28f2f1c7a3d1c6da80ab016e3d02797c39d071e3cba7a3c50d1e7a39043a98d3f043e1e9c3ae87f50a5638b4189805b00363cac7218f471c6a3c9c1954f478a1a3cf472087531a7e087c3cf874f10a614ac7168313041a162c275853506ba38ca793c4f309e210242088f269e8b3cf47208f438a1a3cac721805b0a5638b478d87f50eba1e9c69f820d0ea6088278dc31306520c9401a8409193a02a478d4f3d8aa2168479583630a5d016e02d8f3786c638b210ec20d04393c7e1068f1e9e1f160c2d7405b9e7a3cac72184f309de3cdc3cf874f103a016c01e803f193a33a41c9839d083a38d471e8f0f0715016e79b87a70eba1fd469f803b0626016c7958e430a1a13d427980251e7e33a420e832a9e8332741c98e349e7f1e9c3ae87f506263cac721850d023e38ec208832a9e6f3cdc69f4f3d9a7e00ec189820d1e56390c2868f3d007e33a479f8f169e7b34fc01d820d00b63cac721850d09ea13cc0128f3d1e7f1fd43ae87a704413cf61898f17065a33a4208811f1c753ce62c285ae8ea714ac69f803b1c59016e02d80591b26083c2868d3f007638b42958e410ea6087202dc05b1e7234fa3f8c7f11e77220c4364f3980b2364c10787ab8a1a088202dc04b00b638cc3cf874f0f5601646c9820f0a6a08a479c8db504fe373a79cc05b1c6614d43cf874f00961e9c3ae87f50ff20c5428687531c8214ac1378e2d193a0cfc19483ad07263cd677f8e348ea714343a9485f8da618ca3a9c7a10ea6217c02d8e330a6a3c742ad4f2b8a52390479a8f2b1a7e14b47168f378076143410f4f359a7e14b4716803b062614a4720850d1e620ca469f852d1c5a00ec2868f338fea1d743d3821e9e630e441cf8f2f9c6a02b464e4f2b8f4e1d743fa879f0e9e1fe469f852d1c5a00ec18985251c7e143427984ef1e5633a41948391073e38d464e8043019a041462183891e5b0eb41db8e330a6a014419f4f2b8f4e1d743fa8d3f0a5a38b401d83130a1a3cac71a839106513cae2968e2d09e613bc7968f2b07153cb669f852d1c5a00ec189850d06553cae20984191c7a119c71d4f298eb221f43194f279c763c9623384049e47201444787ec9e43310c07a8dce9e3f00cc1114f1d8bd2373a78dc3131e2e33a400d800d16ee2dec1948035005e327462180a702923c660c2817f03e93c5e28e8039083a0cb278ac50509e20cca789c51f04453c460fe81d709a21e4c45088449e1f11642338e3b0632181c08883e68eef1e9443787768f2b075c41b88970f291a4634586910e5d3c360a9865d02f61a1c785c785109e2232784c5d5052d3c1e18481510cbe0b5434387d511422212782c6b708f13bfe18f8efe9e07150c120806104753c062c183950b613bfe2ce80b707113bf636082f89df7142c2f086130e5d3be608d811903e93bde01680f31a5d3bae77587aa9deb0c3c14a46fb8992177c1e146f98df21c4437d4ef380c60092778c7b31003210c4004871914221c2777c88f10093bb63a787f89dd7223c42e480f90ee203a76ec31b1db93ba644787b49dcf0e546f64ee582c607d2410c75910413b8e29a833e9dc3157476fc75310bd1f3e3ac87ce8ff71d4c3fd47ad91221eb276ec52d08660cca148c30f052120263ae88089db7223c3d547cd8f9a3b6644187b69daf03fc76ac84b1da721dc3b84ed182ca059c0124ecf82c2057c0124ecd80ca08ea041c7dd1142224a03cc07901060092765cecb1c5e0e4c71b4ecb872e0e747154ec9842a006427d823c843f083410f4ec78e321c4413182fc9d8b23d4458829b119531ae02e806103e9303e0228332981b303c6068029005a31aa606cc0f182e00cc6064c0f805600c401b8c0e9d873b0c660839d1d713b0e1cf839b1979) (ReplayFast.packedGroup 6 0x1e6c0eb47998f32075a3cbc79d03ad1e4e3cb81d68eb71e4c0eb40098eb600223abc75700111d463a880088e9b1d340044fe1808e10bc19942f1860e0bc2175c30705d50bb618382ec85df0c1c1774463897a118a221c4bf0885111625f8444876313041d843b589820ed21bbc31706ed0dee18b837a86eb0c5c1ba43e786320f9a7efc4bb09a1133625d84cc899f12ec2674fcf86363f3a7e5c4c51f953ec61868fb09e0b13147824f9989863e627c5c2151f15303e18d8c0e9ecb131c7b24f9f842e3e7a7bec30d1ef93e561908f949fbb080c2694f5f8b163d7a7a1c31f1e853d2e3108f4a9e370c7c78d4f1786263c5a7e3c51b1e3d3cae18f8f2a8eb30c543ac4f15808a3c52436c4c510d93c261878f089dfb0c3477e4293861e0a4a14cc30f05310f0e26483c288eb131423a433386360cca1c6c31f07190e1e18f8386870b0c7c1c243ff86420ffa17fc30d05fd0be618682f885ef0c3417b423b842a08ea11bc215046d08f610a823c880f0c8420344018642100211ac2150469115e263845688ab131c22a4453898e114a15ac219056909b610b826c86a70c741a94389863e0e221c5c31f071510161908404889f131c2274451898e114226dc4c309b511f6262847c88f3131423c4477898a11da23dc4c508f53e7618e8fc69f130c847c445098a123e72781c2151e053b760238edc9fb705dc7ecc8490f0322243c04295846a08ec2a382949faf1edc11d854306d13f5601c832a9067213c41947d791121f5a7e9c5d50c053f4612e82f699bb18c443fc32b0fea21fa66bccd719b93f3e29583329f9b081c0ca4fcb83563c127e4c05900ca0da27e3c0650a9a0d4a7e2c2190d721acc15a4fc381ce038c012432b86260caa7e0c4fb003208e27dfc4ad09b53b1e6728de1036a32526ccc1a91d8d336666c8415082233ca66ccd03083a39e2201c3210805335e66b8cd9083a366266bc4150822335a7dec1631b493eee0ce81be9cf7105473d4fb981b607d27dbc1fd10a206fc3c8c7eb0f213ed60d186b107b6118a7d9c20503193ec635c82f889ab12ec26a4faf8ba2173c285467f89761cec268867f1f5b2124443c889110d3eae25d81fd092a13427d4c95505b2264a7d3ca37147a0f6c5204fa58a8615fa75ac059007e0252745cd131d16104c75a4fa38e261c6c378477b862600e409c877b0655100e31084029f431d042dc86f29b4b131c339834b08a9337666e8da508263672201c12908053e7e18f859d0a153e7627d801904753e6e26182070e86136a17dc30d05f53e6610384da9f2f161404e84eb04b2216c3dec7e90f793e5608f84049f273e1c7c54f91802e02527c7c2b5004a09a47c6c1a905f93e2e02c823a9f13131426383fe9f0f152c2a3872e9f0b097417c42a984260aa27c1c41318a93e0649c8a4d053627927bfc321023e100a731c4131cc53df635c82fa9ef7318c2078c5e8ec31d043b04f798642100a7bbc8650ecb210c3b24871842a150c11b47bf90e21efa7bac0d5050d0bf618682fc9ee70c3435c82fc852f0c3c14b4f718a2615727b7c211013a09527b6c2931ed717742ec850a864f0c4c1934caf8422027412d4ca786d20ef41a94a7194e2329c6558391198d329e5388ca7071e32ba7b4c5130655329e1ca8a71996e32d41cd8ca694d71c6c38886a094cf299c538848314d53d9e39a86dc9ecb058c2294f63872e0e4c7444f6183b2078c0c74f5f8422029412d4f5d8a320cb23fac8430fe93d6e0ec81e303293b360888037082a3c4c3bb81388ef3210c3bc477b8fee1fa43bd485789ee13e436247b78a9a3b323d7c5230a863cb23b8ceb907220e6473f8c0f1979198e101873d0976171c18580d505ca211442588a110ee1e4c3df889f0ee221d47ac828701f603f42f785f104a614dc027809d00521614287825b0f761edc42188830eb6215c3d7800909d608ac0aa866303ae1c3c0cc86a505f93d662e3830b0536035414244d389761cf42694f578a2e3d56016821e9ea73ba43cf4f519e5a1cfc3974f4f8d1e1a5c3974e91814a09623e5c88f0f95065e0cb851f0a363a420cbcd5b0a2e35720c9c19303b6065a7a6c145087d3d2e094840685a70c241694f4984461fba7a3c02f06513d1618e805f01d60d4a7a1c0ad070d3d0645087be9e7f12ec26981bd1e7b211c3c4c8970f113cc60b181949e5f17c443888129e5b1ad4359850a8473085411c4f2b815a0e22766c2151d993c9e2cc8389070a007435d850a9e4b149434a857e9e3b067c2324f1b815a0e2a436c6bb07e211e2426c84f10991fe60218ef900491eae18686c10ec3173c397475d8aca1a623acc53b00a60d023aac20503291d4e05984fd09f613dc13681a500491d3e10f85ad80e2139e3d0822391221d8202dc50d00b638fc2938d3f1c5a083401d82231c4a1e9c3ae87f50f4a1d6443e87a30eaa21b402d8e3f0a4e38b41898d3f0076149472185231c82143436984e7065a16c43a985831c69139e02d8e3f0a4a390c2938e2d0a46390428684f309de0e44798839b1c6a38f43a9838b10be119c3038e3a84430414066405b80b6310c69f874f09ce38d428682210a5639042c1821f0f461d5443687ab1e3a16b23d5c2210a5639047958e430da63892110c05b188634fc106874f0a1a08843d5805b188638b42a88f2b0a5e1d3c2738e35062e)) (q (ReplayFast.packedGroup 6 0x27fa827c73b0402413a3b8c7711d450d661ac8357049542de0ae90b6a0531ac4814508b83f61cd4062908aa1ab031486a50d781ae43560fd8f8f21a73b5407d50d184ba0bf2867c15d0cd2075c3ec82d2827b04f40a18024a107420c07d50cd87d6114a865c04f045542e62ef90b8a19307f47c750c78d561b7a862c29b0bdd430e0bd87850fb1430624d84a314d942fe3ed88a293d7035c06a89ea9fdf1cdc7f750bd9f860a5a85dc321063e11da85cc0eb052d42de33482d29fcf3f9c0ca819302863b3a7f3c07d010e3b3c7f3802490371e5c40d50b5834e07d2859c89d038142c63c787e2a0570674356902b038142be12f8ef4a15b058c7da41a183420bb2855c25d1ff303ac7fc50a984b6013c3ddc0090f75429e76f87eea14b08942a8824ea14701147e750a18d82427e13282fca0e70c34839509d807e0154012509b9cd633ac20e8e4ea13306b417d5097905e212282cd0590765425609a81bca12720dc423509181ae03ea847d04b0655423606b887aa11716ac82e508983b2077482847578e3a40b2154c14f029a0aa43e78756a10f094c177c19d05dd42160b1845485df0c0417750839da61e6240ac837102942060348368a0ff13547ec817ca0fb1c4c38d86f6a0f709b413c4c958e861ae437b4c91992a323c1c78c90a0f319c4397507786da41d62e683b2a0e71af417d90718c361cba837c5cd050941b62ae906b9dbe1e82834c84d09a90de61bc88090f35419e833839d072e37a2833cded072637da832c59b04d9418e36082fca0c31adc25486f6a0bf1d34705505d81aa171c43d505b84ba40b40f28f72a0b33ffc07d45cb83f63e3c18085caa0af0974388871505fa41560f2902ca0a7094c7ac46638536198a828d02d0e3a0bf2177c6ad05dd3b962638ee48be7033c0e885f2a00b40142f7504f89aa3f640bd486b9dbe21aa826c069044a092a825c7a90fed41260f5818ca08f12a426d50458d620db4232504384c2167a820c0d9076940fe361847ca07b089416a503b826a05da81cc5b70a153da606580c9004921a623e847b07d612da333c66902ba11122e5c6ad033a0c1c24d873703fa12ec42288470fba1e2443e82ef05da06fc0e086df0dba3da404e85850c12043c06285af10d23ba43e5885304b20aa433385cb10a940de0469035840a042a805c5c5201540ce13a903180860332817c0df205b097477a50198b561cd4251819f0d560db436f901908c940ae36f889d8f222272814c1a308c9409e767818ea04b07740f5818ea047016411c50218a8608e280fc15302f540762e283b2a0371aac23250198fd2226a80bcfc7100a16c280ac1ad0d8611ea809c135037d404639184548be70bbc1298ef48bdb17cc38085eca01f037c77a500d81be3fea805c0d7076540260e08f3d1fbd401e35b847aa00b400426a5003833e1aac1ed8462a003213443c4fff90261db27fec0df04ba3fee2ea8ef49ff3177c77a4ff78b9a0a1a7fac8210fe53fce41784429fe307ac0ca4fef9fbe1b7c43e88469fdb3f747f5ced501f93fa63fa879a8f7b1ef43ce4fe7827a06427f2c75b1089015602a805703e93f8e291857e9daf3b5c7ee4fd783ae216a43dc0fb0bde1dd443d4fd1802a025266ec51d19b93efe2918fa49f6b0d1422a4fa98d56220a7cbc0d701f93e4e695851d1a693e3e39b849b1fbd3e1607182909eeb175414947e58fca21427b6c25305dd3da636e85170dbd198e18686629ec708647c74f5d8a3a382a7a3c2111f2d3c4625d8f10852b085414a4f3f842a3f5a793c30f1ed93c7610a8f929e2707f479f4f07805a1d3a268c73b09a1217e28f885e9dc70b647834ecd861a3f42748c4c31f7d22ae25e8fb491530e647b148a7805e3da23b0c6b50ec122961858f7491430c3c7c248979f5226ba3d7c2150f5d22561068ecc91230c4c7ae488f86263d1a444c58b1d21220e25e8f1c90ef0c54771484f806e3c4a421c51f043d20f618f8f268ebb19b43ae47eb8a2a087a152c2130549086e106821a850b0c2c14242578422095a12dc21104b50966108825886fb0c5c1be433b862a0cea1a0c31506810b5618482d48457083c1154229841e08a2143c30b050d0de618b837885a30c24168428986160a2212ac21104a90aae10982aa854f084c153432986260ca2192c31306490cb6189832c87cb0c641f2433d862a0cf219fc315067d0d0e18a834287c30c641f043e986320fa21f1c31907c5119625e8464876713041d94461897a11823cbc7eb0f2d1f963f587e48fb71fac3ed47758fd61dd20ebc84f03ad1e3e427878e9023213c4084819909e20623f4c84f10791dce42787728f0b213c3c247c98fd21f223d4c7e90f511dae3f4876a8ecf1fa43b347d38fd21f4a004c8430011210642188408ed3210c3b448239086208a43ac87710e9205e43b8816905f2224417487d912e225241bc897106d209e44b8826901b225c40647df912e1f7a42ac8a110a91d6e450875a906b228441a482b914220aa409c8a110251f7645087dc8fab22843ea486f90de21f241fc86f107d1f9e43787e6900f220c40347c591061f123e1c8910f85214e44788528e9b223c3a6481d911e2072387c8a70e1d228e455870e913f228c387485b91521c3a42cc8a50e1d215644f870e89d72154275485390a613aa3cec85b09d51e6e42c84ea83af) (ReplayFast.packedGroup 6 0x1e8476f855b0bd22d4a2f2c05102e201ca19dc30d061e08f427c82b5023a452c8b88a9706762c645d385e515e52a5e5998bdd160a179601d87eb0826423a19dc30d061e08f427c82b5023a006c29884f722960cec5908ae5082600e419587ef1dbe156c2f48b0a86770c4c106803b0fd61e7c3d387a10bca3bb43fa8edf23260cac194855b156e168c1c48a9710a60eb41ee833a969f45c45b18b65161e2dc401d87eb0a6a1e8476f855b0bd22d3a5afc5e5043d2d5e5cc8b3118122dbc01d914b05762f64581841322b921864308bec967f02ac1364ad5813a031a430d05910c22e4c5fa803b232a464c55b918915aa161459f85e916ab461410f4ad5a3262adc8bd86050c1e2a5a55bc03b232a2d5254bc03b061e2b5455b821f0f4e1fd4194832b07360e7c2048ac323222a5a56ac03b232a0c3c02c823d09ee087c3d387a10fea3b7c2ad85e916ae0ca41cd839f16be456456a517b80760c4c8ca821322f61e7255ad171061e08d411b912f0096005427b8ab1156a0e241d68876a32b45c418785310a6a08f402c8ab0a3270e44787c03b043e1e9c3fa832890c341648b8830f162a2a7458c8b371666016429a8b0b047a17a427c855b10ba218479d919316360e4478751938626084c8c48b090b0a214c2d7860f23262c8282cd17920b22c9a8c9c30f07360e7c5968ad10846464623380ad080a0e2c00b918f89ee08f22f2c02f0f4e1fd4447839f0722179282ccb93231a4164447518d805a2aa282cc02d17ea0e7c1c887eb0bcb14d4028879f0f4e1e8477687651dbe21dc03980710ab607fc06b85e90bca41628c5c02d0f3e1faa8c4c30d061e2ea62ce80b704d92d5610f87a116aa3b7c563c5e90ab52aa68bd87f6954714d418a8ac695332cec8b88a990a1a149c296852b061e13b411e8059061a13bc00a826d09e2005c15a8aa300962fb45d4830d061e09b45a48b27005a2fec1088535062a2aa43f5879f158f3bb442988770b1616141d68389178d2aa63048b6895472b345658ab1158e2a745518aa90b0a0c5429a820d0c12214c8c3c79f04394616835855aa307161442951818aba219c8bfc7a916cd45f600583329e530a6c4eb4a059e5228128bdc7a90fd545ce00783329e530b645134af989f20ad254ccb3b0e321c9c54c836306c22be47948aed0d42225c5bb4f2996760d8c8bd8abd15320d8c1b08f2922e62bec0158051061a1c640ef830f17da2fec29a917d0a22200c433855b10ee178c1d68b2716b21fac3d3876500e203bc14d83d713a63a444f38301170545ce1b080510812109c216917315f62fb45f28bcd022245f4401882510ee0eb48b48bbd08b60f9c3078b69057209428bec02b0f521fac593506d8a2a41b43f5517b967645e68b88ba89e532a641b184091dba3f842148abd17da2fec5f28bcd0a22181c5938b83005a1fac36a8f290f492d9e01687ea95f307b40ef8145031d139e273807295db1c6439382e30c9a1a6254cd171061a0c3c199800b001a003c01380470082011411a823d09ee13e4298856904da2b7c39381ed08aa3de418682b517520c545b38b0315322b945738aed15f21454028820d013a045c82f4b6796920c5404e8b67157945de41187a696cf2c9c028830d056a08348bb8eed0e9a0d04088810f08823de45b351778f3e448a8bac0090f4d45ce39081e7084e10b423c5171861e45be2a68065047945b65bb8bfb0cfa2fb28b5c5770d3145a61878385070e13dc8b3c015047945962c88f1a900b146c10f88051e01458e00a80cca2c3149c7f0515f876e3bfa8aed08f043d456e29a833aa2b3119c78d51578b8e21628a6c52d229945563ec878502ed18be3d2886f0c5d454e187915193a20b644b0514f8c2a195a8a6c42d181d452e18691498252188415a51478b2216f28a2c527181d450e001800504b61f341555141949a0b644fc513f8bd216ba657c585195d1dde01b81390eee087a89ec5351ee144ee307811707c944e638c87270d3944de10f8631226b21bc3d251338c2a3e52898c7190e4e1a62897c30f225b016411a50c58b8e4312895c3070d5a2152894c217042a0a4a750c3fb08ad121e19088e111ca23a447688e707b60db42438ea0a24f1d142bc8602a0e3187c83851258d5a1b7a857c0251f8642ba891c0370435448606281fb0381447e31e864f1ed5447677a829704c208bc285511b840e058c26d871308a941d606c9074a233058c0c751178e261c8c30151158cba054c2225113805a147c888c073221f139c10f4ef383ea437c779510d840205dc3c0884909a9442e0d686c308f144263a3869ca20f036c06e802485db067435682eca20b1cdc2418fde836307ec422884b0eb63b4c0d880f6a207080c84851018cd2057416a50ff82a6197422150fd8fae1f8287dc4a320551f7e3ef889ea1f31ea43ce50f78542189416350f58bd621d4387502b860240aa878c20121e11c2e424884b110e21d438586868fcb1f947ef470b8e1617aa879d0df004943c626a8ec30fb62142877c1a521db0ab417d50eb9da211523fcc0ab042e1fe2874c65f05b21a02870c2d921c13b0e16c81510cbe0b52538c42308f922a653888a91d8639d2873c1b9037631ca872c20102f5438e32e8682a1c3054482750df824e048c0fa50dd9d4e33041c98e82a1b70fac22750d99d8639fa4ffc15102a6))) (q (q (ReplayFast.packedGroup 6 0x2ab65a98a99168201bc107827f11122e2c54ec0ad01992a3e15d914b151e2df254cc30d061e2cfa547cbfb08222f3243dc5ab10f520161c8913e8f7b0c341878593167d169629a855a8b130a6c4b042e98dae2012089c30d061e19ea037cb3b061e2a6408988710486156403785a517260ba401d802f15390ba61878543047a0054005887104862ab459b82bb161e2c4c174858901de03322c4c30f10e2090c2a1823d16260aec5878a9d00960c3403887670fee1624503888f05ce1464584826f166516260ef830f10e2090c2928543047a005c005824103da1ef421885888f7b0c3c76482150e42079c596839b071e2ccc58d91650b2211e430a850a85d32c2c54e8a8f0aa20c340f8830503be0c3c08587bd15a2248c48e892712560b342bd857d05d20e7c7c089370e72171c87a4aad8a42087c3d387f50eca0c3c2a1823d00962ab4039830f10e2090c55e4aad82d60c3c2a1823d002e002c195840902912a4627f826c8b4b15645c9830f10e2090c2a1823d00962c9c57d85a502e22af22d2c03b0a422a42037c559061e150c11e80150096002c438824322e21694037851d155a2c6454e8ae5005e05c420e8aa31e920caa556caad157a05c457d4aad8a3a00ec548c21f0f4e1d940398abc80df2c545568b5315e2147c0168171043e1e9c3b2806f01de03d40668ad68b4b16945c947bd961603d456845a58a3a0c3c2a1823d002e0054025800b10e2090412185a50f7a03340778abd0f7f00bc3df47bd8a3a1ef45858a9d15a200bc07a87bf86563d2403847bd8a3a2df233dc27b04e2164c13645a5881207b40ef8589832a05222acc30f10e209045bb436f90021e6a19dc58b0f7a3d7a089ca9902260cec28a851316290cee5cc85211661044e5f68b3b15322c9c19d87190e4e044c33b85890d3614a432387bf061e00ec10f8acb0f423b7c2ac806906de14c412882368ab345c418791951562156402c85e3047a168e27b85bc8b132cec54c85890cee0c3c16e82370a620dbc1878b3b05ba08dc2768a991742191c3df45898cee1c64393830f0c4a1a6c2d182dd046e14c41b7918115590dbe01d821f0f423b7c7b8411396762a64593820d06762ad456683130076087c3cf87a70f423bb43e587650fea3b7c5c4888f114e102420e8411174e2ecc7b8855b0cf219ec31488530b82044c0288aa3067e0d04038836f01ae43fc1d988171061044e16b8b3b22e20c1454885a515e62d1415b858916ca2dfc45182e70fb60aac153811305a92ece8b8830f0a6214d411b823d15e60b6c5d7c00b002e05225d3c62522e22ebc29a8ba722960b025d7c62522da3dc25c4c625061e2af402c85a3047a13e45b9c2c9174a0b0255acb3b15322c9c19d8ab508122dcc5bec03b22b92dce54c8ba10a52194c3dfcb3b22e22a645c48535041a1684187821d0f3e1e9c3d08ee90eca3b7c2ae855b0bc61ce42de84f70b22164c11e8b8b1682012c02c8889155a171c01687bf00e12ad65938ab5169f219c590c7a904392ad655a8acc95b714a432b84ff0b792b3654c8b92956b2cec54c8b27067645c401d821f0f4e1fd41958329156a2edc5668af3169e127c5d74acd8a52104c20c8ba7175e185456d4ab596762a64593803b0676087c3d387f506520cac3cf8eed0626083418785351596156c2f18ab5025a104c20c8b2105ae168c5b9804b00a208f45668ac309da13dc37785bc96e71ce419f83410b8a1974871888d1066206422181d502ae0ecc1b880089643178c59d8a9906760c3c59084ed09ee16f416482bf0dde452c5e94ab596762a6419d8b27159614d401d821f0f4e1fd4194832b0eca1e7c77685a116e62bec55a85a3057a2b3255acab5061e016411e84f9174a0b045a7917116fa2f925d2c30d1737047415a4b7d881607b439384551efe2f3255acacd169e2b0c1c7825115692dce39c8051154601c419f834102d607fc2e287bf22a6054c8718b719e1605da3dfc29b218a1efc4524b6f8536276a5b1c5e30ab52d7e36a863296af16447954b4f8a520c3c15e86ef0cae13e4590c237047a01641284af98a522b6e3778656959700ec57c821e954701440394a97806e05c488845a584de462456d83931749168e11f912e86770cec8b885a317122e6458a8b9b0a6a1694556802d152e087a2d2d171171214d4897823f16a62dcc2f4867d043a41ac2ac45a3867616948bc8bed0b462ccc01d8aa3159644bc11f8b7d043e19f457cc7a11dbe44f2551c03b0a6a1824109831300a2462c8c68eed10a60cac194833f082e10441d6836f18022f745e3846722d1168e5f685a3164d169619d85a516622dbc01d914b15f22f622d2c31322e22a8c58c8b651766083401d914b174e181c208821f0f3e1e9c3d287f510de229c4488633232a16944294aa3969e452c5518b3317ba00ec57cc41122b92a8e8a5853506260c3418785a31642181c2088aa3047a13dc27c82b5003604741368ae5161200e41088585156f3fa41954aa386260c34187804b002a005c02c82b5153a13fc453826d0fda2c241088aa290c30c341878235046e005c57c45a38076083429a8313043e3d743d387a10fea3b7c1958329227a156c31485a310a50cee8b8830d10c22d5c5a7833b002e016415a861717422edc5668b37181600bc5af433b969e0c3c11e853106762c545cd821d152f) (ReplayFast.packedGroup 6 0xd8c560805100560024052826f169907868a98bc108b62a4c0f781e1097213141ca90a706f60ebc0518363031e2b044bf816f02e2433c500438d82222b320f9d04b062a416426284c90aa22e5c28981f316ca2bfc5698c0115762b8c5958bf917a22db4106803b0c1e0e3442987ed06520e44597cf4317810e362c08583071a2f0255dc1f305762bfa351c615080d07ce3518b97157607cc89e851300720cac3f78edf17d22ee42f18b2f020a06dc57141f3972e2aec289803906561fbc76f81f3177341642ad41f397a22e5c09681f3086e2fa42628b5d0bd22fe45a98bc7178107ce3518b3d16ba178c02c872903e6130c26485e917f214a437785bd07ae13dc2c980911dea08e2597c4c309920f5a351d04b066a1a8a567c82b1109213e106884f1ea6222255dcabb159e2e5c20e8bfe959f2b3c204917a959f2aec2098b9695772aec20484f11f1214b45dc852b21952aee1b184092096131c2628b2f181e2aec8b9840095772f5c55d84151f9e2b3a5ebc12d181a10247ae8b2b00a20c5428a8bd7221e2a8a5eec7a1043d2f5e28a820d0262087c3cf874d1782027c5714bb99772301420a8bd69773106c2078be0965f10245978bdd17d2106c5ff4b2f97d2103c5e84b238056179258fc52d181d088601e80ab04411f4e89a821e827300dc09c4005841a1f4c42980051c152c4611f8f8a95a72bfc5b28bf1098a30045dc8b2315a6459476e906f163e2c5c5978513071e102c588832496a7102c1c78b52a31b013c8884bb997722bfc76e8b9697732fc428a8aff18022d94262803b15c6087c8b287a70fea0ca4195906f1772102c5f44bb997ae0e3c5dc4c01885630021c6c4c5099202b41c64ed784063b5a8c1c2110a1e460a545c481151544f62118bdca0b314dc29a904a9ee3013c7834b6596ca2f1c5b28f71017609d25b2cbf1098613145b28aff165614540198f1f09621e9c3fa913d085e10c482c51818f523c7a153c7cb054d155e2ab87eea2f314dc0278228a27b10946005059972e2f045ff8bd108220cb27e7c42d22792d9657f8be916ca2f041cb905917a2116c2628a209037206c1d94b65972e2d945f48bf10a2600d47e789890fee1ea43f58b2aa097131c2648b3d1f3a2eb27e7c41717fd302626384c518112f160238fce96cb412c57f8edd17d22f1438f917916ca45ea8b4c4c3098a12248b4517b97ba2f425b2c40b16c945e61cb8bdd0e3e130c2628b8f08b645a45b2516da00217ba5e2cbdd17722f145c6839d0816130c2628a5d090a297a8b4c49514c9412e8258afe9e3f145478f425788b6095a2abcedf0aad45761738f5ea09710ac219840917e2412c58b8b2f16462c7c289803513122c4622d87ed103a095c15d8b10a0972fc42048433172e00cc28a904b13122fa2825c5152095454e26284c91e8544fe4438858a27b130c26284b0a1eb014c29d833ea1c73eb434350cb8e3e1c5c26184c50de612ba853c583072a116c1ba508f884e2f72837c6ef0986131421884aea0cf14ac7f0432d87260cb282cc4291801412e82587bc9ee3131426480b70b3a0e327aec4c509920e1c1c2800d09de0cca380c7011fbd3d2e44386869e67171406b8fd695cb00ec5724989873a0cb24c3c989130a126c4c34989890a123c4c44ec981b241ba648c73d1fba304e80085f080eb00a407a910f00e9302e13f82289813047c203486390de218a600c4c7098a2f625eec6151f112f6608f840097a70c847a54bc7898a13245dbc59107092ece36181ad05f92e9e18089669563160c28c8ab09743419c648460d8c1a1ab41554b99842a09225c5c7450d412e26853855a96ff014c1144b6587b211fc5b24b7d8d6e11d25b2c47508b60e5c52e4b5388b629725a2c59107112d06106884e967716741c54b378f523f1a599c09f0732031a598c53500a20cfa58dc53721952c6629a855c962b1eb43a84b13841a20943d4884e961f0e7c1944b0b8ca21bca584c033005a304a582c26303520bda574c11705562ba410f42a5960a137c10e879f1dd21f2c1524b05854e450c3e787a504351ee601b82e7021e096c3dc8ee90f9e1e7c15584df043d2c0e2338f94854b0a9c15284e5000e096a57ac3010c6509565938b9304aa2bce290803b08124572574c7cb0f3d2b9e00d826c95cb3ccc1964a998a422df212bc11704ad201629087bd8076087a12bc60f07cd09565c18adf164e2a3c5c982bf058e2da401d8521043e1e8c79d879f0f963ba4402825515ce46243de8a9915ea2c142c084ef09fe2ba41c885b1227e1b1c58186950cad09561738ae504ae0954272800705552b96572806e95e316ac50848058076148410f879f0f963ba4037810f100a0b9c15584e504ae09fc5ac48058076148410f87a31e762d248c487bd1532160427784ff17ea2bc436386570d2a2d645de880517d92bc62d8839117792b9613f8ae88fa70aac3e9879c95af16841394ad189de13fc32b4acd88b60f9a547cb27151e14845c94ab5801e006c0664ab1865a1fc42d74a8f951e2bec5c9914b16fa104c5e64aad8c0e1054088831900de083c182879f0f4e1e9440e877910de0f941f381390c6218cc32e81530d56123c0cf81f90e661a1c786888d009e1fa40eb874d01421192547cba509fe2a3c56b8043043a1e7c3d18ee90f8a2a645a0806f155a03bc5a9827f0539)) (q (ReplayFast.packedGroup 6 0x3daa920c53d0a8e093a788c15d1e2148fe8fa843aa47b006c0a4523585b248d2910d2210ef948ee24a91d49e2312140cf8f10a4731e240de5237891e288202bc05702d148d639981f9026a48ce3158b70a463126478947d18fa24382917c63f0c4548b61f3881d0ebd48ae45a82d911a5438e8ec865d21c548a6049921aa44f04ec0c65225842a091a911c20309a948860cf875aa43f13e427f85e0a413130460286b124112dc60a8865f16e121b6255886ca1330abc84c51dd8942477290ec2db0325486e16d87ce9117222c340521985ba193488452178c8e1a7290ac44f084e0da2909c5010bc13f667ec8fdea4230d1422747d1840212ec32f815106121ce424d8fdf109221143c087d7225621540bb82d31d861a9c097802b0556013c03887650fa145ce3299172a41f1c7438a86f2a41b165c285520ba2561ab4180889391261b72904c837113d481e29e857ea40b0d148f644e98bb613a2901c2af05f505d624a8135099e3f640ba52019c8238b41cf8c9ca3ff024c16d8bd6a3fb08b403351fb8e3a1c8c1f686410c4547e602181488f9f05140c947b18f621f3c15551f786420c7422751f584320c84310850a9fb715f435046898cd2057438e8723105e1f5c3444ee58e561c8c7b28ee522320fec054804315993eae10081351fb63eaa8f9c6b10346118a853d0a70fd947c641588850d0d335628d821e999f085c10a90b48dff3334667839119a91a2622190b707b20a8431146858d121bfc34251ef8cba1a1a8f6c3ed089d47ae16d8250a3d30db440d41ef83de133a8f3c3a11951471e22a91c7089d47967bc847ca3c730148f0c8151c15477e100815123a9477636e91db913a06fa5b8cb710d05476639d84d4a3af006c00b80eca3ab3f6c26751d38a6e4614402504d82ba110a7dbd04d21c13cf67db8fde83df3cf40f751d190021f0a85fc3090cd242fc88051cf9da603da8e6c1d908f1472e1ed8442a32f06948cb82faa39312b421f50cb8e72432a8e3c1650809073e0e78f12a38b0544169475184461d428e1c47b08ea069c7bc51c18e7643c28dfc73d09a946f639e84cca37712a423d51b9825a0a84163517ba2f616928dbcef902d1433e52490cf13ed46d632f82d90d0d46ce39e90af09a90cbe19786550a5d314663285e918cd310609281f498230e446088f2b188130ce6288c3318b2213c60c43438a760d0a448c391112146c673987c31b3546be0d681a50809461e0168b6700a216b2785c17b1e161a0a863c7391dc542ce76d918697bb19442974b7f9dd2461a585ced501ed1f0e29d8b7e83931f0c5ee41c794e212ca0e2c19f2166431a0e1c1c3038e07120bec71d0e2a2c2a0bcc17d039205e23efc2ef0d5a1f7a8d6c49b21923cf40e2510f9f3a3d14148400180020ca26bac89700b5359e8878d671ab60e3c6ba423980ca08e28d5c061047546a60278f48a32b038c8ca4eeb8a6e45e4775855aa2e71c7438a9172a34f1c5439186a0a34b1ccc32f81511fad468e1e485e0a3431cec10084d4a33f3f2411d519d8722223a400c7b310021d628cdc02b185546666b685e91add465e09081f4a32b02ac148507787723bfc83b50a79dd22222445d0a7111546460f5810aa2f73ddc0385173895a1bc28b4c5df07ad454e86f8406a27f1c543918698a27b0514164513387723bfa7a5cf4b09a9447632f8686a21f443c6ab83951aa5443e1c8839b1ac53d2e424865f1e953d260178f48a1a706b423e4f4980e23d2444750cf8e72197c865c5eb0d0e221c43950b581be0a42857c84b214f21d42f5508f851a178283fc1d903ca042a83bc5e11f0a0e22837c3b91e5541765c48328a08b221434150038536156a574c60f15d10cee18b833a9f9f44a48574f8b9ed644727c4c20120fd3d7614d905c959b19c45664ab187222ac2563c50f158d2b2e2898aca9e3b44bc78e48658a7a21922f3c1fd0bcd12e610184b895cb14845724ea1806e087a196c035065939762898fd4931300d44c44e0b81b241da602c1a320893006244900289a312ec2684b6d8a422db25ffc49f22d12c2601d8b0897c319c475042ed86020bb25ebc2071e612f463a18e90914f0c4c4534889842222225dcc42b22652db601d832896cb235418088fa96bb00440098fae95a7144c4474259813a161412c4acd8a0e14147688025069a11523dec5130f792aee29e853f0e5d0b4e32f82d2952709745d94a018156029c77a497f8036003c08380cc90cb1634291850a9047017c0fa43b181ae0ec2404c2dd046d1e6e10a831d0a9a3cb22f3c4851fbd17962f2839b072239722f2ce51072a392a2c3c4951a1113a62eb850a89730a6c06a90d31fb90ed606b85c507690ebe30b8656871b1cfc34c4257898a42d20f9c64d0d3d07be0fe81c083c315440f981e115c62d947e781b717d107860f980450a5a0ccc0f08515165507860f9904b22a62f048478bd103c20c5482c81ef0c16161c3cd820d165507be0f9843315fe412c8a68be922a62f048478bd108b60d8c560802b00a2078443287a702221024549862520b212e40f783e716ba209440f87670ff615742ad85e50682197439c86830bce44fa0f7c4df08662bfc1b18ac10056087c59541e183e6423c5e8843315fe0444204914d17d2454c5e0845b2096208c404838d04ae0f8c27284e903c22fe48a98bc1062a) (q (ReplayFast.packedGroup 6 0x3544ec490985b62422485d2490199242605d89eb21e2174c48182d704061cec26a884b1da6242403492a09213080c07b92a701ae03544b14907857e0b0432081489207088c8fb82db03fa27ac39d84d5108a204c265925d04160b5c87885d30b9e1c749508069007a00740668f2b24ca007c054924921c6052c434904f1212240c4858e0b120d4a8611192a0a1e343c4954c22321814a9e39d84d5209e212c0ea91cea54b04b415f529f8b1a49e62dd850aa3ef09441248059248547c643e86d8a1e343c492e822313d616247db8226a1e3497411189eb0b12248c7dbc73b1f6e43c28b9cc41004927ae11189eb2183024c8f549eb92f645cc92e8f8111f223dc8718a510e6e174c4f582010996088c05d91632182497c0348b0b96163f7a8b9d25d1271438e38e91f70b7205f47d750cb9d9e0652786c73b21c524c609484048ee312a43784227a2e627e2111c2270446024c123925d0a7a0d5e8b1823c868741a413942c5825a0b12111d25d0af616247c08ec50aea0d0c113893104460d5c29e8efb16ea1ccc0ff85510ee20a6c86589f896eb293c14d89e6844715ec76289310b1215449068222926315ec2ba853d0e3a1c542c685bd003a458c55a8865047a18fc12382c90dea00f43e8c4ad0291117615782be8687117492e857b0b123e04113834306af0b648b99140868715ec2c492050aa23c348f8857b1a7e0d5c71688050f3e3bb41a183d686af1c8c1b28357048e498c22a43438e460eb47da834524c638cc6c980530685117692e857b1f02089c2bd8589240a15d429e85510fa209bc2c685e1241a16fc3918b7508ba24c46da8fb5068a498c7198d9324df09fc8e847d18b124834762853d0b7e3bec3e8526b92722414906c2d9124545ce14d89d0926f1ce449b4efb8e561c7439487150e4609cc37982170c7e13a42cb8efa8fa3162449b89230fa224ea305c733149d089e2bd860b0a7a089c2c68b35878a1782113c60b044e49747c08ec505ae14f42a8871d0e2a0b6c2c481ff166a0a6c47989f90aea432c3998a4f0de609cc31f920ca1970544479853d0aa21c7488e8ee3111a221413f87850faa1f740bb91c5025a04d41508a3722e6293c1778a1105f20b1c2cb86410a152cd692e8f810ee3278c0ff85bf0e72274432f8151223a22343c28177026a276c86591730c1b275c2d589e6844f497493c925d1f02182c2a882d70447247449b830b0b7e1ce449181f90cbe054488e8ee3111a221411387850faa05dc0bd91c5025a04cc09a812f24de24bc3af822322e61f2c3d0892b1276183410d85ab166a2152305c7710bea49747c0860b240948b68f889308c1717d416b860b24f1481693589348c1717d4762853d0b1a178429185a10aa216fc39182010e76182c78691f1068a11540a591b311e63eac9028a36a3e3277414d8a3c9e1b1cec10090e28c1708042fa85510b7e24dc2d091b288bb1cec10084bb1e1a19740a991f10d0e2234442884d10661e1442a8fdf088a05dc22e860b081e01440968111245a49ba935d26b148d1dc62bd877124ba49e616d858992f21624482526b85362782902c723240a13a23b8c2450ee1499655a9163019a05a4924506981560332533c11f08690076008801d01991dc692e929f05ae090492e857b1d8a15d42a8816b0416494c395871d0e5216fc13982170b2e02ac93085e10a160b941578605213249e40f181e5034a4a8c01287f9008a0b1c1c592650c7e190493584b302de0d6c3b892a514e6299c83489f0a54b3a5c6b58da71d723a8c70c83150a3614ec2c180048ee3496c3b852a38692019a950d25d253f497c8b1c00b22c547a626091e88513036414441ef833a07ba94ec73314954976048925ca537016c2de52998a5216f294bc2c718831cac394812118814a5613180b89f731cac39492611f722a2e059926094e729cc5455293807600dc679528789fa140c2f051978e561c743948273232e498292ed25d0bee4a1a948ca0f0602292a546c48514412a2e8608a8c94e7430453990c115154a3e37784b1084a0b1a946c11f02914a2e38e871509564a2632986f4a50f4974942c58d0792494c2f04e5b994a396c1c98e4ea507054416852818a8a0d4a93fc39319ed49f62d58feea4f71cec52351f18cba47c487f52778a423dc293ac0dd00cd497692e927524ee019492f52798e3a0bec9305277849649d61ad925ca4e739042f48e3ea4e314d4563526f80e200b4934c02b19a1497638a872b0e521c74934824b1f0e0f4c1e4925106d20c6c90f821524ba142a936c51b152d16b601685ad043549ae6798cfd1a1a464c66852698e2a1cac394871d15760f4c933c3c924ba1782932cc2d18ba319c62a91938a36464a931c061248541a639c865f223a432c4469069144616ac52552618b2e09b28c8c1db232149462769250a4bf490c125525d8b2e09ca92dc49f24b3128c51d5257949e0c0450851f78c7e3e82875d1f721d549560fc8976a47f185c91f5241a42649043aa85e10a063b3a653cca70a8a0da2929c53d0a8e092a8d6c1fd2359494627785e0a49f128c926c48f14c93d2628c8f48a1e71cac394872300ce115c19090f2a42713ec90952438e561c7439487152485492e2ca8388a4931cac39492478152029c0fa5245893226ca921cf870479489e767922700493b963918ee523ee) (ReplayFast.packedGroup 6 0x30742088c2298a7314c20e841318c1314e62c841518a54b263048632a58f37ac702841d19c5494e02184252519479692991e509614b163038632a5870af40c752af82920b1a929c6ef096211f408f8129058d490638e87150de605f431f8faea2e7191c1c650f39da243ca738c51b0a1e35b26c4c7150e46485a6a8ccd102e234fa627c21922e52aa6028804f1b1124c63108930948300dc60c4a3d8a32065a046cc4f1ce2354472a802f15522b4a03cc0790e3a1c5404685cf0ba617541e7827b019209cc37986f71e56085c136865321c612c419090d2811b01e451e8205011a0b6c1e48195032646440a080c904e6091c1469240947b1c5403c80ef0e3a494c2ec85df199e09ec52082730de61bdc795828d0c4a191c23f809107a2092c92e90cf05ae28f495785510d0a223442684cf11e128f618d8a3ca5830c1c9045253a4a601e4933c10504f5494e03c925324cd4a1605287b8947b380c6fa8a3d072237aa917c71d0e2a1bcc0be922ea4ab1c7438a86f6a45f18fc27452138792484a0f7c1fd03dd29762428a5c93e70b644f94b7185b22dc2867c1fd24a940de39587291dcb437c2004d059a0a104467a4b7f8ca610d251ecd2f1b1a37ac61c85212351121e38e8723245d01e62c6871d250a17742ef8ccf01be01e4102808d05b640dc8f582471e56148c11680cb0192494419083d124363b947ad847d0962121a03cd2850bbe2dfc1388eff051a037c2d080ef0e4602441e8810b2322092c12381f70aa215f41b0835b05ae115451e8079257d28f62ea85bf219e3c348d98a3ca19f433c52352bf992637ac6fa8d2f24570e4c787c5211e1d2dfe9428ccf0bbe177413e858d1e56024406580c904de42d41169251256615f412088f9063648ac71a8d3f1c5a36d4444852116fd4a162dc928496a737fc6f58df516a637ea800d0010bd94a160489284a57b373c700867d1c094aee08e8148a00b1cf48024587826a161a95cd16d099d4ade0fc9094a56b39ac33e8e66a5670c7418d8368a56304a421d52af80f20f4449c46df8d5a067436f52ad84ba0abc7d851db817609c24fdc6ab033e123c23146dfa3b61b7a4bdc2b5058d14ce12e827280f314cc49c8a4902f6175452685df145e1cf44bd820111ee23e42ee871d0e2a290494789fb00f24a7c37a8151144e1e6423f8fab14263f7c51c8845251620d46028a42a51f1774520863f253d49960488246a4bb0a34123407982f6037c66785dd05ae23e4520929f0c7e0b041588079052209c41168f6880f3333c146825f00f2091a928c71d0e46009494f863f05620b1c08f8622a48720344234a418e3a1c54379817d0c7e3daa3e4d0cd096514ce49c8a410b4205ec2ea827d0b7e25ec52489fb14a20a74526873702a21f24433809112c6143429190c904960944424884b044a0b5c3eb887505aa17ac299855c948324e40bd8091248605ec2ea85bf0aa225ec5248a51149a289c1008737093629047ef524384960a341394a418b5642ba4f5d25112c505ee932817b0bea4a3a0bdc9eb148205ec16d8093048e490c00a926104e127ae92e8a411d8a49940bd871d05b627ac92f886501260abc7ad82faa557125c7ef52a9a3b224ea953c71509b612a495040b983c607ac05c8ecea54316541dc838495171cac394859704da2a2c05781f4a013080c80447e583fa0bbc24d87370fc94a3e8608a40a4cb05ec13d5009818a1264804525f842e09c2115c05304552906520817b249317dc13d52378aa24472906c4f112c5404e2509012a10f1f7484351d98602249a878c1db09b53ede25686f4948305ec520925d1f021624113827b1f6e43c40ff815105b21c748ec904f144a28dc062849f026a05dc3be877f0faa1e248e29095054206640ce82fb142147660bd8a4123b209ea878c29b0e7207fc0a882d90e3a1c548ec904f13ae2dbc062849f026a05dc5b8877f0c4a1e2437a90950952067c4ef4fb7a4ba29047c0893702f609ec11385891f6e43c48ecc963078a4942878c1f902a20b64184871d0e2a413c497813502ee2dc43be86250faa1bd476184a90502476449984bd0eb53ede92e891c9e9715142f04a41948249747c092050b123edc1134a41a4ba15447c092050b1207f439d822705b23d2a481c63f058d089e11389228f331c7438a863f0dea1c8c84c82af251e188a0bdd2a902f5088e01e80cc82f74974878817b1206088c3cc83cf12ed1e668b1925f007a03340348a410ba607fc1e78798a3ef48dc5144a7f8946123424f8a7ea39f1ccc81547998176082c924814b145a278450784c101ae0c2c0ce91cf0f3147660cf8932a1e343c41e7817aa1e3240c92e89349483458c38e925f007a033405580a905f905ee111817b13d70b6c8fb417b9206088c92e8f8113d602ec38e92050b12458c55a925f00d200f406690f1015a02a48dd817b044d1f465b78a3682f7054416c81ff209e1f440bd87390efe29045128a370f12067c2469094a1e316240fc893722c62ad492f8069007a48343e88922a09f1c7438a84ad25111f460a8817b0cbe1c7438a877d0f0a1f5444691c50d060a8431286f50fa20b1a4f5d25d0446240c902916324be00f406680ab078a494413989638b1a16f2484c20323b1240e11190f10ba6240c484820313d61cec05d84d510963b4c4b1806904a1258e10180f701ae))))) (q (q (q (ReplayFast.packedGroup 6 0x4b121f0c51d07c14bde05a838aa47b003491e52f58a7e19c42854a9d808a2a72001c4c1097a000a979d15b15654bc62c7859108e94bb62c8850a900f00d49768f2306511ff626084bd014a162c1be4377a2b62eaa001c7fd1dda201c3f6837700060ca2976c4c1097a4bb2977c41717cd3fd625e84bb09490f86208832b1fea12f425f860707c11b460568024894b1b442524375898212f42c18374a2b7130425f915aa5db027c1bb43278072104c19392eb9fea0f8e25e84bf02220f8a974c11f00494b9e3378f64a5cb014419e4f6f85ce09fc7b7475588d610142008671210901de03b87548e9f00b406680ef0e9d425e8bf88028adf46fc84b8444854f03642b742a58596086c152879f09ca0a9a971c6370c8613a281cc5b320712cee05b8b3a98d731ac11e52e18ce61152890c32107de3f0a858c19d05de42c489051378a3e44da67bcd1119ee0e3c68052df81ce08ea96bceff25ae0e2296ec61d0c321cba96dc6710e5e187422b52d9968a3bfc96bc0e31de94b5678f87a30f8a0a7a0e4c1c9053d4b4e2a1823aa5a31ccc041c6ad05de020c36e4ff78c2618443974b7b81b23fda5bbcb7b16ee07d2967c66d0cd6142a93cc5b524f14b2e2be82dd04a117be2e285eea57338ec72184111c594ab62b292aca56719141c652238e7a488a1c0c38107854ab62b88f2ca53f1cfc378529d8c6e0e321fec3fd08f9499e93389aca50f1f44497527b8a921cba933c98b053624428fed129004a3f0c02c82969bfb01f48fe46a3887e1a8c21b456f8b9a41d42b7828699cb37b46fe841319c949462cc8384a4931c743888602a47715842b68f2ca45f2cfc139522b8e221c6c34c47c18ad6157c796456f90321f022b1c5630ade3cb20f0c1e117e11dde290841302221dda909c52309ee163c7a7857ea2eb45d410d517b80a217a4287917aa3db0db42e287350b56122c35585eb10f21fa440c846523cb07441d94cdf836e06ec66f51d58a5616f28e2c0b7175243b40124a0994120c0451851bb93620c044cc51b38e7a1cdc527508b8536422a7c6c2631f19314e2cb8c529be314846f84a3d8b4228f28cbc73b253942be39c927aa1331adc8dd508f85b24712837c6c32131410633891ec9d23081c7484ef38b9a410211cc54d04713a362ca906e97c305945f04ca7863a3bca40dc4c110350aa60a882a882fb4acc653407982fa01e49334d898fe20c9203cc17d00f23a346c485bb010a42bc3298333020a0f24047908ea2db39fc65e83931d4542be38e87150dea01e40be8e8d1b12023c1649067020a0f24847c2711dfe409e44b8fcb9c6a34fc64e922b1c593f0632382e29f7316541c24fb381660bcc09281ae9f274ab47b54f4b9c9e3c3c6a54f25830607d2746c17d06ce3a3277dc25f04e13a3603c817d011e1c8c8b982e294fb078c23c4635891a126453e41f78a3a00e420e887f0c6905f60be924907a207da4e2c73d22da46f2461c0df02151a262a382368a7b1cf495c4505931641d44d141f782fa09ec2dd858d03ee05f403c80ef1b12481c92f8689112e1414959928f0f3214f2282c1f71b1201e42c685bb240e1c7438a82c90dea419c7a5871d0e2a1bd40fb82c9058204746c4807902fa1a242c683c904e2225c77f925f20fe16ec07785dd04be09748fa82b508fa1414258814724a2012c69f88c18b5a310a344c2052322497c0858fb301b6037406f81412426489a29ece3f1a7e310c8c38e3283ef0b5c03c8e8d0a7a3c9438e87150dea11fc379858d0b4214f42a8817d00f216fc391907f2322497c13883c906c20d6c22a8c530bc23bfc93a80df04be042c0fb8689138a49444618997118127160a380488d131c7438a86f508fe1bcc2d0868923c9265e39e90af1fbd1a264d585bf099e46cc42489970d122712746c72322e605f4138919100f23a3415b919700f208141714e8d82fa464483f80791efa0b8c102810b01be3ee2629c547211d30ce0fe8135247530ae8c887548f3315141de85e08ebb08048ea45099f962d120bec3d30a1205f403c875d0c7e194c32392071df63f023aed20f0a1301e42c685bb04de142432986472146481c96545098a1216ec03c871d0e2a1c8c16486f520ce1a749038e8d204d1426137858d0792142485a9213243e4a1c432875d0ca63e4a3aec58d079209bc28490b50bc216ec38a875d204d14262dd929f0e560404394810700f2151c8d581f50b1a0f242f0827d042a41bc1e8826f0b76032406580ef0e3a1c5437a922f0cee0b7c284823b0a16012c00b86050f3206bc255846b214605246298c1918562a646194c538b5a4b346aa8c531ae14b3666c8d70a45f151c8d58107240e3a348339197831e0b8a879c8971b9d3f069598fc0a1a70444209877a9f8309cc2cb82170e2a1c7437b80cb01923dac917850b04da492c2a28101020e0f448cb90f309623de48694efb8a8e09cc1468fc11df54b2e94f90b51e954a7e03c8647240e18fc10a854725664a7a95dc2c925760b02813c71d0e2a1bcc13790b52426163437a80c9019601e49038f4b20ce0b24163821905c608148134f93a1463d2e1b483c91e95382628f8e089d1b151c8cf4df18a32144c6bb4c318a2a146c2908e8c985730ac60b8c3100723372630c03b18b314dc8364c53805e3372611cf930a3e14846f84c1d8b7605f260ccc531832) (ReplayFast.packedGroup 6 0x3fe41c3432d81620eec1c3431988da494205fc23b10e2017477a4031873e383c1cc8e150062339c1d08e191dba0d847f0842f09de13c45818e1b06c60d842318315073214d470b8e1f1a6e30ec18c8607016e462c8c18db0806302fc1d0832d0061118e1aa8e12865b108470c40bf817e003c199852709de006c23183990633139470d40bf8d920e641d0832d0063118c0188d371c2e083418c811109ba0d545b38e1300a2461c3cf80bf0e990cb670a832d1c311b2623184ff09e20ccc006839909ba13961aa8e131a6e38541c49097075a2cc226ec3611c35118e1b18c3a86f71854196c4670809050e0f581dd0112050c0c7430583f603147ae42a5894640ac0e085a10f0e421c13941c1833a0c040e041c5891e0712063c1fd090a134c8498462812f3adc2f48eb8800b00145b4914b179a025c5f28b83018e2bec15d8b2717f64be428f8b211101031e04b8be503722e0a04bcb83065a2fec0028b6922962f3404b8b93018e2fd4369837b15f62c9c30384150549031e19684dd012e2e4c063800516d2452c5e68bfb0c0e2a54037830d060a0c3c83390a315f6102459382c90a3e00dc152884305ae1b3c36487a50f422ab489b889510de3b7c29b8679211e2bd42ad87d722ae274a26ecadf000a2da404b8b93036a2bec1bdcba509e23f82196c00516d2025c5c9830d0c2e0ad4007934e818f00145b480971726031c8a682bb15be06d457d40c7818e2fec0028b6922962f3404b8b930e421c64379906715f6105430386c7164e0a9628f80370fa618ca063c9fd061a0c044f74005964e2e0c15080971726031c5a482a5000a2bec1638037229a2b7c04e832d09ba1ee2002cb8316920b9c04b8b93063601bc390830d0e32419c2178bf504f2303c78a851b0b0a453427684f50a4e4c745fd8bed0c121b4c29b88d900090a961528be5170606e457d42a5812e2e4c76e8be50e322e0c0638b4905ce1c841868bfb0dea1b5450a40c79706025c5c9830d061e2ea45de80c7006e00cc57d8adf04de2cfc5fa84ef0a3608743d18f3b1fc22f9436b8f00818f0c3c1868ba9177a0a945fa8583018d0a96187830d17060a8404b8b9304de164c56f826d001a06ec5f29067269e0b1a063c31717060a8404b8b9300de083c28d82e9043e2f943d480c717f60b1c304879d0a6e45845f640c78a36025c5c9914d15be0e640da837b15f5025e04b8b27202e2da401d8521061a0c3c5c182a5018e087c3d387f5065a2d245d48bbd07260ca2196c21f0f3e1f2c774809d05ce096c5748f5f09ca2f345de82ab0c2a108c233810d08090a96593901716d22e0c56b8bf5012e00ec191806f03da07c40ef81e715be09541378b4905ce0a9415e8b76818f06ec5f24097964e405c5b4803b0a422b5c5fa830d061e2fec3048b5f17060b0416388430f4a21bc3f380970d8e18cc20480c716922ea42c9826d177a0e4c4d082db2479031e1738302812f00ec42187a70fea1e7c774901716d214840378097065a2ef48c48f6f1691025e01d88430f4e1da456b8bf5061a0c3c204898916922ea42c9826d177a025c5ac8393018e03d491e81891579262620485210076210c3d387f513122f943cf8ee9202e2da41738f5f177a4d5c25a4989882e26225afcb2715be2e0c56b8bf504de2d2480b8b690c1200ec290884305ce1e7c3d28ae91dd221bc5e68f5f177a16448b2915926ae2d7c5f24f6f9ede2d6280bd14b179a405c99c8bfaa02f0c8c54782bb15f606d45c14ad7a6b22b5a7e3c46717710dee04f85831f8e405c3cf8eef06f611641808bb915d22f329acc30f061a2ea45de83911e1e2c9a8d2c1f923494d5e2088417179a119c5f2507983c23fda263c4c720f14d563a085b90af63f4a7c9d0710569307627885bc907730747c941cb86da1ac40d18c05268a20ec0e5881707654d4e05d827aa6a3069c1f98476a69f10b49a6c52d06654d2e2268352a5d30a8415f40ff807e4ba207cc0f9039603fa9a4c30902a21e5a9a3c1df03da063a413cfdf083e209c42353459fbe424c2324ee787223b9a788c73b1e21480e35e9202a687013c28987bea00340047ee50fda1fa0b529a0c6470d3d4cfe14d85c718271cf46099222a67b238446e8024a677145410e533988222a6299bc591071546de8db81f4a66b1c6c22b533392622ee416053318a464ca42de532f8a26147475f532d9c5a38ec2098ce8a6572cec13b532989ee13bc2bf5315a62a39ca993c4fd09ea15fa992c50309ea16f2991c50109e616f2990c09303252c567d7860284532c54114531f8602281a758cd0d1d06104c758531da4f21bca66fc5850b6131b666f8c6d03723232530ca610936297a98dc0f522f54c668c28b66a62f147c3e992c4a62b3a742088e9487cf044420a860707cd4c4e2959146a6230114066530f834e04aa835c51516ce41ac58c52218cde113a416c8371059192691081768c73192431c850aa61b0c3c2ee872ea60712a47824a2d898212ec51641ab83564c0a368c03d0da14c2e3a287410cad2f7e0d686c305f52e765ef841317393ed63378fb4a61313d42838656a60f149432b52ed863e14a49765305808e0cca981c1a700494c0616f819287070fac82090db08a21c6c33981e31da2142c1c1847ca5ff079423e52fd8d6e11f281fc1ad207d4bee35d86bf0a154be628f840d0daa)) (q (ReplayFast.packedGroup 6 0x104c67e43d587220f5229cc393197d14066b08393190113ee1c7839d196513ce03c900e87ab0e7c65943b18726324a190c51923390c7e62a8c5d0722319a18ecd710a3a1efa188cdeb1e1e34ba115cdeb072237d20e5c71b0e221a72075c0511e0d036639f9216818714ec115402399b23a1468784131d65007e38d86f2803312048f140138622008c00c801f00260f2499e831d11e212ec07588fd0186232c18588e501b20c844768701063e11fc0cc81fd099e21140e5875a86430c7447288f10622030c46584811c16204c42283d3237a23d218ec3d106233b044588311064223c407588fd116a23b425e80c3063a3b1446588b101aa0c2c0fd819f2106072e0e588e902ba234a190c31d11ea22c406188cb064211fc1d884b8864322c410180c311960c7447a85c71d8a2df42d09004863b008c00c801f00264cf418e83d4863f0c7c19092fc863b22c41e788f1040613cc23f8ec101d623f43a080c3119616e418e88ed1c16478c40988d7108a1ae47ef86f30e76191c47c431d81d623f42dc80c3003e140418f8321063913ce76080eb11fa16e45be44d38ca61be21eac3c711c90c7681f907a8637080c29e41cb82960c72075c6c701d64c8c1e786c701d64c8c1e383d481d703ac18d83d503960f3447a43d591e207f439b88e10946030c465831f064223947ef8845108e204c3c4887d1c1641d4476903f11ae07041cc8f5c863703ac47881fd0e6e238425186c7003e0c6c009831f064222c406688a91fbe12cc423903f0f1214e446b41cb91c2030c465908b079222c2075c8e101d60f3c47a40eb8186232c84583d11161030e06181cb11fa0f5447a84f301d6235c35688e10b5636c41e888f081d713cc0e588fd07aa23d407588e50046006400f8013063e0c8481f84d311d913ce1ea80c3039623f4279830111ae40bc4b1853287ab030c0e583d511e2403412988fd0fca3ff446b44d3a0324cf20e5c1cb11da1adc18f832108fa076426980c301be006427d8079052e403c13788c3012208ea0e5c4d3039616e447a41cb81d6239447088e711e2121406185c50e7a072c60288d691cf0f4406144d381860f4426948b589521c02269c0230032007c009933d11e203ac47284990186301446b819d03fa037c00c84fb063e0c841e988f50b8a1cf426988470f12072c47687010d6e12ac23e88e703b2078c03c8297047607f4048827b01763c4c84a812d116a0b6c0c64c0580f240ba5bec31b063e22a44704ab79da6212c7ef48ad8fca168442382530f1209dc05d81c0863b0c741908450902b1cec2664701863e0c845be45c98d5a0c046d840c38186175465b4461a03a205444140c3818623c41e78cb6818722c4470831f0642080c65a847f018623b481f88d708c223f439b8fdf108e1e2429cc0c503811186190831f018623b481f88d7060e131465a847f1162080c07588e511c232dc06b84c1061e1d0435b84ab0e5e11f447380c5033a07640f1846111f21cec5858f1300d204b409a818f1169118633788d311d205747f284ce876322c4188c0c511c1030e65a847f1162080c26580eb11ca238465b80d7115a0c4422c836d180a168438083a90746030c2dc88fd095e1cdc88286ab081221144238813106a21f41d883b308c21b6429c85c90c0e147455b47019016203c409884b0e020eca602c8e1196a11fc4588203196e3b047808fdf180a2112780c7310e763f4c2bb88f8980b03ac4728835180a235c12e82769d83007c00980cc996b238465b801f0026033407588e50bc609f418d831f115217f45d08ec111da12041b68cb51d564b546b14ec1863e0c8481f90bb08ea235c0f286b71ff623f412987e4996f03ac1eb88b111ca0c7c19081fb196e3c0447686b7095211d265bc8e111ca23d447e93230e6a16ac47088b1003e004c18f8321019a128c062902b196e235c1b68ec09ebb0c048924f019162007c009831f11c203341b680c519653b5e0628ed681d7177c0754ec1a07e23b2075c31d063e03ac1e14e1f9d5a39fc2088eba9c37058c2284c019d5a39fc2098d088df703ac37d48938d563004399862b106a224a70cc61d07fd385e37686e70e5d1f263e484b69c2b14a45e64e138c961a7a6f8c1a9252936c624d81fd1fdd356e3a386a099cf11a43624bc3873a0e4c5e14cb993163bcc4d14c3b8b1a163c3974c3182a20b648724bfb976612ca5fac615058d168e27685a297db46540664be584ba09c25e6cf6b0a16164c77a4bbd8e7e1a825d2c58d0b26403a5c4c64b0a5d2dde85c924b16ed2e0e5c4832a96ef3bfc1494b6984c209ca5afcd551ad2104c6684b59815e02c42cf4b55986237c46ad850f1ab12d2631b86430a152cc66b6867d1ae12c8609d8190960734fc54c8e2c95f707740c84af5a1723bfa574c16508a52b7e686841d1d812b5e65c841119852af629b8b54955b1524337835290ff21fc319456b89fe15aa070c3af057d036e07080db07112a566c9827f1b690fee18e834b02ca114c1fd850a942b280406649ef9e1e34fa4c4c529075d236613d80ab04e522062dc827290871bbc8a347d38dde4a623e5c7470cde1a823dcc73f0de61c6c1c6476981be0a5a36bc66f08a5031e0cf80c68d9f1d047e946c984ca1b0417f456b84c23c9a1bdc42306f514d6014931a89cb1664236838a89bb15ac96744639676) (ReplayFast.packedGroup 6 0x14ac285826f0c0a2fc482c8317169a08442c58b2b1582145487c8b669673144428a8b388a072e3427b84ff0a06345a5c6c717207241345c68bcb071e2e7a5c6c39b072a2e32826c4ef0a0613fc1b08b14a07313142648f4317f20e845714bff898613145ff82cf14bd40be336866b0e46345c893480b861a130c3a186b91c2111960cf836d074a202c409883507661c1c23247b18cd242dc80c84450c1e1ec43e1501ba01a1a723cac19f097a035c3ca87cca03319a482650179b0245ca792c00d002a02cc04a818b1e49404e0a29300a01b192c31d850a9ffb044420983e490ff148401d841110fd3fb62148bc49fcf2ecc15a4fcf840603ea25cc49909713f0e0a8815310013ebe8f087cc9f1722bc0c7482380c6208a7b5c5710aca142a7b4c1ad0d86442c20182fa9ec718f41f8843483c308947c3854303c13d4607480249e7b46bc7be4f2d833e07f49a24f2784063fb2273c03b09ce20121b7c36f067d3c0627e85430a82019c0124ab19aaa30b40178d6f15623582778c6b70de50a262e682888fd3122c2e287e89da310947bf4ecf841a45d270ac4a709b6076c86648019002030a708c54524f537f677887c2905b20b447a4df781264b2a009c01323892f360098bcc9b8b004c70a4b4980262d226dbc01324f136ce00990bc9b43004c94744dd802613722b5c0130ad503fe00980fe8c73004c31c46d180261b426c8c0132639363e00992fa8707004c1c14d8b80264bd258ac013162906ae00981aa9b0f004c8fe45638026158a6c0c01325591f0600987c09aff004c9674d7d80264b8a68ec0132475345e0099038992f004c8654c4f8026313a5ccc013248102e600980b896cb004c8714b3d8026489a274c01309d1219600988649617004c88f499780263f3a47dc013220d23de0098f8a827b004c09e47f980261fe2479c0131ed523be009909c91d7004c7b448e580263f9a471c0131f5d23560098f6291a3004c79347af80261eba45cc0131ea122ce0098f2c915f004c767489b80263b42012c0130049142e009850a8db3122c2e285ab0e6a1aac3f4889b0db122ae30e8469080d227e0378b3d03e907a60f381e8855313c415447cd89161f3244ec06f20f1201e1c988069133039c6fe48818a924d2a03bc16100ed0ff60d383fc906f19ac94e46e1802609f44638fc28dbf0c0436f46db83fa3cf231ac20316150aa627c923e82eb07e40ba421384260aa226fc1f920250f3625f90be8677084419d42cf893e18d2165c0e925450a967fc910e806338440188c96850746840e1c2d90d06212200ec01d07a2070a140c74320c1071615f81c50581070e0e188d1042e231c47788f303fa171c39e82730b4222e41408997115615445cc4281893223720e1c881038507163298148838722e447d82810506235478088eb03860b6c16e88b311ee07e439981c4838723ec92f828311aa3c04475848f0432085c17c86a504e6168405d8219057e0b04096862503862274370428391a2085c139828305ba13d42818b990af216f2141c8fb0d5a085c13985a1043223dc399828317320afc16085510c4a4c2436d814511322394459428385b622cc0fc88fb0e66497c05d82a511b90a0610b827324be0b3c5b288fb1172231c1858219042e0b9478082f905ee459447586a50332234425e848f1ffa0f34141827f050236cc1658db705b60b7445991a511ed0f3610c8215042e368468e8d7f0b163d7c774879f043a086c26f91431b210b3e10b827324be23ec45c8215059e345c6be8d8111aa3c044758d8b1ebe123c7748d8f0f3e40344028d86859f085c139925f11f6231c1858219202e22bc99288dd16ca3c0417c84a322ca23ac38d86a511a20f3425e88e30b9a0db43e68dc51bee20dc16784b3096a227c90c873311ed405e077801c9b03086410a82171afa0b9c6c04d8ba2ca362a806c503199e47527fec4f50a0616f4667c3cf096522ae10a82d705b60b7445988f721c2468403488490496221c91b482d905a22aa463c8c7199e0072230c36d08c1071610b827304e2168405d81c49103085c4404f01835a3c027d8c219042e3ec241dc01310751a0e32f81510f021f5c4438177211e1a0c09690f69fdf177c9254feb8026191438d92ad07192b3e8f78acf22293f9605690309fb717dc2ff8ff69a6714842898d329f5319b42a74ec7819a40c401e911898db31b47634f6f83fa07ec49a4f018432085c36182fe803b007492f4ecd88fa11dc35b84b69d8b05c461c4ec18a4616f2748c57d05ba39be04882509cbf14741954e07a05a07947664db18e8a45aa47ac66911e932d62e38cb499b31c7437a4cb78e8e3f6a65ac225050d192625e81350c9132ce35c8fa0995b3b2c64f4c059c0e3b9c6fb4b7d8e361bd247ece87195a0e5c73b48f9860e1ce447c45e58bca397c72a838f1cdd1d463a8807291f3171490448f587b64132478c0790ed123b63a18e909033080c7f547e990321fa41b691e5203523a61808fba91cf47c442348e5910e43a2155c60f05552386170932091af17144cb44b9818a12e23e6c36d1f5107a60f4872e8557045c17382ab0f9a3d7a1f4c4bf097a0fa2469c20d0066027c82f48cb841a146c2c190f9043d230e1c78df4916b39e42078cf287ab43741ea8e75073232a227dd16d09f639d41cb8ca891633a8c7af8dbc8e03))) (q (q (ReplayFast.packedGroup 6 0x2cac16049ed950e29ec50c91e313d94b0e4b68a27222a287a704c51b1c11462e4b68a05a31628128aac15122aa3b0a57dc1eb15f54ad60f58f03052d4ab601e8192a54749fc12343ef87de1142566cacd07f62f8294ec6c10d7a3daa94ac04303254a3e00287288d0f1ce43434a3d8a3a148451e8d7aa32b0bfc35e9194a51302b41e1527f8a862d0a59ec14116791dde0b88776a4f70e3c753469d8e461c5434e51a18a824b823d5c30d0e521eac8d052798e4e07b422a525f827e0092928cd7f0d3110f68a4843ca49b1d04301524b9afe36c2923c0f701ae27628b0c01522c149060758352a47f3f2411e523b969e3de20f8c1df03e2042a0d7d21916c606ba91bcac11685489e87b824aa433041c08081f4a42f470c1ff51f1861e0a4c77a805d23e1039e073813d031d484e85c83d6a413403489f51fd8f6e0da24cdc7e5133547c6560823aa3cb07f40fd8914a3c3106465351c5994e10747454465891a11928dbc2db031946962c791a18d7a142a263c4c70ce6142a661c41d1985452e1a5854e949327dc8a58a48a33b0da41e38f9c926b24d44918939238224124fed1c113f94656360850aa31b0d141b44d01861e2fa47a24c75961a3de2638d27f1a0131be6378c75072231c28c5c2d913e1462620e841b1cfd460e6c79175835611ea31cc27d118e17742ec8639227d45ce0b48b628b3316643944adf95be3a0a8b6c1f5098e05a28b5c68d0d261ca28b2c5930a15458600d8168a2af452421d515381ea3202556c747155a1a628a5c2d912ed06360ee81eb1e3206328a1c0af01d9450600281f4a21b44346335137a56a3892893d0e10e362ef2892c01d0e823474379511f8a9608ea887c01d0e822e64301510d82e23432885d0e51895441e5e0850aa1f33e741b450f7a2de0da2874cecd096143960b88ceaa1c708940378b42a1c3191c86fc73f0de54376015917aa19709047d250bf9ff20f5a85ecb4d16560b1a85dc16903e90ace159850aa13b35fc4315097855e0b0284ac6e91699424e1e183d6a04708fc811505d8a264172843c18b03062d8a841d21f10c941e6560823ca0e72e2c34f85291afd41c61568024a0c30474012505f91661bc282cc30d055a2d8c012505180f2218a826c2650b3d11d66c78474a09706bc0fa5049824205a2823d14112f140e644d8450a04318e42ae4ff78a3e181c19d4fdb9b1e11ea469c31500a6234a7eacb0d004906a60d48f93834a009270bc17f030a385a7c3c523228d3d3e0ee90489e4b1d142bc8fd29e3b2ecc4984f19827605043704ef9840a037c0fa4ee59b1643aa35fc37f0d7e4bfc1e1426984d206a48284e1796c640c2708c71309b5344e3a190469a0f4b0c0ca4191840e058c0c84d0580c201740fa4cf9884a2f62678c51d1fa9329e6538cf91a0e105c6784cf98816103467c4ca79a0a344a635c6411b8930ee05981f498130b7434f4bff87120e1c2cc84788f5f1ebc7604bf9851a49825f8c1ad05fa0bec77f91f5207d208e1ae845481d703ac4114be981d638425e5c0eb1e492f1e0758fda978303ac61d4bad81d6385a5d1c0eb236d2e7e0758f92972f03ac9864b8f81d63b925c6c0eb25b52d8e0759246969f03ac96e4b4d81d63fda5a1c0eb18d52ce60759212965f03ac78c4abb81d62aea595c0eb20e12c5e0758ca68ff303ac3fc4b0d81d6437a477c0eb11dd2b8e075907280ab03ac02a476181d61d82560c0eb1f0d22e60758f1c90ff03ac7a7486381d622e2348c0eb0d211eae07587aa8e5f03ac77c472981d61cba0fac0eb03e9198609a8b708c6303ac96e91528abb35fc34e44c58a2218c4431855c8987126439443df9efa195a075c0eb165507861ef8661088503ae07581e117d2130c2628af309611c9602c8243204103ae5cb836301d51326303887e81d72b0459584c3099203ac5868b1717e20f5c2fe8bf9154e3c3c57183910e492c5e29084c3099241645b387a11dbe2d8c1eb4b0d898613245cb8b8d06c22fc41eb8b670a2a178c2d2c7a11dbe1692075cac1165603bc0758b97171a0d848c38bf081d703bc5608b2b0a423dc4075904a95ff13c42bf4ad9805a41b2557c02d23192a9e1cf8f0e954300b4027807294d315041a94a5d806644da38fc51f25911c5e01b906c8a07212c7698fce83c3140c23f81e10e3e1c5c9444483928a120c4a0472d82a644320f0c1e109861314394924d14dd1ca6242849b14d11c9626284c9165d140e0f084c517fe09fe24a8a5c83c3078413f8bc083c30e3c5cb836104fe2f041c78b9703c20d545d641e183c20d8c56041e197e2078426484c307ae03bc8c38b2a84ff2f1c81c41e183c213242628503070a2f020f0c1e1071e0e543948717173e0d8430141e1871e0e5c18b85e30e5a1ca438f87170e4a17f45f89059169a13e413f836306ba2b642a781e1162e09bc59c8ba3041a2d0c2ad858b10ba219c42987a90c0e2d045c78c0915fd09fe5718bf120b209fc5538b0d0a2a4c6213fcbf10e521c94550904b044a153c1aa826f155e2c5c5a1851504fe3baa550cbf120b21cb4394871f0e2e1c9419a854f03c22ce42ad88670f522d3c10e8aa0969f2fc482c8b390ab6219c3d48bf116ce2caa5a6c39715c617f45f89059071e178c5a68363162e14545a7855a969b0e3c5a68b8d975a0d545cb4b4d8bfa0074281833506d2) (ReplayFast.packedGroup 6 0x44a46c3801d06ba0b5c0348367227e4ecc03d83d10212040c9d68fa9276e20de41b8db6983b02544d082e32252361c00e835d058e0d9c60e808500f60f441e48271275610ec9109049000a4dd49b881ab0961307604a8c85183a499a6c3d3c51b0d4f2e2dd936a9b0f26849e18367190a3f4417189a1012a361c9e582b70cf62f7c99b83b0a7970254171912926c9361e894913f1b0e00fc60ec30f227e0b1c138859304ba2e7c15a873f18394f2665e81b51a114f1e03c8baca78b09c44d083c91dfe0ec2182c73906094f0e6f58c93073e380a9e0c30d23754efe1798a9195220ad29decb3b17be2ea29ddc455089e05941bd4aff89f22bfa9dcc1e51de93ace2058eb287e30fc423a53b7935625548d98f88a76b38146f584171bfd4ece7e88c851b0e499a9d8cf0f082e35c29d7c07912c54dae39f936aa75b44bc896872f132d4eae10b8129229248ce1318024a253191c6b150bb84e242c62c98ec08d271a4c85d4f919cfe3c3c6b542c3a2920b0a4c4c989057d3c7e47982969cef1ae433d4d89974a403c03c85bc9acb34a47878dd890af215c3244d63a532355e2c982709aa713fc60e4c85801e3e4263ec43f0876129c20345cf8472153415245578b06362229cc01d0b9d025613d827107a60d747e8811306ce164c2db801d0bfe32149288bc71afe27a41b183c71d6a016404a800f004e345c29886771dfe193463e8f791aa6155c5af906d1d4a14e4740455787a60d9c1b183c704e2321433b8593003a0d747e881130b6e17fc9288bc71afe27a475a8d170a62016404a80270c9a31f40078f791aa63bfc2f1855718fe41b46aa4d53943a2d7c787906d1d0131f61e9836704e2164c2db801d0bfe321492890731fa2044c5e385f722d616e41ae8d7f13d20f3c1b183c7225a09743628eff04a6113c23484fb0abd155e54c855718f932161e98fd1022616dc2dc85f70bfe0d8c1718c852632102444b8b02990b0b8c1e98367112e178c1648eb51e3d31f663e83931909140654c850098ff35b454c8e8098fb39dc54c8d648aaf144c2ab832a872f31fc6a98d57072e31f26a9c38f0726320a63fcc7f1aa60e746b143b19bea0ec46f5458b88122c0a1b7c39f1add014e029858b06dd19860fc86609e5b12147964f118e663c425e6c01d1799371600e8dc4a10717d484147af8b1e1eba7b1c6171fcd3be62558f6290773ec441d4db3a25236ca6d0c01d1b4115ae277856a91ef128c85842a989fe0aa2468c01d11ed226600e88d08d7f1af49c545d78bae1afa134c0e304d122061878ef88d77058444c406380c622021fec6bb07f92b060458081003a0092324c225158108a60fc8648841f083c1144f1185b248ca385c7390e15224e24488928eab0c247884127824e1d52968c30125a142c618090b09673163459c4b99803a2e6238bc5370e2d27a62db801d1a2e238c2a749d593d20c044ea53a9944e28a43158a1c95034de45404fd1801a3f42159c1a505654e9e73f8e85083633ca9d2d14904ca47d29d1c0bb04aa4e865b180cc979702bc5e54afb9e322bea9cfc03d22c60252525c27304f600f4834455f8abe26d224eca4b1446127451a539d893628a24bbc9a112ee26c2921c47d08f6108425b51e18746490c7ef4e7d881e478473e4977894626ac0f7899888d712dc259846b087500664ba896712ee258400c896ea73715ec1285399969e114a97bcd41153238ba71bc3911c6d0ace00e82b305f9406e97b81f4933704940fa455f933626e226ec55f0bf616cc26e901aa72f069490c53958e8a1a6a9c9c5b320e54e4661f839f188d4e3e0b190850e4e2e32540c49f09462a029c6c1a511d54e2e15782f8a71347ec47153878df23bc42585385896610946c786228567099415982fa887b10f41634e599cb231329c1c4ff0b364b3c3944a7b94f62ea29c0ceb71ad63a5c8c38c62a38b1f049644e8b816609b21fdca07060228a2010c02107f539ee74591c51cf6329a9bcc4cb09324de29bfcb0d11d54df621b8b0d0d454dee3208d16915722ac21f4e599cda35348358e588b9f1d142e75379892a29829bbd149058d4dd61388eff09f5173e2e7860297872e4c5e1825491cf1cdc4738fdea6e719bc5de45638ac61ca24f7c9ef1c594dc6084810303e9131e2638728a6df00149b552b39afe4aca9b6c7410ded4dae6bf92510dc61ca205ac0b5070d4da62b6850aa6cf34a45728dd8a6cb4b1c9b1cd2f26c32a646f5535f800a1a429aec6b9259140ee0fc903aa41330a47878c48a30b050409d80248b9f173c2e892089b1314646c485ae9e3f38fc69f8c9d1b26145478f853723094d6e0078b9ea6b3089411b8ac180de2b02465c31711954d5e28f8f06a69f06ac23b534ba22a269a9a2c2c70806008a85dc68d21754cf62948656a67300945a283fca64745840fa52f783564bda98ec01b168942ee5e0900c80ab015485d427f84fe29942448a5e84ff126413f5245892a491298dc48d138d4c665a68656971b2e34970850aa61b19cc2a743ef82ca0fba984c50b229719cc8a552ff9e0e34aa97ec06302c60d4a97dc8af05c54be627684f90cad4bd60478896a52b4a5464b52e38276063a96ec89b259d4b6e6338ebd1ade461c74d52d59a5e30e470091871be522ae455843aa59f14fc33a52c98e821bca53dd2031f3d187e30f82c09433)) (q (ReplayFast.packedGroup 6 0x2506371863f1b6e2aec936435186a24c3249fc3ff1ef24c748e149298c9236da492cd69082235c230ec6e70c3a339a416c92512522504416893e933b0b1c4ce8022a35f2aec7f14f7f89f62872662ccc51cc93ace00e85bb11661bd253fca7f14393a3e997851f0a2a3a3a73dd3c514c2387a6b9c71d1cf52a065408d729d572d3c7bf4e1f9a9a2a6472849b98942127c4dc42cf859e387a206c40d23763312206d1bb1cc90b3e167841708190b3e7598e8484ff0b3c13f4cc59cd6105c727497582c6114c4b9c7132711259e5d9893105f20bdc30e91ae92cb25944b38975105a25ca540ce87198a0e4c7554a6195022982936d26d06d14e2638d8723098d106e15b899d08354a267e48234a4db0d1c1eb40f9818a03e269bcd691a4635841558d36a05714046aa501b976612d278ed21f21793c2616f807a96732ce47604ea98a0231fc6cd8c591aa939166b88f0f1d09330e38d87230e4e131a5facc811aaa0e4c6b049c3861e0f5c45f86fa881b103473c49c1953232041ce8d6a933b3c748a4491399860e4c67e841d1d5122fe2c883bb203516be4988bf508090ca619485ae917b0f4c2f188bf122622f44e089c30b96267271ccd8f08f9131630384c489bb391412784dd0b723c22650c0c5122113761e78e45049e0f4c71c85a10bfe17dc4d08911136226ac25190c9018a211c40683a906d61374722824f07a600742d985b7136226ac39b8911134203140fe85a1094640ac4cc830d03263d6c1b4812d0276051465093e7094624440fd8737205648c44cc819f202a26a2571cae327ea38da8e9c8d92061328e62480f519453f2e45986f29e4301449364c3b8cce269a14cc0af187506360c682989c6f2b8c9ed4dd39e42327264fc2d913e9137626e8c9f003a4e4c26e8e3695b314c456c44dd993e007426e8c9f0af23c2230fc61f1735360e8dd85e4993f327c12388969a67029c9444cc3998631ca48dcc5501ea32a248cc01d2711243e487891b1232240448a82838e6608061008282993f178c7228d33193e360c1e38eff1f9534ce2f18d329b0739142f193ff1a66327e6218d931c5a38fc54a8c9e9a6737246c18dd31a4e34cc8e953ff84de38e2722c5fd1c71040e05b81029c73091c7844dfd9bfa43d271bc24f1e1138c624b88e686531fc41944ca1869646942634c9f8a263baa64ccc99193e0e741cf8e44993f32841cd8c9e9c5738c4715839b1c6d38c67188e45071e38e29f7d3c1263124360fd890ca7db3e3483882f8a48b3e3417c82ad05fa00940f181e500cd3c2678493ef23f93c269f68ff11e12064c9f783d3079e0da41e38335028a26ac4888203248a133c422881319714fb69f791171716225c1e383d327d9193e31e864f0a154ff67c691baa7b310ec22493d895d30ad48a48ae89c5f12b42694e2b9c5e0e54715539984164e8264cce311c5e0e8464c51a1a342142c6c59398a7f72d3c1ff53f9969a4c1a9fbd1d912894fd6132850aa7df4fbc0c9814107a60d0c13d4b9b85822e6c16453ef8aee225c9f7422b8456380a9f9ca991d054fc606680ad04ce167a9f7c3d3078e0d849f6ce2d1c8234fc4f793e115320e441cd8e351c7a3d0c7f2846726594fae0218a14a7d310a422753e7896248ec76642c3858610ea8ebc0ed0e5d2e9e5d3897c9bf33b144aa45278a4e0cca63ac38f1bf118c621d8c7d23ae18c2225c44b18e94f9697e8368a7c7085c2cd900c83bf077c0f68194a1270d6c8494ff183ba3fc261bc34d00cd30966128a99186d3b166e78ec519c54f8690089eea7bf2aec2854fa58a4e3e929eec3911d454f6e831850aa7b310ec21f84470f9102fe2a180bea7af1ca45f486748b37165c2cd8690a7ab438438d80d8a7a7079414c53d182420ad29e7d1490871497e0a3925ea79b1edc22784510a9646aa970c235047208dc0b392e0a00b171c802520d973e483415a53cb94260c0452847b98c8e1ee2681ccf31a06102c68448b59f222d7c78788b49ae73a1c5728d72a78b28ec1808a0a957b145455e53b797823b029d9cd6919a210546b852af8d322d3c7b5529ba5364aba2a2c8370a8a4daa9d6c5b527954e7e7078e791cea0aac6dd53719cb63d2a940c5df25014bd632a850aa56339fc54c8d6aa5371cbc4cd5279896e29847c85129835611f2813c149195b0014397407b80f604146565011803a23aa765c72f11d539f6090802493370b1c090c121133539ee8a588b2995b4e7c03d4ca78ca60b2264dc6390ed1106e73d8ca7083639f2638c67b05e609c25bbcecb195a2ddc1c78c9a98df31bc2cacc7107320e7c677438b8b2a0e2a7ecc43f095a354c63e4fa99a522a646ec4599a43e2d322cac5950b3105e60bc82011fb13ad6322869e9b0f13ec13f8f9090c700744314d57823a4ac25c6d011171901ee1b1807a990b355c2de4b779d96326204ac73f0de9021693c84c680f709ec03d809506ce409c5bb83c9183a2ddc97a8b77012a021403d89a1190a3ea42c592ba990b09c42c9929a983b3bfc1384b7780f602547e88c85183a499c6c38b4507722ddc1dd8eb5205a0b2415f8d630c7e0ad26c3c09506ce01ec6c39027a2521a7a7d4c6ef09f5361e03d9026983b0d9c03d89a1012a0ec460e8e130d3e191c8a34c1d80f643ca2aec64702131cfc2ae410396ee4ef203dc27b183a00fc096809505c6) (q (ReplayFast.packedGroup 6 0x2b5e20482b7084a25da52eca991a9525de4bb8a99273e393a4bbcd371a9522263cc840904fa4fac77a899708760b1c0f28027229238dc286884f907622046aa8e851b76213c73a488195320cac6b090a71a4520ee6688a9919e51e6665682708a8b354c11284b5152620ec96c85450c3a4b1c91e9031257d18769e28fa88a8b4b6425a8a931aa61e6438d858f0c3a2ba422982c702ca47e42a2483b8e460a345748271058e1e6e55a91f88f332a4c037872925b2111c23e81e51dea09bc2a2c5450c674f1472d8a1c8a8b151472d8977125515169548ad708174ea472243bd9dfe3e121cbc83b20b5008606d80211f8216d43a1801d0b760b4692882e2827b37ec2058dea8043036c010801d0b6a16ec1b4879904960da43a1868922e204f2010c0db0e8616d42dd85a105ae0074125822f281636dc759847f095218141258225003a0c3c13e87430d8e0da4344879b271200847db84c7072e0a3405d91f90b5e267448184530542052c4fa82d10fb2204450e83ab077a2a641dfc02f0072305a1dec3a907564cbc54c832b0fda1fcc774886f111218cc692439786d20074187874304e2092c344828d027b1e6c26340db877e085c1378593077a31ec1cb9035015e151481a80dd204a04f481a902520fe4644440867b2532354c06d84b7202a3e5447ec2cf134915161df826f077a0e5c81a907f23222204057867b1efa0adc81243978a8a326c1df826f077a361c2048c7b20fe164c1e4836925323bfc11c82e30cee48ac4d08c0d072e2a6452e88fc981b354c259886908fa3b446068ea89d974acc1714c9b877a31ec6c391fd19360b8a6c3cd8718f60efc13783bd03e2164c10b83c906d23bfc3cc8ecb096e39f2765d3ad05c5361e1df825d18f6164c2a29299081b12dc2068e7a8a8b0ef41df826f06d231ec0f88593042e16ec2a24c7ba44e0efc1378d870b264a64765824b04be08b463d4ecb877e09bc1de8d870b264a6491383c904ba12dc73d8cc526ea0fea6c3c3bf077a361c9134eaba78e1bb46614d8784de0f2477f85bb0496085c06f825f045a234462c81f10b76037c468824b045e08b483f83c906d20d4c33893c71fb6361a673d25f217932b612f8c7b842e339a62cc2a924be240a1dec3bd0e461c5438e872b18b245a41dec3bf077a457c1b449779aca482465180f51e1e31ea1dec3bf04de0ef46568369077a1edc90943bd85ba0efc125822500de0ef42c9826f042e0da47e4854d22de097c145897718d6339e92f8049058e4eac21d49778e964a641eb834512ee4d1493c497787ae0d1475584b7059e3dfa49ac28d22dd20de10b81e5015e19ec7be82ad056e01247a843bd87ae25dc36383bf04de085c16b836924da457c1a283bd1b6e20dc673822522e2425476582db1df21bb45a790bd165604b48159135076224d456bc91b15ae0e4c07a8c5ca26b289c51190af280140ae50e871fa056140438f8e849df33dfc27d8cc51f224ec40dd8ca89d9745c41eb83bd0692447c5d68e7d89f62682673c24b217232b693392be962f085c2749263055e2a2a4e2c22500de085c145822d04be39f24bbc3bf042e164c89a83d70b420da49368349077a36dc15482c7028e04fc4cb916f0496499c4e246938b461a4c56d441ba062029c9f591fb11a10efe6568ce704e2092c06580c9077e007405d83690202041c765825512ee0b1c58b84b7083626924bbc2b925323bf48dd8976962f10fc21d846b162d3b2e00e82bd1d9612dc4d28cc5059e259c8dd4ecb825a02ec09f814515da23ac0758199280d339e1388cad19ce00741b48fc928120404083916f11d614a494b900e99cf09c4656801d044a01bc7e48101020e3b2a656c2710176339c12a8cad04960efc00e85a3280a499c9b2869315b610249b14ce7857a09c4656824b077e0da4a0283d724ce0d141a4931b008604fc0a28aed02d24e62656c36907ae3fe48b743bf84e20efc06580c9281a092c2da85bb003a02ec1b48107195a09547c585458a8a0b8a656c1070202092c00e8ce71df232b48fc4ef9825a032c06480bb115e001490c8199134226ac4d289ad093e1cf47894ce7a566051417143bf84e25034125801d0b4249b4a028ce707ae36dc1df9393156a499c0219031015227140a48187030245024e2cef9134226b44d58915138950362dd9408a8171b8c374863f125150261b4916f1ff236241eb5407935626848d99230a80b3fe485a83d698531efc614539d89324e724e2c9c50b8e262aa01d019134d50064b6872d143d4ffe54c8deca7eb48142c48f812382089a647cdb71166188a63bcc771532323a9edc22500dd0efe1df8368a4f312dc53089c124f14e4e9339364a63712dc9da89a48c7318e487cc6e11de936766988f0f1bd9321e47d903481cf0a440ee81eb01c6039a0dacddf19c606d46494c59a6360da252ecb09153231648368c871b3a138c52e4e538b8a28226a7cd4f1532394a344c3c521f1017611c82350d1201741e1531d87863d460728f50a6372f043cc8728a3930aa41f68622a26b49b43274cd98e2a3362706c4ad0e862f448e484351f6e3acc0ed813f0d6e1acc6d2840685530adc154471f96124c5c7068b090a3e087c89a871e9383270473f530d82422e7a48ac49926350c1648a89cb131a0c144e64b7d8e262df2284c509176d339e31f926d1b6d) (ReplayFast.packedGroup 6 0x480c6db431d94ce10fa0f6c941004215a4385801d1b6e148c459824107ee09bc85a80cb019203bc2da83c9020e04041ad85e11dca07b4204864f086a0fd4475804b063a3a146aa935718a90c7654c831d185907b65ab8ac324ea078c0f6847b212a2e3c13f82cf25612b0e00e80cb019203bc475933904fe31640378b93165a49dc5614c59a12a2c340908b7d0c45250638583f712820f245ab4ba998d2104462f49c19b5610446d149418dda00842b4870b003a36dc29188b304820fdc13790b5019603242da89411dca0f242f083fd08122704545cb9315322c9a4e0c4090202041c376930d169e25da1fec4b107fa4ce493a81e303da4f9a4a0c35b004120de20489768e1700841fb83c903e215a42be82410aa2168416b801d04e236dc57a883711e219ec841800d003642546438eb30e62433c27d8a271446289438584d4920727047c84837804209041388af50ad200746db852307ee0d6c1e4907f232207c42be85b50d8e15442d082d708fe1bbc3768b8d11e219ec841801b16562d3c9f384090e3e289c5118d371449156685c82710cf62bd462c4487a40a3e042c48201044d10f60bd92be87ef0fdc0108487003a16d47b5843d0d7209bc9c5443d87ee1ae41868021090e21fc1eb85df06b600742da843d1ed5121e24383f70042148c903905b24ce0c3435c8fe315763664374853f175a15041eb855920624d922acc27120b620dc17183c31f7a3d347b48b3a890f008412083f7003a0f5c1ad85691b6e121c13786be890f36dc85c843da40641bc157863f087a078c48184870e46336422a8cf8887b09c441b906f1b0d0fde21e802107ee458c9698ab504de00742da8523280a156434a82df1b0215947b5820b012a359493391f926c915661ad83d7156a0074291920715fe0b8c15a8559268e0b1c37489408ab300740a08fe526390fde21e802104e200742da83d706b62ea434a82df1b023dac10580950ab242e4545867b22c2410425883f71a49156616b88710ab20a3443f4ba984e2148c7df920715ea42e441b83c295eb2bd45d44d8796760f0a69bc70b23792a2e13883d706b642e45d4867b1516316605783c2887b007401085691b6e148c45982db0c7e082c21e826f156a458c69b8d871d662df438c8c59239245ca6c3c021003a15a46db843d04de34dc16d820b0a4635966b282a9120535963769163156a00746db863f11660adc81884250152029c64784870e4e45b269bc63f05b6090455a91f9133a5014691d28726c910f616d820b003a00842b48db70c7e148c45982410b6a09c46918d651d6633645be843d0e32472409f81471a6d3596691802105b6082c00e85691b6e090415482711b6e18fc2da8523120604fc0a38425191e121c3938d8b1a6f36cc33d8e8b002a02bc5d14d23803a00842b48db70c7e34dc66c82710482348c0248903056245246d9802317523dfa691cd23004134de010801d0ad236dc2da84b104e2090469189032292484c692cba91d163b32691c2db048248f4909867a9a3f13047994d078622246c787915318593316383853c995b22645f08ca38dc20a4264dc22d00493236157867a98f74ddc21d4c57816609c2281c503099930be6d68a991a3d2ab607a8aac982f315c54c8c2e955b320c54c8caa91130ffc01143059ae6131a06dc30513690086444802101b6081c1b483c5154a168c97e8d06954b1bbc7cd489f8e263d92444c0db07a2008406d8889155a305c1259267040e227c0c79119258e057c7ec89a4913f092c9338c23040e06040b590310152029c5b1889f164e2abc5524c179112008416d926704e20da48af92be91130084556888904de0a4452ecf19204925167a2829691132ab485c8889003a036c010820704e2097412f8eff128a0c3c78c8a5d040e06043978d1320952ab644491fc928b01247c54889a3d60082440cb7512890b9e35880d708c1008606d83d111120b9c0109325110202ec137824b0a52354c44c92672532092c15c82bd1dfa0954349840911ab46ec7d448819102222606d83d105ce222406d824b22c60da41e28aad05c5222606d83d111aa305c010827124ce222463d840918ee244406289a098f7499c4d293b5258e12d415b8bde91132ea48dd8888982f008446a82e704e242e477f825d14bb46ec9b848899112359246ac2e7049522266468dd90726376a440c0211ac51e662d1835685cf43dc17391fc8a8b352c19dca991c9d0b9e117827d044a01bc010932501b61a246a9854505ce1a4c94c82b9057a31ac97684090b02098421b9121004e0cec20dc83b1c9e35546dd8e75250a383a19dcc7f0a262202173c54501b61a241e283d105ba08b413e8021264a2224204843f0f320adc92f826f16ae106c582850d11aa31fc7278e851b7639d470793cb24ae182417385530675235654c8881005e30b2444c5450042036c6a983c507a22354163888904e22974606cab50569297682b908909b523562a280db07a2008446a893d8f3609c246ac3c5111309bc12e8889278a18747328a5d24b2328c49e4889a76a33149ba93f71f224ec448d45458042354c117822500de4c942a2869325320ae421192ed081209844bb454581b6135c34480211aa60f141b483d105ba08bc11693250a8a129c5db879904de2ad4444871d12c6143456b840904fa0b1c46a8027109d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c706470b804201ec138809101020f148a1808b250e1c2c26c9375116a0af4167470b8e86136c377929a853b00742dd85b50e860c141e2827d20b60a5c06781e503ba42645e884db27f611fc377829d143a1c2c4b28a21172227fc114429d97ea3a3c10e879f1db60a7405bc0b726291c7e0108091003a18741eb871f00f6060c0c5808900fe1e8c00288be8f470084048801d0c3a0f5c38f807b00fe062c044818313860f0c0f280e51ea200840488ab50cf61ae4876471f800a024438f80810126022c3d181eb27311e8e36883c28e3f08fc13885590d72098c8778ac08da3007455a86d08123024436ac08f00f51a1e31f8db68c9f1bbc9b2461d86ba0082305c30d272d106e39782c6880f00149db43f799962b946704167886a0c7420340959f021624113865f03f20544305888d110a1e143ea81772372423a033d16f0495008601083d100cd0216211914e8043059c0338021010a025434a9331057218942d082d71d822b6c2c98efd0812486c13880bb0aa20f141fb8fa90d0e495a1fbcf81044e197c2a292570e72394c44541678042021404a86952662090400e856b1d81025601080950afa0214327409580ce02541378021010a4cc4120801d0a4616847608d53228e15ac20d8167087e2674943861d176637ac54c8a7f1a61059e8b18ab5017615a400e85512062010c0b380a9230610d4831840707ee377c92b82db0d0f2e9c0fc83c50bda21e43b992a9212228221fbd0310152418c55a81670812090416b8f81088202ec2a883c506b6446c2c4822703f2197c1fb86870d270fec54c8db91c9249bc6ca4687a4ae394c39c85eb10e6221c34086d50c572dd449d43f787ee399220dc021010a4cc404a826f1d82148c8a38241003a15ac20d855105ae0b6c16382a126ca3e042c48227211e197c3ea88850c174474343860a88372ad456b81668803495c9e58ba71ca61ce40fc92a9211a28221fdcd211a3249bc6a443f7a4ae394c39c85eb255221e45ba829b0f1e07044e9416780860b6c0a44095804242ec042c06707a200840338085012a1a5455282e2812b0fdc8b18ab504de02ec0108067010a00743a185b50a46059c34785651b0202547db84a907f6100412a8b350e51100616f91f887f7269479f830f19460a4402181eb004610041ad8b8c82cf0fdc137808500ce00842918fe31f7e481c29f829324ce059c70689a482cf059c9da43f78042019c00e83f71b02159434787430b6a00143948b3500ce008404283f7000a1a3c3a1801d1b021ca42ef86951f6e269404a84d906b609c414785bf095216d42b2852305be0fec5c78b8d029624444d0895503f2264c4d489a30612067c06b91e887f7008c15b8c8e87ef019c01080851fc6148c90383f71f360b8a1fbc53f02cf00145d6408580ce0f440108569010a00746db826f00ce2ad42918569003a22cc3a182db0c7e1afc37a8fb708fe12a48fc857d133a0f144fa841b1439021603383d105b6019c0108569003a36dc31f852311661d0c37a84a908fe3edc12085b50d8e059c395830d06b602141fb429d883627d20b3c02104e2019c2b4801d1b6e18fc29188b30e861bd42548b3b048216d41e2835b07f611045f084c7171a17840b3827d04be0094013829c883728e432f8a0b146e28cc47c8a2a853b4afc14e8d0712550a7620d8bf504361e8c3e280c50539106e64491d119610fee010835b00ce0f141388569003a36dc31f852311661d0c37a84a9167611fc7db857d04821b1c2a882d707ee0e5c90190831e3a07a40968659257e16247c08227245a07e40a881770efa1e14415888d08861a1c7d343f784e22cec95f83f7268a2874280891b125d0fde1388b3b056e48f45ec867b04fa0fec5fa8b0907ed0fee50e8d0710590fde5fa871f04364c543cf8edb016f1f0c4e08d9a80cf02dc010862b016e00842be874b04820fdc1fd801d020e04041ad841b0196032444d90eb08a2019c393937e8837001434b43fb87f602dc01082db05be4cc21fdc3f7016e00842918ec112c62ad42c783fb10e221fa1fdc3f7016e00849988ec1003a09042b5858f0b02148c4b191471aa609bc47e869308122ad41ad83d703da0f0c7d481e5014e0bf481882b507f637fc461841a8d272ad4438801d23f21a4c4ce928714c224969ff8d3091fb1d2c55a88710d2e148c8a38d53096e12cc20483eb1fce25da438c0bb172609545938af323f1218e537848d15111c2e78789248d2f354c96793b680bf02bc02f80ec8c9f0084315c0051671188e52e829687fb00145e043f7804202dc85d43f586223914315928683db48148d98486834b4f142a240b783da02dc00e81a507ee00841fa86951b0202520f6c0b707ee069401081ed00f221c400e86e70dda148c2da86ef0196032405d83c906b62d5c77283f50d1e21fc7b58255151e0ff4212862287eb0404083801d019603247f192fb05c64b8c78041ed84de148c6c440b7834a0fdc2da80210a4607c48c8907f016e3ec435c8f731efa09740f687130d2e1bb43748fe30a820f2477f8455200e2f4c21a88fc83db2aec8d18ae2816f0fdc0f881a50042148c05b868f0aca01e443140b783e2148c7df8fe3240e14fc3b48bad0cf609c405b8e7c834b0fdc010824103da0fd47d8826f1ee6078c0d288eb06b649d21fac1ed00420fdc83f8fb10ad2) (ReplayFast.packedGroup 6 0x1455d402180420d9c029428f9d1e4cbc6ae85111ab1004e138855907860bd40094257800a2c32107ce5115ca353205bc01d1796450c7ea409f803a00945e58ca280ab027c1074053816e1634395871d0e2a1c8c01080910c3a01542d18d532532014c12b89eb20460a3c0c4818b012642147cc843f24ce41dc1e091c306090a3e02a802104ae02dc029807b0b1a4a6489f817b276a4d8a12bc053016e1c540108091003a187412b8183031601fc0448f991385095e05b805300aa0084048861d00f608fc045882d0036177c1de858d2532354c38e87150e46007418e90eb07ae24fc26d82cf03ba2ad4148825d0c65014e02a80b70b1a4a6489f8055016e163494c85a30042014c0c481830316024c14785e104ae100483b428f8e560f141e0846b03e9095e30e802100a602dc39190850112024c03f818b0306062402a89630a1a163494c8d530e56024400e827d1386100412b843b18fa2ad4586828f0816268212bc021012202dc0298093011210045f6802100aa02dc0298183031601fc044801d04e21cac12f828f004a095c25a44018e3a1c5445c4053816e163402a85a3004201ec11f861d20ee10041379299083627ac0bd83ad1c0a38046978df31bd6014c9b186291595106e0488ab51059102e5fa9293043a213c3cf89131db646c2200c02100f6015405b858d2532168c04882712266100403d823f0e560f1426c85e1105a0a3c620841a88030f5c2ef843c82f316240bc920487f744bc11a828b161a265a05bc021016e0fd616e8f088527164c3178ae7056902de01080b70112062c0c181890122015438f8021016e024c03f80550b4608ec0c48091003a4d9493389a121720a4c2b5825d25ae09bc8dd8e5a83db10fc1e284d709b2129c31840b7816e008403d823f00aa354c2d18091003a01a416b81ed0c4a4a6456d92ed057216042c9856b081220dc21184431f5230bc3858a99199606e469841ed804201ec05b823f00aa0b5c04580810122007403482c7054207b48a4812927564fb45d989970b5e1c6c455882302964d947c08589044e0b4c0fc90c283db0b1c048843b004607b413782931a4507b6138862f034902de15e812d004201ec0458081047e1874048801d00aa01a42d082d7056e02dc1ec80ff023e2c144cb81ed017609bc91e80a7015a10241e183fb1f02162431582270e6607e40a881730efa1e0c4158ed310ea43fc349862b24ae4764862924683db008403d8081011602dc08f8997056e024400e80ff160a08fc30e805504e2156408192bf056e09c408181ed07ea10242ee41ed83da4a1c212937483db102494640b7856e008403d812d010208fc30e809100aa01a42d082d7016e02ec137864f0526006c91e80a7015202b45828871086a0f0c1eb84d916c62e8c0a581ed07f710046ef41ed87ae11fc7c085890c56089c0fc8733061205cc3bf880d03da1b7c50341ed8882129c23f84090756140454c83fa816f0adc010807b047e09c408192bf00aa09c42c985bd0a1a0adc010807b047e040c04580810c3a02440f680b7081617769b88271003a28743e2925f228618ac5128df113aa0a6c8ec440b856e102a280c62b2552495c0fc829b13b21e544ef440b97ea14047398e0f195239e46cd8e75022e234a05bc409081609c42c985bd0a1a0b3c20485dd04fa02dc8598bf483db0f1485c81ec90ff34c45728dec90e706ac71c482d81162b0412f8ca28f8b3bec92f43bd877a3fba3d1d23d0c9d1c7e94c8593274609c2385cd2b1bd233849428dc28c9f022c066462f84c60ab456043f59f020fd444045dda47a4a3425a903f0cf5110e2c48f81044e07e432f81511e1624dc3998b7487ff00145f443b18e7e4dba14ec62f043906d673b86f480ab015416f805500420b7403d40558042024402a872b053a060c0c58089274206d40108091053a2a9402a818b254e23b4049818907fe499c96383b114390ffe0da829d1f36008404880550316344c30e8723210a01fc04488ed012609c42ee801d0e562f2c1478442853b06d430e83c50042024402a872300f608fc045829d1d1a03345f680a902f6487c84c904f238e0ffc91e864f16a50a7602a81b50c3a008414e807b02f609c489992be853b01ec11f801d0b7623cc14e80810116007438e871504e20a3c12f870b16163eda385c3c50b7623cc38e93390bba1c542218da10de9110e39185bb0dde136481b8c4f191d0a760458cad17c2097c56041b58042024402a83d70bbe0a740c481830126062c0449267121606d2182c4b1171e09fc67289a4853b008404880550c3a0f5c2ef85db204601ec0bd801d0b760f5c274860507720eb495f826f00a734bc6f98deb1c0236346fa8daf041a0c54289853700a50156010801d0e3e1d0c30e85b50b7601540c4809303162a94476938f1a2600144d293fb0045015638f83c50042024400e87430b6a16ec03d823f011602043d1829d0886033455a86d110e2029c05483052132015491d84d916a5110e1388eff257d0a7638f8021012200743a1807b047e1e8c04585b50b760014182829d04de033455a829322c22d8c91e923b0b124a1c26c81351a050a76010807b047e024400e85bb0b6a1c7c3a183050c3a0f141388eff0f4601a416b829d1f021624113922d03f2054c32f901f0efa1f5441582d308860a841ec870a8f47)) (q (ReplayFast.packedGroup 6 0x164c1608b9b1b32415c831903118e103ce00982c1023a02e46a98b7301e6136c0ec82511aa6168c00e857510ca2b8c90640f38026094405c801d00260d6c0798425028e3b042c78d5316e62e6c34b8f8d207103ce05c80131d82164c160811d016247e413840b180260b2400e80b90b46354c0799331002606d438c818d011201fc388814502762f140128d99046606ac59780b109ae11ea119cf95096a0b3c9e29137147106360c9818d0f9e2f120c6c207078a06320dacf99078a02e40799331040e004c6a985a3003a0b245b990670282051409d84b5031a01fc70b81ab165e1b848a18270831b4f940ca40f38172354c00e8013040e024c0ca8161032648a45cd8b3d1b32098c80d8f98817316843a18013046623b47cd847f0dce12a42da83c5070a16ec0da80b9078a004c00e82c90582050409d933301e6499c0c6807f06ce009495e8f8d134226fc4cc899123c627220c6c207032a077c5eb8c9702c246bc7c6817d173d03ce09d8141040e00741878f1912ea46bc1658c970d1203cc12f818c8597007403f8e17165e315c01240f3832a05840be40b9840e0f140b5801d01264c841288247058206540ef8f5b246e04b40a0813b266615441ad8d05029643444e28997017216fc05d80f2847738a47108d390992388a079c2cb047603cc4fa865f146e28ac5198a0b11f2287211dca27142629345218a2f05ce24e2079c23b01e624dc4958923125a24cc493865f258103ce0fd81bd0f0e1e34407887501e60eac51287390bd503ce98a8ba900a203cc2738b29164a1d6a165cc23187234bc016821d0f4e1d945518df28477067c0ce8a0c84671d0c1198fb70d72004c30f4233847600742da85bb002608cc009874305920b0408e8bc51f8a1bd44d284a926664ae211dc01d0b6a16ec009889704671d0c16482c1023a08cc089c2c10592047495d923d23f200fc0898271048e09442b4850b055e2fe459542339f8a3eda0dac3631fc2064a073d24f10c5036e1a5844e812b003c023897a8027127c00e8013226244fc9d685a3004214ac16e8059101216f42c98d5307ea025413882c72456011400e8355248a303202cc5bd0b46354c2b592df1799004e010836300420d8411d8059012a0b1c0da84c5003a0084295833106aa4d1c8128f61002609bc073926701b64c4c4b185bd1aa60f0c2c7909f056a0f5c103812081b716844768f73229210e437689ab156a08cc5cf4013803a168413885930b7a23b41eb90b924ce036c119801302c20b2a119c1fd0b7e4a2c4d089150a7a26b202cc1b5004213147d2823b044a01bc04a82c704660164588912d223e151c2d1905b175a4f3a119c22500de08cc137902522c60a52119c0210a5609c42c985bd11da00741988f6107ae017459d886d09563c146db93ab0466499c636405d8f6e1bec02e455986c60d8412544c585b606d60da849f86c200820dac1b505c50e9e24684a3148906d601081b5074d0e8e0668ab501520ad47e282fc836b08ec26283a3012a0074010852b036a1e64163849f0e86192455a8fc4836b131411d83a3004202542958c85095a1d0c1638271087206d41319148898b08ec01083a3012a131416383310a56177498989630b4615622eec3310bba10e466c8129153a124a2eec22500de1b9c376916320f11316198852b07ae13141384559847a005c24944c5803a164c16385bd04162c5c26284392756143611891f4898b089403786e70dda2eb432490bd098e19d21d1c02107460e9e1b1824a874708b411780210a5608ec00e83a3074e011424f89631429127e3a188b31f6d0e9e11d801d004214ac18782710b26097c14685bd0a161d0c67343a3804208ec19883a304de42fa1d1c09504160b1c4e282708477008429590a3190a0e8c24f816b004214ac199800f001a428c04a801d058e08ec9338c8d1b6e3ef47bc83a71a5d08ee2958333001a428c08985b5072e0ccc005800f058e0ad427c823b00824524013827d02d600743118975250226949d9821b0f3e1e9c76d8765098a1f0c5508c5a898b336c6d588951b45127e17183a385b60e8a1d3cce31c0a22546fd43a3804214ac8518c85004214ac19980410496003c00590a3012a00742d082d7058e09c47e284c50dda1d0c163824b044a0c8c1aa83d7074645241cb93f518d90e8e63693f50df60dac86782c70542127c50e897113ea054494187d90f0a20440bb83a3036e0e9a24fc501093e125451145019a123aec20a8eac898b089403790790c92364414690bc892700741aa931d07ad02562218145012911ae97885bc812b00841b08021088610a4235801d227e025457693ad008e0adc09f8677081214ac2de85a30b263bf431c9267101246ec6f18d851bba379c29b84c48817499c205446b812a0b8a221cbc5004110f62498826880308b44cb4305932e08f204ac021056e0c1404a856920ce00742958fed08364c4c2008ec0812b0c141208021056e0b6c16e82d70ad21544833801d0a563fb420d8ec10ad6025220dcb7d191d10062c9840a860b0c1415b80211fda10041378a9d081736bc6ef8df51b8e0aac6fd4401a0ce06ee6ef8c93037637fa1e0c22d0f890c16182836300410c1616d82dd025a0b5c1258225077a08b418243bd8b12089c7c081f922a90c16010804720ce007429583330f8a4fac66c896280a7) (ReplayFast.packedGroup 6 0x9fc03a42c384e2098c1638f61055e0bd468b85611f7a072c161834f068e1e6424942c386d20f1c3cc41cb89662f4c21c827f0a0226920ddc16901d216cc00e87b10af6092c0dd826f0d7e2ecc68b8f1b046215341b490a303960adc582925e83972ecc17284b301ce36f46848eb71ad6318c7518f5f00563d4c3f541bb81d21ec42bd824b044a05a416b8013003a09c45f2806706d217fc2fb81cb025a0adc5e2842f17be433c0dd8109058629cc4c384c322aa27da084c1092701072e18682c7217a0bd43248d1682d305a416d81cb078305145e2840c839705ac163914923761e320b4c0e90b6e00743d8857b0496089403783c104de072c02180cd27322ad48b1820b247a02a405381691ff6019c5a18383090d0f063d880e90af616cc2db82711012007410583c1096e2f1424e83691f22457c27d43c18496089403783c100ce02bc1b482e727d120263d881cb858e03a42bd81cb04951f162fb8b9e8f63004c171448ba5c2452a241c2c31bfd02be1368e8b015e4c8a084c109129e122c4a141098212120a245c48b12a5072e112806f003a17fc2fb90bd173e345c00d8ab503951b16112806f0b6617fc2fb90bd1a2e1b1432447999dfe490a24ed37909391e5616084dd10c22e7a243c5ff10ad12065d08d9c8587318c07a8cbc83db1ca42a78d8e8213125c240895081d300cc009c01d02121e5407485b50b761cfc009871881d31e64760858f0a4615946a9868312c615f40848361004244e407491090e8e19bc8f881ed24ce09c46ef9031237602a483140e986c2148c2b28d530d06451c760801d090e0f5c0f280e901ca418c92f82c28f33004c34f4109803a04243cac5b70b66492a084c0130211072e117867a821300740e585b50b7604220e5c01d039616dc2d985771afe4e520e5c01d0dbe1a7c291805924ce072c1b08367258e064c762895a8397072c36f869f003a148c02c92671aa6168c34182711bbe4ff4818478d9cd639846a5889519d51e0e7a588b527891cae2958bc5066602240c940e181c20b2238fc9631c6e483238ccd7f0d421594810470b885a2be2370ce3d193a0e7471646df8afa1a7a368d23d23ae052231ec63d0dc61ba4494469793e628ba349d1630da1039e26180e68d130854a0540b381664efa339c3d3275d176e00e8f1e81b719cc06d43518bb60d422b5c01d0ad5086610c90608d07085c8b2464f82ba1ec216cc2d90d0506be08381ae8c7313c456646338b2e4e0a318c21920b1187600e8c6a8bc31b0c5f845dd803a36422a3c02f20b90fb61f693088a7b148c273c5690a1513264118251098b0d6c22a4493858e012483843a3a68e0e8a243c01d10ca424a1dec44d03e90e8e7b08369223249021acc069044a09321a4c6e111e63bd2182c08900fe0092173c71319850a76057827084674fb415a41b59aa62e6a0c6c9b914c105e61ad83c28067004c01982c88227126476b40b1a37626844d884a31c4d00ce0198013031a044c058818d002600cc00e81790a563f8402c80470582047466c86e100f63bd44cb826f009634fc6e988c082f302c40c68013058200cc0bc8d53046505e600986c705820e5c8a481788163063401980130162044e9338dce816305140c680b10026044c6a984b717362a4c13f8e3c8227051405880130066044c4d2418d8162004c160811d0066007444b8141028a2f144d2818d24ce4ed425b84b10dda1b9c36381b5061a41bc7c691af1b6e009403f926c836b308c5cd860515fe34bc95e829d1c0906360198897028a26945e280b10026044c6a984b717360b3c12e8966822716ec2da8f19061e05145e281410582047400e839705962e6c8a48aff0c3625d41678369175a0f5c1a4928080eb39fc65e8dff18c63aec6b5851d00e900ce019801305920b046a9811d056a044c173862f04e1044e6a9811d056a168c8b1903104de02a40da90631d820922019c1130162004c1648bc5028a082c20485bb1fc2336421480470d8e0b0408e85a11f8a1bd43988719031a09c41828359090e349c6eb8c8b1b9a00cc98b4359938a36ca182d0cf064629248c5849923c20dac249418d978a05141058047206209bc9cc93eb074602a48b084f920822d0c1ac41799a7e390c71684c91c75044e26282710162004c1648113028e102418282c1023a04b40c68dcf077a01a40408ac12756097c21a8f8108fe42bc0bc43bd803a091c112838507790636138820b1492462c823818d0e7a31dc24383d7138a42e2262c0130592044c0a383050582047481880a904de3dcc43880b12732004c160916107464524338844f068a0f5a089c0b1060a433c2dd85b50d8e004c16482c1023a04b400e92bb23f2044c01f86ed04a2091c2b4822523ea0b3c2628971147245544fa44c59492462c0c68499190632ac66484c919750c16058801301263d6c16481412452024c2dd85b50582047400e91eb048e15a46db91f5055e0c14138838522ce09b21c2c25f19350c168b18fe5060a3b342588cd885cf42ec12840b18162004c16440f38e2643c205cc369078a0d4a058c0b901e602c40098d53058208ce08e8897056a373c933826904ba40c413840f3802602c405c8d530b4603cc045808125760d9c00e925f00260b0408e8249036b0ad4134823c81e7004c0798250831b031493540f381e6004c05c8d531d82))) (q (q (ReplayFast.packedGroup 6 0x14a400e84310b7a047c15f84f70b26163426b8271156a458c0c1418984920d9c1234183973e1c7c82a823c823f004c218852900ae16f42c9827100ea0afc2598ab51ec500f6009864100ea015c29485a312c61a0c138803d066210cc1b18a15032604269338df8807b14a432085a30d0616f44b18409007a0aec0a3813f1dfa43e493388d4807b14a432085a30d0616f4204801d00b209c48b1858f003a499c7d491bb20c64fb47c681d9007a4a546fc40e9857625da03ac0570042004c03a90a31ac501d60098057004214a432085a312c61a0c1388075066228542d183570ab101d602b802100260cc429486410b461a0c4b18271142a0ae421393130815015e009805700ea15dc2fd85f5000a4fe203ac0e900ae01d42d980130a520074124822500de41cc5e3865681ff024c3d140e980ae01d42d980130a52007483983af016203a403d807f011203fc09d81bb004903fe009805700ea00742d99073131102c65e282be80af004c00e810900ea004c02b801d079e0cc42138edd0c82345c06d80b12452094412482bf01020894117806f052641249cc82708163004c03a80571dba02c41b181928163004c02b801d00ea16cc839842d1dba225c7128ce9037238f202bc0ff0af60074009807501d2024c04085b30c82345c124822f079e089403780b108560aec09f925f01b6082c5828056816303fc2bd8075003a004c07480930492190468b85ff0c921a9411283cf045e16cc83984090c4a168415f829304e2433c08f8a49231638c4058411f956a3d8c25980e725ed04262b0937a81ff0074009807501d201ec3208d171f7a05142d983cf08120f1c15f803301fe10dc5e9901501d903fe2d980330812108c259903f01db46ec2a240e989ba089403780b7178e345a05bc561015f15341b4407580260af403a409f8af64674125407580ea0b7404f80750026007429486570c2618448a792f90af616cc2ff85f7079e0f1c5e381e9113a1eac01980af044a12bc2ac8bc30f05027e03a857b003a004c294864111c60f3c68b84090b660f1c019809f049615648a5835d0102022c4f4871b016e45d435180e7156a240a05bc01d084644a425940b194a227f44be409f803a004c3208d170a9601d411f857b0a9a485411885b3078e00cc1e782b9233a109c2168331269e1b140738b05019a03a203ac013057a004c294801d00ea1a542b085fb0bea345c5a686150c2619041e781e7096e11e407393ef170d01d603a807b00fe02241e7801307ea14a42ff85f7078e0d8c1ae809f000a4c6204fc5b300f6007429485f70bfe4e3c019818303160ae432080b1013e0c345ef8b051c0e03b49be409f80f610dc20485b30066060c0c5816b003a03fc4f48727274209c405b809f021a0fcc0738a81021246ec72841099532144c3bd8cd281ff17dc89686c507f64d4487c40b18966108c9879129132e1c6c390912d03d901d61e78074815f4be48a78e3880eb004c15c80b117be039c259830d0a5200742fb8bc71c0e345c03a92f90d1a45ac05789e922960d5470c8c01134902be3db823522fa0da203ac0b1061a004c5e382b917be039c5829337096610240578f6105ee0bec137871b01fe27a41aa8c1700ea244207fc4b301ce1edc074c483021102c600985290bfe17dc05882df01d212dc98c914f27822bbc5c38b81081e22f2074c5b3078e00cc00984090c823d848dd80e90a8a109c23b8e65122a2682074c4090e161512058c5f70bfe004c29480af096e02c48dd88bd137233b46a68e6d170e365c38b8677263102c605784b70bee17fc0098529003a0894037889d2632345c33b854d237622f44dc8e58815f004c32682e280eb2ab424040339e563072009c01300ea16e401940758026007407485e300ea06242bd80810126022c05782c90582086405882e50c5e0abc1388bb31a2e3f9491e8531079e0d8c204828f096631fc581855b149221742618ee9116102c60c480e90af602bc12482c905820474112806f0bfe1f12057c0750312022c049808101d200740e582b7079e02bc18680b1160a097492f820b078e1b42057c1cb056e04b40c48075047e0b5c0458093010203a42bd85b30b6e004c00e820b052a047c07f928d105a001402b891907d9015e02b80af16c609c214ac363052a10d41678e7a852b12dc20480690a8a4f2c5d39291232e3e220e5c18900ea08fc045808101d215ec00e82c7039618bc15793ed0e360d744f441cb81d20f3c03a82c722920d8c21d8023096e39ea0c4c07500f6022403f818905820b2408e8219037700140448e17053a0b2a0c4c07500f601fc044801d031606240c182c7037618c4156923304e106ee03a807b03120b1c8a48363004605a621d89a481630bdc5828f9280eb03a41e780e900ea4e6c03a82c90582047407485b30b6e004c00e80b105ca0c341578d1711c614c42b0816904de010c5d983491e36122c5e981bb1fe205148b18bc5052a13720ddc8971a7e390c6da8e351fee38ea0b4c56104e209742458169028a2f148ce84dc82d3225c6e9890e81630b241e082c9058204740b485fb0bea1e545e2842f112e02c20b4d1bb226e26ba03ac0e9003a05a418681bb05b601d413786bf1766345c7de81cb030f061c02181812741072e0e582c680eb06ec16d816b02d203a400e82c3056e05145ef84b7178a) (ReplayFast.packedGroup 6 0xf241d181ed040a49d40a581e307da05ec15883f10e221d2c17d86f908fe12ac00c849113da1d744b5401980ee433c00c81770efe067491c449180ee283c786875d12d10fc600e863315c62cfa1f6c12d00ee14cc3b488d10e4601e49c283f125222e9c073875c80cb0f440c582b704960404083872f003a010c03b80c911d609cc0328149045a08c49de832f07da3f2223ac7bf182d0fb600e80ef085e10a437c8475090508161f68a991851062e0c582b30409120624090e7279112066758ca5036e3992102c27b03160814159c3d3093d08160c5827307a215a42ba801d04820b1c9d282050df2483c3b483610202041c1e482b308763bfc0f18e390961081613985690aea0b1c9d28361032e03bc240835b087612dc5308e7f040a305a245cf7d17be12ca1e0c583078107b66128aa903da4bfa243c3951ce9120666b8c19009e12021d1c34d074512069668f07183110e6295802085630ac47878d9b1ee23152158cd551a3646a461641e988420cca0c5c48107a60084295824b003a0f4416e8673031616d415886e70dda3aac0f442b189020f4412582dd031616d41e980210a560b1c00e8b7d056245bc1e48033091641fc8c8900708aa2f4c21c84870665122e2958101020e032c06490a3024200942868438856316d4163852b049600741e980df045e08b46c488d123ea09bc12f82b120fe0094782848786aa0cc41c1c27f01d1062e1e980210a5619cc00e80ef0b4647543a58d530d062e942c7818b20f2047c8b7800b070612cc241c0e72701120613d81070202092c10a8481045a266c475448184f6041c080824b042a09cc163812105660184475444780a23a6214ec49905390e8e44d9274840b1efc028804f1b3d065622385490c3219d20c7cce51249057e0af8b20811f2cec1394077800a023c03b41818d7205863a186f280ef058403b8205032a057c8088c2a82c306041b181611ec20f44096819905be0b6c83f80bb090505860c0818f02c240940808bc504f505860c7820503ea40d40af8161019623ac27a833283030f4c16d8205011e0f2416f84810176040406480cb074606040fa819907920f4c102808f05be0e8c09683d109070f4c22b83f287473e2c27e9327074512061e9846f804209ea22bd0af139e1cf44e642cf8a360b3a219cded1d0e17a4744440d96760172205d2a304a1065e51e819680cb0854032802485e704841798b9e87f70b9c22b43f3934248c44d543ed989216b46a342c39dfa0b0a1e0c5170b621fc478b435787362b921a7c39b24f50d2623780b4861f3fac86f418f828a063a186c9a105eb12644d542cf859e35dc28b8d78859f1454288850f1af50b2e3a78d6c85871afc285418f811e08140c7815f003a05844759190856707d409080b2853b1234542429589322a32149c8eb02150a3e0fc890c84670994139409f9a3a4922013c027056e004c1494027813e0b6c0b58295078e0f3c21d843f0bc6102400982c704f6236415491490442458c0668cb304ca3cfc01384b3046615842b685e084670074297828f0a1614c463f8b830465027e14a8013003a10ec163827b0552088404f85610ada142c1329148813f0f3c88b910f06d236c49ec809f05c50a560098272852709ec46c9031058d09561338276847f0e6c1c88cfe846b393422d8e4a846731546aa8aaf1b3507b655487be83d319240c541e7800a4f5a0efcd01052d072e00290bc831742f433a910681ff14a498c40e989064e02058c4bb097e130453b4075800a2d3201ec3552701004e00e8013007a01d407f801d002600f429485b50dc61ba407481bb01622a942dc818a83772d246bf8b968163004c01e80e9037601d444b830f0dd216d437785290d1218fc6d083972172226496b826f13422ddc199935b016101d6009803d0b7203a403a8aa503171a2490940e9803a004c01e818b01fe03a40c581bb0e5603a401e80130b72499c55286ef26c60c446ff8491135506ee00986530079062e07482df007a03a400985b900423b7429482b90ca618fc8518333001a010433d8f6107bd03a6009803d0b6a14a400e807501d22d246bf8565177903a603a803d0026007407f80e88313094412480810c9208f207fc5b50d1218fc29e824881d300f403a85b924ce43ca03ac013007a191c01e80130b72008400e82e30b6a14a432986890c7e0ccc29e808b0495016600d82b304d9015e1178248807b00f402b80130a52354c2d18adb0d06047c074827100b203fc9654059807a004c29480571aa6168c341811f01d209c42de82bb1dfa2b6c2c7896300ea007402c9267046e06240c58e1723762d420c5c67703be46ec3488dd91bc634a46308d848313004c02b803d0a52354c2d18683023e24f4074411fa14609c2074c03d00ae004c56d85290b7a163c6a985a30d06258c03a82710176095434880e904924b2c045808104e2285411e410983fe03da074c057002614a42de858f007a2b6c6a985a30d0601d40848271057e0074074930100fe022455a82328213007402c40e980f6042201ec075007a060c00986410812015c29485a3228e1a0c08f842b01d1060e1b0836304a1047e03a803d057e047c21b81290026015c29486410b461a0c138896303120894037801d22c6060c0c590570569062e8b1823d0311047e03a803d0312089403780570026)) (q (ReplayFast.packedGroup 6 0xc362dd826f00ee164c10b807b03e20c349b5856521390c3603b82e300ee16ec137807b08ae07c4019830d13562554164812d112e1cb42c9821723be38f4755899485a3126c527403d887216f2019c091007a00cc2c9821705a21b8c374826f03e22aec6db8b4915fe425412383c918a50b468588032807b127c019c2d104a209bc83f85930fa611ac94c823b0dc60f24019847b122a03bc01e84fa85a309bc83f85290b2600843e992990dc6194c199846b07920d540068b4508f60e0a11dc5b9047600841b0823b05a2112c00980770b7616d400e8eca8897004c048844b0032007431e824a8897004c048865308950b462dc823b0042004c04890a305a2092c344844a85a316e411d80210b764c144d9801300ee255c1e889b50b0e1bbc168423b802601dc04885b50d8e268491286e10afa14f4123863f05821b14385918b0592452430c8bc504751c2e009863d02cd1b860098e6f13411b16344854305820abc6db46b181be2342357ca250e6a28a2347d15908ce13fc196840512fe2c32324c091002518c61cf83288c430edc5ab4559873233f2102c205098d148e1cd8c748a271764289424f9ff2024c7988f9d14d2093a194c02f065111d60028e16886b24ac7948a2487e7091403d4303a31e09b2151c7350605068635782a303410ef600e88ef192d0e361b0858a863b0ef439442b3835a0ad2074c07104a10066159806f16fa059c048838d01d2092c9ed801881d32df41c680e88567059c75a806f19b202ec2d0809100ee0f4c07785b504de0324807825107a20f244d090cf08ae00cc159819908ae0b2409683f2856700742048f73200e245409f8fdf0592211c92f880d00960eac191932f08e9059e03785230b6a059c159801d01960324048835b07920d840808033063a10d477282c123ea2f4c78081e3200d059e1e9849f00de02442ac81670e2241fc1e48361086a19244368621176e0bec5bb86308c930d8400e85b50a7a1b844d0416780de336400e85b50a463acc37a84f90e421adc048919106c246840b345598b6a148c037801d0c923acc38c85690ab1192603785b50a461cfc1b084350ab215a48fa82c08ab301dc44b406f8d62156403786ed0c9101be112806f0dce1bb41e98241235e1a3c9e34649844a01bc3738649003a1afc6db46b1803a1b9c37685590c9236dc358822500de1afe03c8a188d631564112806f012201c4168455988121b9c37685590d7e16ec00e85b50e321b1404886b08d8b0f4c8d7836115151afe2ac83d300420d84168c5bb0b6a0074376807705a115661e992650ab20082358c2c9081201dc0779067112e1a466218e3f1b264d0c716468d812219ee00280708ce701e485e41ab83561012318c6191c4918b63ab88a08c530b6c4d04619813225b403b86191341157600993d489eb16e488740998c62026451244d3a3a609ea261c5bb0b6a15721bcc01d0c8e4712100c4f5224d070e26187b8813327c40a88673144e197c0b5918b140e0c1c46d88df263e28a439c820103860a045108e2f143a19843168629207608a43c084890d6212f40ce83070f1620e442c92b7205217142e085c301320de20e1c9f1040219cc513873902a205ac8c581f9263e28a45118fab143a134c23f81c28403004c3398a2707a20802339d31f1452007433990e10b7616d46bf80d905ba2682339d31f14521c6c00e90168c63268498f8a290b7215ec887420194461cec3188077040118c64d08a230e761864100c9f1040225b230cc2db012617ee009827b11b240c40c945f7878a286a2fac3d3002517864b9844e8b63107467845a5873e3d222c6c0ef11d6012c78345839c7212ca2b9c58f0d21156e29b88050f423b7c3cf8edb0a4245e48018f708a8f14542d28ea089c3014414a43298bd2143c2a384e10651152e8438fd08a933b6479d8caf0602337a2a2c50f0ab621ac79c452b876e0da2289c6b5208514469ee8eb88a1b2b0403d450191e6498227ed20f249913de145827289eb007439f85670ae63f2a147c0fb1f9e0a3a257c005095d007e389801e89a31bac3728647157615fa261c01d1b024382257c6eb0dca2d349ef449384c247c2248d1c7111111de69e83911a8508fe67b823f19ea0e54677446b87a2004a225c1f100e1110e08c92188853112c0fa40ff8dde03fa013c3d3004d106e6ad8e131afd0b5616a822521710fc61b6900a8387070c268425b8b0a096a1d3d0d9074e479c74143ed87a624421d3c39d073633021c2cc5118710d5e20c835685872c341bd42b1894e0fac70a84db0e36473214ac02d2221077637d83c303ca07740f59335246d08161a88d8e83db0e9c8fb41bd8e7608020c5c1fb018a06f20bbcc3b132504fe4cf89bb131a478c4e340e980ee0b8a038c2dd003101960388f771631006600c836107a60084032401980ca062c1e9844300ca062c00c813f003a051c47d8177056e0f4c138802104960e1483f93bd20ce3fb41aa847701d207b424c848d147d07b614a8a2282ef0824085406584f600660c583d30032019424f824a80cb0404083872f056e0074021807707a623ac21c802104de05240308231085e10a4161841b08d606ba00cc3d103160adc16b806504820d840cb85510202041c397801d008602ec096807707a603bc06488eb04e60524867804b020610242ba856906b6) (q (ReplayFast.packedGroup 6 0x281a078c08d1d222682071c08d134209bc4f884f311e200cc112820100ee25b404cca2723820f44511408d836209bc07183970c32268404c82db12da289411d827b11b2088c0669031008a33ac09a80f11a9e17a404641b19256038c4d0809905b601c44f88a251342026416d896d02a20c2416e86af14520b5c1378a270cbe004c2998a07033a1ab468f8a1b1ff242e41298225041903c607189a101320b6c4b68135143a04b41378533048215ac00e88d904f6033402280f1058e190403c40f18572455a071c3cf01c609bc4d093550b05038e1e781b3144e178c07182690c3201c4137827d12da236c46f8a071256288c14f8307033a07bc25d873b1fbe1f1c36d80bd01ea03c4060812f0012053c0d84269934209bc29985ff03ad038e4d082db01c5075e2d985b70baa007412e902d1eea0794117850b0f56186c8ca41b3934209bc02bc2dd000a007481785791e4a1d142ea869b169a015c68b417383f625b403b892a827718fc328850a8213037c00e8290819f193434e409984de10d44958a07033a038c4b6809913e2033c09d8a050f1e042209dc19d060e038c4b680990fc6033c502826f144a18f409d86af14521ab417782ed04a60b347fc885b0b8a286a09dc9a1003a130c10040cf819e2892084c01301c625b44d0857d040207cc51484df1439033e071896d134227c40678069048e094411285512596431c51340cf81c625b40a8830911be07fc0678c27155604ec3ec8785021205cc0d98c3c82772684123822501c625b476192cb144d04260ff878503ae05cc06880d3026604bc76740cf81c625b40a8830911be07fc13780cf02e604b4099812f02760264503819d0212094c12f822305aa0bac3f087e30fae09a40eb42eb833a4ba417542d581e203440698ecf18f109a613784c10e1a0b5450d4109833a07fc1378ff91436130406b875b0eda476c08440cf81c625b40a8830903fe09bc3be87810faa1f7435e80cf02770974134813a819f0544184826f0132281c0ce863d0f26033c2f982970e0a40f231ec26f09821c2431e8a1a8d7b1c742ef8a1b0982035c3c98199033a4344503413b8446004c13a404986620122071c64f032604ec4d0864f04de091c2fa822d01c63fec12f8697803a4612071c07701c63d3c14590328c9f024c4d0413b944a09bc03b8645027624aa322c077086b004c299413b8276289c6fb89a0827709bc4d080770c8a193c164813b028210d4200c4011b65193e13789a10c7e194457d88d08c8b281c51486ad0e7219dc4d0861903f606745149229264228749d4812d23b918f67b68ff88c5b46140c9462396d2142a303c533140d160e9ce8a22886b004c907426f8b0610d41e88583086a288c03b826f144e181c4b645cf85b227c22c1c5830b9e25b41e78a230c0f06f44f845638b72445c2b145cf84de289a2c1c9a10ae715ec8604563800a16e43a085630c0509be4d085731342237413745739d2210d2159c2dd0f9504860028525086210b42fa86ef1aa6168c2b980210026024435882470b060afc083810107a2048487182b3096515ce00286ef0a4a15ca2c1c0910dde17d47c3852508464c942d1907f07a2160a02cc01d0a1609b435e8058882f105c68745738fa64cc44b185728523097477a8291045a1c745f2938d05f91186246846085ef097417b81e50c59156e5988d3e80fb01f404381a8885f28e464f8970882b0a6c06a8fce87cf37fc73f8da718c635ac2ad8eb687cb1a5c4b7439980fa021c012437195761a821a0d3cd0b9d0cfe1f6891686730edc795428780a214ec605420da1fa0bba0f4cba7026a4f120b7c62305c505b674186d31d0904e69d3918908323aea098c005274101960288064821b17d401040a58b8e0a1a051cea5073232fc003cea50722001c74040a1888647e2003c63d008a45346b680051d7e001c685842f06c60d542218c651d320524028816b2225001e6b6863d229a3afc0028045041a3a9418b803716821e7c3d387a51dda1de43b2886f06723abc21081e906c63c54276835518ca3a64028800701421d3405283711b7e43d419e8da908823de400b897f161a0a2c11e40a198ca3a6401b81311545001e6b68e9900a23abc776803717d62fbc1068ea5062e001c3a6810d1ef211041a084e310be399a003c051000e02841b880a302720cf419f816f02da19947f98792867335b475283e7082a0dcc3038111006e083418b8b4111961e7c40e874d07ca0ce41aa8e988c7b3a941ca8eb68c17182c55a445782c62d8c22b450189ae1bac25b44438236110c55a43e796260f9a24fc4ff093d0806323820080df1bbc0374383842e14021c0c0050ff104963a1838281cb03941c040b3824a02ca21cc5b7087100ce1e980328c73193c8804587803a491229ec01d15c5139e00e93ec893f141c31c445780ee3b1a225c645253d0ece1e9827b006609c21c1c6b70ee1080616e820086db19b4350430da19222b42e4426fa05e15e416e8b8a83e301a42a8825083070c24399865f0e1d059e06b819f06da062c3c38813106a0ecc383888280f315d4273407183f207ec482403387a200cc03b859304de01c42de8ec108721a7c04881f101d235d2038c079012200cc13785bb061a07c4074807120fe091c3d785430d060f240c1816704763bfc1c186ed26e90e0e37a8b4f21d1) (ReplayFast.packedGroup 6 0x74c1bf871683bb2fdc2e985290bfe17f42d981dc842f130425d8a59018a25220dbc1b700ee0f2401f841115c2130425d8a5913060b9c1ce8135160106de0db8013042d06de5708411073e023417f81b716c10bfe046803f15d50b9e01f84110646130425d83eb086e29d210bc03f15c22c1c0db8c0283a710442368ae0839b10445708393073e004c5e4403f807e02c62088ae108da1afa01fc03f078a0bfc9958319098228ac386803517be0bfc01f8281025a189438484c103a607343818a311412477201fc0b105fe1af426084bb14b202c417f86bd007e12ec501403f876e0eec1dc80b105fe1af429a812d08220c8c01a84bb063a2ee4238847301ca0dfc47f821708f219bc9af90eb007e14aa10bc4bb11fe14d401a9085042e0b9c292852a88f312ec53680350c4a07343818b7113010c761db80b105fe1af429a812d006a189425e81cd0e0612ec227922108a2386c38d81e308f22a1c5b88984863302c417f86bd006a12f425d842b06320ac418e83b7089e114438d81e308f2299218ec0b105fe1af401a842b06321c2c158c4c1097a03cc1db8a5702370ac4389811a81e7113c07984508633130425f8535078a295217fc487183903fe29486e90bfe16f2058c70d006a3f1c05880ff07960bfc5fb86ef0b224a6217fcae1179e2ca45b5837704f32cdc41240ff816200d42088ae1097a12fc25d80ff14c62a0c1cf837f078e1c5a07fc0b1076e0ee401a8fc7086204b42088ae10c4a073438184bb2776488470d871301fe2fdc1cf898114062dc453640b1825a1c3401a84311f8e0bfc0588eff277648843088af904f10bfe058831906921a3c26c84d705fe0cb4950831c8d1f00d42088ae1098212ec52c839f07c22fda17fc03506923bfc18c82ff08222b8431287090982074c0e68703095211ac5fb839f14a6285c52d830123b902c6570868f01611c5e3e98bf68e1b0aec01a470b898212ec52c46bd88222b841cf839d18051a76062894e82371c4408d468f898212fc1e883c514aa03144a3441188222e52307c6330ffe1a3c5e7441195c2104459483550c1e200c3198baa8c1f0d848bf8bee88230d841aa836315922a7c559915b2302200a1f4c35517290f8629485f510850dde307811707d1041635e8e5c806b00d41b18361020a3bb41aa837725e62b221bbc035020a3bb41aa83610c660ddc5d84105806a1e7c1b1869d17fa2afc5fb8f57165100d601a8b950a3a2f9c5ad839b011900d65ca803517fa041455f802f0e162bf420883e10b622f3c3f684671dda3d0c31983b717551c2e55f802f0d3a2fdc5fe83e1179e10942a58bbf23262ca223ac02f00722a6a208c69d17fa2fdc57e8bbf007210743854105806a04145fe870d082210745e78afd08ea494a386ca9916511c2e1ba8f23112100d601a8ae08e0b12ec37083c514bd0fae26084bb01620fac53a46f5897a12fc25d8a6307d6299229ac4bf0976298a01ac69d006a2fda28ec69d17ed00d601a835506c20d8c5d5853517dd00d65ca851d06b62eac01a863d0fda3bb428e83670c662afa28ecbef172a00d428e86f48a6b2afc29a8b5a8deb2eac35e863c8dc3130425e84bf14aa295c1f58a528a3b1b845fe851d100e1bd434e8bfd098212f49778bf7177e119c1cf83b714ad1bd65fe851d100e00d434e84c1097a397c3f98bf7177e20fc1cf8ff5076e2f9c2338a568dc32ff401a83e1179d1b468ad863317b60d9c55c46c588d24a3a35fc08d16b5138e28e8e5f19ba1fbc2718ee088db0e4c5df420585ce436a0eec357040a11b46c784690a9a077235ec7b522b51a76009848707a228b234dc01921451a3e41083e28ce700d431ec519161d18ce26084bf25c90dd61c883748c07137c16344878792004a1a7c34f090e3a0a288c5111cfd17ce36791170f91164e1b093e089df13bc27f8593072e2c52057c0af017117863a486028b7f303c1b445b78ca218fc468459b8e6a43ea2ccc59914723a444d2459980ee25c41e88a35037a27d22bcc6b520f5145e28d85171a89115e33a928e800b001422b454b800a1a3a1b8c00506e1110e002844289e7001435f4205800a081218ec00506390ef600283bc89bf00149e840e9800a03a2268c0050ce510a600284288533001414c40ff800a03fa263c00509a1130e00285e08587001416141dd800a07720c3c005030d0bce00282f2881700142054435800a1b421c5c0050715105e0029050880300142cc43af800a4aba1cbc0050c650d5e00284c6835f00140d742ef800a49fa175c00524310b56002916a859b001484e40eb800a03aa148c005173d09be0028b62842f00145974209800a2caa0fac0050ec1046e86683eb14f90386681932d02e23dea02cc251000a09bc10b80590b36159c8064059800a4c1c30886130a4a0ebc56892f904de07bc055857b048e038402189070232046c02c925d05161ca40fa903104121d2a137c525181e001414881ef04dd0a7e00282918aca4f8a137c52525f203842bf8baf04d34b4c26e41ef815601dc81881ee841b33ac6f08dd91a520d5c6f241efa55a01dc83441b399ca21fa0d8c419082d03c6845898a8143001405040e3800a152c1114099801a006c200408d93e2023403b896d061202341e980e30d5e09bc51480f10132289c112865f217242d43b48a1b04a609742df84c10fbe))))) (q (q (q (ReplayFast.packedGroup 6 0x2442439191023e0da404a8db70c2a10043088453054902de2da801301fe00cc04884870192032c85180b7012a36dc2008611093e0a920dac0ed0591048665380ed802600cc03780ed036a048413841b5802601dc11d84870a1213ec5bf80a0824301dc050842b003103b600980331dba1a6c1384095812203fc37180dc80df004c048806f012a419c07686ed0dce1bbc06e801d09e636da076c01300de025423584b7084a00cc83384b3081210c40768f87207e06d2076c09104a22ecc076409580de004c019846b012a1bbc25984b717661024216812101220da407782510f6e1a448dd910b07c1037602983ff06d10256164806f802611ac21c802120ce0254037842d0662108425993250b46451c439903f1c72076406e8d530c0502568338439006612dc25883330dda1bbc5d984d101290f8e0498f5a87c301dc4aa43c3808a004c1a142098c0217d42ea801d0ac209cc13080030582175410485f5003a15b42b08622877714cc5d3439f86b6113a1cec0d501fa3ffc83a43938bd2028a058c135092a02c21c7c15323950e2e8a889e486f302346e7406385c2024c65b88e10afa1b7c7e68edd00c60da21bbc08d1c050d7e6f78ee71bd10d4e019900e863b307c7c18c5e84db30fc62393911821071e0778012831f19ec1234105a44218548e340b786d214b42df40a78bea15dc29c402786aa0f4c009835b2492029c1e783c706ba09cc8af802704963e7403386cf016e078c224886901ce333c18e818e816f17cc01f8374804f02dc053835d06be009c7b082e2804f0f4c1aa801304e6457c12988d906b649248b183cf078e009c27c8353020a1b3c12e88690966360c2af410589fe480c136402786b60d541e780a7016e0f4c00988d9019a009c139915f04a6492488b8ab522c60f1c1af810509da0d4c19781c7080a2f7443441c79eca0b8a082d249003a2d7458a924d26160ae417d855f2376071c2f2402787a6004c01384fd096e04144d24375811a0c4205bc35506ba137405b835b04a2467a053c3c706aa0d6c1ae83d306ea13748188f9d014e02ac7fd825125c10dd61aa83d3030e0af401380a086bf17d41ad8538867b334420e8d70865b4a3c6c7838a8657035c232431586260c54739432788ee34ea192c02d14810c7601f808c863339e41c88e9e824f049c1b38192824f17d409392c926ba187a093c5f506f22e6400e85250c7e0c6483e84af0a7e19d40b185f5003a049c7f884dd186e453412a9184824f1c6c0a2835f00fe061470d9185024e2d6421443198e82007468e928e85ff14cc93342e79daa488a16ac01d11c5060e13e88c711e5027e04f936c800300040c142c380023f5a158c00126910aae000920a842f00048954205800221620efc0010f250776000875a83a700043cb41cf80021c3a0e6c001114506de000885a8363000442a41398572102a086cf9d03bd04169d3813903623422058c73d039e30ca01fc34f0a2100d662a8c630832307a001c52500ea142a000c1d306b600045d5810d039a00d4058800316f22ca45e7877715fa0aec5b5880522ee0dda001cb29006a18540e680b1005e00fc5f78be7084604140018bf70a522be433b880520da1e7c2988eef0d061ff45a5403f81623c3c01f838f07362efc3108bf6821b02c40e6803517de2ca40868bcf036e0772086c035021a077615e8afc821b0c8c54c840908320414001810d17ed074e0008baa839b2afc000835d175506de20992eb114d02c600083e91755021e215928c80070c8479183748003000c0008bef22b6200c59487a90f79000628e8367016200045ca8409010e14640db839b064a1fb477686d10dea0f1437041b78812021c01a81b708ea0cac3f68eed0c662ae42118ac4836f00d4218842b17a900060588b95157e000428c86331dda1fb4447839b010e2f3c082c03f17ce152c5df400381622e52000c4c1097e14641c8837500063bbc19e87ed000102c601a852d010e00fc6078427179d021e01f803507b2021c8a68be71dba2bf41b1840f0c1e2afa043cb95007e00d4043840908262bf415d80a116d601dc5c290311fca02ac5df82ab1695021e04383e306ee00d457e82bb16d5021e40f87fb0c66456c55f836717dd00fe01a80b1020a021c26c81b7179e021c1e88013007e10445708afd17ee0e7c19341b788ce0cb41614105820a02c404384c1097e0f141e880130d7a294c37082b114a90416208810508322f9a082c03f15f9021e25e84bb010e130453c8ae107921a745324087836e00fc2088323006a12fc25d810514c60734211846708d21c141fc84b7097612fc53184c114b20d1447f81d31302421439183c31ea2409404389b483a712ec2608a59097e298c50188ff006a1894381866114da26d46be857d05aa4dca0e6c4bf0976298c2608a59068a00d431287031406386c4c09221089e29b4391866101ca297c25f84bb14c6130452c83450bae23fc01a8e1b07de0814292850d06d104160db841115c200d425f84bb073e031408283d3003a085c0ee894c820b2b840628411073e06dc01f8323006a12fc25d81d3003a085c4a68013068a07345838bb508ce0dfc5ce81051296301c292820483a72b84208839f036e130425d807703a6260c1738bf707c200d2173cae108220e4c01f8af7026a2a6458e41d395c210441cf81b7006a) (ReplayFast.packedGroup 6 0x7c46e7802f1c8201846c9855100d238b41b4832907220e6c11c8e351c7a02b48af846308ce0d02032c02706d100be2a8802e80c314dc6e780611c82143c56388670f523d5469f40619a7e013c28a81c71e0d017e71e854b1fca4cb202dc65b0d4e189c39981b12089016671f8c431a7e2d9c3d08edf06aa38cc9388dce805f012c00940258096024462183d301de00441e483611c8238b40178025193a480431e87f70ed62b545998f351b69009602583611c5a0f4c0088e410a320244621835b1c66014418a83c901de373c046839b072238f471a83491e563bfc7a182eb0b0236d42338025042238ec6c98a95050e14ec8e887bf0f5a0f74275404b9cde012c0488e3f1886016c03b83d301de00441e883c9020239046e785e9011a257c4e589bd03f212642678e3d108a204c02c83551fc238cc86e8ce880b338fc6e785e906d238b419a83911de638d44c78e8d22be3bd2025c0911c7e310c1e98c9d009638b40088e410c62373a025cc9d1c7e0244621802907a603bc00883551c8238cc8bd8dce801f003c1b08b02801f012c9968409001e149a025c129057d009602580251e060b22025c5251e06009403081eb03b6078c96982ef11a2185c15f402580c24b4c1b0804b023201640308f03042a010c012858b2479012e1218f0303d6076c085804a80b33c0c2a191ab03c6076c121840b00ee07ac02f852511a216dc320804b00260164139405f80ee004c78185432356090c0c980771e06012c78185432356078c0ed8243081605ac03081eb042a0e0494a8ef5049e3fe405685d9028a451402f808d064e09b403280511c65019614a851f0a2e391a02fcc351a4e372c70484e08097004c2c9404984de0a6413a40318c9a00c2003c0071a2900c60248d4b006201241aa8409067500e601d83be806f00e401b919a80930124018835b06ba00741a5846b0caa190415e850b22320b8c5b4806680930f4400e803106960d3423580490862136c38887150caa19040a3925f0a164fc412a404980620d74798801d06aa0d2c01983c508d6017c30a84230892136c38887150caa0afc03791f52292012c024889700ca02da02fc031078a00741a5803308d6033c38d87230ce2017c05a80658caa0afc2858fb30b3d017e01880cf089a1c8c38d806509ae0d741e2835b07a200f402f812b04a20ab48dd405f80be0a4415f405fa2820bf4868805e819f019426b8031003a0d2c22980cf03c603b430986c125e903b694782fb05fa185c2cb92f4819f190457482be810f376c6ec83911bc9012641e80b5070e3ee45ac91408063021c00e86550986033c0f1904107de00c485082b48063021c00e8655098603cc21680cf03c61024018808d0d9218649b34031810e03cc2168033078a11ac220840900923d0c0768d55195200c473c8e8304f244ea076ca9906de3202024c087003a1954261844f0e461c6c0798431085a033c312846b0b3e03b42a88367089e1c6c23587230b3e094c32c80f308fe48840f183d1003a0f3c01e84090d920984133889b009202ec15f82d701fe4d8c5588d6f0b5618aa07fca991bd618ac7c0873325a21a04446881115e20eaa076c36904420f52043c423084e00cc1e2846b010e09ec7a1803e810f10ac211842707a200f40198409011a31b4043861903da083a067c45108aa108c70840b78d82418c17d826b0271021e01983c51e860074320865508d602dc0f18086816f369422a850b0e361c8c8264087800a007432a808d2142130c215842312da136c3888d9905f6088c15c8ec480df0194213801d09b61c5438886410caa00cc1e2846b0696142c7a5861909023d0c826406581e60d5421b404b99323d0c715403d97a2076c6d2801d095a1d0c235865320be3e8c262832e8067129c08d4019805a0192008c06f08d6004c0778091002200640108e9100660d841aa81f3031a4e02019c01300423a4400c80110b464c946a98033012201dc037846b04e2032c080803d1766039c02592bb0a5237144b191a5046e4d7c1f3404b80263a440198091019e07cc1a9835b253a08dc2c3403d802600cc13881010196041c01080190022354c03b8b9b09be193481382be804311ac008874b0032004c9928d53006601dc243806f0b4200842a8835b1d82101c13890cf0192032c96e803d1766039c967845112ce0e3452483e511ae411a01ec101020e01dc26f82bf0582021c22192f1035d008600c8013012209440089325006601dc077806f08d609c405d80c90196008416492bb025a497c025803d23762ecc0738897188a16b46a0403da26e26c48d689cc8043004c019827102020044048846b003209444d0874b0b464c946a9806f25324cf430e858f07fa102401e91bb1362128c010403d8196032404884e726b20e8c33a402187c2387c7138c4d1dba439200cc01300420d541b080110872451c01e85a3264a354c048806f08d602dc01980ef0032120a05bc0130066008408f801106aa0d8401e809101de01bc235842725e2120a04ac07701fd00669788fdb034e3f9c7f682c6802316ec2da809500420d8400c8333002203b41d880b7227d03b604a8013012201dc07680ff8cf60b8a076c095004200641b080b68033194c00980190765025607682c901fe0d8400e85b50026025434340ff824206d405bc01d016e16d400980ff0066)) (q (ReplayFast.packedGroup 6 0x28418e402d81ea01641b3816f06c20d6c13d8031005a086c3d387f500b2150c10a852502062a6429084090cae453c05086111d620c84070805119f61ddc74a40e188120a5454b80e119fa140474680ad0659040e0168e831ce6146c02881030b5a03bc72781431fca39fc1748e7481eb0164018836706c20d6c2928c2d1abe35540288d6f0a3203d43df85a5081232048a780a116bd03d607780f5190202340bccd550a320e6c1c88d6b1ac209a40a18b5f1ad23544869883a82df0d9c0188247049d050e218879a827f10ac8a741238b8e37f2081ca9719e502262d584972001021668e936c8063040c292869500a600c416d84c715fe195c216920726520ae4865807700b209cc0918089028605bc9de926702f20212091c03100b2236413d80770199040e07982bd0206149434a8053219600c403b805905720b6c1e1857f2652481c7de827301ee05bc0918b3e82070af408186950a4a0ae402990cb0062016407b8f61027e2bfc994827b0bb60f7c917413f85b600c2081c03101ee4092042c31127863cac115403186c200c4042869500b20c449b193c3045610241e2826e806302141e8808500b2023413980f306c20f1477f803f09b2135c1f985250d2a0f3c86588d920620d6c00e82e30ad200c4285824302761854320827d04ba069418e8eb116be0c6428d8f550f3e1e9c76d87f523620c843804031810a1a5402c827305ae18942a88b69072e3e042c4822700621a140a89287111a1e1481d408586c209d42b48241048a15ec02c88d901e609cc00e869505ae14942a8835b057209c4080810701960dd4081822b007e04fc0bd80850ca618fc459813b0dd64a3c1cb92dd207208dc0d540858a4a1d2c0428003800640e41cb413f8d6223c409f427184e618941eb8375020642e4115834f240a09c47c042758d2a0b8a138c6851f5a2052091c43717be1a8c091860a8233046407d41b981ae1714797901c806f00dc66641b3811a0fdc0d981b926cd006e233837b00360e1a137c0591e863cac1408ad084d3108c2a541db87a6458c13441d7803a1f049af4005840e00120e1c0ef03b625741958958830b01a488c417f8932140a0b1c1631f69058616e8024827b1bf438385f08243199429d844481cb0394560411b80b2070a03fc07f180903de048812081c70244525409f8126038a03fc52306bd004e2178077125e01fc51a81fb134a0b5c50e80c501ee28dc04f8645141604f451d8185236e16dc30f801302c1027e07b8a37143a10bc4d28093013d03de2178077125e287406281d7085e01dc49789db01aa01fc51a8749134a15ec4fa83091472197c0fd801d05ae0f2c0bf811b145606240348a3b0b9a1a9407b87330eea07320ebc42f00fe28d43a489a50af601dc4978a1d018a28e40fd801d1fa6168408d81d71476496c8e78a0a80ff01fc0c2c9a5012610ba08dc57b16ca158a03fc9a5085e01dc497817f146e01fc16b89db0fa2046a0bfc57b23d5027e2178077125e03140fd89db01aa269416b8b6f01f6046439c8a3880ff269416b842f0126091c11680770026007499088d923090126324807f030a05fc0249184810f19ac28384f109f2105c2ae40538aee15ec17185f504de021c04683671ec20f1c1e785f90c0215dc2b6856105ae0f4c00e857b0aa209ec46c827300a607d429e8ab51dfe419459f8a91251e13bc163865910d21894073809e84df061c13d408786ce0d841e385f90c0215b42b085f50af63d8413980530a7a3bfc08591bb010d07d630085fd0baa0f4c00e827b11b209cc13080d92062072a09fc641096d014e2dc91250aa2014a04fc9af027e1cec340888d109a1332029c01d00b2027c34a87410dca014c23f83d3003a15ec312813b079e07d432c91e5135e19fc4d541aba282095c0d5426d956e03e208bd0b72032045c31c426783f6031409e426584ca128c4d8426585ea12344d4846b0501095645290a90509093e44b82e3004903b639f80ec83f31b0482640e38daa038a0f8c66d06e107960f281f0819f1b04067403b80760c920b9c1f902e509362da851284871004285423b8812124211ccbaf086908de00583a284430e442ab4167891a059a108c525095d07c60ec82f2830f01dc0c341ed8e8216e437841df9ff2103485c41db818a240202ec05d2171012e0258f5a80c301843f141c7892e49f20ddc737255506d631d864b11a106c616480ff257506be39f830f270d06a61b0814586c6051c04681451dba4af412889b6828b0d8c0a2414786c60d8434f8edd028b064c04682511d8a255a09ec5ab0b3504e6048869282571b54090c0131495047e09e8dfe8237035499f92230aa221147a08cb5049904662e3876d0ee63d0443c80a5214a17c2085c6191e9500461e9801081ff010c079c05904f503b632181ba81b315849b440cf84ca0be205bc615242d02d6868825d27a501be06c873f0c8e1c6c29f85dc80c32134882405f905e077a025c07f011206a2017c663244500960128c4301220de40128c431e6e00bc0098e40805f0c8c0128c430b4248041c886931c690096017804b00b20092017c02f06c238fa012ce2d1c822c0c4f7840907220e6c012805f1c69012e02580598bea0042010c5f50041012e01785931c7d00be2a8802f009649cc6e7404b8aa2012c0178e4100d207c419f8dd300b2) (ReplayFast.packedGroup 6 0x85600e900c841700747f541f5800640c20f5c0031edd07960018a9c838b00746bf41b58006499a0d9c003044d06c600191d8835f000c94341ab800649aa0d3c00322c50696001858882f3000c7c0414f803a13a20a6c003156904fe00e88e4824f0074459411d803a22ba066c00301990426001820a820f000c4884101803a142a07ac003123d03be001891c81d7000c49040e9800624aa073c00307ad003e0078a1c81bf18344f140cb94e211ea064c7451629030e337857d05ba302426481eb036902c61898fe90ce5025603b8085812a13d42bd805303ea0214392812700f5021627a808500a645342bd81da812b13d400e8d1d1f4102162fa9255249a17d400e808481230c2c7a0882b16f620040618fc321fe1ecc0ee81150011021e1e980430bea0d0a03ec39d06b20a9a03bc5f504f501d616d802480df03148484047803a01f407a8f7c80830b7c023819300820d9434f81f32699011e02381a506ca404c2934051829a053c00440218b6e1a2427b4019867a3552008ccc511cd003e09a896c8007000c0088647001e01dc1274017814209ea008c01100a20164001801d07a206ba008c01705820b2408e8003003a003c00c809100ee0ecc0d8810711d6004413986f909563ecc0758369112e0e3200bc003010e01bc010400f802209cc00785690022000c048807704f605e408081070196090403a840b047a02cc00b81c480eb27142db82c080434d04001400f812203a4001801900222f7491380030c7e1ac2001c01907a2024403b83d3001e01d404a83b301760404008827307923a4477f874b000603a41258251057a0ae462982d700420bdc0e5810b11a2195425b85990bca02c41dd400387a20f4c04a8e910e960f241d980c901960044139810702f215a42ba835b01be314c4e2800281bf0f441e980951d221d2c1e483b30192032c0088273020e05e42b4857506b6314c87181e5000705e4120801d057e0b0409f8002812b26c400790c9109621d44228835102601d439e801901220f244d189a10b8a1f342d585eb135217242a88999152602541b44075801e0f4c4d691b300ee0f448678a4f12f20b448648849061a284403a82dd149a0b644fc407581220ecc0088273020e02ec084800f07a646cc128824705de066405992a51e25003e1e889ab01de3a44007802107a201dc52480248043024433d8031003a0ecc125802111d608c400c923e8043024433d83b30196041c080805904e6006415c93bd0062092c46c82bd07a2005c12b823d060640fc3a992f90916039c204843303662a646b3400f87a20f4c3a580ef0032024403b80df003a04245249291001e016433d8031057a0ecc139824b19d6041c146822d0526095c03a88d10caa12dc24e85991cc610ca007c01d01220944123822d004223ac221800e8043024412880210b2503be1e983d1148d025619a8cb880a3024404a401981220d84008835500a200640d383d301de35b42ad868d135a17a469740ef802201441b0809106aa069c16780ef042a06ac6324215802201441b0809100320f4c10a8c690cfa0094346838513590856048836100220d540288019034e0f4c07791871d3a19f4012868d135a17a46f941a781de4b6a00cc35500220d8404880ef25b601441b0801106aa069c012868d01220f4c07782cf135a0e1410a8e011be600646974215a33217a40d5c4471e0d069e04882d7035501462968051181e03ca028c0ef01220d84008835525b60cc421684270432069c7008c391be6143c0288c391e0e34ba0d3c0ef01220d8400883551dba085496d808d0742069c6328cbf1d3202b40288e710595069e077809106c200441aa92db1dba17a40d38c5b183e151c61641a781223b74077836100220d5496d83d3011a08541e885e9053a143c1d083c9043632c4056801d17fe069c2c68d5e843703bc8c3926922f50866077809106c200441aa8edd085a085496a808d01460e5467e8c5d21ba3a4a10acc631a123adc75c8e9721ba37fa082c66f020906ae34f8251135d069676e869e831f02743dd825882f703fc10c41798122063c018824682df15ec032414381aa0a6c793410399d631bc30c4055862e015207ac2ad0d723e341cc40e18076087a01ac3c304f500b60188367005a01dc2fd402d80b209ec1b0836706b600c4292802d0d1615942be8059006a038462a8c6715323c3c1cd83910812318c62e80a104d20c72070c059004a03d40818f0f100a09943d387650fea050c0bd832101c233ec749877704d23a52070c8050f4e1d942908a99004a01445918cfd003a09a407041039d0639cc7908cf281eb193405040359a5e00b402c83611aaa35bc046839b072235ac6b08e8d015a13949af402d86c20d9c018816f0a8601640168d2f185a35546b7808d07360e440bc8d6b1ac20f2408081071d1a0d2477f8ef521c500b6018802500b20d841b3835b005a37cc7018c3926c6014428d8409152e0284671402d80620d9c012816f06c20d6c07a8a991e1e1024050802d0206319c01a831d072209a462e41038c7e00c440287a70eca0094081814282f73a5c5918d0882873a6c5918d0c8207149440287a70eca00c42a180250722040c67e8b231d25040e7cf8272805b00c4016802481eb040c62a402d80b20d9c1b0852501ea00b462a8c6715322a9c2048c15229e))) (q (q (ReplayFast.packedGroup 6 0x36450f815301d2288c1018a25237e212441787db012a27c43338dfd22020b5c0a381f3143a05d4072c57d210103664b6809513ae288c074820301b2035c50d85df134205847da81650afa0d1416b814703e61b7c1b480e50209036615889f0812b28940748a2311b6237c046818512da171c06a830b040646fc04a9005267e0364422885100da3d047ac88a50b0a02740be80518562077458d80510f6505f606a817c830b28942e380e901aa288c10188db11be02340b591bf012a401499f80d9108a143c7a087dd1eb2229429b804f02f505f60ce819b04a905560aa875082f7161404e802900e61d443af87631dd2214c2a481a104b505c650386c302f5052e4d082db0126039c5eb8a1f00bf18a432782071a2628841ed80e9078a286c06b819f02e63f344f8814b0612017c80c4075879e28941e28a1b0b8a3e6423f89a113e2197c049867702e2102451493a9096a0aac50386c300ea0b5c9908fcd1f1a050408e417b835a03a454982fd20a6275a0b8ca250d5e1ce408d8a2682d312242508a211452191c092414f8416112a094c0d708c1049e32e856f03aa036208fc49b1fba211c43e8789108a1f744288737060e3d74176819d03821ab43f280bd0dba1824109807f03ba034c0c7401d8c6e190c16a81d70bea0072037c1fb00dd04362fa924882171b8c2bc40ed8a4a131a06cc2e71f9d02ae20e84e2812b2064911407b9e2607442814061a57a26ba01ac8d902f5009e025807b251201ec0da8059006a174413d9117004e153a01ac035003e01ec0da82e30156016413d80bb221e49244d887331326018404a8bdf05f626a40cc81d9091e03b44d58f13025a0362076c98b036a0f2c4d18faf0119036602c81b500f6443c4d8848f07da02ac399898b01aa09ec05d87550c6a06144d3406180f606d41f6803500b2443c02589b104e6094c46c924905420ae4059852f274a29ec23e89a90d5602bc93089990bc2068c4d582f104060182057d2032142040203dc07b036902ae00f89ae80f7014c01a404b80b2000a01ac04b131601ec14d89ad0bea443c00f898b00f626bc14d89ad1326197c2fa804b078e268c4d08265079e26ac101873b1fbe21144098e0b135214141b58f4110921f5c2e692491362085c4cc8bdf202a2fec0d6903f0542094c1318129211e0a244aa8225006a490c26e404b931601ec14d89ad0bea025411983c701b2425c901845d0c82076402580ff047102564c5807b053626b42fa827304a602544d8899911ee0232041c6ad039d01ee1f681b4803f029c0da80af003e020c02c853307ea01ec33b8273189602ac1308031042a352c56c8e6681570b1c84d914902d1007e04180590a6602bc03d91bb0e7e191c3dc90e1003e483c77886b3058e4ad4076823b01563f12057c07b0106016405380ff015d03b63db85410ad6251410f86d6816b1a64915913f0cde0432057c28708dd01ee1b0808305be0d5405380590f7226c433b89ad00f601646289199011a16ac74d906b1d79020e08f810b0c76192c0c1864d015e4d0407686250f6e053c44c80b50e621d1c129808281db03b403d80af06d20c8c093414fa34e1a848f882610389049e02c80af234e047c093874709260912093c0ed219e042c32680a7134a02bc9a089b112aa01ec3128025135a1cd41c28171087a26aa08fc0af14d503b608580af234e29ac076874703e247c4130821481db2bec0578a6b234e042c3128297205a3bd4129826101da1edc02088b90e621934041d1bb136226640c68082808301041b4410b8d3e02be05780bf81fe02de02c828701e502be057829f059102be16485250c76060c05f88988157355c4d2409f84ca268203fc30b01aa074a01dc39b143900e614588d0800b0164071803b0072001432981a7163e191c01880af03bd00ee01c81a70e86194c58f86470c7e194400280311f36027c372817d03ce16fa01cc63f0ca200e404280e706ba053c6998222807300143298b1f0c7e1944018808501ce14ac1b4814f068e049c01d808d143a00e405b811e8073191c31f803880770164323863f007e00e637581e6806f00e401d8036800b0164139824f034e194c58f86470c7e1944018808500b202ac111838300fe1b94375821b04c20a34002918d01cd001600282e280ff02ac111824f0ca62c7c3238031010a016403f871120ca1adc085800503be008417141df84960b8a085d07d0156194431f8383010a08dc073802103bd01fe02c907d0572191c31f8651057a194c01886f70e86039c106807f277a3e7c010854d210a0b8a03fc0e7051e0d1408586fb00fe08fc0d28135035d08361258af5217206d403f86190419093e32982b90c7e194401880851efa1ae479e88a1019e078c127813b22de0d4440580e6851f42b40734237846e4a3a146c0e311b209cc181824a81934b1c9b04097812e01944d6401d803a032201ac01d0609000e0018034850f000c1a1428580064c4213cc01d0c59012600e80488097007402542758006134a09dc01d0275036600e80d884e3000c1e1426f80060bfa038c00300e10966001833e80f3007403c425780060a3a108c01d0421093e00e83fa848b007420d4239800608e2076c01d01d904c600181308487000c31542238006088a11bc01d1ae5089e0018ca0843f00741d7421b803a0d5a10cc01d0599) (ReplayFast.packedGroup 6 0x6ba03ec03b034901de01d925680eb00ec0bc406d8076278a035c03b01d5019601d88ce80c700ec46640618076018c07383b700c21bbc001827301c61674108836880c71bbc254808e80c300ec1dc92a10952039a02fc52d1fc1015e7018e050da6377a02ac1870141014e02c8e2e809f00ec073404580b2010a01dc03b01e5010624c826c807700ec020812a807700ec029804e8077029c01d87cf008201140ed8065008b01040228055004e175450080cc80ab00ec1b0810d050a02a40f281a9064601042f189af04b24af40658edd1d8a0f1c0e1403b8082015401d8045228a4d34030403b810a00ec1e784b68077015c0508055008217d444b8dc91baa33a46e884190075015e043819280ab010401382090082009c2ea8a01019a0f3c042818d008a17d425b8096809f013c032404380860a1a020c0f70082013e1388076808305bc03b403d98e61564686401d9de61d645bd40099342000600483c5007a289c000883110ea3b4c00e8a250e7205cc074808d1436035c2f780fb0b424d4a000c03d144e007451287390002287c020815302d6002401481730cba237c074808d258643fc1ec804f260628840cf838f03c2287425683c51436016406b85c5066e015402b881b08be0b0a02bcbe308b62eea02ac5c501ae1ce41b58b3b1e8606e440d8b470aaa0c2c5f98f4715b9013e004802903b2013c5e88a1c809f07640008a1f008200f45138009005219741c78d13144101064b68001143e002401488ed00be2872014c01d008200f450e93a9001228a401e8a2713e248d44b6809305b63f349908141023a04b401486191b3201d2014c03d144e000450f84a11126352c5108f0f083e20a43c8802904c62eca020ca2500b228a401e8a27011a48a44b683770082275c29986191bbd01060008a1f02e61ccc32e830b0b8e01042e782048083002435586cd0d9628842538e64807b00243a3804105ba00f2020c0e90012013c1e7804100c625b40ff8a1b13ae28942e38001143e27c4334857d00b2023408d82dd1812193410a8a290d5e469c03e8625143a0dac0b481f90556281a027c009079e28940008a1f13e219a4184857d0e8e03a40278335054a09745038041143602d42e283b50c8e205c51486af0105013e2be804f05ba0512027c0090002287c4f8815d061215f4074808d06d20f140348093143625b406b81ff01fa1db40ee8059033a181a01ec56706d900a60b98a070c323eea000c001144a00761e78008800327c400480010e8600a450e811b003a289c510873909523e644b6866100b218940924029807a002200ec0010bc603a400e89d701aa27c4004811b009e0c244b6918b02a208a2000c9a10012015c51489a113e200245138001144200cc02a8a1c800327c432f85e30d5e28a400e89d70b8e0c2400486ab0002073476980290bed015691a8054805303a406b830911b6237c0468173033e3e5c07d81d3056200a405e815902a9007600483cf00820234074801d02e6286c06b80fb00b24d4a02bc57d056501061e28008803b2684004801d1442010402ad1ff12d901060b98a250eda3d044f88309001203a40a883c51436035c0ee819d02e100760b9801d143a1dbc3c4876d13e20c240748489033e01044b68151026a07740df80d70c3242ac50d4041803a28743b6883500120104027c3c502950106004820708b228a425a89fb09b60f6444f401d8eda20d44d080090066288400e896d040e23b451489fb07b23d94391809905b604fa00ec009006628840cf81730eda27c418480e902a2077406b85f6801326840748009078e286c0468a23040600744258ed31f2e01a442288130af60104513805713ae3bcc19a836905ba06a2020c0e900120f1c50d808d1446080c00e884b1da63e5c020896d00d6440c014884510263d04424888701ae178c02c88db11be1cec0278ec916f63bcc04e853b012246d42a28abd1add013e020896d01d200241e38a1b011a288c101801d10963b4c7cb857b0bc601647018e010a1e3bac8e089f0808315cc004401d81d2288c484801c8013039c004804f144e0b7c04a89d700aa1bec1b5804f144e177c51180e9144a1cf410184d5109621d44238789001203dc46d88df011a051c0c98041025a15442b88565182617b409e85c10b863cb4510837f0432040451485830c0a23a42d3807b140e02c47a3825d1b750156004804f144e058c50f8a2301d2289439e820309aa21244178160809f288c0748a250e7a080c26a884b1da600240b588db11be02340278335068a287c32e81270ade07540ab815b01fa00a405e8750809f268400480f7012a275c35d82db0bbe064c04c8696801303a44b68a23144a1cf410184d510963b4c04689a110a2013c51380d903a203f40358257013600a40618a1f10921f5c417809511b6237c4f8866720320cd408a80090f661f0c88082d7028e0392027c96d0186287c0a98a2301d2289439e820309aa212c7698845102621243eb882f0f0202540468677222a27c450291c118620b4c396804f024237f4036810f2206015480540c3934225b404a89d71446039c85c822513e247040618a26803b289c0748a23040601648df8f8f099e2894514847f003a07b40a786b704fd036607380d9143e03a45118203144a46fc424882f020a058619a866713e104161d6857d12da)) (q (ReplayFast.packedGroup 6 0x2c05b4013816602bc548401180b200d2007c5e515ca083c72b8e55046a1292006c07d010a01d4047923501050006000800d000600444f389db13ca0054077800f03fe3c444e8400181de001c000800d001e004c25389df02ce0f144ec401380b2001c000800d0006279c25180170076003c66380431a21004601e800c801f001c00789db025a0044990813512c10046003801105b62582008c00f026a276a007c06d001a000c4f38735000e00444f28059001e004c4ee8033078a277c4ec86ab0b8a00ec00087e90db219e45f981b68027004c4e8830900222794036800f0aa6155416b80590812003400189e70e6a2324462803b1ade2a648918e830f3e1ea41e283631db6276463391790b8a016c1e686a90f39003e017896100222794009802913ba0b5c036800d0006279c39a91ef110a1f544468833159e19744e88ee3001e045a014c00d0006279c036800700660f144ef89d923da00a2009c00d000600ec0178961081204b402c8025221a35bc1b193f2802304b400382dd0c9a0b22006c9e10026004400380f313a20b7405d849b2192211c3c4800d12c204240a8804113b6193436f4041a56e05d40cc8040801b004c4f090c9109220bc003801101e60b74363800d03de001c02489db13a22ecc4b389df25ce23d44ee404985c2193489e401393c2004c4f3404180d2102a01ec0070e8e15f416e8a6b0311004e02c80070402004a006c9e7007a274c006806b00c601942e5400d83fa274c3568007008223144648301001a126c8648961108a211c17087dd0f1221f402886251ecd01060fe89d30d5a06c40e380f48027004c036804100b2236400382db008f0b240fa80f28083001c049800701de00f490e800705b60aec0208b05008e033c34b8247046204ea020c65313b6125409689d32446211c3c48007033a062c000403d93ce004600880ee805f48a400340118012004403a80150506021200ac059000e258416d88d901c609ec0d38278802301b439b801521aa3bdc06980d1018a435c24d807b040606ec423880d109220bc2d58089063600441d583a90e0e17042d8841d0fda1fdc2718eed1dde20743b3862710ee0df403991151ffa031a015c25d00ed0076908804e802f0314077401584060102003c0071356000c4d88099020e268413380f113322a4c4d486ab02520072003c09f0012132c02780171332067404c81071fba211c3c4818b0972262c1138007135200bc8dd880d109220bc02c801500560dac1d483a50b52264c0de895521a60edca018e1b215a119c83e402b8df60cd41a28176800f005c4cc8099020e3f744228835102640a41b58007004e26841f8805d1345001e00488b70132041c45d804d1316005c4cc8fdd108a20d4814836b23e606744258ed3108e1e24424882f002a1ce40378113000e062c1b989a30056034c08886fb0ea20cd41a2934a802f016400b8272805f0164139802f002f22dc45d81070132097400b402f933202640178106801b067439a849b001900be39e819d2012002200ec3c51345005e017898a802b02a44d7401393ca25840de89d0801f029c10b400d801a04bc36d400d9fba211c3c48203023e04cc4744007818a05fa001c0070006014c02a80f2800f000c00684d90e86001c00786e500be004c1f1809301ba3cc4052840a8027000c007800d00a6028402f806100b20f54004400780060034003805909b2004c00786e502be05040488017077a00540248f310169005e0a081e3026209ea007c0590e86003a009c059000600343a1805f001f060430f86f2800f000c02c8053002d000e001809d00b21d0c16386f301e605347e24003859200343778003001a1bbc0588013000e014c00686ef00c2003c37283d5034e00b405c4013878a001c00684a900a60644007802500c2191c37783e5002604dc09a86470356004c22082bf1262036c7588b5f02763354126879f071601f4776806f0eda3d04409801c800f003467480610c8e1bbc0558007229a00f2003c64719d2003467580ab078a014c016863f0dca018437784a90b2a31bc0a680070b5e1bfc99d87a50fce02c403840b981c602d63a180dd017101c603882bf029a023415a8013112e06ac1f282e50a663e3475880d705460e2c1118393023102c607181928157462c99089a0801b016464a87430dee1be405580531f32003491e81f5021500363a18f9900b2325437b82810df202ac02980b504ee2cec832800d269a22a405840b58e86016437b86b5192a02ac91740b1801e040a055c0590156014c3a186f7016a05347cd80a1016102d613b87430dee02ac13d825f029a07d4058cfc5057d02ae02c86f9000a09ea052c647027618fc2ec8456813b0014079407f829a0522028c2ed11d20a84162404d8e7a179c42588751da621143ee8f4110a2067c24282030616171c25c80d500fe02947ac841502864314648804d0a6e0274060850f00a205ea054c11b136202a40f580990e6a007c33b80b10936432408388471096203476988750012089c2d590d501f201ec1d585ed00223bdc05540b1935602a61e289a3003e02642e28735020e002406b81fb018a21ea053c5c5024500ee01d80de813700ec51b4099807626b204bc03b08dd025601d826e812300ec076408f8076090a046c03b208d021e01d9328810b00ec0d940838076) (q (ReplayFast.packedGroup 5 0x15c1c883c0800300ac0008059000a03fc00881f300fe09ea002c00d000a0164139800b0002236416482bf1712001c31d92cb010218bc01a8018801b0044000400b800200440f9869f000e4b2c045934c8003000402c802b0042009c046400180020092002c249000d000605f800b002a03cc002805904e60084015800d001e009c000401580160164010804b0012009c04d400b80b200e4079802b00420cbc320827305c609c42048037003a009c00582210272005201cc03900b20cbc015827311b20b1c1548d5705c62b0401bc369049600dc00c4039866202da015d0c1000d00060158000801b09f4006403784fa019a00cc039000100260048018806b09f41814033a1720002017c533000100a613e8082804f00248cc4023801234aa010c0091a5d00760048d54803700246654017801234d200ac0091ac1004e0048d2c80230b74003400f8012352a005cd6f0013001c02c82750012002c15f400980b209d4004805900260044402879f1dd2012c16e800b01ee0054018824b06d22a642048eb1032a005c0028ad1067200fc734800f126a140436284b4802f01641ea83a7076e006a00ac0110012012c02c8adf1531004e02c800906ed0046004805900963a0a004c009008a0042004c04b00b203dc00e8009063e03dc025803719aa004400e8013002e001416e82db189600540048a9908120e44010800b15a23c6c5ef81e88043012c07b8c21183609a418e8a98803b004407b804b006e33543d387f505ba004c00b8031003a00145b680a3015a2a642048ad10a560e2200ec0f7002e00c412580130022012c01b8cd50f4e1fd428d82dd00b22a645698409000a2b4497c81a7047a09f41b4833904560e4c0e4401780160b1a00ac7a70fea0e6c5b640138016004c01882c68027012c74080f70496012c00582c700b2393c6f590f70bd209cc010802a8023012c04b400f9c3a37048ae8ea68017012c0038011057201640cb821d0f4a21bc005800f056e14cc5b49149004601e454c861b056e0ae4011843b073e004a008c00f001603dc123822f0022185c292805916d20402008c2c9001603dc123822d0021003e003800b01ee092c1178251057201642978017056e45240118a9906d210ec5aa80e10f4a21bc3d3884111b209cc8af8bf90072186c0e5801d0996005426b800e803b0adc15c8023087600740094017855e04040c1826b2772418a009c2b900b2100c7428e4f1cf205b4962400b80160ae415b8013004e0322009c00b00b20ae415b80170192236413985690aea004c9d28d570046020a00bc0f7244d00568a4800300464f12005c00701ee09441238543047a) (ReplayFast.packedGroup 2 0x1005a000c02c88d9008d000e02c8275000200c402580050012016413985750ad2090416393a508764d94014802f0066003c9e28003009d00160008031009601640028677003e006c011801700ae07da002c0010062012c004808700b203cc4d2843f087631ec8ac80950026006c7018023002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32526 : (runProg 6 (evenMask 217) (s32526,get4 s32526 0) p32526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h14 h20 h32 h44 h78 h82 h86 h88 h90 h91 h94 h96 h100 h102 h104 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),(R (R Z5620 u91 91) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2131,Z6694,Z2131,Z2131⟩,⟨(R u104 Z2902 104),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u100 Z177 100),Z3849,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1135,Z5849,Z1135,Z1135⟩,⟨Z2350,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2350,Z2350⟩,⟨Z3093,(R (R Z7760 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u104 Z383 104),(R Z4734 u20 20),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u14 Z1510 14),Z6155,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u113 Z2535 113),Z7150,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3234 63)⟩,⟨⟨Z594,(R Z5025 u102 102),Z594,Z594⟩,⟨Z1912,(R Z6510 u94 94),Z1912,Z1912⟩,⟨Z2700,(R Z7307 u88 88),Z2700,Z2700⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5720 u32 32) u96 96) u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2167,Z6744,Z2167,Z2167⟩,⟨(R u113 Z2958 113),(R Z7633 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3881,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1235,(R Z5964 u82 82),Z1235,Z1235⟩,⟨(R u14 Z2367 14),Z6980,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3122 u108 108),Z7804,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4810,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6210 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),(R (R Z7191 u82 82) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z630 15),(R (R (R (R Z5259 u20 20) u32 32) u96 96) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1944,Z6566,Z1944,Z1944⟩,⟨Z2753,Z7373,Z2753,Z2753⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3747,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,(R (R Z5744 u32 32) u96 96),Z1005,Z1005⟩,⟨Z2189,Z6821,Z2189,Z2189⟩,⟨(R u90 Z3001 90),(R (R Z7680 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4240 u20 20),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R Z6012 u44 44) u108 108),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7029 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3165 127),(R (R Z7848 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4871 u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1789 u36 36),Z6310,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2623 113),(R Z7234 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u14 Z695 14),(R Z5294 u20 20),(R u14 Z695 14),(R u14 Z695 14)⟩,⟨(R u104 Z2013 104),(R (R Z6612 u44 44) u108 108),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2808 63),(R (R Z7481 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1053 86),(R Z5801 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2316,Z6873,Z2316,Z2316⟩,⟨(R u63 Z3030 63),(R (R (R Z7718 u44 44) u94 94) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4520 u32 32) u96 96) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1440,(R (R Z6083 u44 44) u108 108),Z1440,Z1440⟩,⟨(R u49 Z2514 49),(R Z7085 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3202⟩,⟨⟨(R u79 Z543 79),(R (R Z4955 u32 32) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6387 u88 88),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2679 100),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3352⟩,⟨⟨(R u79 Z746 79),(R (R Z5460 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2104,Z6672,Z2104,Z2104⟩,⟨Z2855,(R (R Z7518 u88 88) u94 94),Z2855,Z2855⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),(R (R Z5655 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2136,Z6706,Z2136,Z2136⟩,⟨(R u49 Z2921 49),(R Z7566 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3861,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1155,Z5865,Z1155,Z1155⟩,⟨(R u14 Z2355 14),(R (R Z6927 u44 44) u108 108),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R Z3097 u44 44),Z7764,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u104 Z397 104),Z4743,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),(R (R Z7163 u44 44) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u63 Z3239 63)⟩,⟨⟨Z605,Z5053,Z605,Z605⟩,⟨(R Z1920 u102 102),Z6534,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2718 49),(R Z7311 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5724 u32 32) u96 96) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2171,(R (R Z6753 u82 82) u94 94),Z2171,Z2171⟩,⟨Z2968,(R Z7642 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u26 26),Z5978,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2377,(R (R Z6996 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u63 Z3126 63),(R (R Z7811 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4840 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1735 u36 36),(R (R (R Z6215 u44 44) u82 82) u108 108),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2572 113),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5263 u20 20) u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1948 u40 40),(R (R Z6582 u44 44) u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2765,(R (R Z7389 u44 44) u108 108),Z2765,Z2765⟩,Z3496⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3760,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5748 u32 32) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2230,(R Z6829 u94 94),Z2230,Z2230⟩,⟨Z3005,(R Z7688 u94 94),Z3005,Z3005⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4327 u32 32) u96 96),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z6019,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7033,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3184⟩,⟨⟨(R Z507 u78 78),Z4879,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u100 Z1798 100),(R (R Z6330 u44 44) u108 108),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2634 113),(R (R Z7239 u82 82) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z727 15),(R Z5305 u20 20),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6623,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z2820 63),(R Z7502 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3551⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨Z1063,(R Z5810 u102 102),Z1063,Z1063⟩,⟨Z2327,(R (R Z6877 u44 44) u108 108),Z2327,Z2327⟩,⟨(R u63 Z3037 63),(R (R (R Z7725 u44 44) u94 94) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4532 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1454,(R Z6114 u88 88),Z1454,Z1454⟩,⟨(R u49 Z2522 49),(R (R Z7113 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3214⟩,⟨⟨(R Z562 u91 91),Z4996,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z6430 u44 44) u108 108),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2683 100),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3378⟩,⟨⟨(R u79 Z750 79),(R Z5480 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2109,(R (R Z6676 u44 44) u108 108),Z2109,Z2109⟩,⟨Z2872,(R Z7523 u88 88),Z2872,Z2872⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5660 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2144,Z6719,Z2144,Z2144⟩,⟨(R u113 Z2940 113),Z7595,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3868,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1176 u88 88),Z5919,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2359,(R Z6951 u88 88),Z2359,Z2359⟩,⟨Z3108,Z7768,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4773 u20 20) u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1659,(R Z6184 u82 82),Z1659,Z1659⟩,⟨(R u49 Z2543 49),Z7168,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z614 u108 108),(R Z5220 u20 20),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1930,(R (R Z6549 u44 44) u108 108),Z1930,Z1930⟩,⟨(R u113 Z2732 113),Z7328,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3721,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z953,(R (R Z5731 u32 32) u96 96),Z953,Z953⟩,⟨Z2181,(R Z6763 u82 82),Z2181,Z2181⟩,⟨(R Z2989 u26 26),Z7650,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4008 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1271 90),Z5994,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z7004 u44 44) u108 108),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3140 63),(R (R Z7835 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z463,(R (R Z4853 u32 32) u96 96),Z463,Z463⟩,⟨(R u100 Z1753 100),(R Z6222 u82 82),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2594,(R (R Z7211 u82 82) u88 88),Z2594,Z2594⟩,Z3264⟩,⟨⟨(R u14 Z676 14),(R (R (R Z5267 u20 20) u32 32) u96 96),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1999 u40 40),Z6591,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2778 u22 22),(R (R Z7418 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5752 u32 32) u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2237 u108 108),Z6840,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u90 Z3009 90),(R Z7693 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4426 u32 32) u91 91) u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1362,(R Z6034 u82 82),Z1362,Z1362⟩,⟨(R Z2477 u44 44),(R (R (R Z7048 u44 44) u82 82) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3194⟩,⟨⟨(R u15 Z518 15),Z4897,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1808,(R (R Z6358 u88 88) u94 94),Z1808,Z1808⟩,⟨Z2647,(R (R Z7246 u82 82) u94 94),Z2647,Z2647⟩,Z3319⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z6656 u44 44) u108 108),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z2837 127),(R Z7508 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3560⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3826,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z5815 u102 102),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2338,Z6893,Z2338,Z2338⟩,⟨(R u127 Z3056 127),(R Z7730 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z356,(R (R Z4540 u32 32) u96 96),Z356,Z356⟩,⟨Z1473,Z6130,Z1473,Z1473⟩,⟨(R u113 Z2527 113),Z7131,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3224⟩,⟨⟨Z579,(R (R Z5005 u32 32) u96 96),Z579,Z579⟩,⟨Z1875,Z6442,Z1875,Z1875⟩,⟨(R u100 Z2687 100),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3395⟩,⟨⟨(R u79 Z754 79),(R (R (R (R Z5599 u32 32) u91 91) u96 96) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2115,(R (R Z6680 u44 44) u108 108),Z2115,Z2115⟩,⟨(R Z2884 u40 40),(R Z7530 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5703,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2154,Z6738,Z2154,Z2154⟩,⟨(R u113 Z2952 113),(R (R Z7623 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,Z5958,Z1181,Z1181⟩,⟨(R u14 Z2363 14),Z6972,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3118 u108 108),(R (R Z7788 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4782 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6198 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),(R (R Z7177 u82 82) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3252 127)⟩,⟨⟨Z618,(R (R (R Z5247 u20 20) u32 32) u96 96),Z618,Z618⟩,⟨Z1934,Z6558,Z1934,Z1934⟩,⟨(R u113 Z2743 113),Z7356,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z966,(R (R Z5736 u32 32) u96 96),Z966,Z966⟩,⟨(R Z2185 u108 108),(R (R (R Z6801 u44 44) u88 88) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2994,Z7665,Z2994,Z2994⟩⟩,⟨⟨Z244,(R (R (R Z4210 u20 20) u32 32) u96 96),Z244,Z244⟩,⟨(R u90 Z1318 90),Z6007,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2401,(R (R Z7022 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u127 Z3154 127),(R (R Z7844 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4857 u32 32) u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1785,(R Z6232 u82 82),Z1785,Z1785⟩,⟨(R u49 Z2606 49),(R (R Z7227 u82 82) u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u14 Z690 14),(R (R Z5284 u20 20) u102 102),(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R u104 Z2006 104),Z6608,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u86 Z2794 86),(R Z7434 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1046 u22 22),(R Z5792 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2295,Z6847,Z2295,Z2295⟩,⟨Z3018,(R Z7701 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),Z4511,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1404,Z6064,Z1404,Z1404⟩,⟨(R u104 Z2495 104),Z7062,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3198⟩,⟨⟨(R u15 Z529 15),(R Z4929 u20 20),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u100 Z1848 100),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2669 u20 20),(R Z7254 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3324⟩,⟨⟨(R u79 Z742 79),(R (R Z5456 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2083,Z6662,Z2083,Z2083⟩,⟨(R u127 Z2847 127),(R (R Z7512 u88 88) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3578⟩⟩,⟨⟨⟨Z173,Z3831,Z173,Z173⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5828,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2344,(R Z6905 u82 82),Z2344,Z2344⟩,⟨Z3073,(R (R Z7754 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4548 u32 32) u96 96),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R Z1495 u94 94),Z6146,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2531 113),Z7136,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R Z3228 u94 94)⟩,⟨⟨(R Z589 u44 44),(R (R Z5009 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1894,(R (R Z6475 u44 44) u108 108),Z1894,Z1894⟩,⟨Z2691,(R Z7291 u82 82),Z2691,Z2691⟩,Z3418⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R (R Z5605 u32 32) u91 91) u96 96),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z2122,(R (R Z6684 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u104 Z2891 104),(R Z7544 u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R (R Z5621 u91 91) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2133,Z6695,Z2133,Z2133⟩,⟨(R Z2907 u88 88),(R (R (R Z7559 u44 44) u88 88) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z179,Z3854,Z179,Z179⟩,⟨Z1136,Z5853,Z1136,Z1136⟩,⟨Z2351,(R Z6913 u82 82),Z2351,Z2351⟩,⟨(R Z3094 u44 44),(R (R Z7761 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u104 Z386 104),Z4736,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),Z6158,(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2536 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3235 63)⟩,⟨⟨Z599,Z5032,Z599,Z599⟩,⟨Z1917,(R (R (R Z6514 u44 44) u94 94) u108 108),Z1917,Z1917⟩,⟨(R u49 Z2706 49),(R Z7308 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5721 u32 32) u96 96) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2168,Z6747,Z2168,Z2168⟩,⟨Z2961,(R Z7637 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z212 1),Z3882,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1254,Z5970,Z1254,Z1254⟩,⟨(R u14 Z2368 14),(R Z6982 u94 94),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3123 u108 108),(R (R Z7808 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4827 u32 32) u91 91) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1712,(R Z6212 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2568 113),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5260 u20 20) u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1945 u40 40),Z6568,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2756,(R (R Z7383 u44 44) u108 108),Z2756,Z2756⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,(R (R Z5745 u32 32) u96 96),Z1006,Z1006⟩,⟨(R Z2212 u44 44),(R (R Z6824 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3002,(R (R Z7681 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨Z260,(R Z4244 u20 20),Z260,Z260⟩,⟨(R (R u90 Z1337 90) u94 94),Z6014,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7030 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3166 127)⟩,⟨⟨Z500,(R Z4872 u102 102),Z500,Z500⟩,⟨Z1791,Z6312,Z1791,Z1791⟩,⟨(R u113 Z2624 113),(R Z7236 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u14 Z696 14),(R Z5297 u20 20),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z2029,Z6614,Z2029,Z2029⟩,⟨(R u63 Z2811 63),(R Z7491 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1057 86),(R Z5803 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2318,(R (R Z6874 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u63 Z3031 63),(R Z7719 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4522 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z6084 u44 44) u108 108),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u49 Z2515 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3208⟩,⟨⟨(R u79 Z545 79),Z4958,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6410,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2680,(R Z7268 u82 82),Z2680,Z2680⟩,Z3353⟩,⟨⟨(R u79 Z747 79),(R (R Z5461 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2105,(R (R Z6673 u44 44) u108 108),Z2105,Z2105⟩,⟨Z2859,(R (R Z7519 u88 88) u94 94),Z2859,Z2859⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z5656 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2141,Z6710,Z2141,Z2141⟩,⟨(R u49 Z2929 49),(R (R Z7573 u44 44) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3862,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1167,Z5868,Z1167,Z1167⟩,⟨Z2356,(R Z6947 u88 88),Z2356,Z2356⟩,⟨Z3099,Z7765,Z3099,Z3099⟩⟩,⟨⟨(R Z400 u88 88),Z4746,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6178 u82 82) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3241 63)⟩,⟨⟨Z608,(R (R (R Z5211 u20 20) u32 32) u96 96),Z608,Z608⟩,⟨(R Z1922 u102 102),Z6538,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),(R Z7312 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R (R Z5725 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2172,(R Z6754 u82 82),Z2172,Z2172⟩,⟨Z2977,Z7644,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1260 u26 26),Z5983,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2380,Z6997,Z2380,Z2380⟩,⟨(R u63 Z3127 63),Z7812,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,(R (R (R Z4850 u32 32) u96 96) u102 102),Z455,Z455⟩,⟨(R Z1736 u36 36),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2573 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5264 u20 20) u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1950 u40 40),(R (R Z6583 u44 44) u108 108),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2767,(R (R Z7391 u44 44) u108 108),Z2767,Z2767⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5749 u32 32) u96 96),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2231,(R (R (R Z6834 u44 44) u94 94) u108 108),Z2231,Z2231⟩,⟨(R u90 Z3006 90),(R Z7689 u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4328 u32 32) u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1343,Z6022,Z1343,Z1343⟩,⟨Z2454,(R (R Z7039 u82 82) u88 88),Z2454,Z2454⟩,Z3185⟩,⟨⟨Z512,Z4885,Z512,Z512⟩,⟨(R u100 Z1799 100),(R (R Z6331 u44 44) u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2635 113),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u15 Z728 15),(R Z5307 u20 20),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2064 104),Z6624,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2824 63),(R Z7503 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3553⟩⟩,⟨⟨⟨Z146,Z3811,Z146,Z146⟩,⟨Z1064,(R Z5811 u102 102),Z1064,Z1064⟩,⟨Z2328,(R Z6884 u82 82),Z2328,Z2328⟩,⟨(R u127 Z3045 127),(R (R (R Z7726 u44 44) u94 94) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4534 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1468,(R Z6115 u88 88),Z1468,Z1468⟩,⟨(R u49 Z2524 49),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3215⟩,⟨⟨Z565,Z5000,Z565,Z565⟩,⟨Z1871,(R (R Z6431 u44 44) u108 108),Z1871,Z1871⟩,⟨Z2684,(R (R (R Z7283 u44 44) u82 82) u108 108),Z2684,Z2684⟩,Z3380⟩,⟨⟨(R u79 Z751 79),Z5486,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2110,(R (R Z6677 u44 44) u108 108),Z2110,Z2110⟩,⟨(R Z2880 u40 40),(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5661 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2145,Z6721,Z2145,Z2145⟩,⟨(R u113 Z2943 113),(R (R Z7600 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3873,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1177 u88 88),(R (R Z5934 u44 44) u108 108),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2360,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2360,Z2360⟩,⟨Z3110,(R (R Z7771 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z420 1),(R Z4777 u20 20),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6190 u82 82) u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),Z7169,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z615 u108 108),(R (R (R (R Z5236 u20 20) u32 32) u91 91) u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1931,(R (R Z6550 u44 44) u108 108),Z1931,Z1931⟩,⟨(R u113 Z2733 113),(R (R Z7338 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z962,(R (R Z5733 u32 32) u96 96),Z962,Z962⟩,⟨Z2182,Z6783,Z2182,Z2182⟩,⟨(R Z2990 u26 26),(R (R Z7655 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4078 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,Z5995,Z1280,Z1280⟩,⟨(R (R Z2398 u78 78) u102 102),(R (R Z7011 u44 44) u108 108),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3151 127),(R (R Z7836 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u14 Z470 14),(R (R Z4854 u32 32) u96 96),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R Z1763 u102 102),(R Z6226 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2596 49),(R (R Z7212 u82 82) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u14 Z677 14),(R (R Z5278 u20 20) u102 102),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R Z2001 u40 40),Z6594,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u86 Z2783 86),Z7419,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R Z5789 u102 102),Z1023,Z1023⟩,⟨(R Z2238 u108 108),Z6842,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z3010 90),(R Z7694 u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4428 u32 32) u91 91) u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1364,(R Z6036 u82 82),Z1364,Z1364⟩,⟨(R Z2478 u40 40),(R Z7049 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3195⟩,⟨⟨(R u15 Z519 15),Z4900,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1817,(R Z6362 u88 88),Z1817,Z1817⟩,⟨Z2652,(R Z7249 u82 82),Z2652,Z2652⟩,Z3320⟩,⟨⟨(R u15 Z734 15),(R (R Z5443 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6658,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z2840 127),(R Z7509 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3561⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3828,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z5816 u102 102),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2339,(R (R Z6896 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u127 Z3061 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z359,(R (R Z4542 u32 32) u96 96),Z359,Z359⟩,⟨Z1490,Z6134,Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R Z3225 u94 94)⟩,⟨⟨Z586,(R (R Z5006 u32 32) u96 96),Z586,Z586⟩,⟨Z1880,Z6454,Z1880,Z1880⟩,⟨Z2688,(R Z7287 u82 82),Z2688,Z2688⟩,Z3397⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5600 u32 32) u91 91) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2116,(R (R Z6681 u44 44) u108 108),Z2116,Z2116⟩,⟨(R Z2885 u40 40),(R (R (R Z7534 u44 44) u88 88) u108 108),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z5717 u32 32) u96 96) u102 102),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2155,Z6740,Z2155,Z2155⟩,⟨(R u113 Z2953 113),(R (R Z7624 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3878,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1192,Z5959,Z1192,Z1192⟩,⟨(R u14 Z2364 14),Z6974,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3119,(R (R Z7789 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z437 65),(R Z4783 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6202 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 (R u14 Z619 14) 15),(R (R Z5249 u20 20) u102 102),(R u15 (R u14 Z619 14) 15),(R u15 (R u14 Z619 14) 15)⟩,⟨Z1941,Z6562,Z1941,Z1941⟩,⟨(R u113 Z2744 113),(R (R Z7357 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z967 u91 91),(R (R Z5737 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2186 u108 108),(R (R Z6813 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z2995 90),(R (R Z7673 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z247,(R (R (R Z4211 u20 20) u32 32) u96 96),Z247,Z247⟩,⟨(R u90 Z1324 90),Z6008,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7023,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3162 127),(R (R Z7845 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4858 u32 32) u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1786 u36 36),(R (R Z6274 u44 44) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2610 49),(R Z7228 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u14 Z691 14),(R Z5288 u20 20),(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R u104 Z2007 104),(R (R Z6609 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u86 Z2797 86),(R (R Z7448 u44 44) u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1048 u22 22),(R Z5795 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2300,(R (R Z6851 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u63 Z3019 63),(R (R (R Z7707 u44 44) u94 94) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4517 u32 32) u96 96) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1434 90),Z6066,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2503 u108 108),(R (R Z7063 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3199⟩,⟨⟨(R u15 Z530 15),(R Z4930 u20 20),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7255 u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3325⟩,⟨⟨(R u79 Z743 79),(R (R Z5457 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2084,Z6663,Z2084,Z2084⟩,⟨(R u127 Z2849 127),(R (R Z7514 u88 88) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3579⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3832,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z5833,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2345,(R (R Z6906 u82 82) u94 94),Z2345,Z2345⟩,⟨Z3082,Z7755,Z3082,Z3082⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4550 u32 32) u96 96),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1496 u94 94),(R (R Z6150 u44 44) u108 108),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R Z3229 u94 94)⟩,⟨⟨(R Z590 u44 44),(R (R Z5010 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1896,(R (R Z6476 u44 44) u108 108),Z1896,Z1896⟩,⟨(R u100 Z2692 100),(R Z7292 u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3420⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R (R Z5606 u32 32) u91 91) u96 96),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z2125,(R (R Z6686 u44 44) u108 108),Z2125,Z2125⟩,⟨Z2896,(R (R (R Z7552 u44 44) u88 88) u108 108),Z2896,Z2896⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z789 79),(R (R Z5623 u91 91) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2134,Z6700,Z2134,Z2134⟩,⟨Z2912,(R (R (R Z7560 u44 44) u88 88) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u100 Z180 100),Z3858,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1153,Z5863,Z1153,Z1153⟩,⟨(R u14 Z2352 14),(R Z6914 u82 82),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R Z3095 u44 44),(R (R Z7762 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4740 u32 32) u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1553,Z6162,Z1553,Z1553⟩,⟨(R u113 Z2537 113),Z7159,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3237 63)⟩,⟨⟨Z602,Z5047,Z602,Z602⟩,⟨(R Z1918 u102 102),(R (R (R Z6515 u44 44) u94 94) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),(R (R Z7309 u88 88) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R (R Z5722 u32 32) u96 96) u102 102),Z917,Z917⟩,⟨Z2169,(R (R Z6750 u82 82) u88 88),Z2169,Z2169⟩,⟨Z2965,(R (R (R Z7638 u44 44) u94 94) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1256 u26 26),(R Z5974 u88 88),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2369,(R (R (R Z6987 u44 44) u94 94) u108 108),Z2369,Z2369⟩,⟨Z3124,(R (R Z7809 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4829 u91 91) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1733 u36 36),(R (R (R Z6213 u44 44) u82 82) u108 108),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2569 113),(R Z7201 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5261 u20 20) u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1946 u40 40),Z6570,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2761,Z7387,Z2761,Z2761⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1016,(R (R Z5746 u32 32) u96 96),Z1016,Z1016⟩,⟨(R Z2214 u44 44),Z6825,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3003,Z7683,Z3003,Z3003⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4325 u32 32) u96 96),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6015,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7031,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3175⟩,⟨⟨(R u90 Z501 90),(R Z4875 u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u100 Z1796 100),Z6314,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2632 113),(R Z7237 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u14 Z697 14),(R Z5300 u20 20),(R u14 Z697 14),(R u14 Z697 14)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6616,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z2814 63),(R Z7493 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1058 86),(R Z5807 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2319,(R (R Z6875 u44 44) u108 108),Z2319,Z2319⟩,⟨(R u63 Z3035 63),(R (R (R Z7723 u44 44) u94 94) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4524 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,(R Z6102 u82 82),Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R Z7091 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3209⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4980 u32 32) u91 91) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1860 100),Z6414,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2681 100),(R Z7269 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3357⟩,⟨⟨(R u79 Z748 79),(R (R Z5462 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2107,(R (R Z6674 u44 44) u108 108),Z2107,Z2107⟩,⟨Z2860,(R (R Z7520 u88 88) u94 94),Z2860,Z2860⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5658 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2142,Z6713,Z2142,Z2142⟩,⟨(R u49 Z2930 49),Z7591,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z184,Z3863,Z184,Z184⟩,⟨Z1168,Z5871,Z1168,Z1168⟩,⟨(R u14 Z2357 14),(R (R Z6948 u88 88) u94 94),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3101,Z7766,Z3101,Z3101⟩⟩,⟨⟨Z406,Z4747,Z406,Z406⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6180 u82 82) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,(R (R Z7165 u44 44) u108 108),Z2541,Z2541⟩,(R u63 Z3242 63)⟩,⟨⟨Z612,(R Z5218 u20 20),Z612,Z612⟩,⟨Z1923,Z6540,Z1923,Z1923⟩,⟨(R u113 Z2727 113),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z949,(R (R Z5728 u32 32) u96 96),Z949,Z949⟩,⟨Z2179,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2179,Z2179⟩,⟨Z2979,(R (R Z7647 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3930 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1267 90),Z5990,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2386,Z6998,Z2386,Z2386⟩,⟨(R u63 Z3128 63),(R (R Z7833 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,(R (R Z4851 u32 32) u96 96),Z459,Z459⟩,⟨Z1737,(R Z6218 u82 82),Z1737,Z1737⟩,⟨(R u113 Z2575 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5265 u20 20) u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1977,(R (R Z6584 u44 44) u108 108),Z1977,Z1977⟩,⟨(R Z2775 u22 22),(R Z7401 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1020 u82 82),(R (R Z5750 u32 32) u96 96),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2235,(R Z6835 u94 94),Z2235,Z2235⟩,⟨(R u90 Z3007 90),(R Z7691 u94 94),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4357,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1345,Z6026,Z1345,Z1345⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7043 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3186⟩,⟨⟨(R u15 Z513 15),Z4890,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u100 Z1800 100),(R (R Z6332 u44 44) u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2636 113),(R (R Z7244 u82 82) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3317⟩,⟨⟨(R u15 Z730 15),(R Z5308 u20 20),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z2066 104),(R (R Z6654 u44 44) u108 108),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2826 63),(R Z7506 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3557⟩⟩,⟨⟨⟨Z152,Z3813,Z152,Z152⟩,⟨Z1075,(R Z5812 u102 102),Z1075,Z1075⟩,⟨Z2329,(R Z6887 u88 88),Z2329,Z2329⟩,⟨(R u127 Z3049 127),(R Z7727 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,(R (R Z4536 u32 32) u96 96),Z349,Z349⟩,⟨Z1470,Z6118,Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R Z7124 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3217⟩,⟨⟨Z567,(R (R (R Z5003 u32 32) u96 96) u102 102),Z567,Z567⟩,⟨Z1873,(R (R Z6432 u44 44) u108 108),Z1873,Z1873⟩,⟨(R u100 Z2685 100),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3392⟩,⟨⟨(R u79 Z752 79),Z5504,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2112,(R (R Z6678 u44 44) u108 108),Z2112,Z2112⟩,⟨(R Z2882 u40 40),(R Z7527 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5662 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2146,(R (R Z6726 u44 44) u108 108),Z2146,Z2146⟩,⟨(R u113 Z2946 113),(R (R Z7607 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z188,Z3874,Z188,Z188⟩,⟨(R Z1179 u88 88),(R (R Z5935 u44 44) u108 108),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u14 Z2361 14),(R Z6955 u88 88),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3112,(R (R Z7782 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z424 1),(R Z4780 u20 20),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6194 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),Z7170,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z616 u108 108),(R (R Z5241 u20 20) u91 91),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1932,(R (R Z6551 u44 44) u108 108),Z1932,Z1932⟩,⟨(R u113 Z2738 113),(R Z7343 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u91 91),(R (R Z5734 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2183 u108 108),(R Z6794 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2991 u26 26),(R (R Z7662 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4080 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1287 u91 91),Z5998,(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R (R Z2399 u78 78) u102 102),Z7012,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3152 127),Z7839,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4855 u32 32) u96 96),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1765,(R Z6227 u82 82),Z1765,Z1765⟩,⟨(R u49 Z2597 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u14 Z688 14),(R (R Z5281 u20 20) u102 102),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z2002 u40 40),Z6595,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u86 Z2788 86),(R (R Z7429 u44 44) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1044 u22 22),(R Z5790 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2240 u108 108),(R (R Z6843 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z3011 90),(R Z7695 u94 94),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4470 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1366,(R Z6046 u88 88),Z1366,Z1366⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7051 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3196⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4926 u20 20) u32 32) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6370 u88 88),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2658,(R (R (R Z7252 u44 44) u82 82) u108 108),Z2658,Z2658⟩,Z3322⟩,⟨⟨(R u15 Z735 15),(R Z5445 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2076 104),Z6659,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2841 127),(R Z7510 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3829,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5819,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2342,Z6899,Z2342,Z2342⟩,⟨(R Z3068 u91 91),(R (R Z7743 u44 44) u108 108),(R Z3068 u91 91),(R Z3068 u91 91)⟩⟩,⟨⟨Z365,(R (R Z4544 u32 32) u96 96),Z365,Z365⟩,⟨Z1491,Z6138,Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z7133,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R Z3226 u94 94)⟩,⟨⟨(R Z587 u44 44),(R (R Z5007 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1892,(R (R Z6473 u44 44) u108 108),Z1892,Z1892⟩,⟨(R u100 Z2689 100),(R Z7288 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3399⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5601 u32 32) u91 91) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2119,(R (R Z6682 u44 44) u108 108),Z2119,Z2119⟩,⟨Z2886,(R (R (R Z7541 u44 44) u88 88) u108 108),Z2886,Z2886⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3697,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z5718 u32 32) u96 96) u102 102),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2156,Z6742,Z2156,Z2156⟩,⟨(R u113 Z2955 113),(R (R Z7625 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),(R Z5962 u82 82),(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨Z2365,(R (R Z6977 u44 44) u108 108),Z2365,Z2365⟩,⟨(R Z3120 u108 108),(R (R Z7790 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4802 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6203 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),(R Z7184 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 (R u14 Z621 14) 15),(R Z5251 u20 20),(R u15 (R u14 Z621 14) 15),(R u15 (R u14 Z621 14) 15)⟩,⟨Z1942,Z6563,Z1942,Z1942⟩,⟨(R u113 Z2745 113),Z7361,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u91 91),(R (R Z5740 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2187,(R Z6818 u94 94),Z2187,Z2187⟩,⟨Z2997,(R (R Z7678 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u14 Z249 14),(R Z4225 u20 20),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u90 Z1330 90),(R (R Z6010 u44 44) u108 108),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7027 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3163 127),(R (R Z7846 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z489,(R Z4869 u102 102),Z489,Z489⟩,⟨(R Z1787 u36 36),(R (R Z6276 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2621 113),(R Z7230 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u14 Z693 14),(R Z5289 u20 20),(R u14 Z693 14),(R u14 Z693 14)⟩,⟨(R u104 Z2009 104),(R (R Z6610 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2800 u102 102),(R (R Z7479 u44 44) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1051 86),(R Z5797 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2301,(R (R Z6858 u44 44) u108 108),Z2301,Z2301⟩,⟨(R u63 Z3024 63),(R Z7708 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4518 u32 32) u96 96) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1435 90),(R (R Z6081 u44 44) u108 108),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2510 49),Z7067,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3200⟩,⟨⟨(R u15 Z531 15),(R Z4932 u20 20),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7256 u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3326⟩,⟨⟨(R u79 Z744 79),(R (R Z5458 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2086,Z6666,Z2086,Z2086⟩,⟨(R u127 Z2850 127),(R (R Z7516 u88 88) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3589⟩⟩,⟨⟨⟨Z175,Z3847,Z175,Z175⟩,⟨Z1129,Z5843,Z1129,Z1129⟩,⟨Z2347,(R Z6907 u82 82),Z2347,Z2347⟩,⟨Z3086,Z7758,Z3086,Z3086⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4552 u32 32) u96 96),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1497 u94 94),(R (R Z6151 u44 44) u108 108),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2533 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z591 u44 44),(R (R Z5011 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1897,Z6486,Z1897,Z1897⟩,⟨(R u100 Z2693 100),(R Z7293 u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3432⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R (R Z5607 u32 32) u91 91) u96 96),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z2128,(R (R Z6687 u44 44) u108 108),Z2128,Z2128⟩,⟨(R u104 Z2897 104),(R Z7553 u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z791 79),(R (R (R Z5654 u32 32) u96 96) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2135,Z6703,Z2135,Z2135⟩,⟨(R u49 Z2920 49),(R Z7562 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z181,Z3860,Z181,Z181⟩,⟨Z1154,Z5864,Z1154,Z1154⟩,⟨Z2353,Z6922,Z2353,Z2353⟩,⟨(R Z3096 u44 44),Z7763,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4742 u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6163,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z7162,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3238 63)⟩,⟨⟨Z603,Z5050,Z603,Z603⟩,⟨(R Z1919 u102 102),(R Z6518 u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2717 49),(R Z7310 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3451⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z934,(R (R (R Z5723 u32 32) u96 96) u102 102),Z934,Z934⟩,⟨Z2170,(R Z6752 u82 82),Z2170,Z2170⟩,⟨Z2966,(R Z7639 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1257 u26 26),(R Z5976 u88 88),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2375,Z6993,Z2375,Z2375⟩,⟨(R u63 Z3125 63),(R (R Z7810 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4838 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1734 u36 36),(R (R (R Z6214 u44 44) u82 82) u108 108),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2570 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5262 u20 20) u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1947 u40 40),Z6578,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2764,(R (R Z7388 u44 44) u108 108),Z2764,Z2764⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5747 u32 32) u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2229,Z6827,Z2229,Z2229⟩,⟨(R u90 Z3004 90),Z7687,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4326 u32 32) u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z6018,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7032,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3177⟩,⟨⟨(R u90 Z505 90),Z4877,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u100 Z1797 100),(R (R Z6329 u44 44) u108 108),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2633 113),(R (R Z7238 u82 82) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z726 15),(R Z5303 u20 20),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6622,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z2815 63),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3550⟩⟩,⟨⟨⟨Z139,Z3800,Z139,Z139⟩,⟨(R u86 Z1059 86),(R Z5808 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2326,(R (R Z6876 u44 44) u108 108),Z2326,Z2326⟩,⟨(R u63 Z3036 63),(R (R (R Z7724 u44 44) u94 94) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4528 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,Z6110,Z1452,Z1452⟩,⟨(R u49 Z2521 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3211⟩,⟨⟨(R u79 Z556 79),(R (R Z4991 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6426,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2682,(R Z7270 u82 82),Z2682,Z2682⟩,Z3359⟩,⟨⟨(R u79 Z749 79),(R (R Z5463 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2108,(R (R Z6675 u44 44) u108 108),Z2108,Z2108⟩,⟨Z2866,(R (R Z7521 u88 88) u94 94),Z2866,Z2866⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5659 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2143,(R Z6714 u82 82),Z2143,Z2143⟩,⟨(R u49 Z2932 49),(R (R Z7592 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3866,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1171,(R Z5887 u82 82),Z1171,Z1171⟩,⟨(R u14 Z2358 14),(R Z6949 u88 88),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3106,Z7767,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4771 u20 20) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z7166 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z613 u108 108),(R Z5219 u20 20),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1929,Z6548,Z1929,Z1929⟩,⟨(R u113 Z2731 113),(R Z7316 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z950,(R (R Z5730 u32 32) u96 96),Z950,Z950⟩,⟨Z2180,(R Z6760 u82 82),Z2180,Z2180⟩,⟨(R Z2987 u26 26),Z7648,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4006 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1268 90),Z5992,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2395 u102 102),Z6999,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3137 63),(R (R Z7834 u44 44) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4852 u32 32) u96 96),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u100 Z1752 100),(R Z6220 u82 82),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2593 u82 82),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z669 u78 78),(R (R (R Z5266 u20 20) u32 32) u96 96),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1990,Z6586,Z1990,Z1990⟩,⟨(R Z2776 u22 22),(R (R (R Z7406 u44 44) u88 88) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1021 u88 88),(R (R Z5751 u32 32) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2236 u108 108),(R Z6837 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3008,(R (R (R Z7692 u44 44) u94 94) u108 108),Z3008,Z3008⟩⟩,⟨⟨Z300,Z4359,Z300,Z300⟩,⟨Z1356,Z6028,Z1356,Z1356⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7045 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3190⟩,⟨⟨(R u15 Z517 15),Z4894,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u100 Z1801 100),(R Z6350 u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2645,(R (R Z7245 u82 82) u94 94),Z2645,Z2645⟩,Z3318⟩,⟨⟨(R u15 Z731 15),(R Z5310 u20 20),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z6655 u44 44) u108 108),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2834 127),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3559⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3823,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u86 Z1112 86),(R Z5813 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2330,Z6891,Z2330,Z2330⟩,⟨(R u127 Z3050 127),(R Z7728 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,(R (R Z4538 u32 32) u96 96),Z353,Z353⟩,⟨Z1471,(R Z6126 u94 94),Z1471,Z1471⟩,⟨(R u113 Z2526 113),Z7129,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3220⟩,⟨⟨Z576,(R (R Z5004 u32 32) u96 96),Z576,Z576⟩,⟨Z1874,Z6438,Z1874,Z1874⟩,⟨Z2686,(R (R (R Z7285 u44 44) u82 82) u108 108),Z2686,Z2686⟩,Z3393⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5587 u32 32) u91 91) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2113,(R (R Z6679 u44 44) u108 108),Z2113,Z2113⟩,⟨(R Z2883 u40 40),(R Z7529 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5672 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2153,(R Z6731 u82 82),Z2153,Z2153⟩,⟨(R u113 Z2947 113),(R (R Z7618 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R Z1180 u88 88),Z5954,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2362,Z6961,Z2362,Z2362⟩,⟨Z3115,(R (R Z7787 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z426 1),(R Z4781 u20 20),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6196 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z617 u108 108),(R (R Z5244 u20 20) u91 91),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1933,(R (R Z6552 u44 44) u108 108),Z1933,Z1933⟩,⟨(R u113 Z2739 113),(R Z7349 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z965 u91 91),(R (R Z5735 u32 32) u96 96),(R Z965 u91 91),(R Z965 u91 91)⟩,⟨(R Z2184 u108 108),(R Z6796 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2992,Z7663,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4209 u20 20) u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1317 90),Z6006,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2400 u78 78) u102 102),Z7014,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3153 127),(R (R Z7843 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4856 u32 32) u96 96),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1782,(R Z6230 u82 82),Z1782,Z1782⟩,⟨(R u49 Z2598 49),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u14 Z689 14),(R (R Z5283 u20 20) u102 102),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u104 Z2004 104),Z6598,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u86 Z2792 86),Z7430,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1045 u22 22),(R Z5791 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2241,Z6844,Z2241,Z2241⟩,⟨Z3012,(R Z7696 u94 94),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4472 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,Z6062,Z1394,Z1394⟩,⟨(R u104 Z2494 104),Z7058,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3197⟩,⟨⟨(R u15 Z525 15),(R (R Z4928 u20 20) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u100 Z1847 100),(R Z6378 u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2668 u36 36),(R Z7253 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3323⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5455 u32 32) u96 96) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6660,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2846 127),(R Z7511 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3575⟩⟩,⟨⟨⟨Z172,Z3830,Z172,Z172⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z5824,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2343,(R (R Z6903 u82 82) u88 88),Z2343,Z2343⟩,⟨Z3071,Z7745,Z3071,Z3071⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4546 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1494 u94 94),Z6139,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2530 113),Z7135,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R Z3227 u94 94)⟩,⟨⟨(R Z588 u44 44),(R (R Z5008 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1893,(R (R Z6474 u44 44) u108 108),Z1893,Z1893⟩,⟨(R u100 Z2690 100),(R Z7290 u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3417⟩,⟨⟨Z758,(R (R (R Z5604 u32 32) u91 91) u96 96),Z758,Z758⟩,⟨Z2121,(R (R Z6683 u44 44) u108 108),Z2121,Z2121⟩,⟨(R u104 Z2888 104),(R Z7542 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3699,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5719 u32 32) u96 96) u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2162 u44 44),(R (R Z6743 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2956 113),(R (R Z7626 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3880,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u32 32),(R Z5963 u82 82),(R (R (R Z1204 u20 20) u22 22) u32 32),(R (R (R Z1204 u20 20) u22 22) u32 32)⟩,⟨(R u14 Z2366 14),Z6978,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R Z3121 u108 108),(R (R Z7803 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4804 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6204 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 (R u14 Z622 14) 15),(R Z5254 u20 20),(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,⟨Z1943,Z6564,Z1943,Z1943⟩,⟨Z2750,Z7366,Z2750,Z2750⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1004,(R (R Z5743 u32 32) u96 96),Z1004,Z1004⟩,⟨(R Z2188 u108 108),Z6819,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u90 Z2998 90),(R (R Z7679 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z251,(R Z4227 u20 20),Z251,Z251⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z6011 u44 44) u108 108),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7028 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3164 127),(R (R Z7847 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4870 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1788 u36 36),(R Z6294 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2622 113),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u14 Z694 14),(R Z5290 u20 20),(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R u104 Z2010 104),(R (R Z6611 u44 44) u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2806,(R (R Z7480 u44 44) u108 108),Z2806,Z2806⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1052 86),(R Z5798 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2312,(R (R Z6869 u44 44) u108 108),Z2312,Z2312⟩,⟨(R u63 Z3025 63),(R Z7710 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4519 u32 32) u96 96) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1436 90),(R (R Z6082 u44 44) u108 108),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2511 49),(R (R Z7084 u88 88) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3201⟩,⟨⟨(R u79 Z539 79),(R Z4934 u20 20),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u100 Z1854 100),(R Z6386 u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2678,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2678,Z2678⟩,Z3351⟩,⟨⟨(R u79 Z745 79),(R (R Z5459 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2095,Z6667,Z2095,Z2095⟩,⟨(R u127 Z2852 127),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3591⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3848,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1130,Z5846,Z1130,Z1130⟩,⟨Z2348,(R Z6909 u82 82),Z2348,Z2348⟩,⟨(R Z3092 u44 44),(R (R Z7759 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4606 u102 102),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1499,(R (R Z6152 u44 44) u108 108),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z7148,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3233 63)⟩,⟨⟨Z593,(R Z5024 u102 102),Z593,Z593⟩,⟨Z1911,(R Z6498 u94 94),Z1911,Z1911⟩,⟨Z2695,Z7303,Z2695,Z2695⟩,Z3433⟩,⟨⟨(R u15 Z763 15),(R (R Z5619 u91 91) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2130,(R (R Z6688 u44 44) u108 108),Z2130,Z2130⟩,⟨(R u104 Z2899 104),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32526 ok32526)
