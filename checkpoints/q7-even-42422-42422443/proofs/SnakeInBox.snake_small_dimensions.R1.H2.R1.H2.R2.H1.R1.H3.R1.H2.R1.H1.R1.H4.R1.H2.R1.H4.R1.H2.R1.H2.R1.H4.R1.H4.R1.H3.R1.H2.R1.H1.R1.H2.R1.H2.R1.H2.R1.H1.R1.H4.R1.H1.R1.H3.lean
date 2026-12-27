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
private def s18321 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134986279256686608) (lf 57349) (lf 57349)) (node (lf 62125695688721) (lf 882782497342357516) (lf 62125695688721) (lf 62125695688721)) (lf 942187) (lf 17249050865)) (node (node (lf 6198790635083801870468) (lf 1080981569588297814) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11953940565910645915652) (lf 15838576676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16712016101) (lf 3522875)) (node (node (lf 14295441557) (lf 666607518017028104) (lf 14295441557) (lf 14295441557)) (node (lf 1843407) (lf 129755660517446) (lf 1843407) (lf 1843407)) (lf 1990771) (lf 3375481)) (node (node (lf 270353) (lf 1062958370959122502) (lf 270353) (lf 270353)) (lf 51133398278219) (lf 1121531563521933496) (lf 123158389325878))) (node (node (node (lf 7158066364012550996100) (lf 1008889885857595416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16376021140) (lf 129751768203276) (lf 16376021140) (lf 16376021140)) (lf 1990851) (lf 3293449)) (node (node (lf 1155085) (lf 123151745384502) (lf 1155085) (lf 1155085)) (node (lf 15503777927) (lf 107756703416368) (lf 15503777927) (lf 15503777927)) (lf 16846250187) (lf 3342663)) (node (node (lf 31337759301641) (lf 14966423564) (lf 31337759301641) (lf 31337759301641)) (node (lf 120410953392339) (lf 134156257230956) (lf 120410953392339) (lf 120410953392339)) (lf 68727597867093) (lf 92368640958480)) (node (node (lf 1466531) (lf 14967079004) (lf 1466531) (lf 1466531)) (lf 9224371956382669815962) (lf 16846250171) (lf 954876383787122766))) (node (node (node (lf 13221601413) (lf 963865989043896366) (lf 13221601413) (lf 13221601413)) (node (lf 94905178124558541550600218) (lf 129752305074196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15638241477) (lf 3490079)) (node (node (lf 11745222791) (lf 981901273039798348) (lf 11745222791) (lf 11745222791)) (node (lf 99740291233317385855918146) (lf 120958225186866) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 7584211051) (lf 3490135)) (node (node (lf 6107389979) (lf 122610311200804) (lf 6107389979) (lf 6107389979)) (lf 64327135158293) (lf 16980549861) (lf 107213659242520)) (node (node (lf 128104447402121) (lf 76974940848136) (lf 128104447402121) (lf 128104447402121)) (lf 8389369941) (lf 141304224719069) (lf 1135030264486920288))) (node (node (node (lf 7305658333200028598407) (lf 116559507521612) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 17181376672) (lf 1098979471933243428) (lf 17181376672) (lf 17181376672)) (lf 16577781927) (lf 3309867)) (node (node (lf 5570453523) (lf 8265105228598277226574) (lf 5570453523) (lf 5570453523)) (node (lf 51132458688525) (lf 16375513148) (lf 51132458688525) (lf 51132458688525)) (lf 62129856946281) (lf 3342691)) (node (node (lf 221199) (lf 778300) (lf 221199) (lf 221199)) (lf 1098999269653364932) (lf 2039929) (lf 11274911811)) (node (node (lf 1933482) (lf 115457848393736) (lf 1933482) (lf 1933482)) (lf 1843423) (lf 2105567) (lf 9297843639466133225488)))) (node (node (node (node (lf 1106053) (lf 8265105194513416765456) (lf 1106053) (lf 1106053)) (node (lf 11289920815357025861650) (lf 7453367388276404027404) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1892581) (lf 2105593)) (node (node (lf 5033287691) (lf 1135026964140097626) (lf 5033287691) (lf 5033287691)) (node (lf 1630279) (lf 1099008059235991588) (lf 1630279) (lf 1630279)) (lf 9150666052579048063144) (lf 3547567)) (node (node (lf 3691192343) (lf 1004410478170505224) (lf 3691192343) (lf 3691192343)) (node (lf 1974497) (lf 127556905664586) (lf 1974497) (lf 1974497)) (lf 7718199347) (lf 3506553)) (node (node (lf 6509830161) (lf 14966931530) (lf 6509830161) (lf 6509830161)) (lf 104576584825608357357895706) (lf 8389615731) (lf 981891933633462330))) (node (node (node (lf 2483101701) (lf 1008889885857775640) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730989123407757334) (lf 882786895388868628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315726437) (lf 3522833)) (node (node (lf 9731940485) (lf 1135043453861691446) (lf 9731940485) (lf 9731940485)) (node (lf 1908935) (lf 1098986069003108400) (lf 1908935) (lf 1908935)) (lf 62129722662989) (lf 3359055)) (node (node (lf 10330428900450345598984) (lf 14966489108) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 120410953375891) (lf 136905641320661) (lf 878304191582781456)) (node (node (lf 1315106069256880132) (lf 15838576735) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 6241869909) (lf 68727732084845) (lf 1080977173353726030))) (node (node (node (lf 2617319431) (lf 1135002774884286510) (lf 2617319431) (lf 2617319431)) (node (lf 137451504287914) (lf 101158828245028) (lf 137451504287914) (lf 137451504287914)) (lf 1099008067021611204) (lf 3227941)) (node (node (lf 26939175854093) (lf 1008923970718318668) (lf 26939175854093) (lf 26939175854093)) (node (lf 99740291233317385788735498) (lf 111063023042616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7449731119) (lf 3318163)) (node (node (lf 14698111115) (lf 945849386612178986) (lf 14698111115) (lf 14698111115)) (lf 64327135043605) (lf 2023543) (lf 83567984533528)) (node (node (lf 127555698237576) (lf 1062924286098178056) (lf 127555698237576) (lf 127555698237576)) (lf 139103322218715) (lf 1153060609606975708) (lf 756688309945827344))) (node (node (node (lf 1188963496839159814) (lf 131952670539852) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 565315) (lf 990899676335603748) (lf 565315) (lf 565315)) (lf 66528037642343) (lf 3162419)) (node (node (lf 14161191059) (lf 8265123246295321624660) (lf 14161191059) (lf 14161191059)) (node (lf 59928551661581) (lf 115461874925636) (lf 59928551661581) (lf 59928551661581)) (lf 62129722695729) (lf 3342697)) (node (node (lf 1319067) (lf 1004418178778546244) (lf 1319067) (lf 1319067)) (lf 1098999269653250196) (lf 13872528070710259515448) (lf 131954482937968)) (node (node (lf 1933452) (lf 134149546344456) (lf 1933452) (lf 1933452)) (lf 1843297) (lf 2023663) (lf 92368641032208)))) (node (node (node (node (lf 1597573) (lf 837761899868667928) (lf 1597573) (lf 1597573)) (node (lf 133603213598867) (lf 8707745985290935238668) (lf 133603213598867) (lf 133603213598867)) (lf 1876131) (lf 3187075)) (node (node (lf 10403029131) (lf 1117024660258488432) (lf 10403029131) (lf 10403029131)) (node (lf 12027664488512300269574) (lf 120957419880486) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8255266891) (lf 3260741)) (node (node (lf 10268893331) (lf 9127583752) (lf 10268893331) (lf 10268893331)) (node (lf 1728595) (lf 127557442535506) (lf 1728595) (lf 1728595)) (lf 16443662515) (lf 3391869)) (node (node (lf 1319057) (lf 14093639762) (lf 1319057) (lf 1319057)) (lf 138003542139083) (lf 8255135803) (lf 113262784528460))) (node (node (node (lf 4630618117) (lf 8265123213309972791320) (lf 4630618117) (lf 4630618117)) (node (lf 1515673) (lf 9932603412) (lf 1515673) (lf 1515673)) (lf 7852630117) (lf 3424537)) (node (node (lf 5301723147) (lf 9150548933142830039098) (lf 5301723147) (lf 5301723147)) (node (lf 1908873) (lf 14764703792) (lf 1908873) (lf 1908873)) (lf 13429788191944845590604) (lf 3162451)) (node (node (lf 720660063086346376) (lf 122607492284452) (lf 720660063086346376) (lf 720660063086346376)) (lf 8929188018558074372242) (lf 16443662549) (lf 963877532305375248)) (node (node (lf 10847144912192639614982) (lf 1062970465587003455) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 53332555767885) (lf 68726792364093) (lf 1080981571400237142))) (node (node (node (lf 10134560903) (lf 123156577386550) (lf 10134560903) (lf 10134560903)) (node (lf 8389107771) (lf 120952453464100) (lf 8389107771) (lf 8389107771)) (lf 6912794663) (lf 3162407)) (node (node (lf 9731956877) (lf 1080987063388209228) (lf 9731956877) (lf 9731956877)) (node (lf 981897982089117834) (lf 129754720993336) (lf 981897982089117834) (lf 981897982089117834)) (lf 16175194287) (lf 3473761)) (node (node (lf 6241296397) (lf 1826864) (lf 6241296397) (lf 6241296397)) (lf 121510330785941) (lf 7986798679) (lf 1008913529116033048)) (node (node (lf 11745452171) (lf 7453313342881852227592) (lf 11745452171) (lf 11745452171)) (lf 123160135155924) (lf 1056887) (lf 684626313297985552))) (node (node (node (lf 11342520455) (lf 1080977171541786702) (lf 11342520455) (lf 11342520455)) (node (lf 1614019) (lf 13288128548) (lf 1614019) (lf 1614019)) (lf 1621361844068098148) (lf 3326259)) (node (node (lf 14161240211) (lf 8855446081551400173658) (lf 14161240211) (lf 14161240211)) (node (lf 12322920488879339945998) (lf 134153572876356) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 132507192107241) (lf 3441009)) (node (node (lf 1269911) (lf 990899676537126980) (lf 1269911) (lf 1269911)) (lf 118211661586583) (lf 136905775554793) (lf 136352529449080)) (node (node (lf 91277957943850287122137102) (lf 76969035464716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 12987084341976450695200) (lf 2105473) (lf 981877087407915024)))) (node (node (node (node (lf 1204363) (lf 1080956279747117080) (lf 1204363) (lf 1204363)) (node (lf 16443138197) (lf 8707773006888699510796) (lf 16443138197) (lf 16443138197)) (lf 1892515) (lf 3293443)) (node (node (lf 13624270987) (lf 1008901980485681198) (lf 13624270987) (lf 13624270987)) (node (lf 15503843527) (lf 127554758180906) (lf 15503843527) (lf 15503843527)) (lf 15906726091) (lf 3211591)) (node (node (lf 14429642887) (lf 1099000913752653832) (lf 14429642887) (lf 14429642887)) (node (lf 102157552558725185994768402) (lf 129757136912476) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16846315699) (lf 3359103)) (node (node (lf 352291) (lf 1044950569250971730) (lf 352291) (lf 352291)) (lf 9224371956933029675210) (lf 16980598971) (lf 123158389325900))) (node (node (node (lf 9463472261) (lf 95668786348078) (lf 9463472261) (lf 9463472261)) (node (lf 16711622809) (lf 111060607123476) (lf 16711622809) (lf 16711622809)) (lf 7852564517) (lf 3490077)) (node (node (lf 9731956871) (lf 963883575726948428) (lf 9731956871) (lf 9731956871)) (node (lf 58829174317131) (lf 1099008059235991600) (lf 58829174317131) (lf 58829174317131)) (lf 16980517101) (lf 3342675)) (node (node (lf 828750302635262088) (lf 122609103093796) (lf 828750302635262088) (lf 828750302635262088)) (lf 51132995625029) (lf 136905641205973) (lf 1116999919636250640)) (node (node (lf 8486285992611741450374) (lf 5460866824533992112136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6510321741) (lf 139105067245805) (lf 1117012567442522202))) (node (node (node (lf 13355835527) (lf 102265856294970) (lf 13355835527) (lf 13355835527)) (node (lf 516143) (lf 882806686598234148) (lf 516143) (lf 516143)) (lf 15638257831) (lf 3309863)) (node (node (lf 720655664502898824) (lf 1135039055815114828) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 51132458688581) (lf 1044942872669356092) (lf 51132458688581) (lf 51132458688581)) (lf 16040911023) (lf 3162467)) (node (node (lf 10478164998020239933452) (lf 882806688410271800) (lf 10478164998020239933452) (lf 10478164998020239933452)) (lf 134705007206597) (lf 16712130775) (lf 11274731555)) (node (node (lf 102816082649227) (lf 107761266884616) (lf 102816082649227) (lf 102816082649227)) (lf 794719) (lf 115457138689183988937637950) (lf 8043465042451602014224))) (node (node (node (lf 11342520453) (lf 1080980470076670036) (lf 11342520453) (lf 11342520453)) (node (lf 1613893) (lf 1044946171204288548) (lf 1613893) (lf 1613893)) (lf 136904835915945) (lf 3522871)) (node (node (lf 46730922074131) (lf 9298240000213807661152) (lf 46730922074131) (lf 46730922074131)) (node (lf 13893197967) (lf 111063962566726) (lf 13893197967) (lf 13893197967)) (lf 16175177961) (lf 3539313)) (node (node (lf 1826959) (lf 1099000917779185732) (lf 1826959) (lf 1826959)) (lf 1108007568553951382) (lf 141303956283577) (lf 1008913530592428078)) (node (node (lf 96218677297294) (lf 945832893064970252) (lf 96218677297294) (lf 96218677297294)) (lf 1153045214564941984) (lf 8658034801) (lf 1134999474738790416))))) (node (node (node (node (node (lf 90117) (lf 7896134284241535614992) (lf 90117) (lf 90117)) (node (lf 167133284016174) (lf 9395634188) (lf 167133284016174) (lf 167133284016174)) (lf 942147) (lf 17249050849)) (node (node (lf 1138699) (lf 1135024765116842070) (lf 1138699) (lf 1138699)) (node (lf 97926681115943859833552900) (lf 16375513124) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16712081641) (lf 3178813)) (node (node (lf 14295408773) (lf 74773166325768) (lf 14295408773) (lf 14295408773)) (node (lf 1974479) (lf 134153707094086) (lf 1974479) (lf 1974479)) (lf 7852679251) (lf 3408249)) (node (node (lf 794657) (lf 945866978798223434) (lf 794657) (lf 794657)) (lf 67626206978123) (lf 1153058410315186360) (lf 138551552344118))) (node (node (node (lf 1089541) (lf 837753098675372056) (lf 1089541) (lf 1089541)) (node (lf 16376070292) (lf 134149814779916) (lf 16376070292) (lf 16376070292)) (lf 1597603) (lf 3326217)) (node (node (lf 5167521805) (lf 131948912148534) (lf 5167521805) (lf 5167521805)) (node (lf 127008023109831) (lf 491568) (lf 127008023109831) (lf 127008023109831)) (lf 16846250155) (lf 3162443)) (node (node (lf 18143619751945) (lf 81370236190740) (lf 18143619751945) (lf 18143619751945)) (lf 118211795902611) (lf 13724918087124272316500) (lf 107213659176976)) (node (node (lf 160531180961796) (lf 15570108479) (lf 160531180961796) (lf 160531180961796)) (lf 1810525) (lf 16846119099) (lf 963883583041880142))) (node (node (node (lf 13221666949) (lf 1008901985317683246) (lf 13221666949) (lf 13221666949)) (node (lf 102816351084699) (lf 134150351650836) (lf 102816351084699) (lf 102816351084699)) (lf 16443613413) (lf 3522847)) (node (node (lf 13892706439) (lf 1008922871206674508) (lf 13892706439) (lf 13892706439)) (node (lf 99739700883462732043010058) (lf 12348522552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7584211047) (lf 3359067)) (node (node (lf 12550627475) (lf 134155384815652) (lf 12550627475) (lf 12550627475)) (lf 64327672045637) (lf 16980549845) (lf 107212584697880)) (node (node (lf 101166412513416) (lf 666607514057605128) (lf 101166412513416) (lf 101166412513416)) (lf 8389369933) (lf 141304224653533) (lf 1117024662070427760))) (node (node (node (lf 1122313) (lf 117659019165772) (lf 1122313) (lf 1122313)) (node (lf 2097312) (lf 491556) (lf 2097312) (lf 2097312)) (lf 15503777959) (lf 3359023)) (node (node (lf 10134659219) (lf 8265123242996786741326) (lf 10134659219) (lf 10134659219)) (node (lf 59928551710733) (lf 108864805060676) (lf 59928551710733) (lf 59928551710733)) (lf 62129856946225) (lf 3178857)) (node (node (lf 778267) (lf 909834883244310596) (lf 778267) (lf 778267)) (lf 990909030104334484) (lf 70926621122665) (lf 13087604812)) (node (node (lf 15839084684) (lf 120955406614536) (lf 15839084684) (lf 15839084684)) (lf 1827035) (lf 2056439) (lf 783718703803252752)))) (node (node (node (node (lf 1138821) (lf 8265123208911926280208) (lf 1138821) (lf 1138821)) (node (lf 12550824083) (lf 107761535320076) (lf 12550824083) (lf 12550824083)) (lf 1925349) (lf 2105585)) (node (node (lf 5033385995) (lf 1080987067146436704) (lf 5033385995) (lf 5033385995)) (node (lf 47834057990151) (lf 11140464678) (lf 47834057990151) (lf 47834057990151)) (lf 1925227) (lf 3178821)) (node (node (lf 5838675991) (lf 891787499385962504) (lf 5838675991) (lf 5838675991)) (node (lf 1843345) (lf 129755928952906) (lf 1843345) (lf 1843345)) (lf 16577896691) (lf 3187075)) (node (node (lf 10805780625) (lf 1004423676739420234) (lf 10805780625) (lf 10805780625)) (lf 121510733439179) (lf 8389615723) (lf 1008913531397734458))) (node (node (node (lf 4630585349) (lf 1080947480969445400) (lf 4630585349) (lf 4630585349)) (node (lf 1515577) (lf 909808493555744788) (lf 1515577) (lf 1515577)) (lf 7852597349) (lf 3277077)) (node (node (lf 79174300680324) (lf 927843783054819386) (lf 79174300680324) (lf 79174300680324)) (node (lf 1630345) (lf 13288128560) (lf 1630345) (lf 1630345)) (lf 68727060930637) (lf 3408207)) (node (node (lf 84122774184073) (lf 990873288258060308) (lf 84122774184073) (lf 84122774184073)) (lf 133605361344659) (lf 16712114419) (lf 79169938022416)) (node (node (lf 1315106069256880132) (lf 15839518828) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 68725718605901) (lf 68727732019261) (lf 1117005970372755534))) (node (node (node (lf 4764803079) (lf 102265856147510) (lf 4764803079) (lf 4764803079)) (node (lf 137451504287898) (lf 107756703318052) (lf 137451504287898) (lf 137451504287898)) (lf 1892455) (lf 3260709)) (node (node (lf 26939175837705) (lf 1008926169741606988) (lf 26939175837705) (lf 26939175837705)) (node (lf 129207314800843) (lf 115461069619256) (lf 129207314800843) (lf 129207314800843)) (lf 16175194347) (lf 3375457)) (node (node (lf 14698373275) (lf 11409285162) (lf 14698373275) (lf 14698373275)) (lf 12544308438262509879316) (lf 8121147479) (lf 927848735823216664)) (node (node (lf 1400875) (lf 828737101985349640) (lf 1400875) (lf 1400875)) (lf 139103053766869) (lf 1153060609606910172) (lf 6420151563962208682000))) (node (node (node (lf 1188963496839159812) (lf 136350717116492) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 581699) (lf 1044942872669356068) (lf 581699) (lf 581699)) (lf 66528037642341) (lf 3195187)) (node (node (lf 12013723795) (lf 9298167936022699835476) (lf 12013723795) (lf 12013723795)) (node (lf 59929625468941) (lf 120959433146436) (lf 59929625468941) (lf 59929625468941)) (lf 13577380161132323242088) (lf 3244397)) (node (node (lf 1319063) (lf 13153894463) (lf 1319063) (lf 1319063)) (lf 1761367) (lf 13872496543863466164280) (lf 136350717116451)) (node (node (lf 1433647) (lf 666609713080860684) (lf 1433647) (lf 1433647)) (lf 1585337444088922204) (lf 2023647) (lf 927833891879370768)))) (node (node (node (node (lf 1138823) (lf 92369177903128) (lf 1138823) (lf 1138823)) (node (lf 1089973376418857106) (lf 108861046964236) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1925351) (lf 3219847)) (node (node (lf 11476770955) (lf 1135039058768003184) (lf 11476770955) (lf 11476770955)) (node (lf 12027736546106338197510) (lf 127554489745446) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7181262891) (lf 3293509)) (node (node (lf 10268893319) (lf 14966390792) (lf 10268893319) (lf 10268893319)) (node (lf 63227757764691) (lf 129756465823826) (lf 63227757764691) (lf 63227757764691)) (lf 16577880275) (lf 3416479)) (node (node (lf 1843361) (lf 14966997074) (lf 1843361) (lf 1843361)) (lf 121510733373595) (lf 16980599027) (lf 116561319460940))) (node (node (node (lf 2483200005) (lf 8855446045267516456984) (lf 2483200005) (lf 2483200005)) (node (lf 2039993) (lf 107762072190996) (lf 2039993) (lf 2039993)) (lf 7315693637) (lf 3490073)) (node (node (lf 5301723143) (lf 8855446063959214129210) (lf 5301723143) (lf 5301723143)) (node (lf 127556637982856) (lf 15570108464) (lf 127556637982856) (lf 127556637982856)) (lf 16175177963) (lf 3195219)) (node (node (lf 828750302635278484) (lf 107758515421220) (lf 828750302635278484) (lf 828750302635278484)) (lf 8929206032956583854226) (lf 139104933028069) (lf 981891930814890000)) (node (node (lf 127005338443943) (lf 1062970465587028060) (lf 127005338443943) (lf 127005338443943)) (lf 68725987057749) (lf 114852675792889672658288700) (lf 1135024766928781398))) (node (node (node (lf 11208302727) (lf 131952670539830) (lf 11208302727) (lf 11208302727)) (node (lf 173731159187514) (lf 134148203610148) (lf 173731159187514) (lf 173731159187514)) (lf 16040927463) (lf 3211559)) (node (node (lf 9731956873) (lf 1117015860944044108) (lf 9731956873) (lf 9731956873)) (node (lf 1053955576127045770) (lf 134152767569976) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16040943823) (lf 3490145)) (node (node (lf 6241624077) (lf 120952655151152) (lf 6241624077) (lf 6241624077)) (lf 134704470319301) (lf 7986667575) (lf 1080971123154092056)) (node (node (lf 15772016811) (lf 101164197019656) (lf 15772016811) (lf 15772016811)) (lf 138553499295962) (lf 1056863) (lf 7600743184681767469072))) (node (node (node (lf 9731907717) (lf 1117005968560816206) (lf 9731907717) (lf 9731907717)) (node (lf 1630403) (lf 945866977925742628) (lf 1630403) (lf 1630403)) (lf 136905372803303) (lf 3359031)) (node (node (lf 14161436819) (lf 9150593986731289870426) (lf 14161436819) (lf 14161436819)) (node (lf 12322920488879339913230) (lf 8707854102468317904964) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16175194349) (lf 3457393)) (node (node (lf 1269903) (lf 1044942872669577284) (lf 1269903) (lf 1269903)) (lf 135804116066455) (lf 136905775554745) (lf 138551552704636)) (node (node (lf 91277957943849737030778894) (lf 801717702841630732) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1585337444088922144) (lf 8658067577) (lf 1008898685172187152)))) (node (node (node (node (lf 1335435) (lf 1116985076766146584) (lf 1335435) (lf 1335435)) (node (lf 16443187349) (lf 115458116829196) (lf 16443187349) (lf 16443187349)) (lf 1990891) (lf 3318163)) (node (node (lf 11476885643) (lf 1116988373153185838) (lf 11476885643) (lf 11476885643)) (node (lf 13893165191) (lf 11945787440) (lf 13893165191) (lf 13893165191)) (lf 15906726059) (lf 3227975)) (node (node (lf 963853893275631750) (lf 122604942032908) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 102158438002440724053245970) (lf 134155183489116) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16309182643) (lf 3383707)) (node (node (lf 417827) (lf 1062964968028889170) (lf 417827) (lf 417827)) (lf 8191345281055680184474) (lf 16846315739) (lf 131954482479180))) (node (node (node (lf 10000343173) (lf 837765199477293102) (lf 10000343173) (lf 10000343173)) (node (lf 1531963) (lf 115458653700116) (lf 1531963) (lf 1531963)) (lf 6778560549) (lf 3522845)) (node (node (lf 11745239183) (lf 981897974504865868) (lf 11745239183) (lf 11745239183)) (node (lf 43435877294091) (lf 101167015591986) (lf 43435877294091) (lf 43435877294091)) (lf 16980484325) (lf 3391829)) (node (node (lf 1269787) (lf 122609640030244) (lf 1269787) (lf 1269787)) (lf 51132995624981) (lf 16712114405) (lf 1135014318145765392)) (node (node (lf 1035920284480454790) (lf 630578717038575624) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8389402717) (lf 139105067245789) (lf 1135026965952036954))) (node (node (node (lf 11208417415) (lf 1008908582387449914) (lf 11208417415) (lf 11208417415)) (node (lf 17248493729) (lf 909828284765110308) (lf 17248493729) (lf 17248493729)) (lf 16040911047) (lf 3162411)) (node (node (lf 1204243) (lf 1135043453861691468) (lf 1204243) (lf 1204243)) (node (lf 59928551710789) (lf 13556596796) (lf 59928551710789) (lf 59928551710789)) (lf 16040714415) (lf 3195235)) (node (node (lf 10478164998020239884300) (lf 12348809272) (lf 10478164998020239884300) (lf 10478164998020239884300)) (lf 121510330671253) (lf 16577880279) (lf 11274838070)) (node (node (lf 8633913991695749628042) (lf 8707745983091911983112) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 778331) (lf 2105595) (lf 8264825971336519286800))) (node (node (node (lf 10268844169) (lf 1117009267095699540) (lf 10268844169) (lf 10268844169)) (node (lf 11953940565911115702338) (lf 14093533220) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 15638257833) (lf 3359035)) (node (node (lf 5704458261) (lf 9298276029010826690656) (lf 5704458261) (lf 5704458261)) (node (lf 16040714439) (lf 115462009143366) (lf 16040714439) (lf 16040714439)) (lf 17248952557) (lf 3277173)) (node (node (lf 999887088542466190) (lf 13288333382) (lf 999887088542466190) (lf 999887088542466190)) (lf 1108007568553853078) (lf 136905641238713) (lf 1116999921649516590)) (node (node (lf 130853629149350) (lf 9395535884) (lf 130853629149350) (lf 130853629149350)) (lf 942181) (lf 8658034785) (lf 79169937915920))))) (node (node (node (node (node (lf 155659) (lf 8265069165716397735952) (lf 155659) (lf 155659)) (node (lf 1466419) (lf 101164465455116) (lf 1466419) (lf 1466419)) (lf 942115) (lf 2105597)) (node (node (lf 2885787659) (lf 1008926174573494362) (lf 2885787659) (lf 2885787659)) (node (lf 14295801989) (lf 1062977062656868388) (lf 14295801989) (lf 14295801989)) (lf 16175145129) (lf 3277117)) (node (node (lf 954846693886673028) (lf 122604673597448) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1695889) (lf 115462277578826) (lf 1695889) (lf 1695889)) (lf 7852679219) (lf 3424633)) (node (node (lf 2214797329) (lf 1004418179181199434) (lf 2214797329) (lf 2214797329)) (lf 51133398212635) (lf 1153058410180968632) (lf 107214866579514))) (node (node (node (lf 872488965) (lf 8855274908481676066840) (lf 872488965) (lf 872488965)) (node (lf 31339772796967) (lf 8707854071681992327180) (lf 31339772796967) (lf 31339772796967)) (lf 8929278100447367282850) (lf 3326221)) (node (node (lf 9887797105876965343236) (lf 1008919572671742006) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8486466157489704943750) (lf 13153894448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15772246187) (lf 3244363)) (node (node (lf 31337759285257) (lf 909808494965243924) (lf 31337759285257) (lf 31337759285257)) (lf 120410819158163) (lf 13724936101522781798484) (lf 878297594512916496)) (node (node (lf 160535408844834) (lf 15570108511) (lf 160535408844834) (lf 160535408844834)) (lf 53332555817037) (lf 9298289549712696230074) (lf 1008919577168183374))) (node (node (node (lf 882786900221427845) (lf 1080959579355742254) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 138001260109995) (lf 11140382756) (lf 138001260109995) (lf 138001260109995)) (lf 15906676933) (lf 3178789)) (node (node (lf 13892968591) (lf 1135023662652096588) (lf 13892968591) (lf 13892968591)) (node (lf 99740291179273090748661770) (lf 107764488110136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584211023) (lf 3391835)) (node (node (lf 14698111123) (lf 14966636582) (lf 14698111123) (lf 14698111123)) (lf 51132995510293) (lf 16443547861) (lf 878304192119652376)) (node (node (lf 127555698237606) (lf 81372987424776) (lf 127555698237606) (lf 127555698237606)) (lf 105181121531399715726983244) (lf 139104664527069) (lf 1135039060579942512))) (node (node (node (lf 1188959098322862084) (lf 119858042454092) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 17181376672) (lf 909834881834975268) (lf 17181376672) (lf 17181376672)) (lf 9076870068535266164902) (lf 3506479)) (node (node (lf 10403094675) (lf 9150593980134220103758) (lf 10403094675) (lf 10403094675)) (node (lf 59929625468997) (lf 111063828348996) (lf 59929625468997) (lf 59929625468997)) (lf 62129856913457) (lf 3211625)) (node (node (lf 778263) (lf 1004413780731969604) (lf 778263) (lf 778263)) (lf 1098999269653364884) (lf 66528306077753) (lf 123156577935456)) (node (node (lf 15839084684) (lf 127552476479496) (lf 15839084684) (lf 15839084684)) (lf 1827031) (lf 2056431) (lf 92368640851984)))) (node (node (node (node (lf 1204357) (lf 783718704340123672) (lf 1204357) (lf 1204357)) (node (lf 16308986035) (lf 8117450174931155845132) (lf 16308986035) (lf 16308986035)) (lf 1990885) (lf 2105569)) (node (node (lf 5033517067) (lf 1117015864165466208) (lf 5033517067) (lf 5033517067)) (node (lf 56630687883271) (lf 101166210285606) (lf 56630687883271) (lf 56630687883271)) (lf 7315742795) (lf 3195205)) (node (node (lf 3691175955) (lf 945830694914506760) (lf 3691175955) (lf 3691175955)) (node (lf 1974417) (lf 134153975529546) (lf 1974417) (lf 1974417)) (lf 16846332147) (lf 3219847)) (node (node (lf 1319065) (lf 1062960569982378058) (lf 1319065) (lf 1319065)) (lf 138003542139091) (lf 8389615707) (lf 1080971125435793466))) (node (node (node (lf 1409392645) (lf 1134990677303197720) (lf 1409392645) (lf 1409392645)) (node (lf 66524279136281) (lf 9932505108) (lf 66524279136281) (lf 66524279136281)) (lf 7047258181) (lf 3293461)) (node (node (lf 3154255887) (lf 1008908577555447866) (lf 3154255887) (lf 3154255887)) (node (lf 1908933) (lf 13556596784) (lf 1908933) (lf 1908933)) (lf 13429788193594314408036) (lf 3457359)) (node (node (lf 88520954912905) (lf 1062930883168428052) (lf 88520954912905) (lf 88520954912905)) (lf 8929206034056162730178) (lf 139104664576213) (lf 107212048007184)) (node (node (lf 1368103) (lf 16375513183) (lf 1368103) (lf 1368103)) (lf 6241869901) (lf 68727329366109) (lf 1135020368882270286))) (node (node (node (lf 4765048839) (lf 11274911798) (lf 4765048839) (lf 4765048839)) (node (lf 137451504222362) (lf 111055640854564) (lf 137451504222362) (lf 137451504222362)) (lf 7047274567) (lf 3309861)) (node (node (lf 10035244966473436872716) (lf 1117012562409111628) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 120410416439435) (lf 120958627840056) (lf 120410416439435) (lf 120410416439435)) (lf 16175194343) (lf 3408225)) (node (node (lf 6241394701) (lf 14966669354) (lf 6241394701) (lf 6241394701)) (lf 121510330785989) (lf 8121147447) (lf 963859940656201752)) (node (node (lf 10994736881380117200906) (lf 9127198728) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 139103322218709) (lf 1139548161054703836) (lf 684626311821590544))) (node (node (node (lf 84122371432583) (lf 138549740404812) (lf 84122371432583) (lf 84122371432583)) (node (lf 614467) (lf 1062957271447273508) (lf 614467) (lf 614467)) (lf 1621357445551800420) (lf 3227955)) (node (node (lf 14161207443) (lf 8265123247394833252438) (lf 14161207443) (lf 14161207443)) (node (lf 1695823) (lf 127556503011396) (lf 1695823) (lf 1695823)) (lf 13577380161132323242032) (lf 3285391)) (node (node (lf 1319055) (lf 13154115652) (lf 1319055) (lf 1319055)) (lf 12618104422856248672278) (lf 13872528070710259417144) (lf 136350717468792)) (node (node (lf 26941189349415) (lf 666609713886167052) (lf 26941189349415) (lf 26941189349415)) (lf 1585320401457348640) (lf 1958111) (lf 954855489643642896)))) (node (node (node (node (lf 1204359) (lf 927833892416241688) (lf 1204359) (lf 1204359)) (node (lf 12416606357) (lf 111060070252556) (lf 12416606357) (lf 12416606357)) (lf 1990887) (lf 3252619)) (node (node (lf 13624254603) (lf 1135043456814514296) (lf 13624254603) (lf 13624254603)) (node (lf 12027736550504384708614) (lf 101166478721066) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040960235) (lf 3342661)) (node (node (lf 14429659287) (lf 990866691188293640) (lf 14429659287) (lf 14429659287)) (node (lf 50033618214931) (lf 134154512400466) (lf 50033618214931) (lf 50033618214931)) (lf 16577880243) (lf 3441021)) (node (node (lf 303139) (lf 990907373118521426) (lf 303139) (lf 303139)) (lf 138003407855819) (lf 16980599019) (lf 117660831105100))) (node (node (node (lf 4630683653) (lf 9298167903037351002136) (lf 4630683653) (lf 4630683653)) (node (lf 12416524441) (lf 8560172037099036901396) (lf 12416524441) (lf 12416524441)) (lf 7315693605) (lf 3375389)) (node (node (lf 5301985295) (lf 9150666026733141884986) (lf 5301985295) (lf 5301985295)) (node (lf 1663051) (lf 15838576688) (lf 1663051) (lf 1663051)) (lf 16980484331) (lf 3277139)) (node (node (lf 828746454143238280) (lf 122608700391460) (lf 828746454143238280) (lf 828746454143238280)) (lf 8929206034056095482002) (lf 139104933028053) (lf 1008913528579162128)) (node (node (lf 783718705347707014) (lf 1099000919389798492) (lf 783718705347707014) (lf 783718705347707014)) (lf 6510321749) (lf 114852675792889672121417788) (lf 1008926176385433690))) (node (node (node (lf 13355786375) (lf 136350717116470) (lf 13355786375) (lf 13355786375)) (node (lf 516155) (lf 909824986230177828) (lf 516155) (lf 516155)) (lf 16577798375) (lf 3227943)) (node (node (lf 9731940489) (lf 1135030259721961548) (lf 9731940489) (lf 9731940489)) (node (lf 1053962173196812426) (lf 9003074058645175894072) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16040943791) (lf 3514795)) (node (node (lf 10478164982626674442252) (lf 11946156082) (lf 10478164982626674442252) (lf 10478164982626674442252)) (lf 117112149942421) (lf 16712130803) (lf 1135014318682636312)) (node (node (lf 12550758539) (lf 8707691939896383438856) (lf 12550758539) (lf 12550758539)) (lf 138553499295956) (lf 1007711) (lf 7822104113566684741648))) (node (node (node (lf 92919001325701) (lf 981901278274338900) (lf 92919001325701) (lf 92919001325701)) (node (lf 1663171) (lf 13556596772) (lf 1663171) (lf 1663171)) (lf 16175145191) (lf 3424567)) (node (node (lf 7748434236364146507923) (lf 9298167939321234718810) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13893198023) (lf 9003056050843736145988) (lf 13893198023) (lf 13893198023)) (lf 16175194345) (lf 3482023)) (node (node (lf 1237135) (lf 1062957271447494724) (lf 1237135) (lf 1237135)) (lf 1108007568553951430) (lf 136905775456441) (lf 107214061273134)) (node (node (lf 96218744414351) (lf 882782497342259212) (lf 96218744414351) (lf 96218744414351)) (lf 17248821469) (lf 8658067569) (lf 1080956279210246160)))) (node (node (node (node (lf 1597579) (lf 1134999475275661336) (lf 1597579) (lf 1597579)) (node (lf 12349489300) (lf 120955675049996) (lf 12349489300) (lf 12349489300)) (lf 1925315) (lf 3178761)) (node (node (lf 13624369291) (lf 1116994970222805046) (lf 13624369291) (lf 13624369291)) (node (lf 15503909063) (lf 891813885987192880) (lf 15503909063) (lf 15503909063)) (lf 16040943819) (lf 3260743)) (node (node (lf 1253401) (lf 1004410478438940684) (lf 1253401) (lf 1253401)) (node (lf 102158438020455122562727954) (lf 129757942218856) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 9224480056519836713138) (lf 3441023)) (node (node (lf 1368227) (lf 1099000918718709842) (lf 1368227) (lf 1368227)) (lf 9224371956933029675162) (lf 16846315707) (lf 136352529055820))) (node (node (node (lf 13221568645) (lf 95668786528302) (lf 13221568645) (lf 13221568645)) (node (lf 33539064487979) (lf 120956211920916) (lf 33539064487979) (lf 33539064487979)) (lf 15906709733) (lf 3359007)) (node (node (lf 11745222795) (lf 1008919572671742028) (lf 11745222795) (lf 11745222795)) (node (lf 50032947060747) (lf 7748515314347014651954) (lf 50032947060747) (lf 50032947060747)) (lf 1135039063399416036) (lf 3359063)) (node (node (lf 483355) (lf 778276) (lf 483355) (lf 483355)) (lf 64327135158341) (lf 16712114389) (lf 92369177567256)) (node (node (lf 1035923583015338118) (lf 6789032397843495747592) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 68725718556749) (lf 139105067180253) (lf 1080987068958376032))) (node (node (node (lf 13355901063) (lf 1080966176425508922) (lf 13355901063) (lf 13355901063)) (node (lf 1507488) (lf 12348489764) (lf 1507488) (lf 1507488)) (lf 16040911015) (lf 3244331)) (node (node (lf 3422724115) (lf 8265096221399022469198) (lf 3422724115) (lf 3422724115)) (node (lf 42336231399437) (lf 14093533244) (lf 42336231399437) (lf 42336231399437)) (lf 8855513644349823500462) (lf 3228003)) (node (node (lf 778273) (lf 14966784056) (lf 778273) (lf 778273)) (lf 134705007206549) (lf 16577781975) (lf 13087604790)) (node (node (lf 15906201741) (lf 108860778528776) (lf 15906201741) (lf 15906201741)) (lf 778327) (lf 2105591) (lf 8855121781696298680336))) (node (node (node (lf 11342585993) (lf 1135023665605214292) (lf 11342585993) (lf 11342585993)) (node (lf 11953868503918561476612) (lf 14764703780) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 136905372803301) (lf 3440955)) (node (node (lf 10182981044251920580612) (lf 9298276037806919712880) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13893165199) (lf 120959567364166) (lf 13893165199) (lf 13893165199)) (lf 17248952553) (lf 3342709)) (node (node (lf 1318945) (lf 14966898758) (lf 1318945) (lf 1318945)) (lf 9076798001593970114710) (lf 141303956185273) (lf 107214866432054)) (node (node (lf 130853629149326) (lf 990868890009763852) (lf 130853629149326) (lf 130853629149326)) (lf 876647) (lf 8657969249) (lf 1008885487811264528))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8265096187314162008080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289920813158002606098) (lf 9395732492) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 106994141370981130044981282) (lf 17249018097)) (node (node (lf 5033271307) (lf 1117012565630582874) (lf 5033271307) (lf 5033271307)) (node (lf 1026937276495052932) (lf 1099005860212703268) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712016041) (lf 3350935)) (node (node (lf 1237015) (lf 122604673695752) (lf 1237015) (lf 1237015)) (node (lf 16175079631) (lf 120959835799626) (lf 16175079631) (lf 16175079631)) (lf 8255332435) (lf 3449251)) (node (node (lf 6509830169) (lf 13556768842) (lf 6509830169) (lf 6509830169)) (lf 67626072694859) (lf 2056315) (lf 927848738104918074))) (node (node (node (lf 1409359877) (lf 981868287690899480) (lf 1409359877) (lf 1409359877)) (node (lf 93696104730989123407855638) (lf 9932406804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1876069) (lf 3457297)) (node (node (lf 9731940491) (lf 1080987063388209206) (lf 9731940491) (lf 9731940491)) (node (lf 1630405) (lf 990899676335603760) (lf 1630405) (lf 1630405)) (lf 1941613) (lf 3293515)) (node (node (lf 10330428900450345598996) (lf 9932890132) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 133605361377491) (lf 139104933028083) (lf 107212047826960)) (node (node (lf 1315106069256880132) (lf 15571083368) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 6510321755) (lf 2072701) (lf 1008919579315667022))) (node (node (node (lf 1105927) (lf 1116988376374771758) (lf 1105927) (lf 1105927)) (node (lf 102816283967642) (lf 11408850980) (lf 102816283967642) (lf 102816283967642)) (lf 16443547845) (lf 3195173)) (node (node (lf 1187857) (lf 981902372551442508) (lf 1187857) (lf 1187857)) (node (lf 99740291233316286277107722) (lf 108863999754296) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7584210991) (lf 3277149)) (node (node (lf 12550627467) (lf 1004410480452206634) (lf 12550627467) (lf 12550627467)) (lf 64327672045589) (lf 9298276040563618513108) (lf 83567984271384)) (node (node (lf 1044936279962468488) (lf 9127100424) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 123709890978005) (lf 1153060609606975724) (lf 1135043458626453624))) (node (node (node (lf 1188963496369373188) (lf 123156577386572) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1597507) (lf 13153894436) (lf 1597507) (lf 1597507)) (lf 1908841) (lf 3211569)) (node (node (lf 12013707411) (lf 9298167932724164952142) (lf 12013707411) (lf 12013707411)) (node (lf 51132458639373) (lf 8560199085085080240196) (lf 51132458639373) (lf 51132458639373)) (lf 70926084186217) (lf 3309929)) (node (node (lf 86441664369572614215221262) (lf 945863680263340100) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1098995421161226388) (lf 13872528070710259515496) (lf 123158389915744)) (node (node (lf 15839084684) (lf 129751499767816) (lf 15839084684) (lf 15839084684)) (lf 1827023) (lf 2056415) (lf 837761899331797008)))) (node (node (node (node (lf 1335429) (lf 92369177722904) (lf 1335429) (lf 1335429)) (node (lf 16308920467) (lf 8560172032700990390284) (lf 16308920467) (lf 16308920467)) (lf 1876163) (lf 3162371)) (node (node (lf 9597722763) (lf 1135030262674980960) (lf 9597722763) (lf 9597722763)) (node (lf 12027736550504854511682) (lf 11140562982) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7315742763) (lf 3227973)) (node (node (lf 5838921751) (lf 1004418174752014344) (lf 5838921751) (lf 5838921751)) (node (lf 131956429406352) (lf 120960372670546) (lf 131956429406352) (lf 131956429406352)) (lf 16443662547) (lf 3375485)) (node (node (lf 15100813465) (lf 1062972121162809418) (lf 15100813465) (lf 15100813465)) (lf 121510733439131) (lf 8389615675) (lf 1135014320964337722))) (node (node (node (lf 2483134469) (lf 8265069170114444247064) (lf 2483134469) (lf 2483134469)) (node (lf 1515689) (lf 101165002326036) (lf 1515689) (lf 1515689)) (lf 7047258149) (lf 3326229)) (node (node (lf 5301739535) (lf 1116994970222952506) (lf 5301739535) (lf 5301739535)) (node (lf 1613961) (lf 14093533232) (lf 1613961) (lf 1613961)) (lf 13429734148749317144652) (lf 3490127)) (node (node (lf 101715094446217) (lf 14965669924) (lf 101715094446217) (lf 101715094446217)) (lf 8043744303020015894674) (lf 16980549875) (lf 927848735286345744)) (node (node (lf 10847144907794593103878) (lf 16376389748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8389369947) (lf 68727329366077) (lf 1135023667417153620))) (node (node (node (lf 9597689991) (lf 113260972589110) (lf 9597689991) (lf 9597689991)) (node (lf 1126002723126591642) (lf 393252) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7047274535) (lf 3326245)) (node (node (lf 10035244966473436872712) (lf 1135026961187029068) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1053962173398212802) (lf 127555697705016) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16175194319) (lf 3440993)) (node (node (lf 4093812749) (lf 778288) (lf 4093812749) (lf 4093812749)) (lf 134705007206611) (lf 7986896951) (lf 963877532842246168)) (node (node (lf 12550791339) (lf 7231952413996934955016) (lf 12550791339) (lf 12550791339)) (lf 1135030266232520916) (lf 1153060609204256988) (lf 6862873421732043227152))) (node (node (node (lf 9731907719) (lf 1008919577503727694) (lf 9731907719) (lf 9731907719)) (node (lf 680003) (lf 1098986069003108388) (lf 680003) (lf 680003)) (lf 1621361843598311524) (lf 3277107)) (node (node (lf 12013756563) (lf 9298276023513268551766) (lf 12013756563) (lf 12013756563)) (node (lf 43435743043599) (lf 129755526299716) (lf 43435743043599) (lf 43435743043599)) (lf 13577380161132323209264) (lf 3408241)) (node (node (lf 1826977) (lf 14966882372) (lf 1826977) (lf 1826977)) (lf 12618104422856248573974) (lf 13872528070710125199416) (lf 136350717116483)) (node (node (lf 91277957943850287122169870) (lf 81373255860236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 12987084341976450695200) (lf 1153058960071049438) (lf 963862688898400272)))) (node (node (node (node (lf 1597575) (lf 1008898685709058072) (lf 1597575) (lf 1597575)) (node (lf 16443187379) (lf 8117477196528920117260) (lf 16443187379) (lf 16443187379)) (lf 1892547) (lf 3285391)) (node (node (lf 11476787339) (lf 95662612332590) (lf 11476787339) (lf 11476787339)) (node (lf 14430101703) (lf 107763548586026) (lf 14430101703) (lf 14430101703)) (lf 16846266603) (lf 3162439)) (node (node (lf 14429642899) (lf 1044909887320743944) (lf 14429642899) (lf 14429642899)) (node (lf 102158438020456222141603906) (lf 127558113624156) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846315731) (lf 3539325)) (node (node (lf 319523) (lf 1004423677276291154) (lf 319523) (lf 319523)) (lf 120410684874907) (lf 16980599003) (lf 123156241842252))) (node (node (node (lf 4630814725) (lf 9298239960631389061144) (lf 4630814725) (lf 4630814725)) (node (lf 16711622825) (lf 108861583835156) (lf 16711622825) (lf 16711622825)) (lf 7852564549) (lf 3391773)) (node (node (lf 9731956875) (lf 954876376337989708) (lf 9731956875) (lf 9731956875)) (node (lf 50033081294923) (lf 16375513136) (lf 50033081294923) (lf 50033081294923)) (lf 16175177957) (lf 3293523)) (node (node (lf 828750302635278472) (lf 111057050353700) (lf 828750302635278472) (lf 828750302635278472)) (lf 1744981) (lf 16980582645) (lf 1080971122617221136)) (node (node (lf 1035923583082487970) (lf 1062977062656868447) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 68725987057741) (lf 114852675792886373586534460) (lf 1080983770423492698))) (node (node (node (lf 11208351879) (lf 138549740404790) (lf 11208351879) (lf 11208351879)) (node (lf 516151) (lf 11945787428) (lf 516151) (lf 516151)) (lf 15638257863) (lf 3260711)) (node (node (lf 10805715085) (lf 1117024657037197388) (lf 10805715085) (lf 10805715085)) (node (lf 8634058124478159274122) (lf 13153894460) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040911055) (lf 3539297)) (node (node (lf 10478164998020239933460) (lf 14966734898) (lf 10478164998020239933460) (lf 10478164998020239933460)) (lf 134704470319253) (lf 16712130791) (lf 107214062026798)) (node (node (lf 15772115115) (lf 9127297032) (lf 15772115115) (lf 15772115115)) (lf 1826911) (lf 974943) (lf 7895891089861657165840))) (node (node (node (lf 10268778629) (lf 1008922876038611028) (lf 10268778629) (lf 10268778629)) (node (lf 1728707) (lf 990902974870536228) (lf 1728707) (lf 1728707)) (lf 16712016103) (lf 3506487)) (node (node (lf 1220629) (lf 9150666047623862812768) (lf 1220629) (lf 1220629)) (node (lf 16040714443) (lf 9003074065242245660740) (lf 16040714443) (lf 16040714443)) (lf 141303419347177) (lf 3506545)) (node (node (lf 1826967) (lf 1062972120760156228) (lf 1826967) (lf 1826967)) (lf 999917328870719638) (lf 141303956283625) (lf 927848737299611694)) (node (node (lf 131403384971431) (lf 909804095509135372) (lf 131403384971431) (lf 131403384971431)) (lf 15101304993) (lf 8658067553) (lf 1116985076229275664)))) (node (node (node (node (lf 1597587) (lf 783709903146827800) (lf 1597587) (lf 1597587)) (node (lf 16376070322) (lf 127552744914956) (lf 16376070322) (lf 16376070322)) (lf 1925283) (lf 3211529)) (node (node (lf 13624500363) (lf 119852807847990) (lf 13624500363) (lf 13624500363)) (node (lf 14430036103) (lf 12348489776) (lf 14430036103) (lf 14430036103)) (lf 16040943787) (lf 3293511)) (node (node (lf 13745439023113) (lf 9396019212) (lf 13745439023113) (lf 13745439023113)) (node (lf 102158438020456222074355730) (lf 134155988795496) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2007157) (lf 3506559)) (node (node (lf 1400995) (lf 14764728412) (lf 1400995) (lf 1400995)) (lf 9224371956933029609626) (lf 16846250203) (lf 138551552344140))) (node (node (node (lf 10000375941) (lf 954858789789138990) (lf 10000375941) (lf 10000375941)) (node (lf 94905178124558541550665754) (lf 127553281785876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16443580645) (lf 3440927)) (node (node (lf 13892706443) (lf 1135020364117164108) (lf 13892706443) (lf 13892706443)) (node (lf 58829979639883) (lf 107764085456946) (lf 58829979639883) (lf 58829979639883)) (lf 1957999) (lf 3424599)) (node (node (lf 745499) (lf 1826852) (lf 745499) (lf 745499)) (lf 46734814781461) (lf 139104664461525) (lf 92369177829400)) (node (node (lf 128105521160359) (lf 7231754255613330292744) (lf 128105521160359) (lf 128105521160359)) (lf 6241820749) (lf 141304224719085) (lf 1117015865977405536))) (node (node (node (lf 13356032135) (lf 1116994973444538426) (lf 13356032135) (lf 13356032135)) (node (lf 2097336) (lf 1062950674377408548) (lf 2097336) (lf 2097336)) (lf 16577781959) (lf 3260715)) (node (node (lf 5570207763) (lf 9150539936938691559502) (lf 5570207763) (lf 5570207763)) (node (lf 59929625469003) (lf 15570108476) (lf 59929625469003) (lf 59929625469003)) (lf 1974385) (lf 3309923)) (node (node (lf 221207) (lf 107758515421244) (lf 221207) (lf 221207)) (lf 134704470204565) (lf 1117028513516142806) (lf 11274911779)) (node (node (lf 1392780) (lf 111059801817096) (lf 1392780) (lf 1392780)) (lf 778319) (lf 2105583) (lf 9150269686876188377104))) (node (node (node (lf 11342651529) (lf 1008923975550238806) (lf 11342651529) (lf 11342651529)) (node (lf 11953940561512599404548) (lf 15570108452) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16175145189) (lf 3506491)) (node (node (lf 14295408787) (lf 1826879) (lf 14295408787) (lf 14295408787)) (node (lf 8781650092016033906830) (lf 127556637229126) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153054011731837160) (lf 3252619)) (node (node (lf 270361) (lf 1044943972181205062) (lf 270361) (lf 270361)) (lf 1794139) (lf 1153058410315284712) (lf 117660831105078)) (node (node (lf 130853629116558) (lf 1044912086343516172) (lf 130853629116558) (lf 130853629116558)) (lf 942183) (lf 17249050873) (lf 1116971880478769168))))))
set_option maxRecDepth 524288 in
private def p18321 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a452e8037087e2b4c21e8ad1084e16bc0d482830962184c2468ac883530154567843f15a61104562843d15a2109c207840b05b62db41728ac9159a184c16a86e50716140c565418f81aa02aa02ac05513a6297430884031592109c0c7844515a212340d386490c2a1bac0d48b5b095906a60c7844515a22d9c56985af1585063e02a89d314ba065430884270352194402a89d3158a119c5b384490c22100c564826d15a6109c326861b0d2609fc14082dd05b20cdc1a4833d0d2e28145668a2f159600fc5b98371020a04dc0c784bb07a9194602a89d3158a2d9c3088403159209b45698427081e1034328864d0c361a4c140833706920cf45178acb16e60cc2328c05513a629740ca86110ca11a5e02a858588ce0aca2c0c5850bba1602308c02914b9100e201840f081618441358ac705ea0b4a308c40300aa274c213840f0816297416981a70c8a184434b8b688d472dd4324461386920d0c19e8a2f159a2b2c0748b64880701544e98b6715a6109c00c8095140a00942018ac504d2184c5ac828116d62d94566461380aa274c04a8a05004a109c349861b0c9a2dea201c05513a602545028025013e2a540cc801916ce2b4c213844514ba2b4424781a70c8a192430886150db21bac2018acd0c262b2c1378503080e11341538ac68c27103c206834d16c5100e2d682eb096101565aa8403159a01545b5827916e22de2201cb6715a62d742818acb00aa0064207840d0c262b2404a8b650716281419a803106d62d9c569850315960e2c20183ff084e103c20582cf05da0bd45638281051e196e59d868a8c272d9c5698b5d0a0a2aec202840100aa020c00c8427082210345bb8a0501262a5435182db15a2184c52e81a70c8a184432d81cd0476084a351c05516ce2b4c5ae85031596100c20080830032109c207840d16b21a2c34986110c361a8c32682c706fe0ccc1a88a2f006a2dee0d38a5c96f32d9c233844896ef09e45b3846705ba2dc42244b5d80aa2d745688445158a2de45b58acd16f62a54049809f16ed2dae17382d916d52dee2138b5d15a2184c52e81a70c9a186c3498445158a09a402a801916ce2b4c5bd8ac916ca0a025bdc42716ba2b443098a5d034e191430886d9088a2b1413481950926101c22682ab158d2d96207840d066e0cf45b24b7996ba2b445b8c42716ce2b4c02a8445158a2d64349861b0c9a29740ca861303512d66134827f04f600c419b8a0501222d625aec467094e2d9c157844880ab01545aac2af158906960ca81a4969b06545ae405596aa2d9c569840f08162dc432286110d62015401c803b140a28bc16e82e706922b245668b4d05a901565b8864d0c361a4c52e803704d201545b38ad3084e1044207802116e628bc1a4828096ef281416e8ac896e7193430d869304d22d9c569842701d22b2c19e828096e32dc452e4b5594ba00dc134819516ce2b4c2138b73007628bc5bb8b5496e7297401b819500aa2d9c56984270822103c0108b7316ef1a4c30d864d03512dce1348b55050628bc19e80e91595184e2228a5d006e2b1202ac05500a62a340cb842714ba00dc562844515a2184c0d2405580aa2dcc52e468f8d1e2dd637f86ea96e7014c54681970ca3109c0d44055808e015456386450c2219440298a8d032e11340d78b73152a07b454f4b7380aa2b1c22686450c22011c326861b0d261a5c13584270c262b4422281dd158a2814149827f05da0b745b7cb431591184e21386128dcb16bc29246138c8e184c3728055158e11345ad846c96cf110c5688b6f16ce29742238ac516e300dc21381a696df29742238ac5006e09a42218ad1084e2db413f8a5d088e2b1401b84270d26186c32681a696db0b6c1748b6b959202545024b678c9a186c34986450c221a5c52e8447158a00dc134843f159e109c207840b16ce28bc13f82db05d22b24502803f015603544e982d316d30bb417a8ac7089a012c1494b678c9a186c3498a5d088e2b1401b8269084e2d9c56482db04fd2d9e2238ac5081e102c5b48b6705a92da652e8447158a00dc134842705012d9e19f8345159a0e2c5654b6595962d8e1c5833296c31a8c385868a96bf274c0658a9e96bb00bc0d54b5b89d22a7a5acc26916aa28bc00c800b12ba09fc018802b140a274c047810516af04b4095817a96ab10dc01a834905052d4e210840d050d2d4621c81aa969f060c0b383ef0c7a1c6c3654b4d86fe0e2c565826f0a06037c18e462b8c961bb431545778ae215dc2f746338c661b543844b4b89a207fa5a4c25702121534114856d0ce61c6c3804b4384ea2d0a5a3c459037e016c0dd4b45891a0b7c2584b43894a027c1694b4181ca038c0bd4b37966e19422e7c3e709b60bfa2e6c5cd0bb6173a59fc05d00411a7e364869e967b1c2c3514b3b8c221a5a59cc697166f1c2c3714b3184e22cc259ac70b0cb51ad630b86b49667184c372466f8c2e19ba34cc6130d31194e38686529663111c1af82868d4f186c3534b2f8bf215a2596c70b0ca119b633686ff0cb92cae3688b298dea189a08cc11702320082593c11302220082592c05f037507462ef81d103f927ae0ce8017082e06f20d3c195034d270e02b805b02f526ee0208286937326ec4dc8025005227aa4dcc9bb138600bc4dc49bb804e00b401989ba96472c8c51082e716312c8e17482e51439) (ReplayFast.packedGroup 6 0x2f0607d8126977f12dc2124bbd8152029c0104bbb807e02aa5dcc1cf03f91c5e2da863b8c761c5a5dbc14107112ed60e581e2976705b40ba81309763052c2d1839e974b17a41bd4b7b817607f2332c6170cc92d6e0ac8b5195762eb25a7c6170ded2d2626881fc9587136c0fe4a538396028425381e294971ad4348471f8d7e0db238ecbad0b6a1c6e37686cc80a3042c093404f809e01440bd4719887a122237cc1670bb118a606684ed0c521be2389c0130101187e2c6861e8e23292c21b8a528e1b17dc385c3bb17591c1e34086d68dff0f645a746fb833a2e9237ac19d16f51b960c18ac28dab00a420143ef8bf60fba364c4390dc91a4e1168b488cab0b8c32a461180561a4a2cac5950c2109860ce82608c5f09a431746af84d22d6a30fc3db0c3d1a260198b50859310bc0d341a3832a068a0e6c19903990a5613682c8851f09ac147422984d60a520d8c2570451065e0cb81b0835f065c0d742c584da0b120f9c25903e508260cd820884ff09a413f427b84d209ea141c26905050c6e137831a852309ac148429384d60a4a18bc26f062d0c7e137831e863309bc18c438987b60e22178c3df05e118fe344863e8d031a2434046798d1219e2314c6890c51059e36a81668c731b5431c46878daa1aba327c6870c9d189634386248c471a1c31146718d0e19c2003c6c9000d1ade36486b68de71bd437946ad8dea1ab235fc7070d7d1bb638987108d8b1c4c36246bb8e261aea36dc71b0db5186638d86188d871c6c36146bd8e361af2354c71b0d5119ee38d867a8ce71c6c33946e18dda1bea363c6ed0d8d1a1637686848d4b1bfc35246678e1a199a36cc70b0db1183e385860e8d631c2c35845d98e3e176236fc71d0bb11b6e38c85d8880f1b6c20346d98db2101a321c6e1080d190636f840682cf19040b3463f8c86059a31ec63f02cd186631e8166800f1864003460f8c1e001a5d7c04306b60a1a11fc255047d090612a824086db0f741b6436f87ba0dba179c3df05e50b0e13682c2858f09b416342c184da0b0218ec26f06392eb61ec83ee87d70f641f543ed87b20fb25cec27117392dce0ce8b72937709c44dd4b83833e2e0a5bfc27716fd2eae0c483f08ca3124c3284b2584ea2c925b1c51b16c5186e13a861a973710d45a6469784ea1a5a256c26b09592d4e0208b5285ff0f9c17f439987c60e62143c271050d0b5e13a82d685a309d416842cf84ea0b3a196c277065906ee0ce81ba836f06740db41bd833a06f219ac27706690cbe13b832e836b06740da437d87ca0df21bdc3e506f50de61f2837883a302f40e842138342084a0edc19f03b50a9613982a485a709d416942d584ea0b52199c27706650dd61f2837486ef0f941bb43f987c20fe21d0c3e307410e761f1839c87370f8c1cd439f87c60e7a5c0c27317352dc613b8b708847108c5c04b47833a2d1a598c04316612ea60938ba78d9e18c63838630974b06d40dd845d03f92e8e01a82808d831b5436046758e0e19d25d0c4d109fd2e7e0c68262973b11141434b9b80be118c1524b99834216642c98212972f030405e8020850309a41404b95972a0d0419e8a32972b28ec1a48ae8866309dc1984b93827a055a31dc6890c750fce1ec83f2972313342658424971f0f642fd83ef0ace2e3636787058e0e1c125c5c3d903060ed41f74b8988b212225c3c05300760202277c269006a03f427782808663146c1984b858c0212e42e3429d87ca157414e837a866303cc1984b8384ea12942124b81882e005c0dd4b7f81d20cca5bec011002e02025bdcb6d16e52de600a808096ef29ec19c8a6696eb051c1264b7380a606ea5b8c3e307ca0cb25b6c46108ba17ba103c19b040d2dae19f89d895e716641254a2593c60cec4f046118c02184250cc2770661285e37386218d921882508c19d08b206da506c59904992826216846e8dbb07ec331c4d909aa109213ec26904f919863308663141a0b6c51246638cc2198c16c8a108d2710b4140466385be198650c8a1705ca282232ec5f50b65195617082dd15e519460cc808d039918be21982828c5b1b24349462782d205c409b454f8d9218b2277c6950d0e18ba247c4630ca1098621e84590da507c6306819304c1043630285ca819f06242fe83d9098e0964056823b0d961b4438d86f50c7a198c38c86270de607bc0f880cd019e13b427781cb089e01240428025091e10a40e686610cba1b2437f86190dba19540038407036204342a781670bb204ec2c3824c96d318345b3c19304c507be2638259040202b40f74b658c0a098a1f8c3d90bfa0fc257bc19104c529b6218857d8052069a2bac5750afa17ba334c70b0cd104e609c8439086a2bda09cca6d086229ba09ac13502d604e25b1c0f30669089e12b822696bb06a43464b5b805609fa5acc27300b203141524b25812a0b42569c71b0cc52b0e1ec83f102aa2aee36686378e2618da375c115026d1b4e2ca8593084906e60ce81b88d2f02541694651833a2c92324c43f0af6122230fc13f0711186e04a82d48c2f1b543694615807e2d0401046138b42184626585ee8b5f02ec258c19101b112b6228804d0529109e0c581368807069c1b8c0650357191c0d4c70d0c3d01562138055159e110452e8ac5032a00dc0d58ac30c9a186c349864b0c2e1bec32486150dd601545678441158a)) (q (ReplayFast.packedGroup 6 0xf9c04f84a505ad02ce1f183e705a20b3c005840b050d02c605880b30c1d32561738282992707b40d74c9181d20cd2646c3e507c63232647c50f16e13236074832e96c709dc5b1467188da19c40324a2b87c60f9c24c82ce9453168c0a5824c93db27b451582dd145108e60c6823904c90ece1ec83b30a420fbc5c685689917181c2c14bf597ea11b2644c04d035d321618883a31909321e2cb8398990b0e641c082e11181320e1c088c0990312641694689832a1a2263fc4a505a92f665ec81a69737193c5cd4c7d810e0b8c0524c7b889a012c1494c798b32171a63bc44d08dd31d60ca86b90c9e1a22639c2e904fd2cd62a085c6937f00bc01489be8cbf07540a38246839b00cc11e80dd039a197c59a866f0c8a08241fd81a698e309442924bef887600dc19b8bee98ab10ec62a4c6b81c231aa637c43b18db00dc0d34c6b8a120c72338c201035d190e10486710c8531a6205841b0a8d319e1c0831c98cb003400c80aa98c702540554c618aca148a351c44d08d916c62d886a298bf106c0ed4c5d80560a045ae806498b707a40ef849b03b5316620984bc98af002400a810498ab00dc5f74c538dd2314632781a4989f110c2a3841b0979313607382128c6718cc0934c4b89be11b2624c4990d2d311e22185c50a8d019e0258066988b00cc09288f69887143c07483571431310601b833d17dd30fe025812500cd021604280a4987b0b6c61dc037034e1934316827e9873129404f81da986f13a42364c3597b211b2619c64f185d0b1624982c4986300341434bdb885e2f6c1644c2f80520b22616c6b70c9930ae003864c968b120c2bf461b8932186a351c435034e1a8c5a24013802602aa614c5a707a9309e17a8b4297df2fbc0d3428f889a0a3a612c38b0c3530862238c209847143c2a34c2186b226ea60fc0f30a36084a60ec4990979110622089ba976b02845da4c1b889a012c114462b806603f431581a6941311345044c198a12038418d4c158dc2192a5bfc50f16fd304e02981b497ff131c5ff4bfb84aa163c36d4519833e06740fd45158a3214522dac58f0b6906ce0fe81ff03a606cc2124be1816a2f825e5c5fb0ad12ee62ee85e909fd2cfe0c6825c91f700a421c88f780ce06ae0d581a6916705ec0788b3e915b042c2fd88a7830e049c31886cf07e519f60a585a3073902de05b80b9004108fe09e858f047d06c62a9810f036116be0c880bb0b5e304c0fe46618776056231cc10b0a960db22d7c191115e1b1405d81cb180e30540d68be90c7216bc5f58b6904ba08c433e88f711f222cc4198661114d19f633e88fb0956234a33ec88f095622b445088290cc309445e586610cea19f22d7c6c50b5e0284603863917d62da40c882630be20974118888f1772205a38bc3c30e2d2ee642d817f0e2e0f0c4334639832222bc5f480bb0b5e30540fb8c0701421b1431c871b0462060c40e88190bee0eec45a87171772204246dc64f0c8522d625588129163081428f82208e37064412e45b78e3616da457c2330c12099231ccc1b17f6236c0c880bb0b5e024c60a81ad180e072c0cf80a117d202a45f582630bba108c24783bb030e22d445884ab115e04f41288638916317dc0c38717113a1c3408486cf0cea06c42a9811911611c5e1288716916b22d41288c188c7318e45e54c1b832208ac12e4c19916a0eec5e5813d0c712fee5f488db0bee061c0c880bb0b5e30540d68c070142305c5fd8191017630540fb8bb8982f061c60c4bfb8bee212c4268853076e09445fd47078e0e2eb246dcc1711b530661f986610cf319e436b4c17832217c413148db832202ec60a81ad11b530560ff8c138bbe098a477c20b0495236e60380bb0322098c2ef81ff091e108c12e822b0c1217740c385af0126067c36280a9182622a446d810907722eb436786750362154c477811982320dea609c18707e61b3c33a866110ad301e0c88c068c2b024c0cf86148b5f06442d78c07845e0972591c22d180d198611681090a9a06c232ac6610caa2c8c5724c1184a21c72094c187025130262a58568980f042460445af8b5e2bdc30580bb0bbe07fc0c88c070d8a074c5b98409097a07a2078c0f101da05ea607c32507a528865858a2105ba2bba606c32106e9302e1dd83b9105930262fd8bc9830e2f22603c1fd03f2177c26c8265045e2dca5fbc10f17ed2ede2c88bb68c7318e40ac4bed830217d40518bec980b2cac0664677821e154c0b38677044d300e190837897f3136c5fc4c018c1a0fe2386c1830e192ffe10084ec97fb18e40ab4bfb89561c5a356c6ad0da11c762fb871c97f303140ff4bf78aa6089a31cc6390cfd1c5e09e858f0e2e0562561c0c515852fd6599868c97e701045ce45a18b42075c1264bf18d7e1b3a0aac0fb02a92fbe5e3828097db12ac3144beb97a2073c131816902da2f3235ec6bd0d960fca5f4c60b15ed090609e824097cf04541bd424184a20902362c19116c91aae36286aa97cb156c2f74be3856e2f8626482f097bf167412585158a2a17ba5eec60b04c52f6e2378bd99666191a5ebc5df03fd2f562d0824c97a7165c1e485ca8c5302b4263862897a3073c2ed85df049a2f3e0b98bb8819f08040674bcd977217941264bcb827a09062c7824097930fcc5d38128978f193c34a43898b220adc1c44bc5816a0bca5e1c5a30741) (ReplayFast.packedGroup 6 0x17f41f54945820e25123a6c74d0d4526d65a0811a935f1534116856c933b17f434983f2932f1514224499393ca13a44f345a98b521b6a4c5c2db137a1a5c4e8462f85b618ba4c2c029185e012c1b8495d97b21a8a4abc22f03e125062288c888ccf199c4a049518bca177c59a494585120dea0adc3bb0e1a2aec0ad41f997022d640fc493b800209fa49cc3c702ed017e02f81b89233016c0dd490f889e06bc59b846c91ff15341d9489f8c3a0192432c5fb0d3f061c1f9465985b61aba256c6590d3e12b2413ca7f09d22a023a7c17501b11d3650b80648df3064413246f189b60c3a2bfc5df0bd215fa373c2f716851b7e2a6856c8d7b00ac0328b5d0d5d1ade5c683f28d4f13ac2b687050de11a4e36886f309d51a360b4817301b119de17b86968ce32fd413f462380921a2c34a868d165a188c59986708367198c0d94629840218a2330c42b18c10ece2f983b28c8310a461b463983061982163c183058d064e0c481928c2300cc0d345b7885a2e8a1c4c0b517c505060a0838887df0f641f745858bf61a4a1fdc43b07f5158e1df8cb28a0f00dc4df423f84a208fa248c2690c2111be1ab8b7e880b18145cf43fb806e09fa1ebc00f00222e421e7c38b05a90e162168c6c8703114c22a85ee844f1534113435f839e28a2179cbad0d5a0bca1a3c5fd095616dc38642d78032003406b80aa80b301640bd42c7874e2eb211cc74d0e9e10920d5c4d30849064e10080ad180a2eaa0bbc193180105be2888546829b17fc2bf41318c1208e2059c5fb181101462fd81870d7a18e2003c4670166001c4908051029a05444d04007816601042238287000e10bc49f4007816632146558989193e264c003826b059204c428384910c82065449f413181660d7c4948c85184226846558989193e264c1c082af1226009c02580070dce193406f833711fe147c16483d702620c744a886b90d66188c34c846f08da30fc114854b0bf215a427286de82630fec1af8929055e244c01381a7127d001e0598c9f13260d7c49480df066e30844d08cab13120e0464286b70d4e06ac65783190802101409889ab1956262413582af1226012c0138007011a07744a64131995626241c088ff02ee05bc1eb83e305be328416382ef01160abc0988913104e048c0928677113d06ae06f8c668167321413582c907c60f9c233896f085a02cc02889290df2158c0d58921127e26ac4c98957032a00dc28482d70db21a2c13f82db065f2c944c442d78916123416b8988835702cc10c892882f3143c19a40b3835625bc0598179070a10b401a82810d1a2ccc4d0834709be0cbc06a8151124105e64b780b3085a00d4140868d166605e41a3c2c908d905e64c9896f01ee05e41b189a107c6254427489ab10ca28ac4c44179835625144a884df00a617b40bc83e107ce13a44d584430b8a12f41878413093601f40fe81b8865f0f841f3830e835732141448584816702cc0d5896f069226ba0d5c1ab066e32d20d5c0b3067e25ba059c0b3066e10345b88447068e11141e740b3855e0cdc64283e507c624e44dd80b318620cba059c0b3121e0d040a68918816703dc4dc8337016624fc025826b085e24ec0d580669283191c0d3493b885e065407c81a70c8a183c4c4808712410d1e1a389b50682265a1a3c3470676267249cc3371272323c4d08347135d24e64d0833b132524c60138c3e9237111c4dd48cd982a069a07ec03301f91be64948051134e0f8c2b186f91276246c30d8b31193a24e449a8941085a0b6419c893104f5231e31186a090cb0ce416c8c828df31be44948b3112dd1be64d3842f1252158c02883e3006e24840d3861b0c9a18b413f8281193a1be419c89a08df3265c16c89848ac70d5c64642d787c60f9c04a82d6870b0d3c64742c9889e1134642428380921b52028c0511456014464b80a103c501464d383e107c60144494893f085e00bc65883d10c9a18b4164835b06ba0a0a18ac64f196106be2278049035d0b261a88c8c850725bc4c489af13260cf4141414d86b232a2028c92913162684164898900a232642f085eb0afe0b841f1899307022332028c9a113160b244c482e11932269c1f283e3062a26bc2b1899307020e140a688c707e60f8c0a6822b0d9e18c437c8051104d1be61f1823510c90e161f083e311950c564d7856512b90a2e18a828b0c1d0b26164896e87070e141c186f88593262c4d089a7085a00c45e38c950d2a193c164893e990b0f941f38945170225f25e3c343135d2e761f283e319212d3e0218b9c93172f1c4948b311342262c2f38b4f190a32d2659c3e107c60ea46594cb5991e264a642c33919092d3e1708c8f0bce0f841f18969070232cc64244ed969e13b24c5cc8f130a262c4b282e706720f841f188c1074e230a659c3b511952f1e5e38928996310bc5a64caf870231aa5e3c35706be0cdc4d38bc7126a250449d8939085a00c464a893187021a2c3588c6b043224c25e3c9a7066e0d7c4b7802f085e2f1c64a89a0978f10bc5e34cad949631aa655c3e307ce2c9236fc7050dbd32a61f083e307a1329e0268451052532965c6856c9947042c0c385f717522eb21e7c5e70bc20f841f185c7079d328624682df07020b0264fc353191d32762e283e107c60d741e74c9b888a2eba141c2dd050532661aa8c8c978f2f1c6364c9787c6))) (q (q (ReplayFast.packedGroup 6 0x97a68fc60b04bd2e2e2ce8b8a9a3b06444574cc78bea331a68dc42d18b9081e07082069a33126416a4d178bc6092a4dac9b502f534562f1837c83c710440f14d13887a343425e4d11885a10dc58f4d0f958a2b2c19f8a2e9a1b104c20584889a17105c20784888823107c20884bc9a07107420784bc9a032e4427f4b1394822bbc19f8b12918b23141dd88c299b3032c3a64c35986a30ba466c439119a3362600c0df0682140c18e48a5888a30722ebc60b09fd14e62ac83748a5314e4294842482cb05942bd83dd07b20f7c47088a51a02256a0b2c3df07b2237447283dd11c2147c2eb815d02ca174c6008d01114905260a48d028b5b00e42d64d01845608b468088e50ab218242c14d01845a3402684c14b0b46092a4bac99b067e25d2683c43f0a8d33ce13a844319e5341602182869a0705140104d0190de121c4724cff82e60e8267ec59707412f0e0a58bc299f7166c2cf8424862f10dc18b4cf9813a0b52641c00b1905239e29088e698c70104631400387be0f6c0014cf7851e242a67ac49709320e62679c4990849292e0188a4b16c209fa678c3df07b60234249829485870a3c4bd40038d362cec352868b0586000c13f4a4b87be0f6c67843438686267a1e2c3db07b20f1218bc33d0502292c1ed83dd0a060c5a2d6c09500410f162d683c485830f7c1ed848d05810a3e1ef83dd051d33c604382c299df00d419f827d19db292c18cc3db07ba037c18c4ceb80960a42103c509040d33a6302825e80db01b42134403805202ac063840297e327445f8836e9977149c29981aa977f12cc5df4c7f813e31fa4e1c9c303792ff62ae837a8ccf04f45fe8240818303040dd45138a2e144c2f7455b8ab617bc28b837c8407199c1014c3188b206ea2abc17f03021f42286c50d0a1617ba2aac5570aaa10925cbc4b519750cae23b832a890317f461842cd859a0bfa195c4810da501ae2ac837a80d30cac1d0400180d60004034445f88be17ba28cc51900422e5c02981fe82f30da40bc836299cf088c10e85110425339625082ce99a317942ed84fe985711d423f86d288fb11f423986d2800f001c4d3462b88760cfc06f862a8aeb10f420984970aea1222477c195009230ac0d1474d809613a4214874c83ef027c61c88ef004106e60fb81b897db08045f64b7583aa2dd264bc4a719a1164e2c98c9699c7181428e4227845a089a5e2c4c91789017e231805e8cef127433b438387b60e0a459c27311650a2e135828a8c87066c3214ce195d6287416e8b068373014c0dc4cdf82e20e72474c3ad077223a222ec45d036d13b62fe84ec8d2717f43498bac840b214c1028880978f060c07d8bc695731d3c21344dd88b60bec26e42c5811a0b12277c0df067e13ba554c439157106e622e81b88e231c4421c843b15513376282852499b72a9455b8349145903a601f835101d13366281852499af10bc36a49518bca177c2e389510a5e2e4266ac435085229fa669ca27024a2972590caef16420cf45894cd1886604e20e6c08d03991ab63568be091830e9c4604633845a18ca667ca03154a2ab452782dd187710ec61d4cbd953e2acc2b28ab689db13b41f6415582fe055226cc4d9199e14bc65e4ccf8bca177c2e389510a5e198a666cc0307a50c960a283249997127417b82ce96b706245ad4707830609041dd85f70e0d2d6e05183b916b5065e0268196993b0e7c64e82b299931034660470b8be61c2a663c4ab0b6933160b583f8998700e40554cc1892a12f265fc21d043e14c40824cbd892a32ee25d8424964f2c9c09b4bd98bf62f6265cc5df0a3932de00d81e093df0784131809302d232aa00dc0930155003e007801b0155004e004801283e702d40f9402f944e00bc4f74cb58396077a659c443097900de01b8033146503a6074810495b7150c2e44a07940e2b6c16e8ad6864b0c941d04cb189561c72192c39f064a0f52657c0b900c132ae2f2824b193132a656884e9159d329622686409943009c5134c9f886a31121b8c02906e2068a61ec435187932761ea83d3069a0e8264cc49f03b51d3e0b5874e992f14bc5c241198a3604620f1c19f03c5325612581da82b7060c0ad4c918786323e1d788ca8d7b10cc35e4c8d893a0b4a644c091011e05ea641c019020931861168c60978f0ed45e34c6d874e04fc37f4b5187762d4431c4c678a361ec2630c5f302fe03ec2908632879b0f340bb4bd997b2152c6524c3f846607c25a2c5df0bd22d1261bc23103e130c60c483f28c6704242a68632983705a413141578782055a60bc5fb180b04241b643b3830e0eca600c0fb0c652ea62f285df0b8d114e22984888357135c0d54b8b841a092a35fcad1158a0ba450245d1807e04122b7c6570cde082228dc27704e60dd20d0c1a104ee146c212451d845e097a102c553021e17942f486bf0cea08121b6c18701f62ea45c5420586da2fdc18882050a3915ae2b785d10ad51aae2fb86aa97c7177c5cf46ab876e0faa31dc6ab071116ce0c38109178d055e2d9863b02ad18ce319856897b317ec1f94bc797520fb230ec6d90c392e36087836c96ff061c0c287f296e317ec44848c78096306c463806496bb12b44a04b5982d20e724cec18713391a9e2fc86a6966f057c37242278212089a59ac39f0732051450c4b2d8bf6305a4e8c5fd07e526fe0848126937b) (ReplayFast.packedGroup 6 0x7c2a4854d0a96146c3bf401f824217f413982710566119c13b856d0ace08ac28f801f0d5627444de817d07460ec413283610c0a1eba00fc27304e20acc23381210bfa159c28f856d07d209dc0cb833707622c6c5ca825507a20cdc115827304e20acc00f841d002209dc11c8b211a5602bc313810484ab09c413a827715ca0cf458241fb84e209d455282db1559065e36886f3024217f413982710566119c2b3819703f608e4090827304e20acc098848508ce13ac26284c304aa340c4f38b0115de012c01584370526196c1404255815e321c1e581730f4108e6090827304e2007400884a905b60b8c57189d91416012c2018a6683f709cc13882b308ce04842fe85670ada08ac0cb86d10de61b2c1ec827703f612ac16d896b15d22a9427186db070e33a43dd41fb84e609c41598467024217f42b6822b09d612fc26384c503f608e418280170eed08e600b872483f70fa41398271056604c42428275018e0c3c17f816d04b9065e1398271003a004413a89df15ca2be4556804b086e317406380cb1ad104861398271056604c4242848708ce09d413b879b0f8607ec0cb8737060a0c2c3d487bf0f7a04843db83a5056e0fac4ef8ae5160a2be4367804b0e0a08e42b3412184e609c41598131090a09d413b8bc30f1a09cc13882b3026212142338487032e1cdc18587bd0f7e0c143d487c303f61e6c13a827703060fcc36786cd0e0a1bb42b685670242277c5728b0515f2012c11cc437067a3172090c22b027a0ee412a827104e608e457189d905de1bfc0838121084e1d4a11cc2db09b61b143e24197832e2da43de41fb8a92152c6334197818e1f0c139827504ee0fa40c4830f19720bfc0b6817504ba0ddc1158bd90f6104c613982710566119c0cb813083cb012c36a419784e609c4159801d00220c3427c85328263342c3b48131002e1d043ab84c703ca0c2c3628767032e26720f2c763003a004439180ab0402028c50141978ec612ac3b9416788a2065a09fcb9515e2290c19f8b14815f09d413b8cfc802f16bc2da85870746108c00b8783015e2da43c082510b1e060438e870d01931c1c25386cd039618dc0f280a102b102be5f5877c802f07ec5f5858703020e8c0628017082e09d413b825702122da411c80c90f0e1e2c1ef80af0e1a1b2c30c813b027e1e241d085db0bca147413181bb1a7d0326084825703020e8c062813d04a2059c3d385f70dfe2d440648aa282cf04f4084825703020f7c057861902ce18d433f81590482028465a423983021eb43c787c107be02bc09e8d250dae2eac43287c51a461f1a0fdc587018a07ec0578d410e9507ee2c381fb1a821d0a0fdc0c504722fac0fd813d1a821d1211cc27304ee0f741ef874b1aca1e8a0fdc1fb0dae35043aa8b690e1a1d420fdc25717d606042108017081e107420b827304ee1a0431f8107021e1c9c0dd87291a821d1411c824106fa072c2f481fa8e531d546b387b28e4f1084207841d082e09cc13b8d4104720df42ee851c88471814674826302da1c9c25c8b4b174206fc211472796d2031418745878b0e2da439a45878746005c20b87270e6e182c5f587290b0e1cc45d087330e7633a45ee816d169606fc0dd473397d61ca438381cb169205b45ee47318306129c25c8c110e751c9e0c180c50e5e0e8c26285fd175a185c39987390c12031439783df04e609dc5f5872904aa161c2ec854904c61c9c0b5855306fa1cc2399c5fd0746060c062872f175a185c26283df17d61ca412a85870bb216462a687268b0f09d413b85870b1e164439d87330c0a306c1d047bf9ade1efc2fe87c29adf17e42fd87bc8b6b007400880ab0b6935ae2ed82628b6b07a42da80c51ad612e45b4830e990f09d413b8c869ad7340c00b841717ba05b40dd8b4a8cab163c128871c8b6b35ac5f5827104ea2da46b7865503ca1e7c3c285b50f3135be6818d6d8c1614726b5c0c516d207a425c830e95e7181460d8af29ad302ac50a45b583961c1a26dc2510b69031626d827304ea031417f4b1b84e209dc5878aeb067a2c6a6b3c27304ee359608a83768f4309cc13a84bf098a0bfc3d045cf818a173a239c409082a11cc6804d63895613b233cc1870e1619e41134ccd999a0f526b0c2f51901357e28983329abb3564445471d8776060c38e4d5b881212f26acc7f30402210a6abc495092e17ba094c109045a04a25cfc60b173d355640682010f91354e69f826298b3102462c4d51839e077a6a6c663084a126c0fe45838bfe160a646cbf9191a35325facbf50501353e0b685df03f935365a181fa9a97299c53d833f144d14ce05581e88a4f149c29984249a93176c1d04d4794fe15945414d4594ba31545624d4397f22d0a63cc84704021fda511c60518f1286e50d833d144535061188b3e981f303c1ea46dd88361b7269fc16d03fd34f60b7821c9a772a340f68a949a7330ec52e4d3783d2024c0f04d358b8a3072699c5c519651b760e986dc9a5b0d3c6964cd9804a3362698c4a107220b52697cc7f15860b4204cc09905f20b42672c39119c934b6287838b066508d611a8b3e8c530604051862882b304f4128815898a32c5c2748b188dfb314437e4d2b887a13e425e4be5871611ba1f2c3e517c934a628a82129a4f103425e4d2584ae042431f4d238466347a11bc609046e097a690c6090466)) (q (ReplayFast.packedGroup 6 0x1c0d28988800f0b644b782ad034a262416c896f000e0a9c4be4007800e0abc4894007934e001c1f383e1061e031c4c2893e834b28ac2b14007800e0f9c1f1841f059e2622003c00705b20b7c2f685e112ee0ab427f400785b20b8413684df0bda179c2f085eb09f2269c1648501082a069415782ab123a1194003893503ba15bc4bc8195128e11b424986e30dd21b6432785030d1225a45ce8928834b24844d382c9034a241c497842f186906964d385ed0bd6069464281ad08ca0a9c0ee8909126a251c21781ed121d06964d382c90bda179c2f085eb05121194003856f08da1ba43278619034a241230cc9a7059215bc23686e90c9e269c617893e8a030b8449084f9134e0b2416c84df0a020abc49a842f18a611b2280c2d90a0218564be82a712dd140627c800f083e0a24159844507f6077428089a7059209b44a68199092624fc489842f11b630ba2b7c42b085e250a20fc56f0826106c20f84708adf17842b1856f0c2a263c16c89768c2b0b9416f89648adf102c20f841b055a145a2b1c3e307ce2c944d582eb1241154e1f083e30ac60ec4461436f8aa62fdc29d836f0a1215bc4a0453b8aa62e32295c53b0a560fea304c60b0a2516d61aa8b4e8b5b28a4109445b898e116a066c1890199064e1dc819283370c841bb405d8c76066a02cc05d00b116460a585a30cfa0cc41254587876e0fc22b6c60515b5001e0d68b6d08b2001a2b4c0c30041132621c86fd0cc10c7606f831c895b165c2e341f3899207ca22fc3c707f205ac601445b876e358a0b3c4ad02cd0d2e22d845e83ef15ac1a586bb0e05004600881f68aab00446a645278022149a299c011172d11ce008847289b3004426c452980221b72291c0110a51146e00885ac8a33004467d4517802234020a4c011029113ae008851888fb004423e44e380221552254c011197512360088c2a88e300445df442780222c9a212c01112a106ae00881aa816f004405b41b3802206ca211c0110c2910860088662883b00445de441780222e42130c01104c1103e00886d28043004401043fb8022109219ac517071a0cd21d5c0dd0a0a190a0cdc3ab03350ece16e8a4a8227024c655406d822601b2034c14500d10d1e1db834687630efc47443a582fe1c2a0fccac303f10e264328387845a0c7c367437d8c062f4a1b0c02911dd003e0cf8361001e077a1b0c19f0d8a2fa420881e0848f091c0b48d6b04910cae2fd86de863f153408486310cea1c14093822705df15a4162c0f71161053600885350bc60cac0a6428b812a2eea13ec4f309f6143213bc3a10736165c1ea4275824a2732139c43d097909c603e81c884cf10dc14042558bca172211cc54d047108f62f185c8847308b41d94207974e0fba0fdc2511725029628480a48353131434941938146064a0cdc2b70c3d063e11282070cd6194c0b340a581c208f4104866d0ca101361ee83db063d007e0ca8435091a236c0d3401d99c207ec57282e11415005e2fb8c6c8023007c00e8017002227ea00bc01d002e289c0a78a62802f09d400e8a75010e0bbc16e8031002e09f434a8625014a06040268a7d02a6298a026c03104ea29d416e827d0d221b8434580f7010e09cc538827714f6007c1d1804d150610dc2818523031e295c10a8a5d0562351a0c7c5030a4a1ac459e866903360384635820918320a2c63882c50ccd01361ae8792802f09d400e8a75010e0bbc16e803104e629c413b8a7b083a099c1388b77067a29f4541821914ae066c070818f04fe1a2c307804d148a005c4f5418f886610b45408a7f0b8a34aa00ec2ef04e209d413b8c5518de0cdc32686470c5a2ccc1fd8255003a338411c827104ea06a4510843b084210742e28c471a56340c2b0836109be11c200ec01f00230074008818e83530b6c0d4436196120b7450f42ef803e018c1778d4116d22df40c888af0ee21d743a08b230ecd0bbe13882ef045e2b12177c01f00fa08ac00e80110a3a33a43058d030a65099653a82dd13f507ee16c82e7142906a61748a14832f182412f413185ba280a090c4330cb1007e13982710566048400f819703f6005c098820116d21de2098c01704e609c41598131090a048400f8197090e119c0d4826506020c2c0f887390b221cbc11584c50d4d0996138827504ee1efc39a8779060a131c3d384eb016a1bdc37786c50d0e1bb468187c105e20e2457782d90f6a2f0c26d878a835309cc1388121003e065c25481a915c6276402586d514cd06a6139827505b6277c57c804b005601940d48647034e29d212ac27504ee0b6419c8b048473286c16e8255161907ee20e827104ea09dc5528aaf155a07ec16c8ab5156234ac2e28a4f156e1c4462041978f320c2c3968271002e1dd410080c5954a30ec52740af8c062d9a00fc12104e609c41598131090e119c2fe801f0f3a065c06280af0d9e1c142b6822b19d10316090801f018a09cc13882b30262121c3ce85fd07d20f64233879f0e1a1e7c0cb827104ea09dc36786cb0e0a159c28f85210f260d841e98bc317f61e12062c4c7098a1dd40628790832f15242a5851b0f29007e09085fd04e609c41598131090e119c00f8197137a1b44379823909d6099425587c684cb338c0984239898e13143d580c50ef5065e1d183b7074a1f1c64387b8803f048400f87090c2e02be0c189d0803f) (q (ReplayFast.packedGroup 6 0x18140dc8d5284cb10840ff41f996d2018c3a141b98c0a014c5c38c13037211b45f586190b7208820e7ccb30936077a040c41b1a4d014e0068b78805f017c23181f8805b07a40ef82b10936003c016823309c500b668f81df061a129425b84b9093613cc27d82b106120aac0078063005a09f410b874b04360cdc5ee816902d6156c3a1802f1aa61c4c68b81da805f077c18684b9093613ec1818b43055e0ac426f80530376304c04081eb039e003401185a506fe00bc13282e115b228d40a78a0e85c3080c533426598aa0b8419a82650f120b744ff4265885a1dcc14082dd0d1627cc4fc86b118d500be4f6802f1402053c550403798aa0992017cc550e4e2932016c1df093613cc27d830d05620aac2528bdd02d200b45c382151aa6076c2f5824b0bc61c4a016c4f303be003c15584fb09720c0c5a182af05620c2426f80630cd211c42258743003a0f5419b878d0f1600dc017802d13f51e3653f8c5515d91e2e3c58af114ce2b8c21c895c8f1734445fa478995ce315453c477394ca29cc52a842d195a0a02101c42f04051c9e62a82dd13e10b86393877314d20b844fa477385b20b744fe472793ee29941738a7682632ab40988aa48b370cdc6a242c982fe0b222aac00f0aa9148e266852284c3125c13045998a2216b226cc00f09b114a620585288367003c0d944d38b3a1dca0ecc5f90e4d051e26981d8817b02f40a340798c0a1662034c59b00d101c603c8071001e00822bac4950ae91c4e25b800f08e2105c23246678ed21dd2252c00b0e2508460a18210802312943338010807300e400980808f0f07840f4803900351bbe37788668f0b0e841cf834d07a91e0e33484708f030d94143477f87aa0f4c1c783668efb0e841a681328423003c108824c81df03bc0bd46ef8dde21b2383c82910461c1c416477b82861bf23bcc00b18b51dde4e782e913a91dd61df83c311d51dce10682488b9b173425683d08a7f14fc20b421183ae084412547398836128c39c832e8e6f1cdc61c457f962e29f457e898513c511f6007847d0af62e12239c60108e613fc265857e8ed30fa41dc87688ee30f541c683668ed30ed446245838ab2160a3b3cd3915890f961f2832e8b97181c23942d18c02172a04ec09d05a10f8e1f182128ec711fc1fd475d99b61d5e5278c5515491d562cb832e8c3f05fc5e0461582e2185430f82208ea715dc0db401f84da007a2b9c221066204fa1d4c5730751199e0a48cf88753189c295404f809e199a0d2c1a511960ea446141a5877206923a8c3ad11091d2e28685468e8b204c4358867115a218a2adc55b17fa0fea2aec55d08c90c8e08b83228e8721ac409884d1646219a293c00f0a4e171a394c409082a151a213c729084d1d064f38b1d15022614580473b949e2734559898515551ce622a855e8e6f2e2c5c1457f8a4e15fa39ac43515511cce11687e48e6305d45a381fe8e5f00e409a472d8e3a070a191c32306ed19261c086488e5300fc09a47278bf617cc47c4725886e10ec64b8a888e47025417f471d88b2184a388c50d0a260d9a315c1250c551b7e16c8b0a87c70cbc1f186de8e1703fc01045238996148c5a247038a26286231ac63503691bfe2bb86128dfb035c068817a8df32cd419646f7891e0aca37ac3bb19451bbe3838858837715dc0dd46e3830606043f946df8b3a0fea1f2c3e50aba0fea36ec2b306062e02369cb7b0bbe1be235dc29705651286250832e8d5b15cc2bc832e8d57126c1fd46a798aa282a351c0cb13f51a1e01388c68d03097412f816d17ad19fe0078601091a171a33ec00f084b180421284fe8ce309dc1e8466d8bfe171a335c0270e9906fe0df8b888cd3143428a82208ccf046c0bd466386822332108c21107f519863028d528cb316fc286465185fe0c3a321c42d0ce118fe21e800f08ea182c278863e89c7322c2c0844309c518fe2f583fa8c77082c01043998a320e6230ac0eb023504ce28c839e825b182c1c0412b825604b4099459f8d5a1c320ecc2cb0b3e33fc17f414783b2051c5e641338c2a2eea08ac115026518d602d805702f5182621b8ba28b3316642e442d385a60b44250839c84c309841394007800e182202cc00700b10d2e003834a84fb001c13e4627800e355a311c0071abd187e00389b48c33001c694455b800e156a30ac0071911144e00385128a1b001c2864613800e270a2bac0070ae917be0038b568703001c1c04515800e14522f6c0071165108e003842281e3001c07845eb800e2f7a027c007009d165600385948aef001c5b6446d800e1bd21f3c0070aed0f8e003861287c3001c5a0432f800e17ba0bdc00702f50b2607d863283cb0ee42364007927e079400389a107c20f8c5f783d083cb25bc1578913127e0f841f381e50bd60b244d3830f09f226ac2b78c3b12420b6c19742c988760f841f382c9185e191c5998c4b061d17ae1f083e712de185415689a7061e30bc21784df0bcf191c59986a283cb244c49f80c703ca25bc30a82ad130a269a0f2c0c7122624fc21d828303ca32122f0c40d091115be1748c3a8ac7188c248455388ae0a921b0c0e106c1140621c8cdc883f1b4459480cc800f107c1d180070bce178456d44938216229a003c00707c20f8c2368c8f11a911b61d383bb119d0cbe1f183e7065d107e00383e30aa606961da88c0800f) (ReplayFast.packedGroup 6 0x11465981cf19e6313c10b821b0916126c19b80d1018e003c0a181cd0f1a03c43d680470839011611780690d8a31642d781b715ee176c040819104b6088402281dd0152029c00780d101d6107410986150bda0a7c09f40458b5e003c0ef80450962126c04b80b70416076a12dc0690b5e064410a82fb001e096a17dcaf70bb6077c258868d0936025c64a425b818e02a406883e1083a041402387ae80d308c40348443001e096c0408cb3183a330424584970936348410b821b045e0ea419b830f0dce2b0c159829705aa17c40e6811b0f45096e034800f061e0acc3ca82fb0cb214ca102c0a31079076620f83ea82370b84081813116fe0e246ae410386fe214a034c22f0566123c187829b05ea0a5c03480810236076409f836907a61dc45148b7503ba040a09fc3d50b2206941968a3d15222ac45758b1713c604fc2278d11006a158a0eccd21045603dc10a82470f221d140ee801c823701a462c830f05660a5c0408d210abe08bc2478bf905360bf425381d9040a0da41b383d3181e0e3c3b8811b02f6096c2804205894e1b9c2b9875d066a080441f41d9845603dc37384a5066a076424086d10de62ffc423880d115a2102034c6f70c0a145403441a787da1b4437986cf097e08ac0d3820509da0b842fd84ed1aaa2ffc1c48838834f144c3fb40698dee069c302826302d207745068c6500d2186419b87b50442186c3c785c88a2b17a42f28500834f0c3c37b860504c605a4007851d00d2069c15945138bf61f241c487e489bb21ac0c98846894b1e2c43341a7866e348430284b50b4e08ac26e829705ea0a6429985130a2a1c4407b81a70e8901a630282b3061e12d400784dd052e0bd414c85c90a66129403483d08f6b034c1e5823c8def181428e830f0dee2fe23d9c0a30fed1ec610a8d088f5f0cdc3c687ad14ce27641e086d48f5b315468d89c68f57315456b41cd8f122b5c5338a9715ca073455f478f86a2050e3c78c5502862b5a3c7c78f14c51e265138c551465138e63285d086732abc19c8aa48207067c08180450442138c1b341a78f1200dc0d38af08f53020462c844319e6330417f477f8c360bfa1d4cc590752313a2f6c36906ce1dfc2f647a7866e1d5a3d1cc55149d1dbe2dc85bf0a5e1dba17ec2fd05651e865288c3b154d140628082b288bb271c63d8a7080af017c0da845d00ae0bfa313c50705fd15a626385d883b307642fb85fd11f9141e05f85688a03189c26e832e84ab177c12a41a78a0e233455e85070872069c60a85008ea30ee43a8478b8fe6222c421878b111915762ef8464847b177411e42a3854615723b7c5770a650de63b783788f3f22a4128889c8f3b316460e83a08b931e5425dc00f0976103c2e443c19a2210e42178af487630f041df886c834b0ec40d2479b8bba1dba3ccc48f00a70dec2ee80528ccf199c462479585660a6418747938ff209443f3478f94f6291c53a80a514ad1e2601b8a668aeb15d4139476f8bc617a41f244af93f6299c16e8a7484ff09fc25743a18a320e8235bc769078223522f5c5fb0d6e17ec2b3455b8bd6156c230476b9a6e2eea3aac04b193d11862f584608e472d7c502470b811e1c8a381c9d90196282a373c7e50ff21fdc3e487f30d1f17cc328c1870711027e3f987f90caa1f9a027c09f009d09fe347827e8c77219c436865510b109265ba863b049118565ba824904160934010817102e601822f0c03f03d1156e0eb83fa89d7087c6268222894b0f4438182768947067c0ff852a84eb2a7c13a8a2c89431afc3b3449d85b62c1a230cbd507f50b56197834b0abd07fe24f84a307cd07e607582128207040c38541e382d60a720dcc48f06ea0ddc2308918832f18646648212830b28cc51d83391479050e55f8ae915ca029454b403995d6315453e40118022035401c40ef801e1072075c0eb01dd00e601c801080df01bc16a41319aaa2062069c6050ea901be24e84a080a72e942ad4011855e0042016c5ff0b9100460f4801103e233a40168063032e097c38d85df094a014c03780d309323074659840d043e088c01d84eb042607fc17040d385560044016825d02da097c2ef871b03e21942037c011005a33a438d825f0bbe065c68981f100dd01ce5a181de80df014c25281f9005a073c1118cbd007613ac62d876f0ed6211c44888950fee206c44680cf030a161a027cc8d0e4d00460f482ab03f200b4098807300de16bc0c886c503c6077c57b81cf093617742ed80d3097a0044206814300322dd404d8213009e08841ba801d06a2320a0a1c02118b6046407883e10416050c30a80f4826304c4119802d00c612943c48c8103be2da437382f9037217823c4c4a502620aac119802d00c62da418785cf0bc30b8462d81ff8bc235646aa8b2310ca1f943ad8759019e20e2098c1f90f1207e43c7802d03f212940ef8b69061e04c468c82f705f206e462d8d09042e08543ae41b9893607fc0dc8d5b16e51e466848af307a51e3e0ef8305168604c23c5c5f90c511e265528a0305d22ad23b9c2430e87317c109472798fe342461c45e190a6222c5918818822f0dec1ba81171a5915e620a85e083f307e40cb823303f1138e0cf80f3183e0754010446d83be126c13943a98af20ea2216cb39141110865758c3b14f90dfe1008838866b224c445865510b90b8663c88908373))))) (q (q (q (ReplayFast.packedGroup 6 0x1c22180090a62316412d853d183a330400e81df00c20dfc0478357043a03cc2218cc1183a0dfc007830f00720244008807705560bea048c44318b2096c68982b3052e16640bc408f888614c462c825b183a0cdc1b180838432050a030c0070886002400e800f069e09741e981690f3900e6061829b0f5100de2ee855c803b00240168007003a2fcc0e7401d801200b400384430a62316412d8cc103be22945b4837e8013347c11780070436001c007800908ea13dc278850d08e1002600e8309000e003c13e8471001208cc3944009800e14f400482171a1207941e98231048e077417686e68013001c10b8bdd1a42182c0b4816b02da12cc0038443094e003c279827d06061d2c238833700120a7401b863b00c20d3c1a982a50071018619b80f5011e0a9c0a7828500c20e6c0108751010609ba047c14303ba030201bc31f0dba053c1a9839a80131a5c03940079a42001c25c8008800f0a8c68f822f000e0a8c00ecb9f0021001e1518309000e347c151400785462e7c1178007003a00dc10a803f0cbe02aa01bc2a3001e001c00e81dd09a611c423a8a2904422f740b4816b02da004c1e9824d053a1bec2f18b630e260d94153813e803b001c00e82a31a42085468483d303be003c25b8d510e4e03dc11584b317ba05a40b58b8b049618fc23884170bc60a74373803708ca0a9c069403781ee0cc4409886710c61bd4436401d800e077c0ea800f054635446908221041a082c122824308e204b45ee860b02d605b41a5875306060acc0308b4300421b9c3c2828507a606941764007800e2e7c1514007845e07ac00e803f03ba0a8c0078c651776004c1458105010602440478337042a129c37d863b006e16d41a88757012e11d4278800708e1025e19b832d0f1a0a9454889e304762baa01bc3370406050a00ecd21054607ac10a84f917ba05ac30581df096612dc00780370f360de466687990b6a06dc00e8096806f2f740b4860b03be129c04f863b09e60c0c5a183311aa6316c0418c83066e00dc1b0835504070d6c101826e86c31c0c552426f961e2a445608a7d13c609bc1b043318dba2d3c1aa835b01462874101c39b0ea107ae151822103d6182c63284f30c3107ae151800f0c1607ac23a84f10f0507ae15182210c1626e426f84a7013e13cc30c801918b607ac31d80a3143e280c10189fa85db0bb4558431f896613ec279866908e216942bb42ed93c6032c50e42a587860ee444742a39a420022130cd3d0445065e6608461032d053e1ac8c4681831e24503814f018108ee015823a847b004c13041e583ca08f2150c19d0edd026e04d877284cb003c132429f89ae0a8a13bc4190b95096e0cf86aa821f043c1b74255845a0c7a129c5190ef9092624f87388477113c2b1421f8bfe149a107c02b0c8506ee26084c30db1069e2a683828343221c1d3888c8237097c6a7825c81cf08b409840d3803a1d12060c6a7095d02f61b9817a80170a7c0e4400980120204007800b005a034c2228221097a125c24d81df18ca004c02082490425002e05e800b1a820024689808116d2097c2f885db0182077c24d84bd088a13ac5ba86e7023600441598d61199d03061118081001e004c0ee803f049213aa004c00919d102f6005800f017a00b40048445018102f65f58ce9010213aa03cc3b10ccd002e117822319d2087c04080e70426002c03c829f03bd002e04080e7042631640098bbb03ba02440058bd504e6071203cc46d039100f62ee8cc480470acc18082a48017084c05e81bc80132da40698009005a181425d841500f211141c482208013181425a80d3001e00b422285bd00120d34110833103420f9426b830e8013034c11085bd045e1814016844504c605b4004800f003200541078c65041606ec1328c5a801312d401684450c0a003c131816b06f205b40b48231045e004400480d3044216f41d1800b141a075410680210a660a842bb80608017098c0be80d30442129c30c82130de208c411781a70949002606985bd045e18142d3802d088a00240058023007a010414281bb07a2098c0ef816904ee2d0c0db8c8d0e6e0bb414c823b07020e3c12986830d0a2cec32581a308ba29fa11ecc9104b5034e0168445193605dc02180d318ca318c11e8cc106d108f664d8177008609541b440d3805a11146828c9b02ee010c07f81df093612f411e825501a631fc1b4438f94622b74570866314c50e261098c1f001a1e021bfc04118ca0da2060c4bd18b2020429480c10aa9015e24785cf00ad0da600782a70c4e0c3a1b3cb4f00590cd6157802c865b0f046888a6f085629aa016c02d045e0bf66a0801085f7003c1308c650c4d05260a483a0853f0754105807084c3003c632851a80fb01f403d8010818b212444982010ff101161a78c22805b2da4022802d0189096e46a83ad11e903161178574812f0314373402d8c0a098c01686c502da01141178233087a1c64229845708aa034c3bf830e805b1814022822f005a16e4324402d808a08bc12d86050976115c12a802d00f21b1404b830e805b10f45c482610af600b212dc22f0c0a01142de838104661c620e6c2a9195d025e5fc81df18b6025c0dbcd431871025e04b82fe808b2da402240c5818a1c0c61d86a3138d02a60c183f280d322541dd888c808b08c403486c5010231640c88d1d001e) (ReplayFast.packedGroup 6 0x9b401986890c8a19343258b3b0a9e1884370801f16220d340c582af16a6102415389e515fe012c00280670c1e023415d8a99194e0a44549836b1432005416b80f103ea06f2033c9e515fe00cc07c8066800b29fc57f804b16222cec01989a3134a0654584826d000a183c06d8a1906d608a41ff86c915bd0016025800501120aec04580fd05220a4c091811f0aa21c7c31e401f94fe2c241228341057a140c06f8033032a09b4344801f0c8a1ac4307831b051a0a9c57f428396120b7c58b427f8ef6319213ec3f50b820f5204fc0e5013e3192122cc75180102fe05f82cc836f12dc0db41b1861a0912087c10f036109be007855a84cb2da43c840c987761c340648654848f018c23381c883e707cc0b38bc4848b126c36284bd036e1c6a121c1b7097902ee05d826484771b140034215984a0e2c20d809906660b5c078421385d204ba0e3c2f51891006624c838b079e332c00c83330c4610342e184fb183903be07783e480ff2b0c03f86eb1702154c0e3421182061f92097c02b025d02f605e832e841f08bc0e44207877a331a101c4b90cf907b63b581e883d7001c0f48d37177604d20f2c30d000d075e3cd837483ab0d2430441bb85d21af20dac0c7083a011c36a41a7885e179c3084197809605b20a7c38b18fd04be2748429041e0ff413f410785ea0aca07fc49d163102de33281ee80e301c400840b194b60b6c52f40a78616001a04fc0e30df9026e06f8027089a2cec35881bb0db231ec18e82bf01620bc2041c60b174101862e2806080b312ac55a404f800e13fa021c04f02ee08cc0368043001e041c07f80b70b5e085418680c70d8a027c008841d014e011c02c8171032e04bc04d802d054e020a04dc14f03ca1ec4152809a829f0c3403b8c51029d016657b85db00da00443628177001e064418680c70496016404181e11872076c1cf8d0d026d020e18680c7005a06dc2ba8355010615fa083c043032201b4186810507c203441b381e8813f0c34258833503d1013e5b48233061a013c03bc0770bfa2dc203bc88b0bf22232027c09f042a013c0d3879110b5013e03b81070086003c07f80b70746013c09d80f709620284372404f820e0d441ad85af042a064418686350d8a2bdc01681e1009e35241e941a784a21b144474127830e081c093414f80da0c3440c88911116214c0c3838707dd041e119822b00da0c346148107103222444458879182e214a083c1070bf2053a083c06d0d8a223c40e887d180a215a04fc21b0b5e01b40638ae114c610e404f8c57036a2a3c141807d13ad027e19b835b0f55010e2f0830d008600b204bc09f111e21fc1908096813f0eec1d388830642222200bc30d002e027c3fb40178bae0c3418487f3173e1f2443286cb0d522dfc0eb87ed002e2ee425f84cf09a21fac3f18bc504b202d45f082890bf61fbc1bd8c0d020e1f940ea81a70fe1075e5cf81d7061a0c243f985fb0f921a7c36586a90d9e18c400b87ef1772175c26784d10fd61f8c30f89451789075e1158d1e83ab17ec1f586cf0e0a1f943998b2306561a1c2d94017861a003c00b84250ff1005e04f85a7002e175a04fc09f001e11ca04fc30d0c0e13fc26787eb17421f8c668800f0ff20c243f9870d0b3e1b3415a86370a461fa41ea82b70fe20e7c5d8813b013e1e4c1718638802f0c3426887e304b212fc3fc83dd19a21fdc2f9854b03aa17642c7858d0fce1fc40a58be300221f24085817f16d2005a0eac30d03a9005e18687f309a21f8c12c84cf0fd602d425f87f90bee0eec00b859f05e61fc415a82891939075630b870d06121fca0e7c993139907360788d2c82e70f1c190845f07f2178c5ac416d805223da079c5cf05fe05cc0b681751a2a1bfa077c29f0a3103ae2fd8650806f07a406880d70b5e098c075803681371bbc41e81ed013503ae06b82630be20c2c117806d061a031c15380ef1032222c448865110a5026e0368867102621ac596884c806f029c00782210892078407580f3083a026c3a1805901222e2c01b406580ca285c63b41c585be2b920dbc4450059062e1a68286826f07942bf41119732171a079c19d01d60784079805b083903be39d87411326209c274837101a7012c57f407b8772034a036c07b046201b40c58137022203bc55c41a5805a07a20cbca110399053e2fe888c825b10d4096414d8e5a072209cc7250271050e17286de806f00dc1fd409d8726027209fc14d0cd904be5598a4f19ae2732096c12d150a10c4543412d885e10ac2148a8881eb100c53f408398b2229404140f382f603ac04d40d3875a23c2061c4e10b51030644588670956223a04bc3af07762212048c1d703c1023e2468cd081070e640f24077825e0042030c4430e9500261ec83dd07be2382003c009000e01842df82a109b2354a030c00919d2002400384b9005a110c10b854315e62fcc3bc82868073006410881da803b2fcc0ef40098012001c00e8d21189d007600e803900ee001c29883370012110c62c8c1d04b601841ab808280ef0ab415781c880c3007401c821d00c20d8c07980070012110c2988c5904b6077c660808f001e004c03b809117a2084a048c013037a023a030c01d0072023c00480070886003c1ae84bd00c20874209849b092a0fd40ef8c65002601da047c1c50562070a03bc619032e2f3c0de403996d2)) (q (ReplayFast.packedGroup 6 0x147c0ae85d307b2045c29c8d650bba01844d482e91052228431988d2817b03dc0cf801906ba2f9405e817b1686045c29c850b188e079a05ec17b19ca02740b183f707ea055c04c8ccb0179058e00c80e9123e0f7c1ec88bd05d2021c4d44157803202745a18ce5049e03a448f851f0baa0f7c0b1815d0ba60f2405389a905d222dc45588bf04a2055a0bdc91f02f600220e2cd331351067e10c8018833703a448f82e905ce26ca0c5c0a3101503962ed80e482f70f7c1ee830b060222e4051880281d303a44b6412b82b21a740bd899081d3247c074893d054e04ac350815912f504ae1568c33134903a615682a7055e245c481890b051e0c5435040d5854e25b2043c44303ca34d2026c50901c20132018c18b0b6d006601882af055a006459d82a7010e33dc48b40878062006459d82a7055a0564161897e803300c432282af003226b448889a914da24f2018c03112da021c4cf894f05ca013a018c96d006226b406a8911005604ac49380e9062e07544c8868b07162cec592815905ea25ea095c911005600644d489ad062e26441a88215130e30f449e4035805600d448040e9803226b44d48927130e00d41a4819a81ab00c406a89ad033e0cf41a48991124e04ac074419f98aa24f20cdc14316c218ba018c031123d06561ec80f30602230a0c2c3df07b2002419088dc82a70f6c1ee83d911920c84465414f87ba0f644644031803200c44d44087803226a2018c031054e0ab4157897b02a62692018c96d010e0aa44bd803102be1a2c59d8087056205644884087934a25b40188087029d054e4888cd9129d053e4bd818b02bd03ce1ef83db07ba22e445d8321116d021e04389ad086e0ecc0798019135a0f7c1ed83431352261c1c582e905ea22ea079c9ad086e0ecc018801907be0f6c13386911352261c36382e9078a0bd44cf838b1175021e4d68031062e2642035c28f02b22664158890c80a7013c4a74019830a00640358499054e111415783df07b2001c182830b0e9e1e94029800880d700644d68185088a0abc1ef83db07b2001c18282a706161d3c34687a511c6002414e83a104a601ac193853311ba239c4724019929e067c043804f05ba261c019895b0336269424c89ad0032021c0cd80330aca03cc4bd82f5059e16041ef83d911be24e44724087935a067c0198959033625cc00c818507be0f6c4af815312e224cc0ef8195099219142008503167a259c0a78963010e0a520cdc1850032066a0dcc2dd130d06b63cd8c0c83370f7c1ed83d9000e01f418282a906161d3c00488dd0336238a0cfc185123d03ce216828e81df0f9407783910a320e3423180f2803306144d6894f003225b20cac439169900661a1891f067a0cdc02782dd130e00644c8418b8cb60a3a0c3c1231891061600383df07b203540c2820f06160c14437418583ca0ab4016871a82f71ad418c415f886631ca0acc3df07ba33aa0a1c2db058104960fc822082470c14003411f8286071457740ff81fe2baa08dc2ad0941042e205841b0936092428b4105846633a204dc5410a5e06ca028c5f50e2d009e0c3810b0a9617e44e88bf117921b3c365804b0e0a1aa4085854b030e2fc402885f918122f642498bc90a0611ac013809b113d03f621a843114c103e63028ce9020a08ac5cf87650cfa078404784670b2622345ee8169102e18140868b8507020e8c28f85410a862e0c43b867101f60c440fb40e598060c8466f4039830a343c0928a248037072407c819f003607fc23c852a8037341c21f816f18d21ca407c801b0126070c130803f197e038c072803903ea05ec0c88bba81f303e423b84a281f310fc3948d1f0911006e049806d17761cbc036801a81bf0eec0c1870d15760562045c17f137d013e06f85af01be013c1178d1f011503c6297854107f5022e671851d17d6074408d81d30116072413981e917763194673408b9986001c0f4404f81be2fac02781cb01e2022c07c404f81e2022c02780df15861b4c18740f999d21bba078c1f1011703c45b4808b10cd013e07880df061a1344184860b173e219c409804f109a354c23381ad0b0903c6690886a81bf037c30580f101f212e467480fd10d6041623e827709fe3344265821e81fb03e406f84b90cfa03f407cc0f101f221b207ec46701e203f45b48ce910ce08ac43286cf0e0a0cac42640fd81be2e7c40940f981be03e46b68b6910cd03e606f8b9f061a03c42ab8d2110d617dc409884d070e0e92078cd6d01bf037c078886901f22364690851d1a822da446b85f10aae20ac46883a50d9e095445140f981e2338c43440f181e234846a08b691136207c44c80eb112d03c606f82010fd21cac5b48235046e1ff43e887ff19c6200406d87fa81bf2da460386c500da204c41e886d0ec221a44338d2110d6213406dc70d0d9e1c1426386170d960eec1ec85f9045a19e42a68109165a26bc5fd8b2f013e049c227846b0b160eaa01cc00f07f6076c2ce8038813f09642b4408d9a8e2972045c231109a03ac409402f837200ba044c30d00da206200bc0170fe9019e025845119250196025806480670794016401f82be1b3431b8154800b2c241718a1f16120b6c0028aec802b027c2e84005850601046108a7f163e001451f835b055e0a9c04f89e515fe0414025811d11f5001653f828318422c7c02081951612) (q (ReplayFast.packedGroup 6 0x1f44e98025061a031c00e82a715a22b1c3a68a9e8043016c0108b470445016e21f8b470042016c0ba816b02e230c438e81b30a220872010c05b18620ab403f80e300c2016c5a3819d007e00842cd8c8280ff07045a3817502d603640404061968e116448c817102d607040a6806d02ea018421f81b3013614c4040800700360782030c06d000e2d1c22c8919038204d40368b4701022d1c22c891902e205ac0e0814d023a016c0ba819d0846109c0fe807f1586025426a8101088202940278061010602ac0258ac6815705b421c80fd15a902964e58a49153a1cd40cb4081800e046a032c3c7017900b60148064803b02ac003802d054e0ab411d81b7183a090c62c8411010201f405280a7003a06c406380b1026d007600381b1005a007411d82a7055a090c03e80c7014a029c1a98cf5026d02c667a8133028a16b42da8220814b0294055c71b000d029600380a7036e00b464d80a50d8a0d64142834d07a6104462c8c1d02922f0c1d081690172020409240a58d8a0f5204fc30d0af22e2405d40418082001c65b4099903a22d440c403181f60ed4018408f809e2a7a043c9c516d62782041c9cf13aa1ddc4c54075818e001a039c07302d22f72039c30d000e078469b82a900e6020c20d8b8b03b501ce18682a71a3e001c0f08d3701560aa403980830bae085c0894073861a001c22483d70bad01c6007841707c501be197851900dd01ae134826b15c501860588a5880a72cac240404d811e0b42001c003013d00f600180c28077000c692403580062fea019c0030db500c62fe8b37178d006608f80fe801327644f183451389000e02982a9000625ec019803d003200d4004895b127a26443158927043225546378c2d0099002649e80190a1e00f401a802b006226944cf834f00c200244d48443188e15846378bdb0c8a112c59e825b19e2252a018c035187600c416c82e5130e071c4d44033806a00f400c89a5127a00cc4c8803b00d500ce00c803300d7086c493403384f2315419b834500c2002401989a880a7000c4bd403d9222000c155897a80770cfc6768490806b000c06a897a801304845b081428007014c00189a5051e1a8449e864f0709000e00189a9006a00641ef83db07b2001c091806d06160024471882f0642059201ac003007600c44cd82b1121a056434d86a5006a260c67881dd129100d60c3803080070ac401e800312da0cdc01d8433006a0b9413d868b167601ac0a9830101e500d619b803b003201c401a82810d162cec0ac890d069e2452038c01906ba0d5c4ca4003807a25b448880030866056459d868b0d5e0b9401d899100c300c44cf8215130d014e01e896c80070f7c1ee843305b6050c0018b3d05221a2c49d403d8032111c01d803113760d4c4c8403b80620064188803b1842267c5988927055e0cec0958910807725b4018801900760cdc19f8927043200544aa806d12c22eec1458093130e02944a5403b80760c640268019124e08644aa403b8d661a640ac828f12220ac44d240318032014c01e803107ee01844c880310616001c01d80e9123e249c4d482e919dd01861c58099039900f6030805300620f7c1ee83010616001c0cd88b701e600f445c406181d201841a2899e80c300ec493403187b60f6401883df11c6247c182818b119500c6072803b01d209e400c83dd07b200c44648061069e0e2c1c6819506520f541ec83dd11920f7c45e82970f2e01c44148be70bd20bfc2838bb300ea219a038c3d907be22f41ee88c911421e5c00c851f0ba60b2446988670952121c356858280c30f741ec88c907be22f414b80190a3e174c4508d65105214e41ba88d30bd20b2405f88c307ba0f6446483df117a0a5c0a387970032359419181ad087e01c4159403181ca03a448f801907ba0f6417480a300620c34007811701de2022018c91f014603a417480e5007609e400c83dd07b201cc00781171012001c14b8061125a26041c582cb12ea00c440389b7087e06b2039c91f01d20ba407283df07b201b4039882f023226a404380188233247c07482dd0076249407d8c55126d01ce48f80e905d2039400c807305960712077c9a9099e110c27d84f9096603ba08bc3df07b222f4051880481cb03940368305007603a448f83df07b222f4417811705ce03ec49540e58232001c0724119923e03a4174804f023205444a94119809e00ec4914117807603a413c83df07b206141b188dc81cb00ec48f892d02a226ca039c0e90372247a030c0e9123e0b741748007131900ee01d805381d2247c0dc8052807700ec00c821b03e100ee030807303360f7c1ec88bd00c201cc0cd803b07b2228201dc2f505f20bdc03080730336053c07b80e904f200641ec80e508de0e541cb80bf05961e5c0ab81170ab20f9c08c803b020d055e1ec8797029e00645f385ef0f3610fc083411787b2234c00c851f02ba174c319882881cb0bd403080730336053c07b80190a3e0f6c0ae85d307b20dd429c83771aca178c0b8839d11e618cc418403d87be0f6c01e82f5117602f60b985dd01c900f61ba803d06ed01ce091807280c3067c00c8be5017a018418381171352171424c8cb2822f247c4c8893d12aa01345cd86b880c302f400c80e9123e0f6c1ee83d900c2232447682e905960c0c0e24061817a0bd417b801917ca0d7407b80e9123e) (ReplayFast.packedGroup 6 0x2bbc5718435009601141b880c715ae01a41458aeb0b622b9203cc02b00760ac415682a9087e271c5388a6700962a04219807918ba06ec19b89fb184600546a54079818e032c4fd804f00ef299c21982e505b629f453a807500d2352c53d8cd309de1e2201ec2b1055a0aa401d843f08ce347c3408077038600f203bc25f0bba09740b5837b02d205f42ed8ce903e22aac54580770f4e05ba03bcaa30a3e092c54d8225031e1e7c0b38aaf0a96310c2f58275104101a61ae84e2808b3114519403b96d208bc02682ad0af610fc24484571a1a114c01581e1001e085c034836b053a075c03c803b0e6201142108727003101a62bd821b042e10fc28f8467045606fc00f856b0e0219ec3398ad30e121b0430b8077000e34342298489005607840e58d3700be01a4362809f0e52076c132807e80d302a43f9887f10a207bc034884304821984447407f86c634240bc80ed04fd01e600780f103c62d9203ac34f042901ce2a6822d1795018e430822f009e33a40f8806307aa01cc3d0406b80fa01aa02ac07d0f0d001e02a8d411032001c43c885318c2348400f405591261814082801f04be08ac003887916d2222c1da8d41103203ec093810910a5001e003822b00aa2cfc40c400780aa20640c68b691116001c449870d0d9e1c1433a8d21003e040411881151102214c05988b117ed01565b4888b000e224c38686cf0e0a18c4690801f0bee214c2a68679045a0bbc03a400796d201e429a8055001e001c040407980f2101440c407996d2222c00f80eb10a5015602a8b691115015636288930bee02240bf8d1d003e0e94367825510a50136241847f08ea0794186800f090a13f427a830905520c0c15681e103da072c5a1826303d234dc02680790cd205a40b58c6500aa09bc085874306ee088402280190ddd01e627e84f909a20c3400781e91a6e07840e98055177619a2026c4b90cfe119c007802b009a15ec30085bb07020e8c186800f090a00ac28f80f1061216542a486e3003e2e3c07c4075845a022a034cbf70a76038408740638ed21dd403a40578302028c028404380862da4152404380860ee43a883bf010621da021c3ad077e010c1e688748087029c1be403d9a42350438d80628077025c03c403789ce00f200fc01116d22232008c01f112a004442f80371122163c128818300fd00de008885f027a007c44a82510bee0c3404287f6802321ac04d80370086004201bc86b013608ac5f580571036211c00f88950bee1db43fb81931122001c3058bdd10aa07a40488169021201045c5836d00aa21ec4cb851680232fac4238011016a023a008c01f061a064413185db112a060c448858717d6211c26383e900d212ac34984670136015c00886d71036215401d813b049a092c0d88217006d026e5f5809b0e361fda04dc8470326347c4484057908e01b43fb8193173e224200fc6c50fee015c00f889117d61372047c30510e5015e435805710f60ed442f813d003e22440c183f10d9a18dc36287b302aa101440d405790be21ac00f88910d8a1fdc0c983b9108e26f436586c30106221c5db8141056a21cc02b8bf8803f2e7c00f408596b621aa00fc4b907d2007c0d08d1f04561db4042808f0bae150c33f408f975214b429f4085903621ec07d85b310a9007e68f822b103612e418681830b2e04341e5886b10f61ecc00f40838b2e0f2c2b6407f90d60edc658401f876a2f1c00f83ec80430084603881280430214414807f10561d1c3a487d101062fac0104083810a20a4041882d10461c1c32a8a5301bd02164ab88128043008440f408399c6204a040c5ff027e173203fcd1f045e204a039c2ad055e01fc0278073166232f40e4886a80e70abc039407f855e0ab42c08b3100e704d402781c900e501d635b866680e709d4409405189560142035c0070f0d019e19c8ab0803b0c3400e40638422039c170405f805607a202dc1c9038611640de405588ea1d8a024c50f0df100be4e48c5513b500962ef89ee8043033c2404017802e274c03e808f002e274c5aa8021000e2b42010c279002e274c25386bf05b608f45644017802e00940158020802f005c1568ace80432b145688d450ece0cdc16d82e50042016c5644025804a00ae0f2801c804b005c08d8ace802f119c015801719522a7a00bc467004a00ac5688063048e005c3918055048e2a7c0158ad100922a342338063158a0acc09782db05ca017c5648acd012a309c697838b005d018603982b28057119c0154049889e2a7c0248ad108521904374864f0afa2972024ca5d009210bc03a86d480b72b3410a828b1a1d015656789d314ba30bc3238b33054e2b1c6528a9e805700940034021804a01f44e9830d018e007418282ad15a22b140158021140a1afc0af86950c4a021463e8b6f1529008601282ad158a0c3400e8ad1086601f44e982a9158e012c0358305018e2a7c02782e505b62b34564809d0d2e2d0c59286fd09162a541c5802103322b2c5468d3b00ce11445ae8c5d0ca60c4c203402584e2009403e8acf13a60154036830d018e0074185830501a22b4454f84e9009e2064445887102fe0ee41f68acd0d961aa402d82a7175e2b1c3358a2e80b72b3c54f84e905662b1414482db178a2b244228677184e07f2012c07d159e274c1868a05004a2b1400e8ad104262a7a012ca05159e)))) (q (q (ReplayFast.packedGroup 6 0x1741288207187e1c3c014803500a71534016402f804201440188053078e00bc1af805c805f01e4017802b008212ac2fa8251040e1c543878705187e00a42a58521006a159c2728ab480a701440bb803080a3060c1af80c900b9013626380388093001441d8bed10b100de0028beb00b22162003cb2d0a9a095c5d586cd0dda1b3c38286750c621b2c2fe822d044e04a42d98073135e141406e846b035e195c370866f0a4a082401b84da800b00140034041800a01da01fc005104900ee0028832804f001441b400d804e00fc00686050056150c0888220804f00ac0464025800a008441a84ab1065001602f80051ada0bf2002cd1f009a018402080048033081403740178056173200ac05301990046372816103b100060088001002a006400b4023971616840284019805607a469b81e11772182c2eb84cd004a326410b820b041a112403840179a82021c5b480831a420204075808a802b0054008802b0076348468681e11a6e076c51180851a822da40408083010e1a3c0454015809a0042000c02b0001004600880150402347c00340158022348400f807516d2347c59f80150106001c04380db01150056674802680232da4421806f1a42007c0088d41010e03ac08140118bf601bc0c48b9f0022203442483a50d9e095441c400f8056015400780150a86004c301891b00760acc011834b0b7605da007c52f0a82006400880170556003c3858088803300542a1891b0a5e150401d8011002e041c159800f053201ec00c804f00c6023c0248066811f14dc297808e803300ac29b852f0032023e2e082d4802b00ac0f08543123600ec008809301122da435d80168003000400a408d800232da020c0010081022e0008210811300046614087800204c2042c0010189020e0008d5c81030004170407f80022eea009c0010025003e00781aa80fb00045bf407b801e103a03cc0010fa901de00087dc80eb0004390406f80021f8a036c0010fd101a600087e680bb00043e74051801e0fea025c0010fa5011e00087e0808b00043f9403d80021f2201cc0010f9500c600087da805f00043eb402d80021f32014c0010fbd009e00087f8803b00043ec401780020c3a008c203009a347a002c1e503d100063628c071a3a005c00e85fd002200a4002807d00da0c3406385af0e3608ac01581a503c20c1405081cb004e1cf439f880d101e302c0108099102a060c38688ff0a9a06a4017859f0c2e000c235846900020ae42c4861c804f219407586cb0eb21d6c427883915a61aa4018802703e500a6036881d030621941c38856803b0c346038006802f0c346038007060a00ac0f08b4303d202840c882630bb6003c60385af115e0014185807d00da0c340638817111e007c42188510182219c437817f00a2318402e885b10ee00bc4428bb1064a2f0c20e834f008e04e462e8aee800b01f4156801d054e0014014802d061a005c53f808d045e001c2748a4e802f007400282ad00fa0a9c016812d018e005c01c89e4802f007400282ad00fa00a4186803d13d2159400b822f039e001a01ec07d055a00741538005005200b418680c7130a2c0c2b28017045e001c2748aaa805b031c3a04029854e0074156807d018e1d0400282ad003a0a9c0148017045e01f418680c7025a001c0e7803d15662aac0168a4e807b209c274803981a61b52014c07d045600a2002c447000a26ec02f4005818e01f4156801d054e1d04142835906a6001401c8ab3139a2aac214804b139a1b545274039818e01f4156801d054e2cc401c8741009e0bac01e89e5143e2bfc04a804b19aa03d201ec0c700fa0ab400e82a70e822cc4274803d13ba27140d389c6807b01f459880c7055a00741538741061a013c01c830b09d201ec21482eb060a00f45098095001e0b4c0a281b514e100f6063898519421d32002c0c700fa0ab400e82a716620d6401c873b009e001416f8a3913be19ac57c403993c628f458b8b1915fa19ac55840298b02072400f4015808207a2004c03b0562002403681ea801300ac0f482ad05620aa401d843f001215c423b8487005600a401c89d913ce315461d82e505b60cdc4f189df002a01d404340398056005c01e8045187631bc021864d0c4218b40378079024200e451b8af90c5601d457d403998de1934310843b18aa005c02589311472003c03a8038808b2bbc5718755146500f629e80148053293c004802b055a299c540804f05ca0b6c53e8a750cee025469883e680130ab4158803b002e00f422c802b0012293c4e38a671502013c17282db00ee29f453a830501a2035c33b809d168607f430940098076005c01582ad05620aa40048aab156a27343ab804b086a0cdc62280151459002601d82b1002e00f415682a9008a315461d8337002a00a403489e70012021c16d807513bd01a6297803b18de1934310801700d201ba03ccafd126228f2037cb0112622902034c43f18de1934310803b08b2005c16d8069147224c457c406997060782014c03b0052005a022c04513b100a601582b1055a10fc03c802913b2279c62a856f066e27046118015010d00a603c802b056200f415682a903d200ec01481a30c9a18b40158459033a10fc0228c5508760cdc2a38c23002a142c58981210072012c51b862b15f500e619b816d188a00e451c827d0cee025403740458052) (ReplayFast.packedGroup 4 0x1440b8015176a002a00dc02100220064671802b003a00ec0c1802703c2017c117809300fe022406482230392097400d803f0a8a11ec0b48022803b000c0158201156a064c01240198c1a147400c8c37000602bc008800517da2072009c22300fe017a003c239000d00460158011045e017c009805500b5006661b802080230044421802b015e2124002800100390046014801f00222124202880d01d620e2008c0110052007c0378005077620e400380188023004400ccd411019004603780050bfa0ed400080fb00320042014c02b000a000455a8105109212ac41e401d80b220f2005c0b70901000e0018035008d000e020802116d200c4015801d0006169c25583d30caa26c402e8beb009a002a00ec003003a0e9c1d78031015e011a005c003003a163402085fd058e1b2c01980531a4200a2001c0030062255c01e4003805e00d402380410306012c02e85a302960934125870d0c2e0eec2fa8039098e00b401e8237045e00a42a6800300a216ac34984670015014601a8047007a017c050822f00a2088c07b815a80a3010428f83470041012e38686cd0dda18dc365867b0776163c128823f03f60b1432e40358c0a147401e402f805e011c015860504be017c00784ac805f01040108051006217d40178065060201e402584c506be)) (q (ReplayFast.packedGroup 2 0x12c01b800b0091000600285f509562da4001807d000218a4008805700862fac690885b003e001c4254001800a12ac022865500d22fac008800108b50036057800c800700145b488170306000c5f5881100962074006cce90c0a017c007800d002d002e06780108007350400c802b0022000c056801b0002) (q (ReplayFast.packedGroup 1 0xc000823100062cfc000400380d6083a000c00d00022da444780031a42007c07588568003000c5b4807d00560014000804f10ce01b43af87610e1a) (ReplayFast.packedGroup 0 0x18009000200ac69b8012800308bc11880008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18321 : (runProg 6 (evenMask 217) (s18321,get4 s18321 0) p18321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h14 h20 h44 h78 h82 h86 h88 h90 h91 h94 h96 h100 h102 h104 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s18321 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4875 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1192,(R Z6949 u88 88),Z1192,Z1192⟩,(R u49 Z2518 49),(R u127 Z3292 127)⟩,⟨⟨Z188,(R Z5300 u20 20),Z188,Z188⟩,⟨(R Z1736 u36 36),(R (R (R Z7285 u44 44) u82 82) u108 108),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u100 Z2687 100),Z3596⟩,⟨⟨(R u90 Z501 90),Z5959,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z7789 u44 44) u108 108),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z2912,Z3858⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z6595,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,Z2300,(R Z3121 u108 108),(R Z4456 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4987 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z7029 u44 44) u108 108),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,(R u113 Z2537 113),Z3357⟩,⟨⟨Z247,(R (R Z5621 u91 91) u102 102),Z247,Z247⟩,⟨(R u100 Z1801 100),(R (R Z7512 u88 88) u94 94),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u113 Z2743 113),Z3651⟩,⟨⟨Z573,(R (R Z6084 u44 44) u108 108),Z573,Z573⟩,⟨Z2110,(R (R Z7848 u44 44) u108 108),Z2110,Z2110⟩,Z2977,(R Z3983 u20 20)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6676 u44 44) u108 108),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2347,(R u127 Z3165 127),Z4624⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5216 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1471,(R (R Z7165 u44 44) u108 108),Z1471,Z1471⟩,(R u113 Z2570 113),Z3465⟩,⟨⟨(R u79 Z343 79),(R Z5797 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1892,(R (R Z7623 u44 44) u108 108),Z1892,Z1892⟩,(R u63 Z2808 63),Z3722⟩,⟨⟨(R u15 Z634 15),(R Z6220 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2146,(R u90 Z3009 90),(R Z4056 u20 20)⟩,⟨⟨Z1006,(R (R Z6726 u44 44) u108 108),Z1006,Z1006⟩,(R u14 Z2367 14),Z3215,Z4720⟩⟩,⟨⟨⟨Z139,(R (R Z5278 u20 20) u102 102),Z139,Z139⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z7237 u82 82),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,(R u113 Z2635 113),Z3524⟩,⟨⟨(R u1 Z426 1),Z5824,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1933,(R (R (R Z7726 u44 44) u94 94) u108 108),Z1933,Z1933⟩,Z2860,Z3774⟩,⟨⟨(R u15 Z732 15),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u15 Z732 15),(R u15 Z732 15)⟩,(R Z2183 u108 108),Z3071,(R (R Z4219 u20 20) u102 102)⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R Z6869 u44 44) u108 108),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,(R u127 (R u79 Z2437 79) 127),(R u127 Z3251 127),Z4750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4890,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1260 u26 26),Z6993,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2525 113),(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u1 Z207 1),(R Z5306 u20 20),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1765,(R Z7292 u82 82),Z1765,Z1765⟩,Z2695,Z3620⟩,⟨⟨(R u15 Z518 15),Z5992,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z7809 u44 44) u108 108),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u49 Z2932 49),Z3863⟩,⟨⟨(R u15 Z767 15),(R (R Z6612 u44 44) u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2319,(R u63 Z3125 63),Z4496⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5025 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1366,(R Z7085 u88 88),Z1366,Z1366⟩,(R u49 Z2542 49),Z3399⟩,⟨⟨(R u86 Z285 86),(R Z5652 u91 91),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z7530 u88 88),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z2765,Z3680⟩,⟨⟨(R Z590 u44 44),(R (R Z6152 u44 44) u108 108),(R Z590 u44 44),(R Z590 u44 44)⟩,Z2122,Z2994,Z4004⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z6683 u44 44) u108 108),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u14 Z2355 14),Z3182,Z4640⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5221 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z7203 u82 82) u88 88),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R Z2593 u82 82),Z3491⟩,⟨⟨Z356,(R Z5803 u102 102),Z356,Z356⟩,⟨Z1897,(R (R Z7662 u44 44) u108 108),Z1897,Z1897⟩,(R u63 Z2826 63),Z3756⟩,⟨⟨(R u79 Z659 79),Z6327,(R u79 Z659 79),(R u79 Z659 79)⟩,Z2156,Z3018,(R Z4087 u102 102)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z6762 u82 82),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,Z2377,(R Z3226 u94 94),(R Z4734 u20 20)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5282 u20 20) u102 102),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7253 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2652,Z3553⟩,⟨⟨(R u65 Z441 65),Z5843,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1943,(R (R Z7754 u44 44) u108 108),Z1943,Z1943⟩,Z2872,Z3800⟩,⟨⟨(R u79 Z742 79),Z6548,(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2188 u108 108),(R Z3094 u44 44),(R Z4244 u20 20)⟩,⟨⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R Z6877 u44 44) u108 108),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,Z2454,(R u127 Z3257 127),(R (R Z4775 u20 20) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4925 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1280,Z6999,Z1280,Z1280⟩,(R u113 Z2529 113),Z3318⟩,⟨⟨(R u65 Z225 65),(R Z5310 u20 20),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1787 u36 36),(R (R Z7388 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u49 Z2717 49),Z3637⟩,⟨⟨(R u79 Z539 79),(R (R Z6011 u44 44) u108 108),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z2083,(R (R Z7834 u44 44) u108 108),Z2083,Z2083⟩,(R u113 Z2947 113),Z3874⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z6655 u44 44) u108 108),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,Z2329,(R u63 Z3140 63),(R Z4592 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5047,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,(R u49 Z2546 49),Z3434⟩,⟨⟨(R u15 Z315 15),Z5696,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R Z2778 u22 22),Z3697⟩,⟨⟨(R Z613 u108 108),(R Z6184 u82 82),(R Z613 u108 108),(R Z613 u108 108)⟩,Z2133,(R u90 Z3001 90),Z4028⟩,⟨⟨(R Z941 u20 20),Z6693,(R Z941 u20 20),(R Z941 u20 20)⟩,Z2359,Z3197,Z4684⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5243 u20 20) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u14 Z1510 14),(R (R Z7211 u82 82) u88 88),(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u49 Z2610 49),Z3498⟩,⟨⟨(R u104 Z383 104),(R Z5811 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1919 u102 102),(R (R Z7680 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z2841 127),Z3761⟩,⟨⟨(R u14 Z689 14),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u14 Z689 14),(R u14 Z689 14)⟩,Z2169,(R u63 Z3035 63),Z4108⟩,⟨⟨(R u86 Z1052 86),Z6821,(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R (R Z2396 u78 78) u102 102),(R u63 Z3233 63),(R Z4742 u102 102)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z5289 u20 20),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2673 u20 20) u36 36),Z3561⟩,⟨⟨(R u65 Z450 65),Z5863,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z2001 u40 40),(R (R Z7762 u44 44) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2886,Z3828⟩,⟨⟨(R u79 Z747 79),Z6555,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2230,Z3099,(R Z4248 u20 20)⟩,⟨⟨Z1154,(R (R Z6903 u82 82) u88 88),Z1154,Z1154⟩,(R Z2478 u40 40),Z3264,(R Z4779 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4934 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1324 90),Z7014,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u113 Z2533 113),Z3325⟩,⟨⟨(R u65 Z233 65),(R Z5477 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u100 Z1797 100),(R (R Z7480 u44 44) u108 108),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u113 Z2732 113),Z3644⟩,⟨⟨(R u79 Z556 79),Z6028,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2105,(R (R Z7844 u44 44) u108 108),Z2105,Z2105⟩,(R u113 Z2956 113),Z3880⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6663,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2342,(R u127 Z3154 127),(R Z4608 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5209 u20 20) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1439 96),(R (R Z7147 u44 44) u108 108),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u49 Z2550 49),Z3456⟩,⟨⟨(R u79 Z331 79),(R Z5790 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1874,(R Z7566 u88 88),Z1874,Z1874⟩,(R u86 Z2794 86),Z3706⟩,⟨⟨(R Z617 u108 108),(R Z6204 u82 82),(R Z617 u108 108),(R Z617 u108 108)⟩,Z2141,Z3005,Z4044⟩,⟨⟨Z966,Z6713,Z966,Z966⟩,(R u14 Z2363 14),Z3208,Z4704⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5249 u20 20) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7228 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2624 113),Z3505⟩,⟨⟨(R Z400 u88 88),(R Z5815 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1929,(R Z7694 u94 94),Z1929,Z1929⟩,(R u127 Z2850 127),Z3765⟩,⟨⟨(R u14 Z695 14),Z6455,(R u14 Z695 14),(R u14 Z695 14)⟩,Z2179,(R u127 Z3050 127),(R (R Z4201 u20 20) u91 91)⟩,⟨⟨Z1063,(R (R Z6843 u44 44) u108 108),Z1063,Z1063⟩,(R u63 (R u15 Z2411 15) 63),(R u63 Z3247 63),Z4746⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5295 u20 20),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1712,(R Z7269 u82 82),Z1712,Z1712⟩,Z2682,Z3579⟩,⟨⟨Z463,Z5870,Z463,Z463⟩,⟨(R u104 Z2007 104),(R (R Z7771 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u104 Z2897 104),Z3832⟩,⟨⟨(R u79 Z755 79),Z6568,(R u79 Z755 79),(R u79 Z755 79)⟩,(R Z2238 u108 108),Z3110,Z4356⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R Z6911 u82 82),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R Z2503 u108 108),(R u63 Z3269 63),(R Z4783 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u32 32),(R (R (R Z6954 u44 44) u88 88) u108 108),(R (R (R Z1204 u20 20) u22 22) u32 32),(R (R (R Z1204 u20 20) u22 22) u32 32)⟩,(R u49 Z2521 49),(R u127 Z3293 127)⟩,⟨⟨Z194,(R Z5302 u20 20),Z194,Z194⟩,⟨Z1737,(R (R (R Z7286 u44 44) u82 82) u108 108),Z1737,Z1737⟩,(R u100 Z2690 100),Z3598⟩,⟨⟨(R u90 Z505 90),(R Z5963 u82 82),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z7790 u44 44) u108 108),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u49 Z2920 49),Z3859⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z6607,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,Z2303,(R Z3122 u108 108),(R Z4468 u91 91)⟩⟩,⟨⟨⟨Z35,(R Z4993 u102 102),Z35,Z35⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R Z7030 u44 44) u108 108),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,(R u113 Z2539 113),Z3359⟩,⟨⟨(R u14 Z262 14),(R (R Z5622 u91 91) u102 102),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1808,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),Z1808,Z1808⟩,(R u113 Z2744 113),Z3661⟩,⟨⟨Z576,(R Z6115 u88 88),Z576,Z576⟩,Z2113,(R Z2989 u26 26),(R Z3984 u20 20)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z6677 u44 44) u108 108),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,Z2348,(R u127 Z3166 127),Z4628⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5218 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1490,(R (R Z7166 u44 44) u108 108),Z1490,Z1490⟩,(R u113 Z2572 113),Z3467⟩,⟨⟨(R u79 Z344 79),(R Z5798 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1893,(R (R (R Z7638 u44 44) u94 94) u108 108),Z1893,Z1893⟩,(R u63 Z2811 63),Z3733⟩,⟨⟨(R u79 Z656 79),(R Z6232 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2153,(R u90 Z3010 90),(R Z4072 u91 91)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z6731 u82 82),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,(R u14 Z2368 14),Z3217,Z4724⟩⟩,⟨⟨⟨Z141,(R (R Z5279 u20 20) u102 102),Z141,Z141⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,(R u113 Z2636 113),Z3536⟩,⟨⟨(R u65 Z434 65),Z5828,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1934,(R (R Z7736 u44 44) u108 108),Z1934,Z1934⟩,Z2863,Z3793⟩,⟨⟨(R u15 Z734 15),Z6539,(R u15 Z734 15),(R u15 Z734 15)⟩,(R Z2184 u108 108),Z3082,(R (R Z4220 u20 20) u102 102)⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z6874 u44 44) u108 108),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3253 127),(R Z4769 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4894,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1267 90),(R (R Z6996 u44 44) u108 108),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2526 113),(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u1 Z212 1),(R Z5307 u20 20),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1783,(R (R (R Z7315 u44 44) u88 88) u108 108),Z1783,Z1783⟩,Z2700,Z3632⟩,⟨⟨(R u15 Z519 15),Z5995,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z7810 u44 44) u108 108),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u113 Z2940 113),Z3866⟩,⟨⟨(R u79 Z789 79),Z6616,(R u79 Z789 79),(R u79 Z789 79)⟩,Z2326,(R u63 Z3126 63),Z4500⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5026 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,(R Z7087 u88 88),Z1394,Z1394⟩,(R u49 Z2543 49),Z3417⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z5672 u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z2767,Z3682⟩,⟨⟨Z593,Z6155,Z593,Z593⟩,Z2128,(R u90 Z2995 90),(R Z4015 u102 102)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z6684 u44 44) u108 108),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,Z2356,Z3186,Z4644⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5235 u20 20) u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z7205 u82 82) u88 88),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,Z2594,Z3493⟩,⟨⟨Z365,(R Z5807 u102 102),Z365,Z365⟩,⟨Z1911,(R (R Z7673 u44 44) u108 108),Z1911,Z1911⟩,(R u127 Z2834 127),Z3758⟩,⟨⟨(R u79 Z660 79),(R (R Z6331 u44 44) u108 108),(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z2159 u44 44),(R u63 Z3024 63),Z4092⟩,⟨⟨Z1023,(R Z6794 u88 88),Z1023,Z1023⟩,Z2380,(R Z3227 u94 94),Z4736⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z5283 u20 20) u102 102),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7254 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2658,Z3555⟩,⟨⟨(R u65 Z446 65),Z5849,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1944,(R (R Z7759 u44 44) u108 108),Z1944,Z1944⟩,(R Z2880 u40 40),Z3813⟩,⟨⟨(R u79 Z743 79),(R (R Z6549 u44 44) u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2189,(R Z3095 u44 44),(R Z4245 u20 20)⟩,⟨⟨Z1129,(R Z6884 u82 82),Z1129,Z1129⟩,(R (R Z2475 u40 40) u44 44),(R u127 Z3258 127),(R Z4776 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4928 u20 20) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1287 u91 91),(R (R Z7004 u44 44) u108 108),(R Z1287 u91 91),(R Z1287 u91 91)⟩,(R u113 Z2530 113),Z3320⟩,⟨⟨(R u65 Z226 65),(R Z5311 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1788 u36 36),(R (R Z7389 u44 44) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u49 Z2719 49),Z3639⟩,⟨⟨(R u79 Z543 79),(R (R Z6012 u44 44) u108 108),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z2086,(R (R Z7835 u44 44) u108 108),Z2086,Z2086⟩,(R u113 Z2952 113),Z3875⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z6656 u44 44) u108 108),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,Z2330,(R u127 Z3151 127),(R Z4596 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5051,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z7132 u44 44) u108 108),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R u49 Z2547 49),Z3437⟩,⟨⟨(R u15 Z318 15),Z5702,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R (R Z7558 u44 44) u88 88) u108 108),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u86 Z2783 86),Z3699⟩,⟨⟨(R Z614 u108 108),(R Z6195 u82 82),(R Z614 u108 108),(R Z614 u108 108)⟩,Z2134,Z3002,Z4032⟩,⟨⟨Z950,Z6695,Z950,Z950⟩,Z2360,Z3200,Z4692⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5244 u20 20) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R Z7214 u82 82) u88 88),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,(R u113 Z2621 113),Z3500⟩,⟨⟨(R u104 Z386 104),(R Z5812 u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1920 u102 102),(R (R Z7681 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z2846 127),Z3762⟩,⟨⟨(R u14 Z691 14),(R Z6387 u88 88),(R u14 Z691 14),(R u14 Z691 14)⟩,Z2170,(R u63 Z3037 63),Z4112⟩,⟨⟨(R u86 Z1053 86),(R (R Z6824 u44 44) u108 108),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R (R Z2398 u78 78) u102 102),(R u63 Z3235 63),Z4743⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z5290 u20 20),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7266 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2678,Z3572⟩,⟨⟨(R u65 Z452 65),Z5864,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z2002 u40 40),Z7764,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u104 Z2888 104),Z3829⟩,⟨⟨(R u79 Z748 79),Z6559,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2235,Z3101,(R Z4252 u20 20)⟩,⟨⟨Z1155,(R Z6904 u82 82),Z1155,Z1155⟩,(R (R Z2479 u40 40) u44 44),(R u63 Z3265 63),(R Z4780 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4935 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1330 90),(R (R Z7022 u44 44) u108 108),(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u113 Z2534 113),Z3326⟩,⟨⟨(R u65 Z237 65),(R Z5479 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u100 Z1798 100),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u113 Z2733 113),Z3645⟩,⟨⟨(R Z562 u91 91),(R Z6036 u82 82),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z2107,(R (R Z7845 u44 44) u108 108),Z2107,Z2107⟩,(R u113 Z2958 113),Z3881⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6667,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2343,(R u127 Z3162 127),(R Z4612 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5210 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1447,(R (R Z7158 u44 44) u108 108),Z1447,Z1447⟩,(R u49 Z2551 49),Z3458⟩,⟨⟨(R u79 Z334 79),(R Z5791 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1875,(R (R Z7573 u44 44) u108 108),Z1875,Z1875⟩,(R u86 Z2797 86),Z3708⟩,⟨⟨Z618,(R Z6212 u82 82),Z618,Z618⟩,Z2143,(R u90 Z3006 90),Z4048⟩,⟨⟨(R Z967 u91 91),(R Z6714 u82 82),(R Z967 u91 91),(R Z967 u91 91)⟩,(R u14 Z2364 14),Z3209,Z4708⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5254 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1651 96),(R Z7230 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2632 113),Z3517⟩,⟨⟨Z406,(R Z5816 u102 102),Z406,Z406⟩,⟨Z1930,(R (R (R Z7707 u44 44) u94 94) u108 108),Z1930,Z1930⟩,(R u127 Z2852 127),Z3767⟩,⟨⟨(R u14 Z697 14),(R (R Z6475 u44 44) u108 108),(R u14 Z697 14),(R u14 Z697 14)⟩,Z2180,(R u127 Z3056 127),(R (R Z4203 u20 20) u91 91)⟩,⟨⟨Z1075,Z6846,Z1075,Z1075⟩,(R u63 (R u15 Z2417 15) 63),(R u127 Z3248 127),Z4747⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z5296 u20 20),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1733 u36 36),(R (R (R Z7278 u44 44) u82 82) u108 108),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u100 Z2683 100),Z3589⟩,⟨⟨(R u14 Z472 14),Z5871,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u104 Z2009 104),(R (R Z7782 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u104 Z2899 104),Z3847⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z6583 u44 44) u108 108),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,(R Z2240 u108 108),Z3112,Z4364⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R (R (R Z6912 u44 44) u82 82) u108 108),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u49 Z2511 49),(R u63 Z3270 63),(R (R Z4829 u91 91) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1235,(R (R Z6977 u44 44) u108 108),Z1235,Z1235⟩,(R u49 Z2522 49),(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u1 Z200 1),(R Z5303 u20 20),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u100 Z1753 100),(R Z7290 u82 82),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u100 Z2692 100),Z3602⟩,⟨⟨(R Z507 u78 78),(R Z5964 u82 82),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z7803 u44 44) u108 108),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,(R u49 Z2921 49),Z3860⟩,⟨⟨(R u15 Z763 15),Z6608,(R u15 Z763 15),(R u15 Z763 15)⟩,Z2304,(R Z3123 u108 108),(R Z4480 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4999,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1343,Z7032,Z1343,Z1343⟩,(R u113 Z2540 113),Z3380⟩,⟨⟨(R Z270 u22 22),(R Z5628 u91 91),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1817,(R (R (R Z7526 u44 44) u88 88) u108 108),Z1817,Z1817⟩,(R u113 Z2745 113),Z3665⟩,⟨⟨Z579,Z6139,Z579,Z579⟩,Z2116,(R Z2990 u26 26),Z3992⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z6679 u44 44) u108 108),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,Z2350,Z3175,Z4634⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5219 u20 20),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1491,(R (R (R Z7183 u44 44) u82 82) u108 108),Z1491,Z1491⟩,(R u113 Z2573 113),Z3488⟩,⟨⟨(R u79 Z346 79),(R Z5801 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1894,(R (R Z7647 u44 44) u108 108),Z1894,Z1894⟩,(R u63 Z2814 63),Z3735⟩,⟨⟨(R u79 Z657 79),(R (R Z6276 u44 44) u108 108),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2154,(R u90 Z3011 90),Z4076⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z6743 u44 44) u108 108),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,Z2369,Z3220,Z4728⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5280 u20 20) u102 102),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z7249 u82 82),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,Z2645,Z3542⟩,⟨⟨(R u65 Z437 65),Z5833,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1941,(R (R Z7743 u44 44) u108 108),Z1941,Z1941⟩,Z2866,Z3794⟩,⟨⟨(R u15 Z737 15),Z6540,(R u15 Z737 15),(R u15 Z737 15)⟩,(R Z2185 u108 108),Z3086,(R Z4238 u20 20)⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R Z6875 u44 44) u108 108),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3254 127),(R (R Z4771 u20 20) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4922 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1268 90),Z6997,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2527 113),(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u1 Z213 1),(R Z5308 u20 20),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1785,(R (R Z7338 u44 44) u108 108),Z1785,Z1785⟩,(R u49 Z2706 49),Z3633⟩,⟨⟨(R u15 Z524 15),Z6007,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z7811 u44 44) u108 108),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u113 Z2943 113),Z3868⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6623,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,Z2327,(R u63 Z3127 63),Z4504⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5028 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1404,(R (R (R Z7090 u44 44) u88 88) u108 108),Z1404,Z1404⟩,(R u49 Z2544 49),Z3418⟩,⟨⟨(R u15 Z308 15),(R Z5676 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R Z2775 u22 22),Z3684⟩,⟨⟨Z602,Z6163,Z602,Z602⟩,Z2130,Z2997,(R Z4016 u102 102)⟩,⟨⟨Z917,(R (R Z6687 u44 44) u108 108),Z917,Z917⟩,(R u14 Z2357 14),Z3194,Z4648⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5238 u20 20) u91 91) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z7207 u82 82) u88 88),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R u49 Z2597 49),Z3495⟩,⟨⟨(R Z377 u40 40),(R Z5809 u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1912,(R (R Z7678 u44 44) u108 108),Z1912,Z1912⟩,(R u127 Z2837 127),Z3759⟩,⟨⟨(R u14 Z686 14),(R (R Z6332 u44 44) u108 108),(R u14 Z686 14),(R u14 Z686 14)⟩,Z2167,(R u63 Z3025 63),Z4098⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z6801 u44 44) u88 88) u108 108),(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2386,(R Z3228 u94 94),(R Z4738 u91 91)⟩⟩,⟨⟨⟨Z172,(R (R Z5284 u20 20) u102 102),Z172,Z172⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7255 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2670 u20 20) u36 36),Z3557⟩,⟨⟨(R u65 Z447 65),Z5853,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1977,(R (R Z7760 u44 44) u108 108),Z1977,Z1977⟩,(R Z2883 u40 40),Z3823⟩,⟨⟨(R u79 Z744 79),(R (R Z6551 u44 44) u108 108),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2212 u44 44),(R Z3096 u44 44),(R Z4246 u20 20)⟩,⟨⟨Z1130,(R Z6887 u88 88),Z1130,Z1130⟩,(R (R Z2476 u40 40) u44 44),(R u127 Z3260 127),(R Z4777 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4929 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1317 90),(R (R Z7011 u44 44) u108 108),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u113 Z2531 113),Z3322⟩,⟨⟨(R u65 Z227 65),(R Z5312 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1789 u36 36),(R (R Z7429 u44 44) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2727 113),Z3641⟩,⟨⟨(R u79 Z545 79),Z6015,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z2096,(R (R Z7836 u44 44) u108 108),Z2096,Z2096⟩,(R u113 Z2953 113),Z3876⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6659,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2338,(R u127 Z3152 127),(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5053,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1437 96),Z7134,(R u96 Z1437 96),(R u96 Z1437 96)⟩,(R u49 Z2548 49),Z3451⟩,⟨⟨(R u15 Z320 15),Z5705,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1871,(R (R (R Z7559 u44 44) u88 88) u108 108),Z1871,Z1871⟩,(R u86 Z2788 86),Z3703⟩,⟨⟨(R Z615 u108 108),(R Z6196 u82 82),(R Z615 u108 108),(R Z615 u108 108)⟩,Z2135,Z3003,Z4036⟩,⟨⟨(R Z964 u91 91),Z6700,(R Z964 u91 91),(R Z964 u91 91)⟩,(R u14 Z2361 14),Z3201,Z4696⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5245 u20 20) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7219 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2622 113),Z3501⟩,⟨⟨(R u104 Z392 104),(R Z5813 u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1922 u102 102),Z7687,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z2847 127),Z3763⟩,⟨⟨(R u14 Z693 14),(R (R Z6431 u44 44) u108 108),(R u14 Z693 14),(R u14 Z693 14)⟩,Z2171,(R u127 Z3045 127),Z4120⟩,⟨⟨(R u86 Z1057 86),Z6827,(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R (R Z2400 u78 78) u102 102),(R u63 Z3239 63),Z4744⟩⟩,⟨⟨⟨Z181,(R Z5293 u20 20),Z181,Z181⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u100 Z2679 100),Z3575⟩,⟨⟨Z455,Z5865,Z455,Z455⟩,⟨(R u104 Z2004 104),Z7767,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u104 Z2891 104),Z3830⟩,⟨⟨(R u79 Z751 79),Z6563,(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2236 u108 108),Z3106,(R Z4336 u102 102)⟩,⟨⟨Z1167,(R Z6907 u82 82),Z1167,Z1167⟩,(R u104 Z2494 104),(R u63 Z3266 63),(R Z4781 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4936 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z7027 u44 44) u108 108),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,(R u113 Z2535 113),Z3351⟩,⟨⟨(R u65 Z238 65),(R Z5596 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u100 Z1799 100),(R Z7503 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u113 Z2738 113),Z3647⟩,⟨⟨Z565,Z6064,Z565,Z565⟩,⟨Z2108,(R (R Z7846 u44 44) u108 108),Z2108,Z2108⟩,Z2961,Z3883⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6672,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2344,(R u127 Z3163 127),(R Z4616 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5213 u20 20) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1452,(R (R Z7163 u44 44) u108 108),Z1452,Z1452⟩,(R u113 Z2568 113),Z3460⟩,⟨⟨(R u79 Z340 79),(R Z5792 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1880,Z7591,Z1880,Z1880⟩,(R Z2800 u102 102),Z3716⟩,⟨⟨(R u15 (R u14 Z621 14) 15),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u15 (R u14 Z621 14) 15),(R u15 (R u14 Z621 14) 15)⟩,Z2144,(R u90 Z3007 90),(R Z4053 u20 20)⟩,⟨⟨(R Z969 u91 91),Z6719,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2365,Z3211,Z4712⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5255 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,(R u113 Z2633 113),Z3521⟩,⟨⟨(R u1 Z414 1),Z5819,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1931,(R (R (R Z7718 u44 44) u94 94) u108 108),Z1931,Z1931⟩,Z2855,Z3769⟩,⟨⟨(R u15 Z730 15),(R (R Z6476 u44 44) u108 108),(R u15 Z730 15),(R u15 Z730 15)⟩,Z2181,(R u127 Z3061 127),(R (R Z4204 u20 20) u91 91)⟩,⟨⟨(R u86 Z1112 86),(R (R Z6851 u44 44) u108 108),(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u63 (R u15 Z2420 15) 63),(R u127 Z3249 127),Z4748⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5297 u20 20),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1734 u36 36),(R (R (R Z7283 u44 44) u82 82) u108 108),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2684,Z3593⟩,⟨⟨(R Z483 u26 26),Z5872,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u104 Z2010 104),(R (R Z7787 u44 44) u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u104 Z2902 104),Z3849⟩,⟨⟨Z758,(R (R Z6584 u44 44) u108 108),Z758,Z758⟩,Z2241,Z3115,(R Z4424 u91 91)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),(R Z6913 u82 82),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u49 Z2514 49),(R u63 Z3272 63),(R Z4872 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1259 u26 26),(R (R (R Z6987 u44 44) u94 94) u108 108),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2524 49),(R u127 Z3295 127)⟩,⟨⟨(R u1 Z201 1),(R Z5305 u20 20),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1763 u102 102),(R Z7291 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u100 Z2693 100),Z3613⟩,⟨⟨Z512,(R Z5976 u88 88),Z512,Z512⟩,⟨(R u104 Z2064 104),(R (R Z7808 u44 44) u108 108),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u49 Z2929 49),Z3861⟩,⟨⟨(R u15 Z765 15),(R (R Z6611 u44 44) u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2312,Z3124,Z4484⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5024 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1364,(R (R (R Z7048 u44 44) u82 82) u108 108),Z1364,Z1364⟩,Z2541,Z3395⟩,⟨⟨(R u86 Z276 86),(R Z5647 u91 91),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z7527 u88 88),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z2753,Z3668⟩,⟨⟨(R Z588 u44 44),(R (R Z6151 u44 44) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,Z2121,Z2992,(R Z4000 u91 91)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z6680 u44 44) u108 108),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,(R u14 Z2352 14),Z3177,Z4636⟩⟩,⟨⟨⟨Z88,(R Z5220 u20 20),Z88,Z88⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R (R Z7197 u44 44) u82 82) u108 108),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R u113 Z2575 113),Z3489⟩,⟨⟨Z353,(R Z5802 u102 102),Z353,Z353⟩,⟨Z1896,(R (R Z7655 u44 44) u108 108),Z1896,Z1896⟩,(R u63 Z2815 63),Z3746⟩,⟨⟨(R u79 Z658 79),Z6312,(R u79 Z658 79),(R u79 Z658 79)⟩,Z2155,Z3012,(R Z4085 u102 102)⟩,⟨⟨(R Z1021 u88 88),(R (R (R Z6759 u44 44) u82 82) u108 108),(R Z1021 u88 88),(R Z1021 u88 88)⟩,Z2375,(R Z3225 u94 94),Z4732⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5281 u20 20) u102 102),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1659,(R (R (R Z7252 u44 44) u82 82) u108 108),Z1659,Z1659⟩,Z2647,Z3546⟩,⟨⟨(R u65 Z440 65),Z5834,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1942,Z7745,Z1942,Z1942⟩,Z2870,Z3799⟩,⟨⟨(R u15 Z741 15),Z6547,(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2186 u108 108),(R Z3092 u44 44),(R Z4240 u20 20)⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z6876 u44 44) u108 108),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,(R u127 (R u79 Z2447 79) 127),(R u127 Z3255 127),(R Z4772 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4924 u20 20) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1271 90),Z6998,(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u113 Z2528 113),Z3317⟩,⟨⟨(R u65 Z221 65),(R Z5309 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1786 u36 36),(R (R (R Z7348 u44 44) u94 94) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u49 Z2707 49),Z3635⟩,⟨⟨(R u15 Z531 15),Z6008,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z7833 u44 44) u108 108),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u113 Z2946 113),Z3873⟩,⟨⟨(R u79 Z791 79),Z6624,(R u79 Z791 79),(R u79 Z791 79)⟩,Z2328,(R u63 Z3128 63),Z4512⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5032,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R (R Z7113 u44 44) u108 108),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,(R u49 Z2545 49),Z3420⟩,⟨⟨(R u15 Z309 15),(R Z5678 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R Z2776 u22 22),Z3686⟩,⟨⟨Z605,(R (R Z6180 u82 82) u88 88),Z605,Z605⟩,Z2131,(R u90 Z2998 90),Z4020⟩,⟨⟨(R Z940 u20 20),(R (R Z6688 u44 44) u108 108),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u14 Z2358 14),Z3195,Z4672⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5239 u20 20) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1499 u95 95),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u49 Z2598 49),Z3496⟩,⟨⟨(R Z378 u40 40),(R Z5810 u102 102),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1918 u102 102),(R (R Z7679 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z2840 127),Z3760⟩,⟨⟨(R u14 Z688 14),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u14 Z688 14),(R u14 Z688 14)⟩,Z2168,(R u63 Z3031 63),Z4100⟩,⟨⟨(R u86 Z1051 86),Z6819,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R Z2395 u102 102),(R Z3229 u94 94),Z4739⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5288 u20 20),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7256 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2671 u20 20) u36 36),Z3559⟩,⟨⟨(R u65 Z449 65),Z5862,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1990,(R (R Z7761 u44 44) u108 108),Z1990,Z1990⟩,(R Z2884 u40 40),Z3827⟩,⟨⟨(R u79 Z746 79),(R (R Z6552 u44 44) u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,(R Z2214 u44 44),(R Z3097 u44 44),(R Z4247 u20 20)⟩,⟨⟨Z1153,(R (R Z6896 u44 44) u108 108),Z1153,Z1153⟩,(R Z2477 u44 44),(R u127 (R Z3263 u95 95) 127),(R Z4778 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4933 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1318 90),Z7012,(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u113 Z2532 113),Z3324⟩,⟨⟨(R u65 Z232 65),(R (R Z5434 u91 91) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u100 Z1796 100),(R (R Z7448 u44 44) u108 108),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u113 Z2731 113),Z3642⟩,⟨⟨(R u79 Z551 79),Z6019,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2104,(R (R Z7843 u44 44) u108 108),Z2104,Z2104⟩,(R u113 Z2955 113),Z3879⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6660,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2339,(R u127 Z3153 127),(R Z4606 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5055,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1438 96),(R (R Z7140 u44 44) u108 108),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u49 Z2549 49),Z3452⟩,⟨⟨(R u79 Z328 79),(R Z5789 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1873,(R (R (R Z7560 u44 44) u88 88) u108 108),Z1873,Z1873⟩,(R u86 Z2792 86),Z3704⟩,⟨⟨(R Z616 u108 108),(R Z6203 u82 82),(R Z616 u108 108),(R Z616 u108 108)⟩,Z2136,(R u90 Z3004 90),Z4040⟩,⟨⟨(R Z965 u91 91),Z6703,(R Z965 u91 91),(R Z965 u91 91)⟩,Z2362,Z3203,Z4700⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5246 u20 20) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2623 113),Z3503⟩,⟨⟨(R u104 Z394 104),(R Z5814 u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1923,(R (R (R Z7692 u44 44) u94 94) u108 108),Z1923,Z1923⟩,(R u127 Z2849 127),Z3764⟩,⟨⟨(R u14 Z694 14),(R (R Z6432 u44 44) u108 108),(R u14 Z694 14),(R u14 Z694 14)⟩,Z2172,(R u127 Z3049 127),(R Z4196 u20 20)⟩,⟨⟨(R u86 Z1058 86),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u86 Z1058 86),(R u86 Z1058 86)⟩,Z2401,(R u63 Z3242 63),Z4745⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z5294 u20 20),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7268 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u100 Z2681 100),Z3578⟩,⟨⟨Z459,Z5869,Z459,Z459⟩,⟨(R u104 Z2006 104),Z7768,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2896,Z3831⟩,⟨⟨(R u79 Z753 79),Z6564,(R u79 Z753 79),(R u79 Z753 79)⟩,(R Z2237 u108 108),Z3108,Z4340⟩,⟨⟨Z1168,(R Z6909 u82 82),Z1168,Z1168⟩,(R u104 Z2495 104),(R u63 Z3267 63),(R Z4782 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4957 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R Z7028 u44 44) u108 108),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,(R u113 Z2536 113),Z3352⟩,⟨⟨(R u65 Z239 65),(R (R Z5620 u91 91) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u100 Z1800 100),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u113 Z2739 113),Z3649⟩,⟨⟨Z567,(R (R Z6083 u44 44) u108 108),Z567,Z567⟩,⟨Z2109,(R (R Z7847 u44 44) u108 108),Z2109,Z2109⟩,Z2965,Z3885⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6675 u44 44) u108 108),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2345,(R u127 Z3164 127),(R Z4620 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5215 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1470,(R (R Z7164 u44 44) u108 108),Z1470,Z1470⟩,(R u113 Z2569 113),Z3463⟩,⟨⟨(R u79 Z341 79),(R Z5795 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1885,(R (R Z7592 u44 44) u108 108),Z1885,Z1885⟩,Z2806,Z3719⟩,⟨⟨(R u15 (R u14 Z622 14) 15),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,Z2145,Z3008,(R Z4055 u20 20)⟩,⟨⟨Z1005,Z6721,Z1005,Z1005⟩,(R u14 Z2366 14),Z3214,Z4716⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5256 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R Z7236 u82 82),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,(R u113 Z2634 113),Z3522⟩,⟨⟨(R u1 Z415 1),Z5821,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1932,(R (R (R Z7724 u44 44) u94 94) u108 108),Z1932,Z1932⟩,Z2859,Z3773⟩,⟨⟨(R u15 Z731 15),(R Z6495 u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2182,(R Z3068 u91 91),(R (R Z4217 u20 20) u102 102)⟩,⟨⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z6858 u44 44) u108 108),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3250 127),Z4749⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z5299 u20 20),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1735 u36 36),(R (R (R Z7284 u44 44) u82 82) u108 108),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u100 Z2685 100),Z3595⟩,⟨⟨(R u90 Z495 90),(R (R Z5934 u44 44) u108 108),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z2029,(R (R Z7788 u44 44) u108 108),Z2029,Z2029⟩,(R Z2907 u88 88),Z3854⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z6591,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,Z2295,(R Z3118 u108 108),(R Z4448 u91 91)⟩,⟨⟨(R (R Z1180 u88 88) u95 95),(R Z6914 u82 82),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u49 Z2515 49),(R u127 Z3291 127),(R Z4874 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18321 ok18321)
