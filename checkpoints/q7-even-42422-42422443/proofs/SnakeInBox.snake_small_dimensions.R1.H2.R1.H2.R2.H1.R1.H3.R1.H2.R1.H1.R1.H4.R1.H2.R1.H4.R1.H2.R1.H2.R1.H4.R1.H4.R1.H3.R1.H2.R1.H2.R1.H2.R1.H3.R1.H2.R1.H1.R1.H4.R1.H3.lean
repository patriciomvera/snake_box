import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s23835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913529384468508) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 8855256896282189807644) (lf 22542605918217) (lf 22542605918217)) (node (lf 9076798001593970114710) (lf 1044940128051331110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 1044928579018194986) (lf 2072827) (lf 2072827))) (node (node (lf 2885787659) (lf 963872585778118714) (lf 2885787659) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 954863188104085558) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1876131) (lf 134155384815684) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 127557845188676) (lf 3440913) (lf 3440913))) (node (node (lf 10182981044251920580612) (lf 6715317483540607893520) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723570860061) (lf 9150566947541339553850) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980517099) (lf 74772160004104) (lf 16980517099) (lf 16980517099)) (lf 3424585)) (node (node (lf 1319067) (lf 981877083783626776) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929432590) (lf 1044940126038065160) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936101522781798484) (lf 765702099828031524) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3441021))) (node (node (node (lf 1597579) (lf 107214062059566) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 8855446047466539712540) (lf 15637749925) (lf 15637749925)) (node (lf 16846119067) (lf 14965833776) (lf 16846119067) (lf 16846119067)) (node (lf 14093889000144529899614) (lf 108857020432432) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1171471) (lf 1080977171206242382) (lf 1171471) (lf 1171471)) (node (lf 1548453) (lf 1117005968829251662) (lf 1548453) (lf 1548453)) (node (lf 7852564517) (lf 14497079376) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 134148203872330) (lf 3490077) (lf 3490077))) (node (node (lf 12282159239) (lf 837764098355052560) (lf 12282159239) (lf 12282159239)) (node (lf 175930450870320) (lf 9298167932724164952142) (lf 175930450870320) (lf 175930450870320)) (node (lf 7584211023) (lf 134148203773964) (lf 7584211023) (lf 7584211023)) (lf 3293523)) (node (node (lf 2214830105) (lf 1080959575597105176) (lf 2214830105) (lf 2214830105)) (node (lf 12396716473473078771728) (lf 115461539381260) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130791) (lf 891802890871013412) (lf 16712130791) (lf 16712130791)) (lf 107213927612432))) (node (node (node (lf 90169886703749) (lf 131952938975267) (lf 90169886703749) (lf 90169886703749)) (node (lf 11611234469) (lf 6862972514117985091624) (lf 11611234469) (lf 11611234469)) (node (lf 16980287645) (lf 122607492431922) (lf 16980287645) (lf 16980287645)) (node (lf 2105473) (lf 945853783786160178) (lf 2105473) (lf 2105473))) (node (node (lf 44531361882121) (lf 1080981569252753494) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282388647) (lf 1135030262943416416) (lf 12282388647) (lf 12282388647)) (node (lf 16040911047) (lf 1099005865245966440) (lf 16040911047) (lf 16040911047)) (lf 3195179)) (node (node (lf 85232590957988797898440714) (lf 8855256889685120040976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 47834057990151) (lf 9150593984532266614870) (lf 47834057990151) (lf 47834057990151)) (node (lf 8855513644349823500462) (lf 118757188304916) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3440993)) (node (node (lf 352291) (lf 1008926169741606936) (lf 352291) (lf 352291)) (node (lf 8043744303020015894674) (lf 118760074805268) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303956283609) (lf 6936741474914936373286) (lf 141303956283609) (lf 141303956283609)) (lf 1116999919636250640))) (node (node (node (lf 13356032135) (lf 1135014320159031342) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 8265105207707556298792) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12987084341976450596896) (lf 122608834625604) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17248952545) (lf 108857020432452) (lf 17248952545) (lf 17248952545))) (node (node (lf 5570256915) (lf 1135030264486920288) (lf 5570256915) (lf 5570256915)) (node (lf 11585104750433446281242) (lf 9150593962542034059310) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 132506789404841) (lf 846751500763267080) (lf 132506789404841) (lf 132506789404841)) (lf 3506491)) (node (node (lf 10478020865789331144716) (lf 8855419019271705673744) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7046995977) (lf 1004392885984198664) (lf 7046995977) (lf 7046995977)) (node (lf 16577896691) (lf 945837291111792660) (lf 16577896691) (lf 16577896691)) (lf 3539313)) (node (node (lf 30239724199943) (lf 837764099160358940) (lf 30239724199943) (lf 30239724199943)) (node (lf 134704738771093) (lf 105014366961700) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980599019) (lf 1098969576328691750) (lf 16980599019) (lf 16980599019)) (lf 138551552344088)))) (node (node (node (node (lf 155655) (lf 1135014318951071772) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 8855274910680699322396) (lf 57727112241161) (lf 57727112241161)) (node (lf 136904298930389) (lf 105014769516586) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105597) (lf 97861903990832) (lf 2105597) (lf 2105597))) (node (node (lf 5033385995) (lf 1080966176089964602) (lf 5033385995) (lf 5033385995)) (node (lf 12550824083) (lf 1116992774689718326) (lf 12550824083) (lf 12550824083)) (node (lf 1892515) (lf 118760544133190) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 945864778902487110) (lf 3277077) (lf 3277077))) (node (node (lf 10537312389) (lf 8043483056850111528976) (lf 10537312389) (lf 10537312389)) (node (lf 12685107357) (lf 9298239979323086733370) (lf 12685107357) (lf 12685107357)) (node (lf 1925293) (lf 81368424022028) (lf 1925293) (lf 1925293)) (lf 3293515)) (node (node (lf 1826977) (lf 100067101294616) (lf 1826977) (lf 1826977)) (node (lf 130856783569038) (lf 105013292728332) (lf 130856783569038) (lf 130856783569038)) (node (lf 16980549875) (lf 90165322580004) (lf 16980549875) (lf 16980549875)) (lf 3383707))) (node (node (node (lf 1089541) (lf 113261241720910) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 9298275991627431346204) (lf 1400875) (lf 1400875)) (node (lf 1794261) (lf 12818448432) (lf 1794261) (lf 1794261)) (node (lf 2105567) (lf 115454224498736) (lf 2105567) (lf 2105567))) (node (node (lf 9731956875) (lf 1135020368882270286) (lf 9731956875) (lf 9731956875)) (node (lf 2007205) (lf 1117009267364134996) (lf 2007205) (lf 2007205)) (node (lf 15638241445) (lf 118761350226002) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 127557845188688) (lf 3490079) (lf 3490079))) (node (node (lf 10330320810210796666888) (lf 1008900884195442704) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1597507) (lf 8265123246295321624660) (lf 1597507) (lf 1597507)) (node (lf 7449927759) (lf 1044950569250865164) (lf 7449927759) (lf 7449927759)) (lf 3424599)) (node (node (lf 2214797329) (lf 1008908577555300376) (lf 2214797329) (lf 2214797329)) (node (lf 102157552558725185994768402) (lf 127550328922124) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 1044925280483311652) (lf 16577781975) (lf 16577781975)) (lf 878304191582781456))) (node (node (node (lf 4764803079) (lf 136350985904248) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 9297942731852075089960) (lf 1433647) (lf 1433647)) (node (lf 794719) (lf 118759201955890) (lf 794719) (lf 794719)) (node (lf 1056893) (lf 891816085010546748) (lf 1056893) (lf 1056893))) (node (node (lf 82209907429036952849072136) (lf 1008926174237950042) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653868811560468630) (lf 7600878309163263246382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15503777959) (lf 74771354189832) (lf 15503777959) (lf 15503777959)) (lf 3178801)) (node (node (lf 14698127515) (lf 8265069165716397735952) (lf 14698127515) (lf 14698127515)) (node (lf 963883583311200390) (lf 9298167939321234718810) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13577380161132323209264) (lf 846758099175309332) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3539297)) (node (node (lf 1400995) (lf 1080987063388209176) (lf 1400995) (lf 1400995)) (node (lf 64327135158341) (lf 1044957719029415956) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114393) (lf 91264028901414) (lf 16712114393) (lf 16712114393)) (lf 92369915805720))) (node (node (node (lf 1677860873) (lf 954863187500105782) (lf 1677860873) (lf 1677860873)) (node (lf 26941189333009) (lf 9150593959243499175976) (lf 26941189333009) (lf 26941189333009)) (node (lf 17248821409) (lf 12818448452) (lf 17248821409) (lf 17248821409)) (node (lf 3219847) (lf 1098987168514752580) (lf 3219847) (lf 3219847))) (node (node (lf 14161191059) (lf 1135039060579942512) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393243) (lf 8855274924974350483510) (lf 138001394393243) (lf 138001394393243)) (node (lf 9150666052579048063144) (lf 118756382998536) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375425)) (node (node (lf 12684861589) (lf 9298167898639304491024) (lf 12684861589) (lf 12684861589)) (node (lf 1477237857751433224) (lf 105012487815176) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16577880275) (lf 1098959680724140052) (lf 16577880275) (lf 16577880275)) (lf 3252619)) (node (node (lf 88859811084653856798556166) (lf 981879287236476956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12617996332616565440534) (lf 1044940127917113380) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846315707) (lf 9002956955159259398182) (lf 16846315707) (lf 16846315707)) (lf 783715955829489692)))) (node (node (node (node (lf 1204357) (lf 819747502097350696) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 8265096193911231774748) (lf 57727649128457) (lf 57727649128457)) (node (lf 136354476007638) (lf 118760074985514) (lf 136354476007638) (lf 136354476007638)) (node (lf 2072765) (lf 1044938474622779440) (lf 2072765) (lf 2072765))) (node (node (lf 93468824289419) (lf 954876381639639118) (lf 93468824289419) (lf 93468824289419)) (node (lf 8929061901273685835922) (lf 1008908582655885370) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990851) (lf 1098987168514957382) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 1098987168514834502) (lf 3408153) (lf 3408153))) (node (node (lf 1237015) (lf 6420223621556246741008) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 9298113889528636407886) (lf 12684992669) (lf 12684992669)) (node (lf 16980517037) (lf 103358119936012) (lf 16980517037) (lf 16980517037)) (lf 3440975)) (node (node (lf 1826971) (lf 117659287601176) (lf 1826971) (lf 1826971)) (node (lf 5436465169) (lf 12818186252) (lf 5436465169) (lf 5436465169)) (node (lf 16712114389) (lf 1098968476816900132) (lf 16712114389) (lf 16712114389)) (lf 107212852977692))) (node (node (node (lf 1409392645) (lf 117659288232022) (lf 1409392645) (lf 1409392645)) (node (lf 96218878664843) (lf 927836092513239080) (lf 96218878664843) (lf 96218878664843)) (node (lf 16980336797) (lf 14497079344) (lf 16980336797) (lf 16980336797)) (node (lf 2056415) (lf 1044950569250865200) (lf 2056415) (lf 2056415))) (node (node (lf 11745222795) (lf 1008922877850550356) (lf 11745222795) (lf 11745222795)) (node (lf 16443023509) (lf 1080981569856733270) (lf 16443023509) (lf 16443023509)) (node (lf 7449944167) (lf 1044957723190165586) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 1098997070428012626) (lf 3260709) (lf 3260709))) (node (node (lf 1261025489527668744) (lf 6715398548333900709904) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1630403) (lf 9298167936022699835476) (lf 1630403) (lf 1630403)) (node (lf 16175194343) (lf 7748371182666264117268) (lf 16175194343) (lf 16175194343)) (lf 3359067)) (node (node (lf 6509830161) (lf 981897974504865816) (lf 6509830161) (lf 6509830161)) (node (lf 120410953392339) (lf 105013293121556) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259515496) (lf 945846087204864036) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 963859940119330832))) (node (node (node (lf 9597689991) (lf 837765199141748782) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 8855274917277769089064) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843423) (lf 122608163520572) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 891816085681651772) (lf 8657969249) (lf 8657969249))) (node (node (lf 10738606222) (lf 1117012565295038554) (lf 10738606222) (lf 10738606222)) (node (lf 2039977) (lf 9297996778346138517550) (lf 2039977) (lf 2039977)) (node (lf 7047274537) (lf 738665110243147784) (lf 7047274537) (lf 7047274537)) (lf 3277107)) (node (node (lf 14698111115) (lf 8043735258429244735504) (lf 14698111115) (lf 14698111115)) (node (lf 5436399685) (lf 9298240000213807661152) (lf 5436399685) (lf 5436399685)) (node (lf 17248952553) (lf 81369229721620) (lf 17248952553) (lf 17248952553)) (lf 3211625)) (node (node (lf 10773348921001831055364) (lf 774711505353768988) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1531287650685304900) (lf 105014366699556) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712016089) (lf 1098969576328527910) (lf 16712016089) (lf 16712016089)) (lf 102265520603160))) (node (node (node (lf 92918464454789) (lf 1008913531129298998) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695688721) (lf 927837192293302318) (lf 62125695688721) (lf 62125695688721)) (node (lf 942181) (lf 122609640030276) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 134148203823172) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 783705503086870544) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 8855446061760190873654) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1117024664621449384) (lf 8560136001704948105224) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3506497)) (node (node (lf 270351) (lf 783712100156669976) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 891787499385962504) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16309182643) (lf 1098997066267262996) (lf 16309182643) (lf 16309182643)) (lf 3449251)) (node (node (lf 127005875364007) (lf 1135001674567352348) (lf 127005875364007) (lf 127005875364007)) (node (lf 135804250415303) (lf 105014501081126) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298289549712696230074) (lf 93463052156970) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 878304192388087836)))) (node (node (node (node (lf 1204359) (lf 1008898686447255592) (lf 1204359) (lf 1204359)) (node (lf 11342766217) (lf 8265123215508996046876) (lf 11342766217) (lf 11342766217)) (node (lf 12765696389844703002650) (lf 103360468844592) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007735) (lf 115454224400432) (lf 1007735) (lf 1007735))) (node (node (lf 1206973497100812292) (lf 981897979403911246) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 2007219) (lf 954876382243618894) (lf 2007219) (lf 2007219)) (node (lf 7852597349) (lf 127556167467082) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 1098997069622706246) (lf 3522841) (lf 3522841))) (node (node (lf 5838675991) (lf 8855193839290336739344) (lf 5838675991) (lf 5838675991)) (node (lf 1564859) (lf 9150566958536455831630) (lf 1564859) (lf 1564859)) (node (lf 1876141) (lf 97861098684428) (lf 1876141) (lf 1876141)) (lf 3162451)) (node (node (lf 1564815) (lf 136350985551896) (lf 1564815) (lf 1564815)) (node (lf 7584096337) (lf 6375899148) (lf 7584096337) (lf 7584096337)) (node (lf 8121147479) (lf 846766895268331556) (lf 8121147479) (lf 8121147479)) (lf 116561319460899))) (node (node (node (lf 4630683653) (lf 123156845821987) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695816810658) (lf 1080958479844114472) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1843357) (lf 127550328922160) (lf 1843357) (lf 1843357)) (node (lf 2023615) (lf 1099005860212703280) (lf 2023615) (lf 2023615))) (node (node (lf 13892968591) (lf 1135023667417153620) (lf 13892968591) (lf 13892968591)) (node (lf 65424633258023) (lf 1117012565899018330) (lf 65424633258023) (lf 65424633258023)) (node (lf 16040927463) (lf 127558315868264) (lf 16040927463) (lf 16040927463)) (lf 3211559)) (node (node (lf 6107144219) (lf 8855220860888101011472) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 8855419057754612645974) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 9002758786880050085908) (lf 16040943791) (lf 16040943791)) (lf 3539291)) (node (node (lf 15100813457) (lf 981901273039798296) (lf 15100813457) (lf 15100813457)) (node (lf 133605361377491) (lf 105013293219860) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756607080) (lf 8560235096289913225252) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 1008895936393117712))) (node (node (node (lf 11208351879) (lf 1080971124630487086) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 9298086847040151207976) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843297) (lf 118760075132988) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 1044938474622943292) (lf 17249050865) (lf 17249050865))) (node (node (lf 1812111379) (lf 1080987066810892384) (lf 1812111379) (lf 1812111379)) (node (lf 67624059232283) (lf 9298113871936450363438) (lf 67624059232283) (lf 67624059232283)) (node (lf 7584161833) (lf 747672310303211528) (lf 7584161833) (lf 7584161833)) (lf 3424567)) (node (node (lf 33537051025429) (lf 8043744265628499492880) (lf 33537051025429) (lf 33537051025429)) (node (lf 5436399625) (lf 14497079391) (lf 5436399625) (lf 5436399625)) (node (lf 7852679219) (lf 891794095449096212) (lf 7852679219) (lf 7852679219)) (lf 3441009)) (node (node (lf 11342749829) (lf 8855193845887406506012) (lf 11342749829) (lf 11342749829)) (node (lf 16443416787) (lf 122606552907812) (lf 16443416787) (lf 16443416787)) (node (lf 8389615707) (lf 846767994779959334) (lf 8389615707) (lf 8389615707)) (lf 123156241842200))) (node (node (node (lf 92368171745412) (lf 927843788759089210) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583703057) (lf 1080959579624177710) (lf 7583703057) (lf 7583703057)) (node (lf 1892581) (lf 127550328922180) (lf 1892581) (lf 1892581)) (node (lf 3260685) (lf 134148203872324) (lf 3260685) (lf 3260685))) (node (node (lf 15944596496403) (lf 1080943082922508304) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227823600260169882) (lf 8265096210403906191418) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1958123) (lf 1044909887320522760) (lf 1958123) (lf 1958123)) (lf 3260741)) (node (node (lf 778267) (lf 1080949679992307736) (lf 778267) (lf 778267)) (node (lf 61028197556295) (lf 945830694914506760) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867109) (lf 747687702660694052) (lf 68727597867109) (lf 68727597867109)) (lf 3219847)) (node (node (lf 8486322021408760414342) (lf 8855220867485170778140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076798002144061571270) (lf 105014501179430) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227619388) (lf 6936777505910978658346) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 963859940924637212))))) (node (node (node (node (node (lf 90117) (lf 1080953531236483100) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 9297978754052024352796) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709622509781) (lf 1044957720237375526) (lf 123709622509781) (lf 123709622509781)) (node (lf 16980598973) (lf 118758664962090) (lf 16980598973) (lf 16980598973))) (node (node (lf 5033271307) (lf 981886984287633466) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357025861650) (lf 963870387358842934) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925351) (lf 108864469598278) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 134154915053636) (lf 3457297) (lf 3457297))) (node (node (lf 10182981046450943836164) (lf 6862891436130552741904) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8389107741) (lf 8855446063959214129210) (lf 8389107741) (lf 8389107741)) (node (lf 1974507) (lf 118756383260680) (lf 1974507) (lf 1974507)) (lf 3457353)) (node (node (lf 1319063) (lf 1008898681950502936) (lf 1319063) (lf 1319063)) (node (lf 131405532684431) (lf 1044909887320743944) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936103172250566740) (lf 801730896981262372) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3506557))) (node (node (node (lf 1335443) (lf 100067102187574) (lf 1335443) (lf 1335443)) (node (lf 128104447385737) (lf 9298167905236374257692) (lf 128104447385737) (lf 128104447385737)) (node (lf 1126021967331868826) (lf 108864469516336) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105595) (lf 118760543928368) (lf 2105595) (lf 2105595))) (node (node (lf 3154255887) (lf 1080977173353726030) (lf 3154255887) (lf 3154255887)) (node (lf 1548437) (lf 1135020367338766414) (lf 1548437) (lf 1548437)) (node (lf 6778560549) (lf 14967046224) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 1044950569250865226) (lf 3522845) (lf 3522845))) (node (node (lf 14429642887) (lf 927836090902626320) (lf 14429642887) (lf 14429642887)) (node (lf 175930450870304) (lf 9150666037728258162766) (lf 175930450870304) (lf 175930450870304)) (node (lf 7584210991) (lf 115454224498700) (lf 7584210991) (lf 7584210991)) (lf 3490133)) (node (node (lf 2214830097) (lf 1116988373152940056) (lf 2214830097) (lf 2214830097)) (node (lf 1728595) (lf 14497079308) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 90165322743844) (lf 16712130775) (lf 16712130775)) (lf 878297594512916496))) (node (node (node (lf 1105927) (lf 131952939393136) (lf 1105927) (lf 1105927)) (node (lf 12684992683) (lf 7822203205952626606120) (lf 12684992683) (lf 12684992683)) (node (lf 2072733) (lf 1004411580500721714) (lf 2072733) (lf 2072733)) (node (lf 8658067577) (lf 1044932977064804402) (lf 8658067577) (lf 8658067577))) (node (node (lf 44533509398541) (lf 1080981571400237142) (lf 44533509398541) (lf 44533509398541)) (node (lf 16577388723) (lf 1117024660526923888) (lf 16577388723) (lf 16577388723)) (node (lf 16040911015) (lf 1099005860212703327) (lf 16040911015) (lf 16040911015)) (lf 3260715)) (node (node (lf 10537361555) (lf 8264979093723850162192) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 9298167937122211463254) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974385) (lf 1044916484390125588) (lf 1974385) (lf 1974385)) (lf 3473761)) (node (node (lf 417827) (lf 1080983764853276696) (lf 417827) (lf 417827)) (node (lf 8929206032956583854226) (lf 118757188689940) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17249018101) (lf 765703200681836582) (lf 17249018101) (lf 17249018101)) (lf 1134996725959720976))) (node (node (node (lf 1122313) (lf 837769597188259894) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 9298122875837170237480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12987084341976450596896) (lf 12818399300) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1157563659344281824) (lf 945864778902454340) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 5570453523) (lf 1117024659922944112) (lf 5570453523) (lf 5570453523)) (node (lf 11585104750433446215706) (lf 9298167915131978907694) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 136905372803301) (lf 74771354484744) (lf 136905372803301) (lf 136905372803301)) (lf 3522875)) (node (node (lf 10478020867438799912972) (lf 9150566924451595370512) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 7047094281) (lf 860278797419986952) (lf 7047094281) (lf 7047094281)) (node (lf 16846332147) (lf 945837291111841812) (lf 16846332147) (lf 16846332147)) (lf 3178869)) (node (node (lf 56628540203047) (lf 927836091707932700) (lf 56628540203047) (lf 56628540203047)) (node (lf 16443416725) (lf 122606553006116) (lf 16443416725) (lf 16443416725)) (node (lf 16980599003) (lf 8560181054193896308774) (lf 16980599003) (lf 16980599003)) (lf 756694358065217564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94569275613224) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 9150422815860589019164) (lf 26940786647049) (lf 26940786647049)) (node (lf 123159866687700) (lf 122606955561002) (lf 123159866687700) (lf 123159866687700)) (node (lf 17249050813) (lf 118759201587248) (lf 17249050813) (lf 17249050813))) (node (node (lf 5033517067) (lf 1080971125435793466) (lf 5033517067) (lf 5033517067)) (node (lf 16308986035) (lf 1135007173199233078) (lf 16308986035) (lf 16308986035)) (node (lf 1990891) (lf 122610043633734) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 1098987168514785350) (lf 3293461) (lf 3293461))) (node (node (lf 14295474325) (lf 8264843985735028801552) (lf 14295474325) (lf 14295474325)) (node (lf 16980091067) (lf 9298276008120105762874) (lf 16980091067) (lf 16980091067)) (node (lf 16980517093) (lf 81369229328396) (lf 16980517093) (lf 16980517093)) (lf 3342667)) (node (node (lf 1269911) (lf 102266124582936) (lf 1269911) (lf 1269911)) (node (lf 1071978770998018190) (lf 122605478772748) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662549) (lf 945846087204601892) (lf 16443662549) (lf 16443662549)) (lf 3441023))) (node (node (node (lf 1409359877) (lf 113262785298510) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 783720904437121064) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698586269) (lf 6375997488) (lf 14698586269) (lf 14698586269)) (node (lf 2105535) (lf 14496170032) (lf 2105535) (lf 2105535))) (node (node (lf 9731956871) (lf 963886881576763476) (lf 9731956871) (lf 9731956871)) (node (lf 2007189) (lf 1135023665873649748) (lf 2007189) (lf 2007189)) (node (lf 2007269) (lf 118761349439570) (lf 2007269) (lf 2007269)) (node (lf 3522847) (lf 134154915053648) (lf 3522847) (lf 3522847))) (node (node (lf 1261025489527685140) (lf 1080958478233501712) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 565315) (lf 8855419056655101018196) (lf 565315) (lf 565315)) (node (lf 7449927727) (lf 738671705970737172) (lf 7449927727) (lf 7449927727)) (lf 3473751)) (node (node (lf 270361) (lf 1080966172666970136) (lf 270361) (lf 270361)) (node (lf 102158438002440724053245970) (lf 127558314950668) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 1098968476817063972) (lf 16577781943) (lf 16577781943)) (lf 927831143100301328))) (node (node (node (lf 2617368583) (lf 136352529481848) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349415) (lf 8855256902879259574312) (lf 26941189349415) (lf 26941189349415)) (node (lf 778331) (lf 1044932977064927282) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 103359462277180) (lf 8658034801) (lf 8658034801))) (node (node (lf 87970662170760) (lf 1008926176385433690) (lf 87970662170760) (lf 87970662170760)) (node (lf 1499305) (lf 8264961095818015064110) (lf 1499305) (lf 1499305)) (node (lf 9076870068535266164902) (lf 74772159496200) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244337)) (node (node (lf 12550627475) (lf 8855364976076177129488) (lf 12550627475) (lf 12550627475)) (node (lf 1035941177349128326) (lf 9150666044325327929434) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13577380161132323012656) (lf 8560136008302017871892) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3162467)) (node (node (lf 1466531) (lf 1135030259721961496) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 1098983322371915796) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956185305) (lf 91264834207782) (lf 141303956185305) (lf 141303956185305)) (lf 11544059928))) (node (node (node (lf 2751602697) (lf 954870335600754742) (lf 2751602697) (lf 2751602697)) (node (lf 62125695688745) (lf 9298239969427482083368) (lf 62125695688745) (lf 62125695688745)) (node (lf 1153045214564909216) (lf 14965932100) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227907) (lf 5369315396) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 1135043456478969976) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 9297996782744185028662) (lf 102816351084699) (lf 102816351084699)) (node (lf 1080992019110461608) (lf 1044909887320358920) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408193)) (node (node (lf 846764701413228692) (lf 9150666003643397701648) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 58829979639883) (lf 74773166587912) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880243) (lf 972892978165727252) (lf 16577880243) (lf 16577880243)) (lf 3375481)) (node (node (lf 100617059377319) (lf 1008900885000749084) (lf 100617059377319) (lf 100617059377319)) (node (lf 12618104422856248672278) (lf 1044957720103157796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250203) (lf 1044953871946678310) (lf 16846250203) (lf 16846250203)) (lf 819744752848519196)))) (node (node (node (node (lf 1335429) (lf 837761900606865448) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 8855392004271011168284) (lf 11342766245) (lf 11342766245)) (node (lf 136354476007636) (lf 1044940128319766570) (lf 136354476007636) (lf 136354476007636)) (node (lf 1056887) (lf 108856349327408) (lf 1056887) (lf 1056887))) (node (node (lf 15944059559947) (lf 954876383787122766) (lf 15944059559947) (lf 15944059559947)) (node (lf 1548467) (lf 1080966176693944378) (lf 1548467) (lf 1548467)) (node (lf 1990819) (lf 1099000917913403462) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 972892981521170502) (lf 3424537) (lf 3424537))) (node (node (lf 1677910035) (lf 6862945479326081286160) (lf 1677910035) (lf 1677910035)) (node (lf 16980091053) (lf 8043744299713359953998) (lf 16980091053) (lf 16980091053)) (node (lf 1974445) (lf 4563795980) (lf 1974445) (lf 1974445)) (lf 3457359)) (node (node (lf 1237135) (lf 119858310889496) (lf 1237135) (lf 1237135)) (node (lf 62128917192783) (lf 105015306240012) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549845) (lf 801730898189238308) (lf 16980549845) (lf 16980549845)) (lf 11544059971))) (node (node (node (lf 2483134469) (lf 117660831809622) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431499) (lf 954857690277511208) (lf 102815948431499) (lf 102815948431499)) (node (lf 1843413) (lf 14496292912) (lf 1843413) (lf 1843413)) (node (lf 2056383) (lf 1098993765584617520) (lf 2056383) (lf 2056383))) (node (node (lf 13892706443) (lf 1080980469741125716) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675118133396) (lf 1117010366875762774) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 7047274567) (lf 1098993770618060882) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 9003056058540317540434) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 6862972500923845558288) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 9150666041026793046100) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 747678905225494548) (lf 16175194319) (lf 16175194319)) (lf 3391835)) (node (node (lf 794657) (lf 1008919572671741976) (lf 794657) (lf 794657)) (node (lf 133605092925651) (lf 81370236354580) (lf 133605092925651) (lf 133605092925651)) (node (lf 1693423836756623476) (lf 118758262308900) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 963877532305375248))) (node (node (node (lf 10134560903) (lf 954870335063883822) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 9297996775047603634216) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827035) (lf 1004411581171810364) (lf 1827035) (lf 1827035)) (node (lf 1056881) (lf 8560181066288524214332) (lf 1056881) (lf 1056881))) (node (node (lf 87970662170760) (lf 1117012567442522202) (lf 87970662170760) (lf 87970662170760)) (node (lf 16644489384) (lf 8855364992568851546158) (lf 16644489384) (lf 16644489384)) (node (lf 8121032805) (lf 738665111048454152) (lf 8121032805) (lf 8121032805)) (lf 3309875)) (node (node (lf 14698373275) (lf 8265096187314162008080) (lf 14698373275) (lf 14698373275)) (node (lf 7047012421) (lf 9298276029010826690656) (lf 7047012421) (lf 7047012421)) (node (lf 140753663541480) (lf 945837291111743508) (lf 140753663541480) (lf 140753663541480)) (lf 3285391)) (node (node (lf 10773348921001831055364) (lf 6420223628153316507676) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564368595) (lf 122606552743972) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302812360920) (lf 6936777503711955402790) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 113262784528408))) (node (node (node (lf 756683911430455428) (lf 1080963977066709046) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670225) (lf 954858790057574446) (lf 3288670225) (lf 3288670225)) (node (lf 876647) (lf 14496292932) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 115454224498756) (lf 3318163) (lf 3318163))) (node (node (lf 14161436819) (lf 954842291477086224) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 9150666024534118629430) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925227) (lf 891787497708224520) (lf 1925227) (lf 1925227)) (lf 3522881)) (node (node (lf 778273) (lf 837755296490422296) (lf 778273) (lf 778273)) (node (lf 1695823) (lf 1004411577682149384) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 9003056024455457079316) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506553)) (node (node (lf 6715398561535624495238) (lf 6862972507520915324956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119311441649815) (lf 122606687125542) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 93463857463338) (lf 2072701) (lf 2072701)) (lf 927848736091652124)))) (node (node (node (node (lf 1335431) (lf 1080956280485314600) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 8855419025868775440412) (lf 15637749927) (lf 15637749927)) (node (lf 12765696389844702937114) (lf 122608163455024) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007711) (lf 14496071728) (lf 1007711) (lf 1007711))) (node (node (lf 1206980094371930122) (lf 981897981551394894) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 16443220147) (lf 981897980007891022) (lf 16443220147) (lf 16443220147)) (node (lf 7047258181) (lf 127550328922186) (lf 7047258181) (lf 7047258181)) (node (lf 3244315) (lf 9003056051943247773766) (lf 3244315) (lf 3244315))) (node (node (lf 5838921751) (lf 9297915697060171284496) (lf 5838921751) (lf 5838921751)) (node (lf 1564855) (lf 9298140911126400680014) (lf 1564855) (lf 1564855)) (node (lf 2072749) (lf 103359462211596) (lf 2072749) (lf 2072749)) (lf 3195219)) (node (node (lf 1826959) (lf 138550008840216) (lf 1826959) (lf 1826959)) (node (lf 6510223377) (lf 14965833740) (lf 6510223377) (lf 6510223377)) (node (lf 8121147447) (lf 972880884611383332) (lf 8121147447) (lf 8121147447)) (lf 734172510832263184))) (node (node (node (lf 4630814725) (lf 123156846370912) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 1116987276863143976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16980385949) (lf 134153237332016) (lf 16980385949) (lf 16980385949)) (node (lf 1958111) (lf 846774591849726002) (lf 1958111) (lf 1958111))) (node (node (lf 7600842263877932630150) (lf 981902379597906006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633159703) (lf 1135026964408533082) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577798375) (lf 134154915668084) (lf 16577798375) (lf 16577798375)) (lf 3260711)) (node (node (lf 3959644171) (lf 9150368766067990708240) (lf 3959644171) (lf 3959644171)) (node (lf 5839118407) (lf 9150566962934502342742) (lf 5839118407) (lf 5839118407)) (node (lf 16040911055) (lf 81368424251412) (lf 16040911055) (lf 16040911055)) (lf 3318163)) (node (node (lf 123156108116112) (lf 1080980466318344216) (lf 123156108116112) (lf 123156108116112)) (node (lf 120410953375891) (lf 122605479264276) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130805) (lf 1044953871812460580) (lf 16712130805) (lf 16712130805)) (lf 1008913528579162128))) (node (node (node (lf 13355835527) (lf 1116988376039227438) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 8265096200508301541416) (lf 131403384971431) (lf 131403384971431)) (node (lf 1585337444088922192) (lf 1044940129527726140) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 17249050849) (lf 1098981670956695612) (lf 17249050849) (lf 17249050849))) (node (node (lf 3422724115) (lf 1080987068958376032) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 8265123225404600696878) (lf 32439015923739) (lf 32439015923739)) (node (lf 8121032745) (lf 8560036922513145774088) (lf 8121032745) (lf 8121032745)) (lf 3506487)) (node (node (lf 33537050976269) (lf 8265105194513416765456) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047012361) (lf 122604673400840) (lf 7047012361) (lf 7047012361)) (node (lf 7986896979) (lf 7748524305053594992660) (lf 7986896979) (lf 7986896979)) (lf 3457393)) (node (node (lf 8412490009117514285188) (lf 9297915703657241051164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295916693) (lf 891817740586237988) (lf 14295916693) (lf 14295916693)) (node (lf 8389615675) (lf 9002857875967457067046) (lf 8389615675) (lf 8389615675)) (lf 123158389325848))) (node (node (node (lf 92368641532038) (lf 927848738104918074) (lf 92368641532038) (lf 92368641532038)) (node (lf 11216124826914795094032) (lf 1116988376643207214) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1925349) (lf 127558314950724) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 118761349333060) (lf 3293453) (lf 3293453))) (node (node (lf 46730922074131) (lf 6198808649475800924176) (lf 46730922074131) (lf 46730922074131)) (node (lf 1548349) (lf 9298113878533520130106) (lf 1548349) (lf 1548349)) (node (lf 2056427) (lf 891787498379329544) (lf 2056427) (lf 2056427)) (lf 3293509)) (node (node (lf 188431) (lf 1134992876326060056) (lf 188431) (lf 188431)) (node (lf 61028197556239) (lf 1004418174752014344) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867093) (lf 747687703466000420) (lf 68727597867093) (lf 68727597867093)) (lf 3375485)) (node (node (lf 8486322024707295297670) (lf 9150368772665060474908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191327264458147414166) (lf 122606687223846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025499227619388) (lf 846770193803214890) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 963877533110681628))))) (node (node (node (node (node (lf 155653) (lf 1116999920441557020) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 7822257242551085383708) (lf 26940786663433) (lf 26940786663433)) (node (lf 136903762043093) (lf 1099000915765919782) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249050869) (lf 846774590507466800) (lf 17249050869) (lf 17249050869))) (node (node (lf 2885804043) (lf 1008908582051905594) (lf 2885804043) (lf 2885804043)) (node (lf 12550856883) (lf 1008906383632629814) (lf 12550856883) (lf 12550856883)) (node (lf 1990887) (lf 122608834707526) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 1099005860212703300) (lf 3490065) (lf 3490065))) (node (node (lf 10537312403) (lf 7600761199080276983824) (lf 10537312403) (lf 10537312403)) (node (lf 1423205656064114716) (lf 9298167921729048674362) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 2072811) (lf 1044909887320621064) (lf 2072811) (lf 2072811)) (lf 3162443)) (node (node (lf 1319055) (lf 1080956277062172696) (lf 1319055) (lf 1319055)) (node (lf 130856783569094) (lf 1098953083654496264) (lf 130856783569094) (lf 130856783569094)) (node (lf 136905641320661) (lf 846766893926055972) (lf 136905641320661) (lf 136905641320661)) (lf 3539325))) (node (node (node (lf 1597587) (lf 107214598930486) (lf 1597587) (lf 1597587)) (node (lf 15637749897) (lf 9150666010240467468316) (lf 15637749897) (lf 15637749897)) (node (lf 1843419) (lf 122608834625584) (lf 1843419) (lf 1843419)) (node (lf 2105591) (lf 1044943972181000240) (lf 2105591) (lf 2105591))) (node (node (lf 5301739535) (lf 1117005970372755534) (lf 5301739535) (lf 5301739535)) (node (lf 2007229) (lf 1008922876307046484) (lf 2007229) (lf 2007229)) (node (lf 1908965) (lf 127556167467088) (lf 1908965) (lf 1908965)) (node (lf 3359007) (lf 1044950569250865232) (lf 3359007) (lf 3359007))) (node (node (lf 14429905047) (lf 954857688666898448) (lf 14429905047) (lf 14429905047)) (node (lf 1441222253529661472) (lf 8043744303011894837332) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7449960527) (lf 14496169996) (lf 7449960527) (lf 7449960527)) (lf 3359063)) (node (node (lf 270365) (lf 1080963973643681816) (lf 270365) (lf 270365)) (node (lf 50033618231379) (lf 14496292876) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 945846087204765732) (lf 16577880279) (lf 16577880279)) (lf 819744752043212816))) (node (node (node (lf 1006706695) (lf 131952938975299) (lf 1006706695) (lf 1006706695)) (node (lf 12684992677) (lf 8264925063722461151272) (lf 12684992677) (lf 12684992677)) (node (lf 1135030266031145116) (lf 122607492530226) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 8658067569) (lf 1098976173398556722) (lf 8658067569) (lf 8658067569))) (node (node (lf 44533509398537) (lf 1135024764781297750) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282290327) (lf 1135039059036438640) (lf 12282290327) (lf 12282290327)) (node (lf 16577781959) (lf 1099005867393450088) (lf 16577781959) (lf 16577781959)) (lf 3309867)) (node (node (lf 10537361547) (lf 8855274904083629555728) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 8855446081551400173658) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129454063665) (lf 1098959680723877908) (lf 62129454063665) (lf 62129454063665)) (lf 3490145)) (node (node (lf 1351843) (lf 1117012562409111576) (lf 1351843) (lf 1351843)) (node (lf 8929206034056095482002) (lf 1044940126843371540) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641238745) (lf 801731996492890150) (lf 136905641238745) (lf 136905641238745)) (lf 1135014318145765392))) (node (node (node (lf 1677795335) (lf 927841589735833654) (lf 1677795335) (lf 1677795335)) (node (lf 8781505959233624260750) (lf 8265123222106065813544) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 17248821465) (lf 6375948356) (lf 17248821465) (lf 17248821465)) (node (lf 3162371) (lf 118760543928388) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 1117024662070427760) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 9150666020136072118318) (lf 103916399648939) (lf 103916399648939)) (node (lf 136905372803241) (lf 891787497708060680) (lf 136905372803241) (lf 136905372803241)) (lf 3277117)) (node (node (lf 10537361557) (lf 9298140877041540218896) (lf 10537361557) (lf 10537361557)) (node (lf 1477224662940811272) (lf 1004393985495842824) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16443662547) (lf 118757188567060) (lf 16443662547) (lf 16443662547)) (lf 3277173)) (node (node (lf 88858040197222780681601030) (lf 954857689472204828) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1098997070630109332) (lf 1004418176631062564) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980598971) (lf 118758396526630) (lf 16980598971) (lf 16980598971)) (lf 94568940011548)))) (node (node (node (node (lf 1106053) (lf 107213927809064) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 8043708243428550230044) (lf 57727649128485) (lf 57727649128485)) (node (lf 1117015867454570708) (lf 122606955610154) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2072821) (lf 103358656905264) (lf 2072821) (lf 2072821))) (node (node (lf 11476787339) (lf 1135009371618508858) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 927843789363068986) (lf 16308920467) (lf 16308920467)) (node (lf 1925315) (lf 1044943978019749958) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 118760544010310) (lf 3326229) (lf 3326229))) (node (node (lf 14295408773) (lf 8855139796094808195088) (lf 14295408773) (lf 14295408773)) (node (lf 103916399599773) (lf 8043735292514105196622) (lf 103916399599773) (lf 103916399599773)) (node (lf 1974501) (lf 90163174998028) (lf 1974501) (lf 1974501)) (lf 3359055)) (node (node (lf 1269903) (lf 113261241024536) (lf 1269903) (lf 1269903)) (node (lf 6510223439) (lf 105014366601228) (lf 6510223439) (lf 6510223439)) (node (lf 16980582645) (lf 118758262046756) (lf 16980582645) (lf 16980582645)) (lf 3506559))) (node (node (node (lf 2483101701) (lf 116559776604244) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 819749701456150568) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 2072795) (lf 115461539381296) (lf 2072795) (lf 2072795)) (node (lf 2056439) (lf 127550328799280) (lf 2056439) (lf 2056439))) (node (node (lf 11745239183) (lf 981901280086278228) (lf 11745239183) (lf 11745239183)) (node (lf 12684927125) (lf 981902378054402134) (lf 12684927125) (lf 12684927125)) (node (lf 1876133) (lf 122610043732050) (lf 1876133) (lf 1876133)) (node (lf 3178789) (lf 1099005860212703312) (lf 3178789) (lf 3178789))) (node (node (lf 1261021641035644936) (lf 1116987275252531216) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 614467) (lf 9150566961834990714964) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 738671707312914452) (lf 7449731119) (lf 7449731119)) (lf 3490135)) (node (node (lf 6509830169) (lf 1135009369000722456) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020455122562727954) (lf 134153237331980) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 891802891542118436) (lf 16577650871) (lf 16577650871)) (lf 954852740864573456))) (node (node (node (lf 2617434119) (lf 138550009159804) (lf 2617434119) (lf 2617434119)) (node (lf 26941189316623) (lf 9297978760649094119464) (lf 26941189316623) (lf 26941189316623)) (node (lf 778327) (lf 1044957721042681906) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 118759872823356) (lf 8658034785) (lf 8658034785))) (node (node (lf 87970662170760) (lf 1080983768276009050) (lf 87970662170760) (lf 87970662170760)) (node (lf 2039991) (lf 8855256906177794457646) (lf 2039991) (lf 2039991)) (node (lf 1908841) (lf 6125057697579801018376) (lf 1908841) (lf 1908841)) (lf 3162419)) (node (node (lf 14698111123) (lf 9150512881256066826256) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575395639430) (lf 9298239996915272777818) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 111225898279995991730552880) (lf 891794094777991188) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309923)) (node (node (lf 1315073083908046852) (lf 1117024657037197336) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 64327135158293) (lf 1098959680724262932) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018089) (lf 118758396264486) (lf 17249018089) (lf 17249018089)) (lf 13087637528))) (node (node (node (lf 2751668233) (lf 981891933365026870) (lf 2751668233) (lf 2751668233)) (node (lf 3288719377) (lf 819750801236213806) (lf 3288719377) (lf 3288719377)) (node (lf 843877) (lf 115461539381316) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 115454224449604) (lf 3260675) (lf 3260675))) (node (node (lf 14161207443) (lf 1135043458626453624) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 8855392018564662329398) (lf 138001260109995) (lf 138001260109995)) (node (lf 1117020816129425576) (lf 846751501300236296) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440961)) (node (node (lf 270363) (lf 9298239956233342550032) (lf 270363) (lf 270363)) (node (lf 12175256455500754599946) (lf 122604673859592) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315731) (lf 8560235087493820203028) (lf 16846315731) (lf 16846315731)) (lf 3408249)) (node (node (lf 96218610196615) (lf 1080958479038808092) (lf 96218610196615) (lf 96218610196615)) (node (lf 12618104422856248573974) (lf 1098968476817285156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250171) (lf 801734195516145706) (lf 16846250171) (lf 16846250171)) (lf 878301993364799516)))) (node (node (node (node (lf 1597573) (lf 963862690173468712) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 9298113862040845713436) (lf 92919941079177) (lf 92919941079177)) (node (lf 67626072694859) (lf 122607492284464) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056879) (lf 4966613040) (lf 1056879) (lf 1056879))) (node (node (lf 15944059559941) (lf 963883580894396494) (lf 15944059559941) (lf 15944059559941)) (node (lf 1466533) (lf 1116994973712973882) (lf 1466533) (lf 1466533)) (node (lf 8929278100447367282850) (lf 14497079370) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473689) (lf 9002956972751445442630) (lf 3473689) (lf 3473689))) (node (node (lf 1677910023) (lf 7822176171160722800656) (lf 1677910023) (lf 1677910023)) (node (lf 16980091037) (lf 8265105228598277226574) (lf 16980091037) (lf 16980091037)) (node (lf 2072805) (lf 14495907852) (lf 2072805) (lf 2072805)) (lf 3490127)) (node (node (lf 1564823) (lf 123156845821976) (lf 1564823) (lf 1564823)) (node (lf 53331750412305) (lf 105015977410572) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298276040563618513108) (lf 8560090981101837107236) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 107214597963811))) (node (node (node (lf 4630618117) (lf 119858311487578) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 963864889532268584) (lf 129205167038635) (lf 129205167038635)) (node (lf 16980386005) (lf 14967046192) (lf 16980386005) (lf 16980386005)) (node (lf 2023663) (lf 127557845188656) (lf 2023663) (lf 2023663))) (node (node (lf 11745222791) (lf 1080980471888609364) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1008926174841929818) (lf 1499191) (lf 1499191)) (node (lf 7047274535) (lf 1098993765584724050) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 1099005866923688040) (lf 3326245) (lf 3326245))) (node (node (lf 1946378259) (lf 7822203192758487072784) (lf 1946378259) (lf 1946378259)) (node (lf 5704818693) (lf 9298239993616737894484) (lf 5704818693) (lf 5704818693)) (node (lf 16175194287) (lf 747678906567671828) (lf 16175194287) (lf 16175194287)) (lf 3440987)) (node (node (lf 10805813393) (lf 1080977167783411736) (lf 10805813393) (lf 10805813393)) (node (lf 118211795902611) (lf 122605479165972) (lf 118211795902611) (lf 118211795902611)) (node (lf 1693419988264583272) (lf 1044925280483409956) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 981874338628845584))) (node (node (node (lf 11208302727) (lf 1008913530592428078) (lf 11208302727) (lf 11208302727)) (node (lf 11142328842871013457934) (lf 8265069178910537269288) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1827031) (lf 105015977574460) (lf 1827031) (lf 1827031)) (node (lf 1056865) (lf 103359462326332) (lf 1056865) (lf 1056865))) (node (node (lf 10738606216) (lf 1135026963804553306) (lf 10738606216) (lf 10738606216)) (node (lf 1531963) (lf 8855392014166615818286) (lf 1531963) (lf 1531963)) (node (lf 8121098345) (lf 8560027915313891016712) (lf 8121098345) (lf 8121098345)) (lf 3326259)) (node (node (lf 8043618171440365453450) (lf 8855391997673941401616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294601) (lf 9298276037806919712880) (lf 4765294601) (lf 4765294601)) (node (lf 1990771) (lf 118757188468756) (lf 1990771) (lf 1990771)) (lf 3375473)) (node (node (lf 1315106069256880132) (lf 6862945485923151052828) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 134704738771155) (lf 105014366863396) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056315) (lf 846767993974652966) (lf 2056315) (lf 2056315)) (lf 116559171977240))) (node (node (node (lf 79174032212100) (lf 1135007172595253302) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583703081) (lf 963865989312331822) (lf 7583703081) (lf 7583703081)) (node (lf 942183) (lf 14967046212) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 14496170052) (lf 3326211) (lf 3326211))) (node (node (lf 7748434236364146507923) (lf 981863889643962384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 9298239977124063477814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8255266891) (lf 74772159954952) (lf 8255266891) (lf 8255266891)) (lf 3547567)) (node (node (lf 221207) (lf 954848888546885656) (lf 221207) (lf 221207)) (node (lf 44535523139655) (lf 105012487913480) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 747687701318516772) (lf 2007157) (lf 2007157)) (lf 3539321)) (node (node (lf 8486322024707362447522) (lf 7822203199355556839452) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 135804116164807) (lf 891817740720455718) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084797) (lf 118758664699946) (lf 68727732084797) (lf 68727732084797)) (lf 954852741669879836)))) (node (node (node (node (lf 1597575) (lf 1134999476013858856) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 9150566931048665137180) (lf 128104447402121) (lf 128104447402121)) (node (lf 16846119123) (lf 12818350128) (lf 16846119123) (lf 16846119123)) (node (lf 974959) (lf 127550328700976) (lf 974959) (lf 974959))) (node (node (lf 1206980094170578948) (lf 1008919577168183374) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12013838485) (lf 1008919577772163150) (lf 12013838485) (lf 12013838485)) (node (lf 7047258149) (lf 115461539381328) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 115454224498762) (lf 3391773) (lf 3391773))) (node (node (lf 12282159251) (lf 783720902826508304) (lf 12282159251) (lf 12282159251)) (node (lf 1564847) (lf 8855446074954330406990) (lf 1564847) (lf 1564847)) (node (lf 1135039063198040236) (lf 5369266188) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3227987)) (node (node (lf 8191210140627507527822) (lf 819750793317302296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7583965201) (lf 122608834625548) (lf 7583965201) (lf 7583965201)) (node (lf 7986667575) (lf 8560136017098110894116) (lf 7986667575) (lf 7986667575)) (lf 756694357259911184))) (node (node (node (lf 10000343173) (lf 123156845822019) (lf 10000343173) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 1135001675372658728) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 2072789) (lf 105015306387506) (lf 2072789) (lf 2072789)) (node (lf 1958079) (lf 97861501485106) (lf 1958079) (lf 1958079))) (node (node (lf 1187857) (lf 1008923975214694486) (lf 1187857) (lf 1187857)) (node (lf 1396180759362289686) (lf 1080987067414872160) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15638257863) (lf 134154915053663) (lf 15638257863) (lf 15638257863)) (lf 3309863)) (node (node (lf 6107127819) (lf 9297942718657935556624) (lf 6107127819) (lf 6107127819)) (node (lf 6912860231) (lf 9298140915524447191126) (lf 6912860231) (lf 6912860231)) (node (lf 16040911023) (lf 81369229557780) (lf 16040911023) (lf 16040911023)) (lf 3375457)) (node (node (lf 303139) (lf 981902372551442456) (lf 303139) (lf 303139)) (node (lf 133605092909203) (lf 945860935041040404) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130793) (lf 9003056033251550101540) (lf 16712130793) (lf 16712130793)) (lf 1080953530431176720))) (node (node (node (lf 11208417415) (lf 1116999921649516590) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 8855392010868080934952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1585320401457250336) (lf 108864469516356) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 17249018097) (lf 9003056046445689634876) (lf 17249018097) (lf 17249018097))) (node (node (lf 5570207763) (lf 1117015865977405536) (lf 5570207763) (lf 5570207763)) (node (lf 67623924949035) (lf 9298140893534214635566) (lf 67623924949035) (lf 67623924949035)) (node (lf 108807751488355205487820840) (lf 765686706665242632) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522871)) (node (node (lf 10478020867438799962132) (lf 8855401004873196158992) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 7047094341) (lf 1004384089891045384) (lf 7047094341) (lf 7047094341)) (node (lf 8255332403) (lf 8560181044298291658772) (lf 8255332403) (lf 8255332403)) (lf 3482023)) (node (node (lf 1368103) (lf 783720903631814684) (lf 1368103) (lf 1368103)) (node (lf 16443449557) (lf 1004411579561197604) (lf 16443449557) (lf 16443449557)) (node (lf 8255135803) (lf 945847186716393510) (lf 8255135803) (lf 8255135803)) (lf 136352529055768))) (node (node (node (lf 92368641532036) (lf 954865386523361338) (lf 92368641532036) (lf 92368641532036)) (node (lf 1466419) (lf 1135002775152721966) (lf 1466419) (lf 1466419)) (node (lf 1990885) (lf 134153237332036) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 1044950569250865220) (lf 3326221) (lf 3326221))) (node (node (lf 46731190542357) (lf 774704907478597648) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 8265105217603160948794) (lf 4094124061) (lf 4094124061)) (node (lf 1925291) (lf 972886380290555912) (lf 1925291) (lf 1925291)) (lf 3342661)) (node (node (lf 778263) (lf 94569274605592) (lf 778263) (lf 778263)) (node (lf 100948774286038799349235726) (lf 118756383383560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724936103172250681444) (lf 972868789983297572) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3391869)) (node (node (lf 1384489) (lf 9297942725255005323292) (lf 1384489) (lf 1384489)) (node (lf 9076798002144061571222) (lf 1004418176765280294) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711438235534573628) (lf 891806189405896746) (lf 1711438235534573628) (lf 1711438235534573628)) (lf 981874339434151964))))) (node (node (node (node (node (lf 286725) (lf 1134996726765027356) (lf 286725) (lf 286725)) (node (lf 57727649128487) (lf 8264979100320919928860) (lf 57727649128487) (lf 57727649128487)) (node (lf 136904298930391) (lf 105014769352746) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249050869) (lf 97861098684464) (lf 17249050869) (lf 17249050869))) (node (node (lf 5033287691) (lf 1008913531397734458) (lf 5033287691) (lf 5033287691)) (node (lf 16308953267) (lf 1080963977670688822) (lf 16308953267) (lf 16308953267)) (node (lf 1892547) (lf 1004418178912763974) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 108857020465222) (lf 3178773) (lf 3178773))) (node (node (lf 14295408787) (lf 7822122127965194256400) (lf 14295408787) (lf 14295408787)) (node (lf 12685107373) (lf 9150666026733141884986) (lf 12685107373) (lf 12685107373)) (node (lf 16980467885) (lf 1044953869933412360) (lf 16980467885) (lf 16980467885)) (lf 3244363)) (node (node (lf 1564833) (lf 95669054717976) (lf 1564833) (lf 1564833)) (node (lf 122059683840142) (lf 1099000913752653832) (lf 122059683840142) (lf 122059683840142)) (node (lf 16712114419) (lf 90164517273636) (lf 16712114419) (lf 16712114419)) (lf 3359103))) (node (node (node (lf 7158066364012550996100) (lf 102266125443130) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 9298239962830412316700) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16980386011) (lf 14965882928) (lf 16980386011) (lf 16980386011)) (node (lf 2105583) (lf 14496120880) (lf 2105583) (lf 2105583))) (node (node (lf 5301985295) (lf 1135020366734786638) (lf 5301985295) (lf 5301985295)) (node (lf 1351829) (lf 1080980470345105492) (lf 1351829) (lf 1351829)) (node (lf 16443580645) (lf 134155384815696) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 1098993765584617552) (lf 3440927) (lf 3440927))) (node (node (lf 10330320810210796666888) (lf 963864887921655824) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 175930450772000) (lf 8265105231896812109908) (lf 175930450772000) (lf 175930450772000)) (node (lf 7449960495) (lf 127550328799244) (lf 7449960495) (lf 7449960495)) (lf 3408215)) (node (node (lf 6509830173) (lf 927843783054671896) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020456222141603906) (lf 127556167467020) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 118758262210596) (lf 16577880247) (lf 16577880247)) (lf 837759150552727568))) (node (node (node (lf 2617319431) (lf 131954482970736) (lf 2617319431) (lf 2617319431)) (node (lf 103365704237220) (lf 8855220874082240544808) (lf 103365704237220) (lf 103365704237220)) (node (lf 1826911) (lf 118760075051058) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 9003056040948131495986) (lf 8658067553) (lf 8658067553))) (node (node (lf 82209907356971112272592904) (lf 1135024766928781398) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16577388711) (lf 1135043457082949752) (lf 16577388711) (lf 16577388711)) (node (lf 16577781927) (lf 846751500762972168) (lf 16577781927) (lf 16577781927)) (lf 3359023)) (node (node (lf 12550643867) (lf 8043708236831480463376) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575865442498) (lf 9150593986731289870426) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13577380161132323209296) (lf 801722102096216084) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3514795)) (node (node (lf 1368227) (lf 1135026961187029016) (lf 1368227) (lf 1368227)) (node (lf 1744981) (lf 1044916484390510612) (lf 1744981) (lf 1744981)) (node (lf 16712114409) (lf 846767993437683750) (lf 16712114409) (lf 16712114409)) (lf 107212852920344))) (node (node (node (lf 22541666230281) (lf 927848737836482614) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719401) (lf 8855446054063609479208) (lf 3288719401) (lf 3288719401)) (node (lf 15101272225) (lf 14965882948) (lf 15101272225) (lf 15101272225)) (node (lf 3195139) (lf 1044943972181000260) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 1135039058432458864) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393259) (lf 9298239972726016966702) (lf 138001394393259) (lf 138001394393259)) (node (lf 1117024664621465828) (lf 74772159791112) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3350935)) (node (node (lf 10805813397) (lf 8855446040869469945872) (lf 10805813397) (lf 10805813397)) (node (lf 1477237857751449608) (lf 105012487651336) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16443662515) (lf 1044916484390387732) (lf 16443662515) (lf 16443662515)) (lf 3309941)) (node (node (lf 88859811120685952419553314) (lf 963864888726962204) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1761367) (lf 118760074936356) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 1044926379995037734) (lf 16846315739) (lf 16846315739)) (lf 107213927710748)))) (node (node (node (node (lf 1138821) (lf 783718705078321192) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 8265069172313467502620) (lf 57727112224777) (lf 57727112224777)) (node (lf 136354006221012) (lf 105014769614890) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980549821) (lf 103359462211632) (lf 16980549821) (lf 16980549821))) (node (node (lf 11476885643) (lf 1135014320964337722) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 954865387127341114) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925283) (lf 1044943972181205062) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 1044943972181082182) (lf 3375385) (lf 3375385))) (node (node (lf 954848892909928580) (lf 774711504548462608) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 139100906021037) (lf 8265096221399022469198) (lf 139100906021037) (lf 139100906021037)) (node (lf 2072817) (lf 90165322481676) (lf 2072817) (lf 2072817)) (lf 3408207)) (node (node (lf 1564827) (lf 116559775957016) (lf 1564827) (lf 1564827)) (node (lf 7583965263) (lf 122606686879756) (lf 7583965263) (lf 7583965263)) (node (lf 16712114405) (lf 1044925280483147812) (lf 16712114405) (lf 16712114405)) (lf 3539327))) (node (node (node (lf 4630585349) (lf 116561320181844) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 837764099965665320) (lf 102816082665643) (lf 102816082665643)) (node (lf 1794205) (lf 122609640030256) (lf 1794205) (lf 1794205)) (node (lf 2056431) (lf 134148203872304) (lf 2056431) (lf 2056431))) (node (node (lf 13892722831) (lf 1008922875703066708) (lf 13892722831) (lf 13892722831)) (node (lf 16443220117) (lf 1008923975818674262) (lf 16443220117) (lf 16443220117)) (node (lf 1892455) (lf 1044950569250971730) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 1044953874899468370) (lf 3227941) (lf 3227941))) (node (node (lf 1261025489527685128) (lf 1135001673762045968) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 680003) (lf 8855446078252865290324) (lf 680003) (lf 680003)) (node (lf 16175194347) (lf 738671708118220820) (lf 16175194347) (lf 16175194347)) (lf 3539287)) (node (node (lf 270353) (lf 954876376337989656) (lf 270353) (lf 270353)) (node (lf 102158438020456222074355730) (lf 105013292957716) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 8560181053094384680996) (lf 2039929) (lf 2039929)) (lf 954870333050617872))) (node (node (node (lf 4765048839) (lf 138551552737404) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 7822257249148155150376) (lf 25841409253391) (lf 25841409253391)) (node (lf 778319) (lf 105015977476156) (lf 778319) (lf 778319)) (node (lf 1056889) (lf 1044938474622844988) (lf 1056889) (lf 1056889))) (node (node (lf 9731948680) (lf 1080983770423492698) (lf 9731948680) (lf 9731948680)) (node (lf 16711606441) (lf 9150404811357684154414) (lf 16711606441) (lf 16711606441)) (node (lf 8121032807) (lf 738665108900970504) (lf 8121032807) (lf 8121032807)) (lf 3195187)) (node (node (lf 12550627467) (lf 9298086833846011674640) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 9150666047623862812768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194345) (lf 81368827068436) (lf 16175194345) (lf 16175194345)) (lf 3342691)) (node (node (lf 1315106069458231330) (lf 1135039055815114776) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 64327135043605) (lf 1004393987374891044) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018073) (lf 1044926379994775590) (lf 17249018073) (lf 17249018073)) (lf 95668450738200))) (node (node (node (lf 92918464454791) (lf 1008906383028650038) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583703087) (lf 837765199745728558) (lf 7583703087) (lf 7583703087)) (node (lf 876645) (lf 115455096930372) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 127550328750148) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 94567663861776) (lf 12013756563) (lf 12013756563)) (node (lf 138001260044443) (lf 8265123229802647207990) (lf 138001260044443) (lf 138001260044443)) (node (lf 1117024664621465768) (lf 846751502105542664) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3473729)) (node (node (lf 270359) (lf 94568469200920) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 891817738707189768) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315699) (lf 1044953870738718740) (lf 16846315699) (lf 16846315699)) (lf 3424633)) (node (node (lf 127005338443943) (lf 1116987276057837596) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311441748167) (lf 1004400584578973734) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 846770192460939306) (lf 16846119099) (lf 16846119099)) (lf 837759151358033948)))) (node (node (node (node (lf 1138823) (lf 981877088682983464) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 8043744272225569259548) (lf 128104447402149) (lf 128104447402149)) (node (lf 12765696389844703002698) (lf 105015977410608) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1056863) (lf 5369266224) (lf 1056863) (lf 1056863))) (node (node (lf 9887580933094851559428) (lf 963883583041880142) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466517) (lf 1135009372222488634) (lf 1466517) (lf 1466517)) (node (lf 1876069) (lf 14496292938) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 1044953874094161990) (lf 3490073) (lf 3490073))) (node (node (lf 3691192343) (lf 8264898028930557345808) (lf 3691192343) (lf 3691192343)) (node (lf 1135011022429847708) (lf 8265123242996786741326) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16980418733) (lf 127550328537100) (lf 16980418733) (lf 16980418733)) (lf 3211601)) (node (node (lf 1826967) (lf 131952938975256) (lf 1826967) (lf 1826967)) (node (lf 62127843434513) (lf 12818350092) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 846766894463025188) (lf 2023543) (lf 2023543)) (lf 102265520676922))) (node (node (node (lf 2483200005) (lf 119859855065178) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649227) (lf 1008900885806055464) (lf 102816082649227) (lf 102816082649227)) (node (lf 2072801) (lf 127556167467056) (lf 2072801) (lf 2072801)) (node (lf 2023647) (lf 134154915053616) (lf 2023647) (lf 2023647))) (node (node (lf 13892706439) (lf 1117009268907638868) (lf 13892706439) (lf 13892706439)) (node (lf 30239992635415) (lf 1080983768879988826) (lf 30239992635415) (lf 30239992635415)) (node (lf 6912794663) (lf 127557845188703) (lf 6912794663) (lf 6912794663)) (lf 3162407)) (node (node (lf 3959660571) (lf 8264925050528321617936) (lf 3959660571) (lf 3959660571)) (node (lf 11953940565910645915652) (lf 8265123247394833252438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943823) (lf 7748380189865518874644) (lf 16040943823) (lf 16040943823)) (lf 3490139)) (node (node (lf 15100813469) (lf 1135020364117164056) (lf 15100813469) (lf 15100813469)) (node (lf 133605361361107) (lf 1004411578487455764) (lf 133605361361107) (lf 133605361361107)) (node (lf 1693423836756623464) (lf 1098968476817162276) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 981891930814890000))) (node (node (node (lf 13355786375) (lf 1080959579020197934) (lf 13355786375) (lf 13355786375)) (node (lf 11142328842871013425166) (lf 8855364989270316662824) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1827023) (lf 122608163618876) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 118759872921660) (lf 17249050873) (lf 17249050873))) (node (node (lf 1204243) (lf 1135026965952036954) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 9150539919346505515054) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642281) (lf 747672308155727880) (lf 66528037642281) (lf 66528037642281)) (lf 3359031)) (node (node (lf 1286173) (lf 9298113855443775946768) (lf 1286173) (lf 1286173)) (node (lf 7047094343) (lf 12818571332) (lf 7047094343) (lf 7047094343)) (node (lf 7852679251) (lf 1044916484390289428) (lf 7852679251) (lf 7852679251)) (lf 3408241)) (node (node (lf 11611218085) (lf 7822176177757792567324) (lf 11611218085) (lf 11611218085)) (node (lf 119311307530389) (lf 90166329376804) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389615723) (lf 846767994377306150) (lf 8389615723) (lf 8389615723)) (lf 116561319460888))) (node (node (node (lf 756683911430455428) (lf 1135014320695902262) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695639569) (lf 1008901985586118702) (lf 62125695639569) (lf 62125695639569)) (node (lf 106994141370981130044981282) (lf 127556167467076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 127550328799300) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 1008885487810838544) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 8265069188806141919290) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181262891) (lf 118756383162376) (lf 7181262891) (lf 7181262891)) (lf 3178821)) (node (node (lf 221199) (lf 1008892084880637976) (lf 221199) (lf 221199)) (node (lf 61028331806795) (lf 122604673957896) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727597867123) (lf 6936723459416915230756) (lf 68727597867123) (lf 68727597867123)) (lf 3187075)) (node (node (lf 8486285992611741450374) (lf 8264925057125391384604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211661586583) (lf 1004411579695415334) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711438235534573684) (lf 1044928579018031146) (lf 1711438235534573684) (lf 1711438235534573684)) (lf 954870333855924252)))) (node (node (node (node (lf 1204363) (lf 95669055676462) (lf 1204363) (lf 1204363)) (node (lf 11342749833) (lf 9298140883638609985564) (lf 11342749833) (lf 11342749833)) (node (lf 14698569883) (lf 6375899184) (lf 14698569883) (lf 14698569883)) (node (lf 974943) (lf 134148203774000) (lf 974943) (lf 974943))) (node (node (lf 1206980094371930116) (lf 1008919579315667022) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16443138197) (lf 1080977171810222158) (lf 16443138197) (lf 16443138197)) (node (lf 7852564549) (lf 122609640030288) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 127550328799306) (lf 3473693) (lf 3473693))) (node (node (lf 14429642899) (lf 819749699845537808) (lf 14429642899) (lf 14429642899)) (node (lf 175925887369248) (lf 9150593980134220103758) (lf 175925887369248) (lf 175925887369248)) (node (lf 1957999) (lf 14496071692) (lf 1957999) (lf 1957999)) (lf 3277139)) (node (node (lf 1318945) (lf 1008901980485435416) (lf 1318945) (lf 1318945)) (node (lf 62128917192721) (lf 12818448396) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130803) (lf 9002857874867945439268) (lf 16712130803) (lf 16712130803)) (lf 94568939913232))) (node (node (node (lf 11074084997) (lf 123158389948512) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 6715398561528040243240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1745053) (lf 97862910771250) (lf 1745053) (lf 1745053)) (node (lf 9445859000902036996286) (lf 97861904138290) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 26939175837705) (lf 1008923977362178134) (lf 26939175837705) (lf 26939175837705)) (node (lf 1396180759362191382) (lf 1117015864433901664) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 15638257831) (lf 134155385634932) (lf 15638257831) (lf 15638257831)) (lf 3162411)) (node (node (lf 6107389979) (lf 8264961079325340647440) (lf 6107389979) (lf 6107389979)) (node (lf 5302181895) (lf 8855446079352376918102) (lf 5302181895) (lf 5302181895)) (node (lf 16040714415) (lf 945837291111579668) (lf 16040714415) (lf 16040714415)) (lf 3408225)) (node (node (lf 319523) (lf 1080981565829988376) (lf 319523) (lf 319523)) (node (lf 8929206034056162730178) (lf 945837291984273428) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130777) (lf 765703199339659302) (lf 16712130777) (lf 16712130777)) (lf 1080971122617221136))) (node (node (node (lf 13355901063) (lf 1135002774548742190) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 9298113868637915480104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1585337444088922144) (lf 108858027065412) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018081) (lf 108856617779268) (lf 17249018081) (lf 17249018081))) (node (node (lf 3422773267) (lf 1135030262339436640) (lf 3422773267) (lf 3422773267)) (node (lf 67623924949019) (lf 8855446057362144362542) (lf 67623924949019) (lf 67623924949019)) (node (lf 136905372803303) (lf 801715503818473480) (lf 136905372803303) (lf 136905372803303)) (lf 3359035)) (node (node (lf 10478020867438799962124) (lf 8265123208911926280208) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5436383241) (lf 860277697908342792) (lf 5436383241) (lf 5436383241)) (node (lf 7718199347) (lf 9002902902068126203924) (lf 7718199347) (lf 7718199347)) (lf 3506545)) (node (node (lf 30239724216359) (lf 819749700650844188) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564368533) (lf 122606552956964) (lf 14564368533) (lf 14564368533)) (node (lf 16980599027) (lf 1044926379994939430) (lf 16980599027) (lf 16980599027)) (lf 138549404860440))) (node (node (node (lf 1138699) (lf 954870335869190202) (lf 1138699) (lf 1138699)) (node (lf 32439284424723) (lf 837769597792239670) (lf 32439284424723) (lf 32439284424723)) (node (lf 1876163) (lf 134148203995204) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 1098993765584617540) (lf 3375377) (lf 3375377))) (node (node (lf 46730922074117) (lf 6420169578360718196752) (lf 46730922074117) (lf 46730922074117)) (node (lf 8389107771) (lf 8265123232001670463546) (lf 8389107771) (lf 8389107771)) (node (lf 16040943787) (lf 8560181037701221892104) (lf 16040943787) (lf 16040943787)) (lf 3375433)) (node (node (lf 10551960966120767406094) (lf 783718697226534936) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 100949364644900102929465358) (lf 122610043125768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724918087124272316500) (lf 8560036937906308562980) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3416479)) (node (node (lf 26940786663461) (lf 6863008536317934354460) (lf 26940786663461) (lf 26940786663461)) (node (lf 9076798002144061472918) (lf 122610043371558) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599029) (lf 118758664863786) (lf 16980599029) (lf 16980599029)) (lf 1008895937198424092))))))
set_option maxRecDepth 524288 in
private def p23835 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106a1bfc44f06fd105e22584168d4b1bd435246f38dea1bca371c6f50dc51b7637a86dc8d331bd434c417f8e8e05fa391c7470e451a863a386a08e2b1d1c38a46e78e8e1cda342c7470d091a5e3a3869680171b9c00546b58dce1ad233ec6e70cf91b5637386d48ce31cec338467b8e7619ea390c73b0e411d6e3ae875a8e271d7438947038eba1c0a394c7710e511c063b887008ea71dfc3be47338efe1cca355c7890d5519d63c486748e631e2439847258f121c92386c7890e191b7e3c486de8daf1e2436b474f8ea61d92372c7530dc905063b481408e0f1da438346cb8ed21b2a33bc7690ced1c5e3bc871688ef1ddc23b46658eee199238cc7770e3118863c786208e9b1e34310474b8f161882355c7870c4111de3a584768d531d3c23b46a78e9a11da0bfc6a902fd1a96355817e8d371a9c0bf46758d4a05fa0a0c69b0281002e33a800a8ce319c4005466d8cda002a335c66b0015199e333800a8ccb19940054419889610621f5c44d07d50fa622683e887db11341f6437d889e0df21c0c44f07010db6196836c86e30cb41b843ad865e0eb27a8c44908bd116e224845a88bb112422e4ddd8366377210bc2171ea13d1e18c8f469e73071c79c4f3586323cd2230c1b108c13be632a8ef89e3f13dc78f4f0b8ae23c2a771c32b1dc53b3618e8ecc9d8f0c64763425f863a097a132c31d04c908ee0e4823a8473072411c438788ae0e1a1c2c45707090e2e22b838a85930c6c16442f986320be2179c31905e50bc618c82f083f3071c0fc41f5838e07d20fdc1c703f508f60e4823c878b0ccc1e243c186660f020f9c1c703e50d36198834c8803115420043ff88aa0ffa1fec45507f90a460e58290847f072411f434b86620d2a1a3c331068d0d26198834887870ccc1e143f988aa0fe21fdc45507f53d9e2998eba8847114c211434f86620d3a1dfc333077d3b6e22a8eda9d93071c7644f658a6a154a7b1c0d31ec301640fb4f5f82563d763a086938ee21a4a130c1f303f2130c1304f5b84ba02d405680728e5b1d1c39646d98ee21b623b3c7670afd34e60a3816a8ecf1bec3b34d379a6e34e27acc68b0ecd3d5e280850b09290d3e03084c9069d39ee05a80b1004d3776224865508bd35ae32a80fd14b61a747a74d559ad60f341e48d549ad735ac1e78e7a9a6f3d5c69b83cf1bb93d5e1e683c91a693d5618e80ad1d993d4e23c81da9ea3071425f8f09001a07e27a7c1a505fa04dc0ae4e7d879e0f3473e4f4d815206727a5c4a509d91a8e37a86a29e8306cc7a04f49827e17741d284189e8f179417944638892118a7a2c4bf09d93d0e298852f09293cfe3a0876f8ee21dba52dc449034e117a527c1a5149e296c17e8f4089d312fc2744e3386660f926f4cf3f13dd37860a2816a9a7334e46f483cb1bc1351670f8d45079638ca7a0c4490caa117c77e83249e7f0bf454a42f586320bd279ec4c71e713cee22a845108193ce602a81f8877f114c22a83be898f131c261863e9e6f08bc179428183860a0279ac5e505e93cce01e80789e630cc425e834a9e5f39a473883751cf13cb60e384bf03e93cae051825685ef0c6417b4f29836a0342131c31d04c53c9e05f8f25922209bc48c4f2384be3c8629e8539092919ce19684f70ce63c7e0e0808b04591bee39d86fa8d171cec345468d8dce1a3278ec483090a17c23a2c65505fa1d143a386f11d6d3af62648ebc87131144057838884ab148c13880a304a91d5e3be877f0ead3c6e05680d09e3319241914461889219441cf84609e2f1afc3564f1581aa1a1a789c5df0cae18fa788c33108ae11541a74f0583723c12787c5bd0b9a18fa366c08b045503563bb86cc819f03540c280ce9e1b02bc0664f0b81e60f12784c4a903b51b1e3c486c69e0f061c0cc80cc8d3b1cfc2f0c77f0d39177e2f085df09293c1605680d29e0736246e5820119cd076e0e281da83ef071c0fb4ebd838e3af2780c13908351d5622b80b90ea93bfe22481b31df2118477ec6f11df71d1c3a24ef983660c9a77bc5dd027e0b8277ac3190bda14bc31f4ef388a60c642f7863e9de30f3c06d810283a712740e94eef811e12242438483047e052c0134eed8bca18fa775c7250f121a3a774c20d03a107560de803303a93b9e0de81d49dcb005c00780749dc7127c01c83cf066d3b862a8854f0c7d3b7e1e680dd02053b7625081d49db716b409283fc9db3069c0bf845f0d4a1e2439e4ed782061ac4344c7530d113b5608c85991da704bc768c5b71d9f1a5c3a387729d9b14d41314ecb822e166c15f85b700fb1b5c3c4876a80f701f4006807a88d711442354ec9897e086c162805d03f13b1e2f682f281cb039c072819c8eab14fc1c44751863a098238fc45707111c16310854d0f0e1e243aa40078eee1c12000c007000212d40f44005800e001476346bf8eee1afa337c66f0e3d19a633487509d8f0b5c2ac82828da319bc36846c58e0e1da438e46b98d721de4367467386de19cc36247098ef21ae212ec31d04b919ce33987089d8b1ae43bc86c08d6f1ddc35b4ec38e861a0e3ae86828243047c0918026823b048408e80269d83028c13680c89d7f12942a94ebd80c207e275dc453071121660378071004d07460de81d08f7f18ac311814705e91e8e3d1885904da1efa3d1c26f04f21e8a75cc26f04f224ea75bc1b30645) (q (ReplayFast.packedGroup 6 0x2f6e5cb803b03e6080c0e9904d17b60d7464e4bdb8d661bec5cfc3cb066d2e0682986b296c70a6463e4215818631a20f9c1f316c62fe410a81f316c62fe41ae83531905085662e835718d107ce10a81f320ee00ec63b421596c6085481c81fd20ee07cc0e68ba720ee2e7c609808103e600cc5c08c36973f2d8c18d831d042a01540fd848320ee40e461b81fd03e60c6411f807f174e00cc0e68b818d6619ec04c80c31949085683b8b8120ee2d8c5fc8b9f191907ce0f9821504262d8a10ad07717d22d8c5fc8bdb06ae2f820f9c21520ee2d8c5fc903903e62fa45ed835b16bd07ce5b1903920ee2fe40f98c8d17022e7e1ac8ca483e72d8c0f990390332061c065851316d2307418e82111e4a3c9c0628b9e9e4b0c741088f24842b41dc5b18bf920e608545f4835317b541ce8398b62a0f30c6418e8f52a0ef2d8c18d831d04363cb2839cbf920e62d8c5fc907586aa0d7c641507396de0d445ba50718b8a139a828c0dd06320c6c82682910ace32ca307c4a70c1e4142837c08318c53d4e12384fd047d07ce18d831d03e6003418d831d1ea607d2836c2412089085610a9038a0d741ac24e849b17a941ae63b84a317d141a61368a2aa0cf046480890659d9e04aa831c6f90ab21d3c2bf5061810202621b7c4f706dd417e22780a702fd300639086b297f30c6c18e8bf5899201840fd4bf18076128c19b86fd0d6a3b9a5b1cbf117f218f40cc835d06a20d7c6008bf516c612f402b871f06953f567ea815ca0bb0fbc82dc05706994166041809ca0af183482ac4ab0b29414e37d8336a0a31714827c5650b29413618c831b209703cc2b88290a0930734823c6770131411618c831d1f7d410e040809c8cef19dc357503da07a0742820c55f01c60eaa81fcee7207b15fc3a786b0a07715642bf503986360c7481bc05503e540d62ed86aaa0671b5c3745031890a0d2c1de456f8392071c12f43bd877a10022b5c56f0ad540be2ed85fca05b06e4815c66108d5408e0c584228c2b029439587250e261cf41c0861520453fbe3238feea05302a405580269efb3df419342e1826e176c17050278b560b22812c655204706c41cd8462a043167408d82bea03f04642cc83eaa03b09f42ba82b28c3b1d043a1876f0eb616dc30e85468dbb118c80d86dd0e911a760d381390d3a3d4280dc1170b360afa80cc1250801405e0d6812ea02316642d94143822e4042078c14302d503b607880ed0339405601e810ea027003c00b8078a02319347d8c1ad1f61403e0a3830902d525364a68391073a2c8a4a6c96b071e2532806c6230bd217b475f84949f9f01a47e7500b8a7e402605c838aa00f401c5614fe982363fa2803cabf073e24b2802c4fd04753de611d808d01a113c60d98f7889df13bc23c84f09f4f06c47d380c8824f1a6c34981269fd714fc7f5500384ba064c164500180d204ba7ffc5d90bf93ff60978ffb8d2e1b6a370c6e102b93fe601e80749fef1c4c3a14ff5823205fa7f9c1ad1fdd3fc609283fe9fdf3d4477885fa9fdb1b743104f018c8e3c027f5c0b904c53fa62ce82bc9f6f3edc388415f8d46057a370c6a10dc13f9e35185fa9fcb04e420c4fe3899201841a64f3d81723cf27f0c0991fbf19f437e4fc986323f227eec03d1d82009a7edcef11ea13f6634986ed064d3f360d380fd1f9a296a7bbc1b31eed3f5e192815f1fab1a843784fd38e4a045639e84628227045408982810da219b27e8c143028a009a7e7c117025d1c3e399870e8d031a040644fcd9eba04c27e5c5a50c7d3f262f482f50ad715ac31f4fc7806a02727e2c3030c920c927e1c70106cd3f06323846285c704dc2ed82e29f7f13f411c4fbd8c923eee1928fb98bfa1d4c37547038e061d0a7dbc72907d93ed603480c89f6706c40348fb188c63ebe7ae812e9f5b018c0ee82269f570974131853904793ea603180d28d031a4c3404fa79d86118a7d2c3231eda04ba7d1c0a707013e862f784229f3f0cec2ce811b07d93e761cf82791eed3e6e052838106b615327ccc0ad045e1d42351c6a30f093e5e0dc8f0c9f2b01540fb4f019e02118a7c9c119025d3e462f081289f1f01ac0644f8d831a03327c5c5d908353e2637387829f0f06d47bf4f8581fa05727c1c1a51f03194c1924f7f815e03427bec6850de13dee05687509ef31954192469d8d3a057a7a4c0ad1e913dde32a83251eeb3bf42314f738eb6153275bc6551d6d3dc6290833b07011d8637987608d2304c40ae85e18bc21a427b7c273063d3db634b86f09ed70cec1b34f69827217641d284188ebf3bec3af4f498a6a1d4279ec53f0ea11a7e341869e9e6f176420c4f239ea23c062fe8ef18ea61cfa774c2091b1d3b7637d86a69db31aac39e4ec180a2014c0ce478f82fe1d323c6c53307151d962ec87648f17029406447899b0e127c6c84787879234ea3bfc53504bd1df62248ed884c3071c1304779863a3c8a3bbc1c71e79117e326845e8ee3112c7a44673811619ca3b4c31d1e6d1b3627b86cc8ecb112c780475d806e3b723a3c4a11dcd074e0de81d28e7700e47784737893a3ba20e6c1bd039908b60e0822c8457070411546f5835e3b020f3c1bf03cd07a60df81e883cb06fc0f2436f865a0dba0e7c1bd039d0a0e0e18282866f0cac19b43ab865e0eaa1d3c32f074d0ebe19783ae87530cbc1d4441b8896) (ReplayFast.packedGroup 6 0x86402a8ba0820300dc080434f98860d3c5f74b7388aa115c5fe834f190d2d9622a845716e60d3c5b24b8f88aa115c5c74bab84323ce25cec45508ae2f3a1f0c5c907c23cea5c5cbab173518a614e82a717150f8e071855f01090ac61ec83be853b2edc14e83e300162e743148c85056231c21f1c00b07c60f7c019849d173a31d437e86b5186a25760198736853b2edc14e803518090ac6610819b031231ac068854501861154229895c855b0f7c843429d976e0ac46028b9d001612645e9863103222f7c1568c15053a0bd46068c1b066e1bdc37e86f901aa19f43a78ed517ca0262606c07f198a30325f2c0c3193e315c622855719012f8e071828297bf002c24c8b9d17ca2f7c1e48083066e3f845f14c15801612641568241181a306c19b8c150dfa19f404c80c318ad306e5ce83c70792421c6564c15801612645ce83370dfa1be433e874f013230540618557193d303604180811819305604e83030b012f4e6138c2f17a6020c1e483370dee1bf437c80d50cfa1d3c04e82ad1836155c14e8c1519031604071830105050ac65db8c8517b20ac46404c85990a002a7f0c0c31fc1420625a8047041207a24aec95512c20e944ae4f3f8b361aaa76ac09d208601fc0418c0d198b13f411e4c8586c20d4c1ae8c85211a2dda5cec3db17392f3e25a84b3179e0d3c5ee4cbf836619541938efd1bb931d663a8cbf1daa32b25dbc00b17760d5c5db908d06c62d7265cc00b210242346458357194532c6347872507d931ee1ca80a51f4d313622a8457096a12cc5f9cbf3069e3182602c2a717b12ffe22a845717fe0d3c6454beb807a086483e4bc988aa115c602834f19251d9e02b8f328e77114422a84108b2313f428e41d5893a0752005c00b211232e422884550b221042336c5b10ede1d2a005c00b18f50eb6337866c8017331400583c72109002e005803900762f241538bea8017331424f83370df21d3c0058557075a15fa371c1ad0c9a3d4420ccf3f0b6d0eb622884550b5e420a171c767066d002e1d68cc5093e0cdc37c874f0dee035437e908b08aa111c2298cb106663c2c626800b1792424c65c400b8ab21a3424f832b0e76036c2c0857f034204e483b82830502106418081170e6a1ce436c86e30d4a406c00582e2875b331424f8337075a4244658509387ae2e72848ccc50df21d3c37e868d093e42442f9909307a632e2849c45508a60ccc7858c4d08a22e742228bc902ae1cea848ccc508aa114c1998f0b189a15642c0477587be3cea1d6ccc5093e0cdc37b87190aae0eb406e8bc90eea0a5c6264f1180ae3c42847c0470cc942161e783c9210a2f22846c45508ae41fa56ccb3504de2b62845ccb921120f1c1ef83d307ba2f2463d8cb1198a03745c6c039171a3b8a844ccb9210f114422a840aa10b2e746584f599eb21602841c41119712e365c686fc9ee73dcc193475f8ca20e7c230875f0a9918a631d86290aa53dce7b986eea10332e45bf8363194541f602a8078973b11542298b9c975741f45d543bf8aca0efa5cec0e907812e3e5ce834f171d41fe02b8348a0fb115422b8353173a0d841a4805716b541ee2f7815305ed3eee32485d91f7541de2ae85db050541ce224857b08be3cfc2d9505386163cd2776c6591dd93c5606d855902023c541414f8d83023e32828c04f03d13f5e2e884ec8d1312fc5d0467982061a2433c4f278e321a1a3a6c6e70e991b4e39086d29daf056c76f4cc982b63b5c7734bdb810602625e5c4131796197431f41498292108a5e5c4130b46102a5d0c2c103f1199e3848666971b1a340804b898b5a406235cc033005a3322238c0e305061ae4773422d806e0b5c06d822d0d861afc36886ad050611c477344f3971a2e5c27983c717e113ce2798b96970312842ac81d105021ae606a86ac83cf2e0435681d108e211b414086b903cd2e0635b80d517b513ce2798b8d17122e84251803b03e62e045e581d09e4b3f145d6c6750dd12e861e782a517592e560d28fd68eeb038c3ba4b93894600ec77347758abe0eb2279c4f317291aa682f874c89e72e340438b9717262e2401d84a301b63b9c35686b301aa1a2c15984f30506155482b85c9174513ce06d82fd02060f2c5d08ba30aca172482b41e183e606fc18c831d03c60784354866509e601fc11f46d58de61dd2042c2830daa1aa2005c1bf010a012c0054cb381d2043a641c48b0b292f6e0f3847505012ef682986d2810f021c14a8b8c96c71adc0f44087810e128c2508b62810f021c14b8bdb17792f2e0ff8b90977b07cc5de8bcb1966320c0ff8c36990700ec6414cb3853233025e5cbcb0b5e00ec82681f319660f3c77186fd0df21ad43a781d10afe07fc2ab8c2c996700ec82681f319660cdc37e86b5053207440ff8c3a99670f2c65485c519652f2e8268bcb07960f3c14c8cb297f300ec5fc4bcb86360b4c01d81fd17f12ef68268bbd05322f2c1e48baf007607cc0ff8bf89dab0f2419b4c9d81ae4142646c199030e0342641c1d10d661bec7714c69863631762e882d2810f0a5c5ed904d03e62d5c6368bb1006e2d8c04381d103fe3072043c557079a037419781f3037e1ab435986b10e321a2c3a783ab075a3b7c080857f0b02166408c85d90272068432185b71daa1dcc02386e702fe1994043841a97f32e040e84bdb852e2e5c5ed835d1771))) (q (ReplayFast.packedGroup 6 0x44364c3826f132d442e1c690989fa719447e98462a21319547d850d7836a435a077c0ef0339441e1658988a20b166c08b8ed29d9f3b3c097510385962a22880c26f14ed07ee113847903f62fda87fc12f21fb3b3c2d950fb8af62fc287cc399125143de25b8de6a1eb192c76550f3807607425b1cb630d5943c62bd85b8a1df09e449150518362118c76180c6896f12dc82850ed873a0e3c49150eb84f2247a874c68f0c261b5c15f50e7834a43961818f18a1c7426c51c50e18066424c83050df8066000c849c67703a1057e09c815f1ffd05b621b8ac482c71744277416182c205b40b1416f8bb21d2a098d0930d9904b62dc87730d2e04c40b7812ca1bb05d40ae50db879e2fc2135c26b147224ac1348a789fe73fcc51c8273125543661a580b504b93dc686680611ee1435e23d8479212f3c6c84b50d5882610441e98400a1a7193c7d25097a12e0342868c2d10825433e20983d5082107ee03082cb03f5433603081f6999b33341038cd4a1971b541914ed18b363b4476b50338c9e06ac81950c986461b542db466b8b363bfa0a0c1410cd5431e02f83f30699431621e8412a10706d484150c385962a1a860d013047535f66dd82071af942fe31390aaa17b06ac1c69090a17701e485cc05500a60b2285bc64d216306b4231426ba16209ac13b891ca16b28b451b90b3822e3ec2762cec503d142c64878271145542be487806d11dd3f0e7e18710a15b09bc4c346ff86763dac1f687250dfd40ce80d903306453c161378a7a8e071c0c23140d3837211ec23c8f0501a53fb63258fec9f4b06ac7d250ab837211aa854c1ab2121429e13a897ca14b09d451650a3834e1062541c119022e2a0c2038a84a1433d7c231509f86760fb284ec27911dd426e1378275145542660d99090a107420c0c980ca81a7034c84bc0af0a8142566ee90939dfa3ada848c6551eea3ada845c2751475422613c892ca10b09bc13c891c88331064231508388f611e431e8f8d01962fbc0568540a0e7172481ec3dd0825027e1e384448137166c2db4003813e000c04d5031852e05aa76ecedd1dc5406602b8f30a01b0e5454f4ff384f209d44874ff185ea03ac42c4fed8b36151c2db876f0eb13f86056825c9fa71d0c3ad85469f9f09b453c4fc5947a0bfc5174fc184de27727d9c1b502d53e7602b834a9f37176c7f64f718a7e30527b7c29505e93cee0da80ca96e7036c5b94f17947a0c0c4e84f11811e08ea785cac505fe2a4a377c39d0ddd0f8e19783e288e3157c2384f098c5e40325cfc039173d33260198cc89dff190c839461587221852776c6471fe53b5e0d48fce9dab0e6c7d94777a0721dda67accf50f3d30be25c8c2e9d370c647764e6780623b5a6d6c035066d36861c78f7099ff06c47ce4cfd83523dba22fc44908bd0f562d683d48d7300ec35c43bd8b4a0ef2170c30105c131360d28fc48d9b069c7e041c183821b32601c03f18991e36057878c899f133c6014cfb830206340684cf986ae0d746d04cf584d2202a679c267101532b60598386990316b47f84c75897212ec31f4c718cca315e35681cc98a7166c15e4c4d84463c22622c6350c5e15cc7a14c43890e11fc2734c35986a0d7c1ac8e64986b33f41a88cf6963b006408f90309297252c61a8391073a2c7261ac94b12920e3c4b34c2f89f2129424a494b87360e641c6894a984f089403d4c1b887e10bc1e14c1589820d2a5fec05b03392fee0da80ab03392fde60a8bf717fa0d6c5fd4bf7982a2fdc67a835719f1305660a8c1a984b087c03d4c1597fa30545fd4c1b97ee33ca60acbfd06c639825fdcbfb1ced2ff61af8bfc981b0d4c1ae8dac980b30141a983511d59301674d835d1d212ffe25a81e897fb0d841aa8e8e97f70d8c1ac8e6697ef2fdc682835319f52fde1ae835119fd2fce0f9820103fe2d9a5f7c457015e06725a0c1ab02550f5680c812507aa0ffa38ac449089a2d02377c521014a1bc437786850e2a1d6c7cd80c897cb14dc24a4bdf8c5e1c7a5e9c6551dfd2f3e05283970a420e025e4c6570ba52eae0dc80d0974306d47864b9d8c9a40425c7cddd04ea1d243798ef896e715641404b658c9a06b47e9901e8ebb1c641d5469d8c9a1a72267c34f06ae2fea23ac21f00f1114e0de875d1e2e1b321a7c34f16ca0d841dfc45508ae2fca1a7d08d069e0efc1548bdc877f42342298c53077e2e3a229c2a5069d0efe846834f08ea1214266849d053a114c01b8cc9078e0efc5b983cb18c1114e22a845301ae03741e28b72869f11d42438bc9069e4234267434f88aa114c2ab855916e63c2c1a744cf899a133c14e8b8e899f133c5ee8bc9006e1264612820d03a21ac43a78bff0e7631842d783cf0afd134601f807888eb11d45d0834e88eb3c445fb8bab08ea133c5ee447588ea2fdc10c805508aa114c24e8037184a08340e886ad01aa2e742aa855f16e60f1400880788967299c1c68a5688eb2fdc2668beb176d0d3e22a8457069d0f8662684b3096a0f8423a83c7079e0f2c5e483bf16e511d625984b517fe11d45e485c909a12e7615a82c11886036c14044d1896612d439d8bfe88eb0f8401c84b3096a12bc22a845708ea2e741b0834716ca133e5fb821f007e41f21f0c4b3096a2ffc2668629176e2e7484983e100762dcc5e483c908eb11b423a84cf09a240f25d0d08d17ee) (q (ReplayFast.packedGroup 6 0x14fc29a8fcd12562b0c0d8864d08c61d043b786351f3e45645584f9f925620cc76dc0692109039631e863b01ca043a29cc28f05a214e43958eda8237046c84f4edba11214fc876828f0a3e0b2c69390ea9567455c841484b8ede37ac2ba9010906707ac0928edb0ae20b2229cc28f0492440c29c82d1157e0b2c28f8d27150920ae20291628a7314e4168828e8a7319441249103051e06cc88d87410ede14e48838fd3133114e612491030366446c3a0876f0e5244bc6be80ad0ca214e429e853f01a620ac42588332132045c7d880631fa62a848ad8f3b1f3e27bc5598a5b1552459631786350766162c2b9515b815a0a2c8ad4fd389aa026a425c2cb051d20ce28f8fd3151120ae415884b092a420c26a809b06660cc44198b89104944be14782d10492440c0d9911b0e821dbc328828f211213548974f6f85423dba8b1c3b302470ff41fc812306954586199833107f1456e79d8de8a2a7072c19985710929429e3e587cd0929212e424884b092920ae414882b0929429641d883f092920b6416882f09290a3e29a80d31fe642941474cb1884a2ada147c535132e35f44238f210e5614d451c806d0a7e2a7c55e838d0caa3ec40888117150e0a3c65850a58a6a3fcc3958275214e034c51b915f147642941669152a14b429c51b915f147628cc8ad82cd21490a3e29c853d0a7e18d47b8834b1fc20b2400b828f0479457e0d5915d8a3e05c26f5c59d023618bc31a87290db237aa52dc1ad01fa3d7c52d41fb9f5207ea8adc535147214fc51883930356194c7f980ad022e3ec4850806301fa3cec4e8515982322d9480883cd2141455e2cc87250ed616da8a9c5350a7a13ac29f86270c6a25f451b8a3122a628b47b181ad0b0a446c2e98741080a1ca47cf8a34a2ab2e2419983b31e4135f60e481c71fc116e62dc8d7c9fd304841ff45b9841a16e26f5c3eb1fd20e8c13e85728b7307fc6f545b58b72184c2da515390162034790515184ce29ca8a7d137146d4536496826d14f5445e88b8928a2970bfc2ed857b0bf544fe22c8267227d428e32690a2a2930e344f14923871a248a389c3ff0e260fe28a3ca7d04ce28f28a2cac1071a2a8a8a1cea91cea0d4c74651418846062c200513f94e20e3453b4a8382362a0a351c5fb02bb1a8c0ae4fdb9fb640ba541c33b0b3a2a0a1d8c4110762104a89eca3b04ce29ea89dc1172275336e10681ff19b544ee3238fb0a273045c734c30321a5379e18189ea980b301474283571cd135ee6bd8de6a26f099c53b513592fa099c4c34f63871a28c21d8c3b11711379e6da81ff1bcd35fe7ca8f629af708341038d7a842328dc7768a3284170844102820b1afd3bb60d68eff0af6186477650a9a1520bec17f830314de27740a382f504fa0a148958a6ca26709b4538455d80d21572898c26d14f944661368986a22f09b453b50efa0ca16ca834c64d08c5247683490ef04ce2472877c90f20d309cc83450d7824a0b22069c50d01a542d608d83eaa1170e646935085950e3f340a18ac29f5b3eb40a14fed80c6089a7dbc39f1f6d3f36806892a9f6f0e4c4914d2789aa3fb2665cccb1a4e0d8468e4da186a236a20b8c3992231034e0698171132d07ee55e8aa70caa3f3479489ec81a707ec871853f1fe605c406984791f3a14fc0568063153e2eac658cabd071a4424088811702322a1c5588c81059a18d486a4a839f6e0e0253cc11722110b7e6068db483f705c406984a50956125c6d0892b04da29e44cb853f153e018c313863503f6116416f82cf0ba6101c5438a8315623b5c19d859d19610b7e29f8a9f0a3e0b2c16f455d8232420c27aceeb025d0b7e561864f0722029422781af108a2104543859b022e3b5c34786d70e1a1aac33a82bd07020dfc27a82df01be157419e808483f70e4455e90250e821a4c0fd82cf1dae2a1a0fdcabd03f62b0a6d0c47b08f242146d08abca10b145486b8759958a27b42a3c303212907ee0a190c282e305c4871853f04ea28c43298ff3015a034c031838f03f6429c5d582cd216907ee0b890e30a7e09d4518838f1fe602b428f908b1fa62eac51b417181a6018c25284ab0c4e18d40fd9117210a14fc13c90ef0a8e422416785d3080e43ac49381712139151e88b90850ca614fc28f90ed09aa151c3ac876f225f0b2c04d90eaa22f07ec23d84791b43444c2a0872b815a2eaa389c11f078505c608b833b0b3a0fb4395872f0e261a646d08171025d444e0dc8f7e83f709bc0fd9103873229dc29f838f153907ee16881faa1f7301473c4c0d981a368a0fdc0d300c6194c0fd8999157e3ec408b910283f7147c25584a5095a14547e98ac109aa36d473b90fb1d59034e8898ff301a607ea841c119224907ee84181fb22263fcc29f8a9f222e2af2682cd05042208346695083a2263fcc0699082a25b062c164512b822e314a893c0fd1681420e88981fb0a7e09d45188a37072606cc7f99083224e4242894c27d18a534166da820b1a09449e28a8f169fa713540d98fd2a24b0cec891c59907d944863748eb6a23f1d4c3b6511d835a1b7288dc65108c5446626a8fd2a22f420c1c6909913da0c0c28a8ac4a22b03dc13e82b2a22712940fd84ad044e07b429f8c1517ed43d626a90f483f707ec8715111a10a3f3c49550e3a1c6426c1338a78a21f334c6d183611b6907ee25684a503f5) (ReplayFast.packedGroup 6 0x22415f413582820224069851f02b22af441d883f229e2b04299864f03563d0c54e844f026a1b9454882ff06461ba481a859b05962a1209ac44f0aaa06ac3278ac114ee20e441e851f13d60c0c19186ed0de21ba436c876f05962a1408b859b2066314c82f90350d56078c09a85d7010a15e42d94159842210fc2c282110282022406987590a6605bc54589f114fa2a8c08b80a7228a05620b7c64d0892147c2a389df0fce1f9408b859b1e8605bc13e828b18a63e6c4f0416f8fca1f9c7a1858b0a3e459462289e7076e37ac0b789e88b0b084421f85848dbb40d437445858422050404487590b0a0b2c8a345858a66034c31786350a8e1f9c3f28f43050e162c8b2857313ce0e8c8a48b64859f0bcc78882f4842319340a0808901a6147c36e852f0a6608442c286e504720b3c5458a7d1546104c1c68e0304964472167c1ad059e1bfc77f859b05fe29fa167c64d08920b3c776859b151e40d489046e5828e0c2401045858c9a06b42c286e51dfe166c388c54713bd0846044862f0e220dfc16582108dff0bfc5474211835a451c1088fc522a215ec37f421184223bb48a8471181120b2c0d691470dca3bb42bd8f170dff117c3a0876f09b616d2372c54713c91b8601082f30477053c11d46dd835a18bc5628aa70a8e3bb477f89ed1e16166c1bf8a868b0b16144f846c9904a208c7a146bb8326034234dc84d109e1252094c089229a04a4338d11911dd04a60449117123a0504069867112561e843cf85331e860b2c48f859b0d3624944918117035a41a40948741124e1b64894916482b319340d6844920d24264850873d02b219d234dc1ad1dfe143c49746718112445c0a08fcf0a6644cc1ca867104da06b483487410d263b5c536467181120b2c48e461584da2772010c52f0c5e0bd417b81cb051608ec0108f428abb2a9c2ae8a868b0b2a2c555855d822e296a0a0c089028242b229cc2d121c512362468540828302242a190e305a2050221dcf5d1ea110660d68efe859f2a145408eed1515050604481411e0a106421d9101087202247828141083210ec8808fc10a7210dc1674539811210ec880859b022e10cc0d0864b022a15ec22ec0fd21dd10ee044843b059e11742218fc088bb0224325811714b6045421d843d059d10ee0d680890c5e0e6483487410db209bc854441984de29b21bfc14706120d0614282f4860b437409542d9889a3da42ec874c859f09bc53e42bf8596438a15ec2e1060204dc370428f8972139a0fdc4d50b69050604482cb213504561378a7281f714ec5f2408984920a3c0fe8539011202f413d86c90d6e03ec1688535022a10cc55e41158a6a265c0d685351586193429f8a9f0492045207dc28f0a72022429a853f153e03ec0a08ab103f6265c0dc80ad023206ac1678a870b3a046c39786991f5204ba0fdc535132e14d455e8655154e050455880ad0232296c4f681b503f5050629a8aa7015a14fc1678997150e045c0a08407217d05064cb8a9f157a195452d89ed071a3ec40318f3a825306cc09440fb8a6a14e44cb85350a722b0c14781fd0492022405e827b0d921adc29f8141157a0b2c54382bd01f6068421c89ec857b193c56140fb8a6a14e41478089154e07f412480bd04f61b2406a853f153e113c28f816d022e166c07f87730ed61a5c36b86ab0256314c07d907682832b0c54f8249035a193408ac2cb071a2a1c36e81430b36420420c40898a6a14e4069828f011204544cb41298caa118c4258740822b14d44958843108e3c8429f8a9f0a7a189c31a8115157a04a456184090b0a05042e98ab1059e133408c8a870b3a0e4403486fe825314d408a8abd125614fc54f8843108e3c840948ab103521572094c53f0a7a18d42019162822b14d449581a91086211c790853f153e14f428f8fcd025205045588119014a0cec30a838107da1c343098114828318d441541298a6a14fc7e6892b0352210c4238f2115861934834874102522ac4165884b150d04a629f8535153e3f3449580a50a3e06a456190690e7a1c341c083391086455476d40898a6a14e44958aa702520a3c16885350a7202244cb40df85160bd2044c5350a722b0c29f8a9f014a113c0698843108e3c8414781a901be2ac408c808905962b14543843b13da193c425869b027232c206fc5350a72037c29f80d31086211c790828f0a7a18d44198a87022e06a454f80a5089e117476b8123158a1a3c1dc843b0cea2adc09c89ec81ff190c2bd85b281bf14fc29a8539153e0294147851f132e037c2038ab107222a0c86140df8a6a14e406f8ac2811304640d480d30a6a14e442188471e420a3c321857b011240440628ece811315ec3218599023206a429f8535153e029422788451082147c1658a871096419c388869b0e96036407e80ff07020dfc04485d90bb60d040a040df835214fc29a8539153e0294227884510820a3c0fe82490a3e0e44034845d05962a1c2cd81171dae1a3c34a86d70e1a19d434182bf057a0e041bf8089018e12dc02780df0d7a1aec33886e5012a193c86986ab05b20c1222ec6430af60b2c543859b21fa3b5a094c5350a72265c29c8535157a2a9c069828f1f3e24ac29f8fcd059e2a1c29c85350362045c034812913da3f4c2218ac4825303f422e8f5d02513f4e034913a9f3f14d455e8aa71086211c7908413132e)))) (q (q (ReplayFast.packedGroup 6 0x166c22780a712f2147c412864f0dfe0bec18983071322273c36e89aa8dff075c038806f0c5e091c4cc8eef022226744d582fd026e2eb44c8469182e2008406780ef105620f428d84d50c9613e48898541091a06e428f8bab0866064c4cc83071a4e026c1c7876d134e26dc39789ae82e303bc010851f104220ac0d9817112f2151c28d89ce824f2084415908b107903be0778439059603bc01080cf22261a4409380630dfe0bec18983070866209432790d31322045c3758ae915ea2bb4397c7532295049e24680630c5e28945728af31646068408b844f014e1cbc09380fd08662cca397c133026e2c1c18382f511c60bda348c0ef0042033c3f3869103ae01c48898993091a018c0fe851f0dfe0bec15182a505262eac81480d704de434c08b8ac9071e1e8237fc4f92226150424681b90e5e2662348c7cd09f203bc01080cf2226150424681b900c61a4442389988d23068417d8307086620cc21280fd0dfe1a424ccc1d700e201bc317824713323bbc47182f4908f03bc397c193175503be01081d70e5e211c06780ef00c60084165851b131f193c4c58117131e28847348b50931f045c0d6843b202d211e07780210a36211a077c02103ae03bc397c311048e06d431786e50a722662372c14720620bd2077c0210a36033c07780630a3e0b2c372898f04de1cbc89c8aca91c7072c119828910b11e8626a8db51a4e238c6b346e5836605c2077c0cf00c61b940d9865105963d443a08693202e045c3d040eb8c7a18ec07580ee933f08cc04849998c7a18ec27f89991e9926761198ff09333023c27f47038e060d9a471c0371d5a2e04721485b91c609bc42d49938912123c2a049918c9e0c8a4c4c3311311263e1378ae293172bd4500854715e126262468971815e0e1a493c64f2191212e13781ab034a25c2423c6e50f9a151c5aa44ff89fe08fa422cc351a0639d41aa8e8c9083340c73a83611d510a3e253828e907f13041a3482b9056273241ec26f133920ce1378ad6905b26fc4d28a83136920ae13789a2904b06940d5897904de25c2410c9c904de267a406d1611fd11f9e252828e8f9b27ec1378a248e5f1cbc51047a184de2b3a3acc64916a51cbe13789f68dff04e409b8b00891b121c24646e5969e09bc57040bb801a003c05d46bb80b60d2a00fc01f021d175e1d984108b0b063417c453983061aea1dbc3b70d1d14c608882c88a5f018c0974305802e02d47d54135a0ca16da08dc643034203f42bd812881a707240e381cb200502268a984008043022416880208113022489a80d30dca14e42988533004202248a7902d080e17442c2834717ee018c397813504ce0464538811b14d904d608c8a31145a046e0d5859d025e3bac08d40d381120c1489a863501a6008429c852f0a6614c40d680890a3e175c09a882b0b0a046437f806d22111bfe5158a310caa1a82182c089226a14e429885330a5e0224069872f0eb2175c09a830500da099c53c8a6c860b06b45169091022e0bec37f830508863f123acca3314e62a6454081df00da0e3408b8fb121d2405a397c2cd00411bfe4e8865514b51b96044891c8dc306e4204846a8a73022429c80208d430e3419d86a108c51b2625c84ea8d433fdc7d1469b8736248a2f0c01b0695175e89f8f628b0b28d41338a74884f301487d4135826a1254679881e826b2084133880c8043008421981350042022489a8427087225ba213c999131e0b2c4c4859b028210dc4cd4141834a0c0c78c86d501fd04d60108433011204d453d8141158614cc55080a7004244f4213843913dd109e0d58aa9089e03f41658a89057e045c563812b084e1a3c55c83b7827219d209ac021087204d20b6c4850916150209ac021086604d421b8020826b18bc044802102da14bc299851f026a18544ee89e313e2279447e864f0356099c053844f0af606e44e88f790596277c08b859b0b661dcc3b5817f0dae40d40998c5313c209f417c41358c5e034c044802102da14bc1db81b91ef2161409a831705260be40c68baa826b14c4299852f026a03f44168aab06060c142eb41358a6214bc09a869b15160c1408b8a97168217847a74135834214cc09a8305057e1bfc2ebc1a114e62a645408a8f1e32029c2278117026e2eb22c2c0890596451c15f915114650ede1db82bf0abb29cc1368924876f44c449743058a5e18bc14586e082db05044f68aa702da0afe07e81ab06063c6437686f10d261a841824211982a100209ac5310a5e20b42bd85310a5e1a6c36486430253045c2cd90ee8043050404480d30a3e00844cb89870f961f344cc89950a663d0c0d9898d025204d44b784410c9a11244cd838d08c61cf43868fa306720cec4c883b308562e244c989890bb23cfa09ac547087a266a094c9951332263c09481350886266a09ac1b30c9a117c39f875322961b944c54129932a25bc2a3850f1335008609481410112034c09a8ac3004227bc55f8443158e1b9454a81e385fe4252010c1e3158e10f455f8aa91ad62a541858cfb0041078e2a38abe82b3060c1fe41358282022409a8159157a453c53b81e3088627aa0f1c533153a029c0d5843d0a662a742278aa501fa0b2c542811702561a3c36b867518a604cc09b827d20a62a420acc135088604d40ac850f0c9a05044f6843d0ab90566287815882df076c01f80ce82b3) (q (ReplayFast.packedGroup 6 0x35ec52540ef8026006c03c408981de02244db802112ed28965f88e8093f7015c60a49f79b6637946928e031d52127410190e08ec3363471a82031b99022604484370ec1022606780ef011200fc28d81da811310dc04449bf937e34da044c0ef019e18bc308808914f2404c4db851b087a110c802840b21c633ec4c489670ece0fbc3c389fb144a26124dfc9bf06ba27dc53a4a899bb22a246cc4089815a2eac0444a91807a0392044c0cf0a7a14fc7ce862f0c4e03bc80984f90c7618d428d8515087a104c20582cd0eee0222547c35106ba394a044c0ad1f5633ec29c808920a52a261018e58950304bc7b6831e94f301540fb4a759d660f2c6b949f787920f3c53a82031ad926fe69b89bf13ee080c73e8e8494eb0f241e78d3094e739746ed82031b3d29c66ea8d970406393a4fbcd2d1a6a080c6ab478793ee1e1c6a24985930a38420edc4ad03b5296e133827515a9292e6c48e2d0406372a4c2cd850406371a0fac4c303e9083e133827515bd082e105820e92ff2614137897e947f28fc1378a4a8a97152c4b64a4f850a3d1a522c2990591290e2a58f80945b01b40974a29a13228da3b0c5930b1a104a2a5c7610a950dbe045836e944b279417e8a8e8417082c66d8ccc9447290c1378a5c9417127c6de4a0785820aca0fbc4c303ed28061eb8cb28f131e2425084a31c3d0fde1fb842293f7293c4eb49cd9c6e0f3c6a0420f841e33ac4e68cce841f083c7748d74841f083c1008dce93ef35141e683cf1c312736107820319ad26fe6d28d2d079a36aa4c8c3a501fa358a2dac9911c2e16d46714991932216d41a88ce49323264467345b586b20d7c70944d789ae16d24dbc4b9136b129427549af94ce09bc52249ab9c3a2fc46c749a5934a339c71689a786c2385a4d2c9a506ba0d8c67149a599d60d7c70e49a385920b4a4d0c2d30526435a4cec58d179126664cc8cf119da0d74677499993320d8c1b08e4a9333393c1af8e58909738ac674835f1c3515c62b8884a93270204824499186aa38824c5c3c917e1259e4c589671c3a0d44712498b9c2e38841a98e2c93130c2c17b45b58c9e16d4193493d927a27b2077c0cf044a03bc29f853d019e3e7428d84370c6a0b44010853921aa263a4a0c33117ed03be077816d843e033a077c50f019e01bc4c4894102da264c60a8c2f05a203bc4c5898f9c6a38ac1ab8e2293170b4421b90c49283033c11284f90a36143c4c48515128208e421b81fd017a0b4407790c512f3345471a8d8d1bea127487049779c6a38ac1ae8e1a92db194c193496b81b62e022a5c6530a951e1e3c38d3e92cf0d5c1ae8e12928b3dd477c4941861608ec4a081cb01f52506185828b047524f617e8a92927732cc2b9423b9e8e08ec79a493787be104a49ac1b3035606944bb490d921a0bfc1818a06921b2c1417e8a2291f3104c1da841091c7176c09b815d82ba17f2415c29105651f9e3f382ff0606282a3f3ca2905fa2c2a3e6c27912691a7e2bd8fee886b008428984348b6b1b542da466b839217d60e28246886b10d42218435087203bc2a0872f0dfe19ac34f8935035217d4165882c8beb193428f8f510b36193422487410e7a1d243b786ab0de616cc2fa8eb68f4703147fe469f83524572335c0210a3603bc21a872f0dfe19ac21c85408cd72094317866b06fe457c0f189448cd706b4412882d0cd61a7c21f89548d3f06b4412882d0cd610fc47c4435859603bc010843505f61bfc0d5872f0fce20b221ac0210a3603bc39786ff105a008421a869f035224d413689f906061f9a34fc39d11c510d601081d7048e0724077872f086a24dc2a286ff0356193c41681170f4614bc04d8c2f0ee61dac34b86d7025644ac07b827d106609bc3e6443581de243434f86ff03561cbc327802103ae20b408b862f0fce0c0c17e8825128a10d44aa80fd168204a434786970aea1b5c3b9912b2036026c13e81dd099a20aa3f3c59b124e13343f3493781de1cbc41688e38a3e349a415c2b305ea1104073c03d01ce043a3f3c11721a640cc03181dd08811a7e01081d70fce0084077872f0a821bfc0d9882d0c9a1a7c29785451056146c471482b8a82146c41548338b120aca416c8331059240e17f8303120514be08b8ecb013607743b9852f044d24c613c8930926b09b4573493184da2b5247fc95511f309bc49a48f18a2e1252419c2791065238e22c81d711c61a7c062839f131d238e13c898a905720ac49c469f8c9a3eb488e40c78d3e031a425c0f3078514be34b852e905b20b44a048478866103a41ec26f0f7920ce1368acc905b09bc498482b904a09bc2a3890c904b24f4137896c9043092c22947cd927223fc498893d1096166c18189268f43153c3f345418a8209e43d045418a82259a3d0c26d15bd1cbe3978eb904da2b92397ceb912d51bfe37f827904de23c237fc8f904da268236ec429078a0f92348c307056515061378936891b166c493446389aa24ea220c1d7044d10c62ac8be282e30c44082816a824f18bc31a914081df03bc289802081df0b2c0b880ef019e01bc2468c15087205b4415851f0c6a208409384490c9a26844d289b50b36029c1c681b3221620b423187410e7a1dbc35585b30bea273c218844108261c4a246cf8702e30b2c0b881b901de033c27c8021222612344c985410d2227344d089a5136a) (ReplayFast.packedGroup 6 0x21640738acd18f10af6299862f02e6112446c8b03144203ec15e89c8928718bc0b984490f72242c4a180fb11ee0af62b980fd05790ee60e9838900fa0b841e384490666102c1f783b9070a25c429980fb0f720e7446c45cb870a25c4299895b073a2cfa170c44f08920e242268b15044601f42168b210af62c7c4d985a3113e22741d382e107de0ee42178a0f11c62bdc60085cb185e3bca471c0fd11c50b862278449071201f42168b21136605cc30b842f141e03f44e382e115ed271e0a98fa091c705cc30b82e18602238a03ec389089a11244e382e100fa0e242248b31080a287a598c42d1661287e17083890852104a170c389074e074c227844b088e11342248b37162e2ca43aa840513822d1c5f68bbf14ca1c7c313862f0c7a14cc21a8b0b187101f61c483a703a6113c2258449143e0b8458b8b29080a27045a38bed14ca2efc1c383ef00f92efe224844b089e2c5c0578bbf12bd01f6224844b1192113c58b88cb0c2e0e1c38f83f10c5e03ec165857315de09f404d807d22550b861c4844f08920b842148b0e85c3074c1c48a1f08920b841c28331192231fe21488ae85c310a4317863503a60e2450f861b0c2e112445788b101f60ee40a484230ae628440a9827d15f20b8418086df0ef617f256ec3b901f5287e1c4844d0892271e593844d08920e2436a49c5889a112436ac44b08522cda1c4c4250daa10241c4861b089605e40b98617089a2c944de8439086e285c59e80fd0606057236ac38904461094225844d167610cc21b8b250af62cf21c4c6d504460e9c2038c7f086e112c21284390e160e244e2857b138e287c50ec0fd026927162258963073a2d2c2898ab88dab088c1d38403080e31fc21b844b08721e8423384250e161d5429986d51696271450e839d01fa258c5e380af1522033236ac3a70446112c2bd8add0daa2d32385c44f08961c2a15ec27d057932461c2871f07de0d0c0c685e70845049e0938384991f25441ce8b2a8bcf179c2f5849498ff101c1d384251709307e299871e826b187c0b9817d0c2e04d25c2c40308962d5c59689b9170a018c0348f9712a13006647835118f12fb60368b848dab187c0b9861704de16dc36a896c97af0f1c2094bcd815e0e2a5dfc0691709039e1e783c9177e039c5bc4b858c3e05cc0be86171da52d5e227844b08922c5c2018b0c96370d7c5c1401f801e007a38dc4bb0b4a1252385cb190af62c6a2afc35d0e350e9e1ae8b9918ca0db438586b506c62dac1ab8c5f0abe0e9a38dc35718bd1c5e1b18b6a874f0e9c5eb466f83160ff22afc05708eb00fc23a44d1868e3e745be83ef16f10ea600c810e874f257460f41d383a6088a1b6c44f08960db21d0c44b089a155c1d341d3892e11e4225844d094a074c1af835d06a22e0c65b8c8f20b60fbc65783c90aae0e9c33786f9066e00d45d441d3894a11e4225844d18f20d5c1b18c5f16d631cc02b905b07de31bc2ab83a100f601d40fe8029007a00fc5d98bd7079a0e9c60081d28743129463c835718be0d8c5b58c7308f2416c1f78c6f0aae3e7402b90c7089e112405e80af0752307c2a284d10e361c5c1d044d1889611341d783a701ae03741e3901517650ea62ab8b57090211fc2258447089a055c0da819d1fa200a401e8bb3079a0e9c7938ede86db020c1b642238abe2f3463f803906be0d741a88b85198632f464884bd00ae416c1f78cb507960ea433786f9066e128c5f6822309a10ea6225844d01ba0ea22afc55f18fd338e07480268abf338c2af8b8499c70d746618351192208943b3455f86be31fa140c55f0501336e12090048ec30c0c67f406180c21d8226fc4e309be12523b0c4c9069516e62dc8760999b16a41ff4c838a6a3b34641825e88f7120c23d84ec83f3128481f40b1802e02c40fc8ecc8ad315b42b4863e9963169431f856d0801320e058823c98e3158c2b0863e988b086c7a24c358bb217da602c273035e0e447c74be5820a042473d4afd96860bfc57e4be3894a139a4a2c65303660e644a24bc98b42167c24a4bad864e05ec376869316452e060d78fd91dad23c628388f087db0ce41f64b55835e2d525b2c19307152d567be80c896a709e44b64b4f8cc2154a5a0c1190b32193c19386ed0d261ca43b78b41203e0f342d94b338232448a591c1a92001291e7b6896c9263168c1ff49119222291c136891891ff24c447f4b1d898a18fa585cc7509cd244613c826f122120fe7f182630a7e20fa583c56f004e39ec02a8262960b071c13240778026006c03b4b01835e290a579c1af06492ade55b8d6695e312ac641851c95d3249413c8aa694eb29d474249cd939a386a2f0c4890bc12b9624286ba95c711e4241851c95c301dc02880570715016e1a6805b0e3d2b7e7188e1d0796350a0b8c185031a3ecc0b8810920512b5e32f846a95ab1394567c65d0aa52b3625e84ea837b06f4100804718e1274e4e9826f13b12b2e06e80db1c8112e625c907095930bfc4ea4ab79aa20d4c6ac4a9986622a62558c2ff144d26be12d8a78841f083c4d749898bca2622555c52d1f452aa62d28b1c877b1324866411f823e0ef2042c1c30109044e08b8112953f130c7b84a998982125254bc011003201e254ac01d00f12a4e01f81da8113143c0444a4b9c3638ac1a88e229187230c46783a51169022628d8088936f))) (q (q (ReplayFast.packedGroup 6 0xd7438b40e5884a0392147c3011fce3e12072c09f00fa112c1b6871f070e14dc29983ef07ee101c07288d10771039603e8407051e0f1c22580e506ba0d8c26a8b6b1386119c21c8a91143603f45d940e5878e31e4657835f07962e0c5e3803d08ce10e407243f78a6e01f4225844911920ee62558a98875f129c1c543a7894e16521c5c55f18010e262c7849486db027c38f853300fa11f425c836c868b01f42b285670aaa0d121b6c07d0aca159c2aa834506ba30fc225844d18ca31bc5cc80e3075e1b141b643458896113464d8c4b195e038c1d7871d0e0e0db45d4409f80fa112c226809f0e3e0d142aa85670aca325c6558c4901c60ebc38e870706da2e921a2c63522c20f1c389834500fa0e240a280fa8713112c224801311920af48558074813f027c75d419598e215942b0819507f9027e111807d0716159431a91610a6e14ec04f8494844701f40a2c4a701d9027e317809f03160fdc1c3409f8a6618f4317863508920ff421288d9073a1ee404f841f17dd027e2248425085e1ffc0e581c9030210b417c87d911be238c442407d813e109403e40eb890a12241a182e080fb01f40e980eb00fa0e9c25e8cb681d703ac04f807d04460e242148449089e0514587438980fa0e8c268835f18e50b8607d838481d701f407581d398e60d4464440eb85c21d541c4834301d60fd404f833300fa074c2238b5918e60d7c5be83b90e3e02bc1fd84690b97089427644698cba139431f80770bcd0fee224854118650ee629982250d910e2603e838905c212f482d82bc8713113422485ca857b31cc1af8b7c81d711342248389013e0e9c0e98223057a0ee4211818d0e3e14cc4e28b270af603ac38a82d10d910ee604f844d08920e2445e88bf074e074c111862f0bce0e1425e80eb08522c9a1d0c18b03262f7c2114389813e01f41c4838b8c6a18bc81183fc8713027c1c481931d750e2603e809f07fa18b40dbcebb026b063421140e787f60fe40c986350715027e03e8223013e039c2258449036e0e9c1c48b47026a01f404f83e4826b112c22480f7026a27021c4c09f00fa16bc1e382231956155c1d087190ec631cc24f857e836f112c2248b29028b32ac1e48c7281cf01f4225817902e605f4226843701ce2cf40a28b3b15ae06e40db8433137a256450b8b2501fa01a41818f911f090516226844b086e039c59e82230af610cc59240e7886e027c03e83a703a6088c0a283c701ce05643858343071203ac60f84e682b32b5c2d18158828b0ee40a243c19f720c8a0a2c07d013e0ff40c1846b0cc22b5c1fc843703a6088c21981450686139c17043b980fa113c22586250c6a11ac0c2871f08662c32073c44f0896039c0c18185036e0ffc498863507162c3458c89b1143a2832073cad708d61894313865b07fe2d940a2409f813e10cc07342e180fa03b61d38cb681cf027c1c4807d074e074c22380e7215640b40dc862b0cbe03b41e184850771039e04f838900fa113c225843901ce307c4d88a0d128e2c3407e806917862df401e8cb281cf039c04f807d078210dc21c844b089a323c2348b3905c2168c5be8c270ba511a6225839d12ca242415f88f485c3258403489c281cf027c21b83890446112c0a280e7073a1c7c29982e08783027c21b838900fa0e9c0e98223088e189c315865f08d219840a280ed07160f041a183b989ce32da1c4c07d0446112c0c28ad708d6198432d8433028a02bc073839d05c32cac5a5857b16990516227844b0e162c32073c95112c615ec4b2409f866601f40e98223089e112c2268449166e2c5c464809f0686039c1708199015e257c1ce8b450712112c2238449028a15a432e8b468713140c24a42e1889e112c2248b1701ce1c7a0a2c44b0892113459b83b31652111c2bd8b4916b219642b440e7889611242278b1700fa14cc29f8b4515b609bc619409f8892112c464844f162e113459b807d074e074c04f838b0c6a14cc5a2839d12be32dc6448cad0d920d64406807116f9027e224844b089e2c5c2268b3700fa064c1ff8635070901f6227844b089a11241c480e7166e2c5c03e83ef070a25c4299895f073a2d1203ec389089e112c22480e7162e01f41d38223013e1c7c057895f073a2d14075844b0892257c1e389c1082601a4272807b16f20f245b540eb995e0f2463c409f8892039c1c4844b089a2cdc2278b1702a20d0c1a283f307e21d5446488cb00fa074c317863d0a6603ec1c18b450ae60e744af82e117de03ac04f8a191fa205145d0803f007a21647ca8a65159a26fa04fc44b08920e24073844f162e14cc5a2839d12be01f40ab809e85c306d404fc089013d05461c283870c6a05360c9840081cf0b841c481d3089a11240a680e7066605442168b4311be2b720a8c44d08920e141f7815081cf0534170838903a6112415e81270662039c38f8c91031a237c2f1842281cf18bc211814905c20e240a682bd024e14cc03e83a703a6088c22483b9073a10b44b488df01cd0ee6170853307120534224842d16a10af6226844902a310b45a1414d80fa0f1c1c4840b0772271c0e9838900fa0b8422481270662053464888850fb2238c21787fe829b074c1c4807d05c2088c1d383b9138e049c19883f10c5e052415e84230a6611241ce894301ce22143ff88e30fb1039e0a6815103020cc41e38f0d00c6) (ReplayFast.packedGroup 6 0x25a026cb97183a07cc18c8199030e0c74520828300122ffc63b822516d2032c05f8932805b0bec1148246800330740f9800116d208140238c4f0446074460482a117aa00b4151817309e5000660e8c4f044607440f9831d000201346018bd503fe0894515404d8446074460481f3048a2e5c5ea803303fe318c0e086bf18ad00066278c77000201345cb8c1d044607441228bd512ba1abc36582d1191a07cc103831d042a118c13d404d80c6313c11582a1183a313c11181d1063a41bc00081f317aa00cc0a2804d05a2261c8698a7a84570a8415184f2800330740f98c77040e313c11181d118120c7463181c114561b0435f82450e121ab45ea80010e6d088e1219044828b30240f981d103fe05120e9c63d03321c7a0e8c1f3049630220dbc1ab035e23da0cac19b08a2062422b80d1129505f622a845701d505e674c83c91d2505ce0408145828a11bc2368ec5045505160e881450d5a11cc35f822a828b2d8c0e84135877a02e403040ed88c23bf45a940e78e661c9a072c3b70255027e7a1855280fb113430b817d02e6112c227861f00fa15d404f80e701ca03b45898b57080e26c458c813508ba283209ac0e701ca1134225809f089e03b4589840700fa2c644d88899113615d430f817302fa185c87f806906c6251c49382fb153603ee0b88f2881db109407340eb897a0d1a073c07d01ca0f74072807d01ce171420940e7813e039c224844f051e3e74242814508962c5c03e80eb085a1652075c3b901c9039e0728449013e113c03e85750c3e05cc0be86171366039c58f83f721fd039e1d7807c81cb027c15e80ed2032074a04fc0fb0446027c07380eb01ca189c03e8449085e181c214871f024e06340578179026a2d441ce896882f32cbc1ce8952826b1124073809f036e188c03e85750c3605e40b98617026a03dc14f82af0d460bd448641358892039c0db8195026906de510839d1215065607d80fd178504d64e4839d11ed049e32e86590b2903ee07380eb013e189c311807d0b820f741c281b707de1032075c0fb032a03ac04f807d0aea186c225817d0c2e112409a8127168904d632c81351691065603e85750c3e185c2d941358c461dac3b686d70ea617e417d830305fe286457f87bf06fe09f46298aee824f03ec2d7809f00fa150c302866281d7027c225844d0cc203ac59c839d22262562075c09f0cb603ec2d780e500fa03ac201905481d7027c32d80fb0b5e0394075807c81f7039c04f807d089611242e18b4681cf039404f807d0cbe196c07380eb844610cc2ca40e788ca027a072c09f01ce119404f80e70cc2197c07280eb08fa1214226844b16722cec27384d5196d03ae04f807d0aca189c312838881cf039403e8565013e189c312844b089a112459b8389013e01f42e0807d0b16104a072c07d0aca027c3138623036d027e03e861b02e6112404f80e5032a039c23e85630aca15840758149138e0e8409a83fd0e3e0f74598853314222be459784b906020d142a28fbc81d701f422584490b162ca2073c19501ca027c03e844901ce049c07583dd115e051407d8c90828b12ac03e40eb84460654073812701ca027c223844918fe03aa093c3330662049a075c0fb01d60b842f3871f0332051431f40e7832a039404f807d0896111c22488cb165223241ec83dd01ce0d0c076822301f612541c4862d0c72168c2818b0a87130ff41b6c1930e3d0656072844d0892027c36a8b2681cb10cc072809f089611342128b2481cb027c03e80e507ba0db2072c42501ca11ac2198183017a027c03e844b088e323c2998437032a12ac1d1859481cb01f407283dd215603b461382bc81cb027c2258389215603921c4c09f06db10942258407165a26e403e85750c3e05cc0be8617170a0d8c87f40e5884a254204fc09f086e0db204fc44d01ca027c1b6844b084a2cf2072c0e506da027c21c83890c3e05021c4c44b089a109450b436d813e1134224836d1686112c59b80e50b5e0f1c03e85750c3e186c30b90570bee158c2b287810ede108c0c68f67167e13542d8436d88961124226809f085a2cda11ac1530bde0bd2072c09f01ca1c5403e844d089222f445f85750c3605cc30b858f0b1a161c5a180fb046a17ec3c286f31e3108d62268449117a22fc2258b3705f62bf4557907b046a2f2477940e5884a027c225844d16760ee48558959013e112c226839d1672144c556409f878e01f42258447013e06140c98199015e03941c4838b08d6101c4b1839d169614cc1b6438b80fa112c2238449119623244af8b470b460e745a2853318e218fc1d185c5095613ec24a834307150e8e2d183fd0786004429980ed057a139457043898712027c057807d0aea187c30b83f5099a16c43b9872307ee0e8c1a88c2716e10e8e2ba83d1074605421fbc35f06b2317a1fac38b0713027c2d78199078e01f4223838306db31c482b428f86da2c6c63c41458c5a0fd409a40e581ca027c21684250332111c03e8c71078e0a3c2ca841302890a3e0728385013e10b40cc844700fa31c430d817902e6185c22485a31de618fc2f58343066210942ba842f051e0e22072c09f032601f431a838307fe03941d7c5c50715039631a809f03260e0c200807d0aca0f1c21683af0b29027e04f80e517ae0ee404f428f91be1f643ff828f11090ee62e4807c86db)) (q (ReplayFast.packedGroup 6 0x23f22f3c2ff0d3d178e7f18feb20fd17063aa80608acb3fac60a826284f709ec2b1c061153e04d438f455f944a36ea2a4c6090c0218fa1fac4ab07e91086210815484f709ec02b8feb182a098c056807a897310941e1427b84f601ea259c4b90aa50e261868d3884f712cc02b8079007e404c13d83bd0ac612cc28985490966157c7c3838913a5152e14282c88713146c1c444d185f64252259c4b3077a0a7c1ff44b3877a09ec259854900ae01e401e84d120fe0d2c26283ff0042154c32c8cfb08b226847d983b889670ef4268805700f200fc13d854908b2152c13d83bd00ae01e42a482d30aca0ffc01e89a10a1e11648a38cfb1f6612ca2b2c4c50b5a416a2a4c05701de13441de83310a9215942f1834b08f2121489b85c107fd178e88991368acb15242b29113146d15962a48a3700ae0d2c242847904f603bc268806306720cc42e08a39147628ac2b28a308a93015c03c803f202609ec1de80630672157c2a485628b83198404f4549a22629a44c181ab06de1524530456589aa0e3c7e18aaa8ac7152483f455f80ae01e401f901309a209ec1de854920fe444c2a5c4110b71152616985ad013226841428f52829f053c4cf45378ca2135438144f59cea3aac1e78d6489af0bfc81744d184f612e625e8f4a8967099c253c9dd0a8e29da236c1a71e01117626285a320b5103620e85f084f709ec206865d08e617442a9440d88de11b4057805704f61034202834d09821c7a206c27b0b9211b402b911300f200fc79983bd08160fbc253846d04f6444c2e780af01a2061c7c3820f00ae33ec03c803f01de404c871908d08ba0224189840d1ea5129e6bd89bf14b511b602b827b077a406483f8079007e101c031820f08da26dc4bf9109022e0b3451f427b84f619742398553053e4062239c53313f509ee13d846f894a2b3213dc05704f606d41de846900f200fc10790e30a3616e422ec9d30713151c22e427b877a015c19880d1015e178480c907f08d20344057846d015214e41c4827b017a438c03c803f136e25fc4fb8d251cea3aa46d98d650486126c86f80fd01f2332472b446d841e0e341cc8ad304ce12ca234c1b915ad118e40d826f101d1176524826f14d5111e27c84fb0c7d0ffe1ff90e2885b045c80b441f8f3a09b4407440d8bca0cc47e4863f098a23c21ffcff307f7008415743f78a32142424a43f59e42125427e875087a313e427e8f7a877328dc4e8854714790ede1db8a0906062c221dbc2fd15610ebe495900d15790e8e8448ac2874325541398a5c8713168c1fe408d89fa0232103c3891af2081c6d44389841a07fc6ef437184ea099c13989388507156414142398c4a18d42a9408d998a08e4046826286df046427a8b32855f02b4131429f815e307a14dc65f080e42aa111c1b120d102762fb87570a9101ae857806b00d225f204cc5ad21ad021e2718bc8805b092c016404f84de152a025c2251d51002613a82791235001e00080070542013c623804b17822e8c003906d18220c640c3818f063a31640b5815b05ae27844f981d70011013e14a800680970a9c003c09d0132001c15784f2800f2f9c04c82231822128c01d8ee70d661bec33d86ad000e1afc040809d010e311c19581f3037e0abc5e080db0cca013c0258c9509ee3c7c0e0836f173e0dc4830904305ba09441c883810e1e3f9204ccbe7010e311c01d84a306320c7462c829b1dce1acc33d829f182213f411f807f186202640618ca0853f3b9c35686bf053d0a6e04e82ab09e502765f3808719762e8c14d8c59056600ec3a386b30df6128c6d6803b0e8e1acc33d8319063a0f1c1c48c1109fa08fc03f809d02ae007a1c4c03b0e8e1ab435f8087188e0a7e16b8f1f19290a6e65d838917e1021e8268ca9010e262c65d4087a09a32a404384a30aea0a7c5e08c9d07960a6c6648c5887171afc3568b9287130f3c1518bc0868b11547e542e1890a11f427642bd815a3ca2147c56b05210a0613c8397148509fe2518dac84f700f4671422b822e1a92102c1f316be08145e842158c9204e45ca41f58b4e0a1c16440df8bd2037a0f3c1f51e5a154a0f2c2710a461d7a0f0c1ab168107467278e4b06ae39220dec03308e103a68b083fd033a03a481441798936282a04bc0331dce19dc04b414582f23992071c1c91609032e31782f4809b09d426b402d8cce07a2004c1f306320c6c4ea81df13fd000660e8319030e063c18e800105f600248228c0903a229bc16b82fd187a40c44ee4009800230740048241181207440168295187900b65cb82fb0632061c0c7831d05ae0a9c5d8816b02b627ca004c001183a0c6418e800903a213f411f8b9717aa00cc0e881f303fe073435686b30d6a1a2c33d802d187a0134065815701aa318c196801f05560f6c63e8c6d0942156407181e10501032e5ea803320b2318a026cc6301062ec40ad826d012d00b618c831b20960a6414b8c6d18fa399c5d84009983a2f540008319063a00b460484fd18c608fc5cb832d0106002401981f303fe0bec18c8187063a2ec46f0815b039a27cc17f80cb13fa09e428889f880132e5c0198c1d03e607fc14b8c3d009a07340f386ad00121adc0f2404d972e00cc60e81f303fe073435686b701aa051402682ab0ab231f20a2c1f303fe00cc0e6827f037a2da406580bd1dc9032e359867b05fa) (ReplayFast.packedGroup 6 0x23a22adc49108fe01142ca80d906620ccc2ad8f2f0d4211144e3887b110e042c35787a9073e222a350c49108fe01142ca855b06623cbc25a84250d0e1a941d2889b02161abc35087b68d4b0cc4797889702161abc38346a1873a230a343c33106660f9c0a8806511521fcc08d87d28ab7135c248847f008a165406c84b5004a005419883330af60f3444789c711ae0e9446381511152043c2ad44d7892211fc0228595096a009400a833309ae39b4738857b079a353c0878677887217ee470881b0fc110662cd841889af0cc419984d707920d4474444d7892211fc022859506620d4474541498b3616ca09dc4d71de2377206cc13b0872036209dc4b50292190c09d80450fee19dc17f87c70356432c07f40d981b204ec25a81491002011409f87f681b3052402280d903c622c206cc42f096a052409f80d88bcf17ec3438780827f176c0d985e681b3052425a857b0bb6124423f80450d421654198813d1196112c09f86a51f16036446d86af113e1af41bc83771d211af632185db0d0e1d2a06cc57b0c860362352c13d0e6a1a1e3b780fe81cf1a1c07387708d33187c08586af10a61ebc45a84610a463b62310c1b30c9a45620a4c6a1027620240a48617887223820a4c6a1027620240a484b508561124326822b0e7a1aac31088a90c3e185a310c5210d31185e310886084571934115845a82930ccc2ea85dd0292235a09dc6a10c2e04ec4708045117235ac3f046218a5a148c45486af11d104ee25a86a10c2e1884327813a8c43177421288d6827712d43508617008a22e4215833106661884454861f0d5e109443088e902a204ec46b85230d4a231a310c6a10c2e188434cc8e90a26213a310c44f096a1a8430b8045117210ac29086210d321f8436091268c2f1af402287d70d7a181c18084b50c86176c09b80450342185c39188530e6e224c3a6810b01461eba3a6c33106661df4458842502a20e1409d851f0f1d1cde22786a88e47011430b81a10c3e224c84a90e7089e22c4378817f0e561d4235ec301096a190c2ed857b0bf61e1437990e68d4b1d343b846a38c9613547684607896a011419883330c0d1a8621b86648d0f0e9485a46078b32166c3034665808a104c38144b5896a1c0a2adc3750ab512d625a85b7808a104a2c0cd690792354225ac045092211fc21b8595096a10e440286af114a011445b8025002a1f7408780fd09a6156c2c08d5106ea353a2c0c3c906a235a22adc3311abe0f246a644d386620ccc6b08d6306ea356a25ac723034a10dc4768303096a109446985d911ca1cac42e826f1f7912d6391842511a610dc47685d911ca1f040d1830304f23ef2258c1ad214110ee1c6839911450cee39e870d0e821ca4892833b02f60df2022c43d008910ae19883330b322032115c22b073223a2129c3330d5640d42ec876c84570e3435788a883d314b435040d9827a1d7c26a866c808b011421980d9087e200209ec331066616642cd86a28277113422588ba81b3011406c843311c1036602284330fb6036446e410b866225c206cc0d90f761a9418190d301f3018c06740d98d4a0c0c03490d2808b03e42a3804480cb0cc419988671712225a022c045087e1f1a022c045087e2012022c1ad01f2191c21d80f906620ccc0228b89087e11643fd8119202e018c20886ca808b06b43238f510e821dbc022842d01b101160d6864708920ca436c804500ca036408b859b2256026c80d812b0b66070c06d8499041212d4023802b1dbe1a1c35b80d508ee3d445ff81e90e7a149c81a40d9887e1fb2032c55b0aee16ca022c6d9035a0cc419980450256045c3f6810b1aa60d546ad4045835a191c22483c7065200ac7a8873d0e92011406c81030d0e035409d84d3027e04f40f4879500ca19920f4c59b22560a0c2d9413b86520ccc4e3842b0fe21e443f6813b211e406a022c73100560f1c1998f3709a6271c21587f10cee1fb481a85b7225608ac80d82530962036c022820903d2040c34586bc89a70cc4199886d01360d6c1b08e6281f31cdc3f081ad11da19347a887410ede1b6434987d9078e0cc4199881b01ee03e4719885507ce2e2443b912b085a026c269880f0ab20d6c1b085811cc61d743b1485588b2104240dc1ad0c9a3d443a0869302561b0619883330232045c360480f8c9a0cc419985b3173a20362cd86c08cef0cc419985990b3619da354c52d0d511f661ee87028b630d4c2d842818a420a023dfc33b15551db646589c7110d1d7e2908523113e187c42a4757893a11c23a8c0a50f5d1cde21f843d10111c8e21c88048e3b3f54579471788721f1a38ac5d90c9217ea389c1910c7d1c3e25190f28e17144c2754709828e0bc2381c7030e121c2c365833106a20d741128e968e171b2c1988e8d06a6012a384c6cb002a2a520b0d14306a20d7474b414586620ccc0a283531d5e0f2475a40c782c2068c063470791860e743d9470386623994365801d002a01e41128e8106ae39d236ac4a317f105ce01981728d970cc442246c59aaa3a0c6b883cb1d611b0643b8b89118d1abe198861a8d4b0cc4199811702321a8e4388b89117d1a7e326845a8cef1fb45c487fa8ccf0c04817461f8a7e0cc4804461b8a660e1230bc3310666045c08c86068c1309f4142912b10d5181e4358b89115517e675e8fea826b04d43a845eb84e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1eaa186c2ff104d00760d7865300390b663f282fd104d0af63cf882910861f944268653035e1bbc62640e38396072417882f3031a18bc0714281835e0a02108c0b90a7e038a073c43902a635f42b781c71fd607243bf825d0c6a034c21981cb031a18bc17c81930a3e124c011801b086e10941e1821105b20af43d287a70f6a1eb407387b085b32194448889510f2039c44c42bd857a0b643f587ef0ffa039c3fa42d9861a220c431887d111222342ce864505b10c360e28481091e072428e824705f60c3443988cd01ce22ca186c1a30501039e2ce80e6857b231444087f90602068c14088c0842318d4108425387363dda0a9c81f0a26054c189866a8457072c0e4830f1e8d054e335885f02a61fa442b830710a2069487285db0dd61d4c181821d8ca617f20a9c85f02a621442ed82ff10ae194c3e781ab0781054e0e581c9061a1c2207fc15301fd07960e581c906163d1a0bbc64f16a9031e063902481f7005407d41758b36045c34986d90ede04ac89585b301ee40720a8c4bf043a3ce20a2c405126104f631a86270ba504a62d084ca821700542f485ed09bd03fe0e581c90bde0be2072c3711221038609285ad21aa320206cc3a104f209d448a40258ca63dca00ec6ef16a5005601282d1003a005403c86cb004a17444a040c79d861bd2032c1391e4901162258044804b0094332404581fa0392012c43701b203844048065018e08ac248847f008a165401280150fc2043c07e858109a50386085861701b3031c25a857b01fe038406384b50af6190c08580d90666221c09e89c7119617642f340ff818e12d42bd864302160194227822b092211fc0228595066204a409e80ff0ed63a84748837904a504a63818145060612d4063857b0c8608ac248847f008a16541998e791d4e1c5c1e581ab025210e43f6414586620ccc5c48045081d042e022870308b2104a032c0c7096a0544032857b1152042c470406580ca0544063849108fe01142ca86af0b6e310c0a28e828217187c25a886102161abc3e288e909aa0792032c151018e08ac06c84b5066622a443d889f138e1a7c44d87410e7a1ca43b7873102ee01942cc83a507d605d479b41778b3603fa0a8c33106660af40a88176857b031c115849108fe01142ca80d9096a0ccc454887b0af6271c753889b074a225c21c868682ef031c11580d9096a01140128015066603842bd888f118e1f844e3843911ae043c4c8880881c3031c115849108fe01142ca8025002a0ccc73c8ea70796160421c810e818f08ac06c84b5008a0ccc303887f1172271c32188ad0896176406388930c3e042c35788530f5e22d4138852309aa1c12063c177045611fc2438331018e3a1c1aa83531a02172c74f40c782ee08ac25a80451172190c19980d910fe271c45685d901c2112c3038799092211fc2ca832906d60af42bc857708721fdc19d85290a5a0dec23b841910a61cac37b87af066e36b4181802f018d0cee022833301b221fc4e388ad0bb2112c25a86430c0e1aac37490e6857b0cc4748837906a619b20bbc22b096a011445c86430666036443f89c7115a17642258607092211fc2ca83311cd60dac73083790e961b6419e87d71e5e0ccc1158e73008a22e406c887f0f3212d42bc83e30c1238fa070c22b057a39ac15e822b096a011445c833301b221fc4e388ad11621a7c39e870d0e623e2c0bb837d0bb2105c070844b0c86181c35585290a4a1d043b7879906520ddc2bc85770d4e1c8419d83aa86ef12d402288b90c86181c2d842bd808a22c41bb87f7096a08ac45c833301b221fc4e388ad0d3e112c321873d0bb2181c355852d10a614a4292873f0ea61e64248847f0b2a0ca4198837906f610ec21582bd1abe24dc74c42bd896a190c0228799065215e42bb84770dee0cdc6d6802f20a20af43d7443b86623982215c5d90c8617dc20cc5790aee3b721bbc0450666036443f89c702ae1112115c0d9096a0114199807d0456181c43f88b9138e190c45685d906ee22c434c8893072622d4289882e86ef011411588b906620ccc1bb8b8902a221ac44987d7022e106421c87f68833011419980d910fe271c45685d9096a190c303807d02720684354839110a61cac3d74377808a08ac198837711261abc4b888b5073a1eba1bbc045071e0e4445a87af081e40b2115c49108fe01142ca843b045610641bb83510796011401280150662043c6af437788760cc420c849108fe01142ca8376883308ac21d8045004a0054198833307920f3c1a8810f1ab508ae21d84b5087208ac2bd83cf0bf510567af845e86ef0ccc1bb422b88760cc4248847f008a1654199822b06ef0d4474a422b885e10e426b84b504561a941d28418845710e411588cb0726233c289883684570ddc03e84150ab610ac470864d1db208aa2adc07d0c8630d43c1877b1df61aac6ee813c8877156c217855b09ae12d41988333087615ec21c88e10cee398c1ba88a902161abc3e2839f11d119de2bd83cd0ced10ee248847f008a16541998e7f0ab60cc479786a5074a12d421c841988761abc4548065113e10643e9443b808a1a8421d889e8d430cc4199810b02a21ecc35088be8d4b01141988333113610e408586af02a2232c3db86a1873e230a2adc4d7092211fc0228595096a0cc4199855b1cfe398c2bd83751152042c35787c5073a) (q (ReplayFast.packedGroup 6 0x29c28987bc814f01dc1ce838f0f5501de06980a704e201da053c0a70a521e6a053c0d300ee150c291818104561eac3d382bd0f86191416b813701a6029c227800505f6072c0e381a5064a1bc4374905f0d8e40d408882570b2e0aec16487a4857b146c3cf427184e2148c00282fb160108ae002807705f6034c13885231601060603b800505f6060415e830f04560a04453430f80ee060415e800505f60a0441442bd800a1f0c187879e830300140c083070f3d06062f980770302034c13881570a860af207fc82701fe20d20c0c307000901de03b85130a4101de03b822d0f3d01de03b8181107514a600283110f3d148603b88d905ae060600282fb1eed01de21c80771142148416b88e7100614a446680ff1112176c09b87bd1006068c069852d089e001417d81cb038e19240a986f10dd2417c35581110b2e060416488728a531ef440181a30a4b001417d8fba8a4301dc28d884280ef10dc03b441f84ce107a127c24f0f910846108879c80ef01dc15bc5130f3d01de069826d087201dc2898005062e03fc06980a30396071c19d8dcb1c1220d43f2884d056e068c03240778a2601dc19e81c5038e3c0c40545118f7a0e44450405f80be2ff227bc0b7004d13c617c819d04b23d821fac4c11639005600a83f487ef00541fb44df802a23c2043c015010d135e00a871a813f005404f44d3802a2c1a0b8c01502e112d600a8bc8892b00545f24491802a137a243c015205111fe00a8f2088ef00547844463802a3f7222dc0151ead113600a877888930054789443b802a177a08ec0150239048600a81208857005442c4027802a009a20dc0150929024667d8090878b15b420e83c487c707140e383e3041507e601b855903f1038e00282fb01a6072c0e38313062221d444688070f8606ac04c813701460c7c46280e30de11066002841706261f7a20bc4930902123c24490a6810b036c2ac808487d706ac540439390de21941c9887287c707f407743a18c5e154a0e1c18f0e25069e0d381c281cf06bc073401d84f200721c5c3030e290856108846283670c0c10a40ed836603b21bec0a518090dee32a845a840b2fcc102437980661d1a0bcc4a302f106de0d981b686ef06bc5a94159880e05621b8c30b149d0dae67a80d2867b33cc069433b80fa30aa0e1c6471fb5044e0e18112866300cc4c9432986121b92190c64922950c3667c8c0c85bb190c878409b8c9e026a16cc2a500090b5e069826d107a034a128c0af0e3d093e0e581c7022e046440880991029039e1368326800b039c221800482eb42dc0ba87408423099c06941318396071c0988823013220c408c87ca8263045c3e540e781ce10dc00240e78cd608440e581c9000a3d1c06981c705ae209c3f2883b026e069c16c81311b8e0b74128824f061a039c411430d81a6093c12884490caa0ae216cc1cb039200147a382d881cf11240e581c70caa13c437886e902fe039c35542d781a60014137824d8a1e210a116c26d01a5084611681cb039200147a380d30cd633cc108422d845a001406981c9049a20ec3ff82fd1bde144413788d8849b19ac1168449039607240028f4701a6071c3f282d90366195409b8dc11bf237bc12682b702fe1bc4191422d839607240028f4706d5084616c8dee83031ba436386f1014606bc79582bb02fd054e3248af3189a1e6a002c1cb039219ac4268005061a0c0c17881470fc90016335884d000a124c240848f0912429c165882305a2212432481c503563c640ba86ec8263034c0e581c7039237e4702824b1ba5001633580d302a6099c00284930902123c244884d104e0c343248c1906421bc437481310356429a098c0d30396071c0e48dc71bde38140ef8251049e0b6c411903502fe039e2cb853081c711347fa400581a6072c0e480ff05e60bc407185d5026606040a380e7103a21d446a880704ce06940ef800508361cd439c86d90de6408477c832712da231446f864f11ce40ac20388ea800b039c40e80e310ea0b5406981df04ce072c0e281c70392371c6ba8dbf1b8a3c7c27b808b045a1b0c35f8d330da21ab415580051ba1039e0e581c905e2051c07385f50fc90016002874681cf0c0c069813101ce077c0a9c66b101504c60e581c905e2051c17985d501c6034c40887eb04ce06947de40e7838e07146bb81c91b820b546eb8dd507163c7a071c1cb038e072417982f10c5a44b2069c15301ce034c6be832906e20e5419d87bc81a7039c0a980e30396071c0e48d7d0ade1dfc12e86350a3e18bc3de80a1031a034c17c86510f3e06cc3d387a50892084416b83130f8604c4188879a85af072c0e381c91c7637ec19e8dd884230bec33540e381ce02f40a9821101c60ddc13c833102a6039c071837704f20b5a15bc2b70596208a16bc1cb0392382416b8df286ef0cec84c82ff1086146c47340e382a6039c07181cb038e07242b7877f04ba18bc2c2888886e308440e381c90efe2282071c2791eee0bec071836b8cd6209a073c0e702a6084444e833b11b2148422781cb038e07246be856f04ba1ee419486350c5e02840c680d305f221bc44281cb038e072413c8653035e38246f98dcb067b0b6c15cc2dd056e0ae43c7433b838e07243bf43338b2e0b22194c0e702a6084419983290f710cce073815304220e7c1cb889c866333fc7bb83298726) (ReplayFast.packedGroup 6 0x61424a816a857312b42c842b781c61472158c01909a506c608b81b10f46406a156d10f055a33441b18da8855b0d741af8cd4853b065c0bf82b2802b0c742558015053a1472071c4b501c50a763028196851f08647ca427187e60d22134c27104d109fe270807c849f014c29c8074843b093c10e42718d360e4454e4269924624a212bc5c709da0b4c25d8a4484ab030c019909304a700cc5ed424f841e099c13a838d15a5093606e815b006219e4001410b8632042c045414b8296009a116c5330d9108ae4b389fb1349087610e8399071e245c5e68a54843b299c48c838d179a295a02ecfff1f123cda02cc05d00b2011a09aca9f026a0ef2108c58b0029082612d84fe83cb18d426282510695002e00584f080bf002c02f41df80160fd20eac00b088d06fe005854881d3002c07441b380160a3a0d7c00b196106760058b0a8337002c2b44197801631c20cac00b17f506460058c748313002c74d418180162f2a0bfc00b0ad505f6005846282a7002c76041378016131a089c00b0eed04460058f0e81c7002c22440cd80163b82064c00b1de9022e005863e808f002c0ce40398016017c1a5402d8016071c2ff86050a0a131c20d400b819a00e4016845508ae0d441ae907f1916038c00540398116328c22a845108160334005845708aa00b483f8353093604445db80391946018c1e383dd07a603246498c870dee1bf437c855701ba1c64346874f171a006c76f80470afd022e0888ca308aa03342288bbb022600e4653849f079e04dc1e98c9f0aae022c2084137a10e328a088c2ad194503fe7ef8ee281f7411c0ea409782b6025a066c0cd032a31aa066cc6718d62e6c016908d18c20dd40cd84510312115c0688c2101862524289869a80933ebc22f402d805a01245ec802d00922d841b0811100150126066813701f61cec2e8804881f731ac07d800b02fa03fa09bcb6d02a62d6c09b827f0dfa1ad45c9415396b603345ae829d0ba21dd209bc3cf07962e1c1588b7a81ff03fc63040fb86c62db2066c0fb1971022e2d782e2805b00b406682211909011e0d0836e805f037c20d402d819a088400583e10426133c31481fd054e18ec3188191005e2db4610804705420a540eb8c4105ea036c633802d011a302a016c32d037e022c01640cd854e04dc31482a1190a06240c8816b08ae002c0cd8b8b18a22db4633815b019a31ac06088fb120a08241ba83be826f04dc14a84a9032e18dc1698c45059104de2e880fb82fa03ea098c21b0d1100be0988039005e2d72098cbb500562db2089c5c50e7503ee07d8c8a822305f41aa8bdc81ff03fc635835516ed03fe1a8835916d903ee5bf83591945038e22884550ba21042064c49b00720cda053c00d075101261b0800a808f011c024834e812b06ac819848d022e07742668fed21a5024e3238ed4810b0c0c17f897280fb140c286841a80ef163c2c3841a80e70c4407d40658356193c882401b81ba0f2c1d54013814e034c0888269019200140e581c5038e004c00d8307062222343cb87ef0c92313437486c700ca218c0ef82d9054637146ba8f2b1ba234cc250852b0a4e0212032c00505f6072c0e3809911021f4408c80671f49006e00980a701a6044413480a3019201dc1b9800505f6072c0e48793109a209c07f830908961f940d781b3027219240a980650126025438e86f10dd61b9c3a987651e6e0e2c33983cd0aae37b40898f148027029c08881310026019c20b4013814e034c088826903fa006c0e3801300fa01cc66b407d814e034c088826903fa006c0e2801301c6029c0698111035e04c413481fd000a0bec0e5801b0392004c18f86f100e6337466f82db00f904c605381fd0902122438583e28223032405381fd000a0bec108821d0f85032628d80c9000a0c543f240c9800a0c4c0f281a5019204dc41340c9800a0c4c3cf85f3000a0c4c0888013014e07f41b5801b038a032420b806701c701cc66740c9800a0c4c2f980e30dd21b1c069807d1e56148c126407d81a6028c34281cb038e077c10084171046032404c807d1fea20c2088c0a70de21e7c071c00505f633f420c40a7800a060405387c306261e7a053c0a7000a06bc11682fb01c61bc418f40e38d2e1f2c0988b22814f060411680d30146029c03b800505f60c441838313111a201c0d781370222239c299833b15aa23ac3278af30de205fc07181170fbd038e002830701c61062088c137035e034c051800505f6072c0e385230ca63e0c37886e90d8e1b7c7958255045623542258ef70bba05fc15c86ab02220ccc43a422b800a0bec21288df073e3dda0c0c0d3030209b43cf851305ad060600282fb0302087615b87bd0c8a1e7c18883070f36054c3d386eb0ea6199a0c0c1810a26060400282fb060e087444481af0bb63ef210ec005030201dc183831106e60bec069821d0fde3e0c3b086f10dd2221437386c7084a095444186730ec908760d7800505f63e0437587530bb608720c0c181000a0bec2498481091e122412990a48303001417d8425106a06bc7dd40a790161e74002830710260c443f18313103a029c62686e9026e069406980a3030201f412786748303001418887e3062620740538c4d0de23bec0d286cd103210942928816814f034c124841e80ef0604053851100ed06060c080770722144c41441818f3e))) (q (ReplayFast.packedGroup 6 0x6421081c28017144c00540b18486090415940ab85f6025204fc50b0cb2116c21d834480b30c94045400b813e002c10c80ce8017027c0558059146e002c2878a3c80b306e439586611efe35fc25f80b0801702ac4be809f03ba07cc0e3854713a206d47bf8a31217a0e3417f8bd3145e00840a3805901c212fc764813108ee002a070c3590aa60dfc32e82d2813f143c04f84cd01c20b3416580ab147a28ec321897d020e40b40dc8f7f14622acc51a81250b5a100c2a58a33145e0b7488f8320820f02ac4be81ab147a28ec3218f55145628dc1dc81b51efe28c485e81e905fe28d42238a2e81c3027c0708225019d03a6083899481c302ac4be8a3d05a617448168a370a8e27440da8f7f146242f417d852881a30c040d3409f819e027c0cf81b9036a034428780ab05960ee2068c50f01a2087c16880e1157e08044ca40e180c6041c074829f01c1041e4cd854712dd034605583b8813f143c06882cd059602ac51e80ab1476202c2868359020e28dc3308bab013e064c0fa41078156151c4e8843f065228cc09f8a2e81d303a408b8a8501e31c4454540e9825e1a4c37684ff2212141419140d181a20084239896681a33d54093821f06b204ec06880a9200a01c47bf850f169e154c3208cfb0a72323411c8063017a03a41b0800505ee121c0788181082223e41e38107091203d419c829902a608f46f4890d0d3e1d04380836517e2343c6d8824d1a5d054e49a815303ce2afc100ca850a0a02520f3c38d1ea22a343a289e282a726341c6899481e3058483f83fd07760ed422240e980e203447bf8cfb0a72323411c837302c2178483f848701d203c417d84cf212a265404a8a8482770b44093c359191a33ec7bf815305a619742a9830f0042259a055c50f0156033a070c38d1546151c4f140ab827640b40fe8a9701560804093853514f211cc29c81f501c104ee093853503fa2a5c05582010c6a29e4239853919f60b240fa854b06660a6414b8fb30275049e067812703ce12fc0fe82011e950b0e6cd8bf11c9904ee227813a84e336145f88e0c84af386c5f88d8c847b383c6fd8e551bb2366472d88211a91079e0fe81270402154425984a5015607f4077820108f60c241708a970a7233ec19982c90a96095c14b8fb301c204ee7aa80ab205a320436e81e70585049e0678201169e08e411e8539024e132486a8160824f33ec29c81fd015608045a783590472154c1f1823d024e190454989b7204e132c2a585b9052e10442638fb3091e24341c68aa302762a32093ca972026121423c82fb04e200f429c8cfb066607c4264900505f210fc60d844f024e1b1484a8aa483cf24340f38cbe85cb38446888d851bde020425c42c3a12a0faa11ec1fd06b22d3c055901305860b947ca8f4907a208f467d834085cb07f410083e3152602ac2dc841101320a1c03e42c383fa404c1008b4f07c608e41ac80ab063614e41998f951e920f4411e82e5054a01f42b9831f04a23e740b04201859a02ae28781fd01560b4a0f3c26703fa451c2a389dc81571974055902d03723dfc2e880b18aa6008411540ab83fa02ac32e81c703ce3d2429a83d11eca3afc22880b0815707f40558f55092a138c0b7820104ce129c8a342018ba237346c682010a220b0a24ac65d0aa6115601084548157149c17d81b503fa3ca40c680ab092a033a294c5d1036a0014003816b9e52063405480cf02d62a5c0be4527887242544ca8a851582045c324806d1f4914964f78303158d14865e98abe8a2332fc282cde7158113fe3278649158d13c64cd830312dd133e550910b157d03860708480898f0b4c02b84750822026414c8a7315120744538876706ba367486d8d4a897300cc07d449f947625f451a81e11465126e01e8a97021d04de0f98136858732fc1618995022e2a121f5cac1132a2a9415f89ea858732fc1f5899480ef16ec03b418f9f66063c30681bf05660b0c16944959e6605aa249c6471e45123e1a1878c891b11542a9435586aa0c5a0cbc1970b2905868a181611cca0d5c74040e181c22e2421984b88913047c231807c85d30c3c174805e8903211c20844638b52132a22bc03712d51156299822a88a312d408542f9862e0a1417c444f81c2104208ec11d05a509c683e8270889711e4242859484e3404c08e833280bf017c13880468893011c177808a888f04942d6854a88630f141f2442f810a25ea20fc35d0daa363a20ccd8517f2383220bc2ed03650db66c18d8b07423642091c36d02450fd62e88f4a862b05fc18a43e183263b2413140b1847a320c25f80b0879b0c2416443bf8c9a190c5a843ab85260a8c07a42b1897a3332064c3190116032415843a9820e009a1d0c4310da641021c5c8f901e90dd625a85d280ef075403b43738cc20c3621f841285bf0c3416f8da11b5d0dbe1288f9c86d71454282830886c30c5c14982f886b3188c1d04355885e17c21a9c05f06990d3e0108663011505062cd8140801b005c006433b80be0d22199c29305910cb627d82b18bd2106a006c00d05610c961a285a908350c7e2eb8180862b066c07a430f83be0d2a184c5ab0b4e106a171c08d04bd0b6e301860b01150b662df85cf0115085e7a282cd042d0ade0ea851d01120ada16bcaa9082107460e88a8f1cb20d4c72841039eb2040a15ecd1b018602fc67742bb831a) (q (ReplayFast.packedGroup 6 0x91c27e90790a2e195c0448375055e013416c4153878e005403d80bd00ee16bc14982a3048605460f380ff97e234346c88d811a5600d407f906080ab0054166807b152e01dc02a8ebd17d6054479c9037023a11d424284c31f32090c14882b30b92263a09ac1c5048a0a54120807305e2047428d8fe1041e04d409d9094826b054c09a413789a2083a09ad095041d03ee0838b5081e70724079904b0466009a068c903129d026650282ff142901de00a807704fe129403d86c909d632342d081bf15c501de00a80d1002a0b3403d8cfb191a2a5c8098a9300ee195c0448099055e40144c481b30b1a323407d85bf05c204da07dc99d08ba259a03bc01500f63234077827f15c603ec2e1807681f70054166827f15c63ce403d901301f640141578feb045503ee13f8ae300f63234077801501f616fc2e782b708fa07541668cfb152e2a4c09a862f040e06d41b082f7052204de4b38767056504d603d836f12cd044e6898d871be2025c19840fb802a09fc571807b027a0dbc4c740d1804209fc1668ff321c60abc79c8ae30133195c3008112812f080c70e408d93b229ac53380d114a101362f28f52805b04ec5c783b6802b005403d802d1756014423a402d802a0a54169808d08ea10442d690b8802b01ec04682d3005a00540268519013203ec5d580a9012d03ee28c824709fa09ec169827f09de433c14340998a36146412384fd04f60b4c13f84e901321cac14784850866165414340ad815a0c0c573826714d50266123851b04fe07a2026c015005a0b4c03d808d04fe0a4c121804d01323f8410a85190a120c2416481930315013600a8313060e00b413d82d300f6023413f804d0e560a7c14740ad93a6099c4fc404d8a12071c331841108260ec45c483b30be204dc1fb4015805a0b4c18d807b04fe0ffc8718021067a015416383d1015a07c47bd80151756098401082db0b220d3c23e82b8805b0b4c09a802d009a404c03d8519012f001467d853903ea025c7a9847f055d025e14282f50c5a152a026c02d026a0b4c03d808d04fe404c07d8089055e40141b8804d052e026415a404d89de02f41728089031e37a449e84d51a86345c6c78df702b6020404b833112de12840d5804c81f72a5c809802d026a0014169807b011a09fc07d816b007a0a5c243809903172eac20840fb800a13f42c890c1198a12ac14280fa82d704d4169827f09de01ec05e82e515c6001418d808d02d6062c1ee8af083170acc1428de90276259c26d905d1a8638e473e89aa805b00b428d8135005a091c04682d30582015403d827f20263ccc50384ab03d21cac0c583dd0b2907a602a8f33140e198c208841303d20ef41ea42739a26361c0198272805b0b4c1608055026a0c6c1628f33140e20cc01642c585a6015409a807b04fe2b8c7ca83d10a3a12ac130cf33140d04d6149813504c2023215ac437082109861698099090104d6169831b00f6023413f82c705c2098428c824309d204d44b3429f884a119478e813684c309fc5718f9504c202b45d582d3058a0b1c86a4261953e0dba101cdc90406361a08ed03900aa40dc0568260811b09fc277808d00f602f45d5805108ea0a7a07dc2b3007a2fac08e82b48107020c07d418b8b4e12147ca8f5303160b22046c08d055201ec05e829f85d20c020f4c4ab000a0c6c4d781e9032d023614f8005011a0b4c284851906120c7c14a90b908e90c7e03d80bd053e023428482d30a320c0413d8287800a0c248098a97050e00f414b90b9004d0a1e0028309140e0acc14282871ea6106c29e84ca860338d468a8d8d006603ec0418e26856b134c31a82c8853f023412282a505260a8c16982b5053e0ba613d8160853f1e24174408d85a60c6c13f8a93053e0014046829906020dac30285ff0b261624045802d004202642dc849e860312ac169831b0cc62bc428e843f03aa0ee416385b8811b0a7c00282d3063601ec046836b011206fa046c29f00f602f454982d304fe0c043168635058e0ffc2dc8979011a0c2e1bf83b886032a4c169827f060200f414b90ba8603281c1ff82f99b1a386c4e68bf0853f2a4c16982b504fe0a9414982a300f602f418082c705f2022414f430187fe16e46c68e371c16115c6a042f98cc60c6c15a81d50a3a125c23e82e900420d3c87182b91ef50ba66c68e371c16350470d89cd006e2ef45b942e7930a1062170c08905b50ae61738354853f0c6c18582db058e0ffc2dc808d12f109fe005807a84e7361c70387571c310966005891c82171974085402d8a2a00b2027c1ab009d0846108827e8293193c0a44171862205c20d0c1a1089904c62f48130849b192c1df423d84820ae203ec07d0423002c00941a19afa004a09bc1dd026d01160d08044813b191404e420d8c961872027c523009d081e005909684030e6429b41ff84e62f4a0c5c18b01bd07a6503825903e20842063c39b018d079e70f8e071b0e07e469d41c38d2217c2048c027090e02420b5c1b502d5069e0cd83fc834b3e948698758833f001424341818632015c1744153833e060209dc1530275067e133830305fa2b420c0c26713e60bfc4fe415386060bf4529413f85be26dc10681ff040e0d446f1413b9592276a098c28b05e5049e0d28106824b272c4d485db020f19241e040e185da0aca01cc12107f90066798803907e2) (ReplayFast.packedGroup 6 0x36428d822f0872002206cc0b90806101c0eb82cb088207740308f3d045e038c21c83b70132021406c87e721ea03f413c890081c7196c07140b9907e02d405c834881b30edc3f38099010a192c26a90f50392240c2bd8069025901364d281e703ee07b4120812903ce172415681750d7208bc124813b13322fdc4d280130a360b4416682bb1dce3af4026883f0aca1ab4105894b07de101402186b7028a332c06c80bf031e2ffc66c41e782760c34094413b97ee26940f381ed01cb04ec22080e483ef0b4407241ed9e7a2fdc0d0c1a100c211e486c41e783ce09040f680e5134907b6113813b17ed079e117851b03ce0b440f641e7825208bc28d80130cc6079c0f6c9a5001226620f3c22f04620c74120822721a207b40f7820903cd03161ec904e8183031406041f58c9e04f20f8c28b1ea5047e08f83f6821b351c8208d5281c70c7400285070a2e089c12381ed03de08c4071825b0876137c08681e980b2103a0e4caeb05fa280a071c1c903de096c071410d821a0a720f3c10d053a0fda0efc047014d071e1448f528277071c1de40b7870e0e1405b81f680130edc09d800904ee240a0d0cf3d00c20684572825c838f0b2c5fa4125926a04920dac5d108de21120d9c17521c102ce05984f6834f0f5c14b857282cf0d0c231416582a20ff2023c16702ca011a0cac6010ada10320c7ce771d4a0f24756418b86560cbc739417d94260e74483417582f2128424e8e8482e7135432189bb15da2e044aa416b876e13543f3415d966a2c44140895682a718940a94127800a04c4178847f024d054e316863500b1054631686350c7201620a5ca751cfa35b41e48d56828f412c2f78570818b0af406180c5198d03066888e0f018233820a2c91b05fe244a09fc9eb11fa0e544f1413d835a05d209bca370736243a09acbd31251011608b804481d70ac420d84d7034d016e02d80ea810b021421782fd135904a642081291a0e0d7467b412986c60d7c7404127831a099208ec13902b9044e0d5896c821b04341d440ff85e60bd411b814a8133026418182fd15f5032e0658da881df36c41e48db681973a147378e0108a6355a058c00b07f6438a056cff31d9a2472012c1ab0049025e10690b6811b0444277407986a2357203bc021037d015683f905b0a76094201dc24b02e500b63c4802c805f00ec017404f92ea284c02789f4809b17e4805403f9d0235bc1e78eb4805f00cc01b8d08805b079c5f883371b22418c6c140158c5a188c2e94003800609ec00a802d0b92171c0b0402d802a000c13d807b017a2a5c80980ef00ee09fc016803d05460a9c03c848720f2091c02984fd005e12942e886c90222134c11f8bab05de065424d8bcd078e08746d98bf11ce900be03b802d202601ec0778beb002a000c13d8055054e0a8c12384fd052e00fc11f851919f6032c017403f855e18d4317813d0a7a0f5c2b983f6805b00541668a97202601dc13f803f052a0a4c83c8247011a01dc01f82950526091c27e9013005a0054166800304f601ec13f804d047e40dc28d82eb1f66074409f89d3015a0c0c1378a48809b0a541498247059a09ec54b807b045e0a4482584850b3e3ce4157813d0e56102c29c8400807f01dc0588015000609fc03d82cd023a3f840778a9700ee09ec01685090a36146425a804d007e121c5d58015059a000c03d807704fe33ec09a404d856604dc32f81b908d61744183831105f60b342d78c8d02c204fc16f84270b9e274c2508137039e444c5d584070d620284212874f009a022c28f8a23012e293452c8a6314d60e3c5414097824e0afc2ec8980809b17542f881270aaa15f2016c015059a2a5c809807704fe00b414a829320f2091c026808d894a173436484170221013603b802d052a0a4c123901320f20f1c00a82cd000609ec54b80ef00f616bc13f807305be07440b084270b9e1024250808d009a04fc09d81cf045e1ac410789d30e9e151c2c1408d935e40dc7cc81b2805b0054001827b152e03bc03d807704fe023401f84ad048a090423a907d090e3d6c0298bab0a3610fc0a2820f191a025c03d827f19f60744178802c811b0054166800304f62a5c03d807704fe0acc1218311060e0c4c08e8fe10a32323429c808d028a025e2e886c908620442046c3c70b5e0b7c2138433027e2fc4107808d07322adc0fc8e3e80ab01cc24d403587de259a001c07b017a005400185c90b8e0aa41804003802a000c23a805712ce17445254003806a015403d80bd152e404c0778077002a16bc13f8003094a13ac2e885cd0d920abc04b9079048e3d4c0c882ed05de0acc24d81b502f9025e14982a3048627340a84003802a044c2e7807700f603bc8098055152e00d407f804d20f21e2405e85af00e6126c001812905ce297c18189d680071e2404b8985000604a60948786822701dc809801500f62a5c02a80ff20f203bc09e82af1ea6044c0da8389028e05f2089c01500ee01ec54b8055006a03fc3c480bd0b5e126c4e682e70006025c6898d3b02b6275a07fc0bd0546090c08980ff139a1e1c2e78c8d0253259c82e81df07de0f12017c2af025200bc7a9403582a60f1c03d80bd002a16bc3c482710006387c6c38d1306f21acc33d82531c29000e5f88d0d1b2200d419b86fd0df219f43a780032076056c6c182971a55022632f86e0809b)))) (q (q (ReplayFast.packedGroup 6 0x97c1c28967009210cc4a580288023017c0398009043e0acc00285090a320b2c0ce8219003e146c123801100e20abc0378539017603cc208866302a21002008c009043e091c02f807305660014165819d0432007c28d8ee520f2004401683f708c61202008c01102fe119433140bb975602a40e384868143135457a8095139d0046006822f00ea004414840738012067410c801f007a0a8c002805f014201cc1ef840f021e118c08f40a1807a01d4050843f0872104a050c3df014d017e00f8160808b1afc35b81c11bfa12dc6e14029a132150200fc009003e00a44fd8383008a017c2e48083975640f202fc009003e015c23a800303fa00a4260905d0a36011410c80e513f63e1c1c18bab0c5e33ec2118445080a038c1ef804f078e24d405e833900c6017c0e5829307ee037c138890d076e08043f3405f8566090c20f8d131b0e0cc46f840458052002400f89fb0a7e130482e84f9000608640fe805708ea004c7728075007a011425585c91532038c2b382a5207a0f747a9843905aa013c02f812d04e205f40ad8d0d0daa344a02fcadf06ba09ca027c0971a7a38a41e58e16808b002402b801f1dca004c01489fb0a7e130482e862f0c6a11d41fb8573005b0a4c0f840298012007c02b851b005201142e4802d20e6100c225911306950116004801f0006086401482af00e202f40fe805708ea146c16882cb005a0f9c1f783f300be444c5d5840319f63e742f080a10152121c0b884af01ae0eac7a982d5051208d40228789009e020c36a836c81071e24027808301760f241ae8e30809f361c7038e19037a344a022c04515b2013c06a80d90daa0d746de40d581c203546d283a11b25038636a835d1b720e846ca404f809e0c0c01c40458106011405d80d99b5639c4690817504a902ee0bc833506ba391c6de84711d65011605d80d51b2636a4141854509321b3c02286690af6137206ac175039e1ab406a82831a32095471e40bb82f20f241ae8db91a5209547514083831e020c73c8db71d4e39140bc833508e1020e24c80831b4639cc71f81bd1a39020e077833507923a740418d22808b273c5138b4d008a2bd202fc00900060b4401683f100ae11d42098663191a022c1ef825108523e7478e830701c2091a016c411222641fa014c00900060b4401680290a32002402b801f1dca11d428d82a520f2211c2018465032d00b600f903d0053007c004805700ea004401e848107de00a4001821903fa11d428d8063059604ac016840300921e1c04b840307e60fc402b8075007a0044772801308ca119c21c842501b206ac07d83f702ce02ec4a681a105f606040ae815502e630dc02f40fb890a0d2c38f8199068a0a742ea82fb01f60e740838b3481f7041c4ab40d991e60e744dd40498e5e23fc37f882d01b2166c08b857b0c8606ac87f402d83fa104c33183c7087e00b44a580970a821cbc37f8143105900b649a801303fa0d0c38f83f703320a740bf834505f60c1c2ea8049005a093404b8f41024a03ec1ce84d50a5e24fa04bce1700ab1b546c440498a82124c06c401f803e130400489fb0a7e0a3c00182d101c625da01fc62f0c6a0a5c49d40399c961b546cc401f8012012400180710a36015c00f84ab049e142416882a5000a00e42c5841b098a06d402a40398b2a112c827856107fa0d3200fc0090006086402482af00e207f402b84750a360b4416585190a12323400f803908660f94331825108523e742f0907f061e0ed478e842b090e053a01ccc8d19f6093c05e8147037242ac2128bab2226025c31280a90bc200e42b882b3048627dc0b2835d007e157a0b2cda71a3e06cc6ff4147991a093c28485190cc6051c12885e0828f01540b280590336051c20e81c2803f000c038824f05a2015c23a829705460014039801f0866198c02a83db02c9007e67d801f1ea608d417a862321561112024c00900060b4400480030432087c02b851b00c60b2c7728075002200f4024857509560a940e48f5303ce0f1c0b541e78b2a112c827856101be19bc1a641c980ae178c2b28feb03261aec262844b036b0f641fe4049825606d41e382570dfe1cbc4168117086606ac0248540836b0be439780d911fe15ec27a803f06ba3a0a095c5651fd62b9409541a1848e41e42248f52833b0b44001416b84ae051637f872f105a06ac2cd81170c9e43fa09dc55f02d60b0a095c04d045e090c41540e58982416a071c27b13f63fac21a409797de0cea004c0cf001102163f383b7010a243426a80968013038c00485b5109612f42e88be28013038c09582d101c6002412180e50256091439782fb05961bfc04a882c825b34ac5f88d3a81cb12943d08c4504bd038e004824317ee01340714009801204ac168851b001204ac11084a5099a139c24284bd0b6a04b409d82cb01ca10cc1d3413b80121294273851b025604b425e80fd108a1e8410d825f045e04ea068c39d071e034209dc4e708ca109478e819c825b002409684a509ce12f42da812b0a821cbc26682cb0dfe20b42cd86e2825b129427384bd108a12ec3d083e121a903f600080fd06a20d7c5b7412b836a13ba07ec00120ea2dd2072c72f0dfe20b40d5811701361dcc3b586970dae04ac88a912a80130024071c9a501ca2fda06cc7cd104900265fb8009009b3cf40d04009809a26945fb89990252) (q (ReplayFast.packedGroup 6 0x10944f289f113d215ec2ec809c80af18f402b804d13d625bc02789e30a6614ec4f6839d11fa06e414d8089015e10dc21289e713ca27c44f4838702320e9419c835307d204cc39387331e6d013e1c8838f009d015e4b7805713da008428f82d113a21364012405780ae27ac010851f001614cc29a88fd13c62774052896f00d206a43c5867f0e1a1efc1c089e70672101c498818315ad015e22c896f13d6116402b88fd00de017c4f6405780ae002c06b406f8ca2008428f839f08c21cf43a1870d0d061d6c2a6806f13ba14fc4f18c7b06b62f3a037c39f035a028c7da405f93d6002c299813f00af00845e9404d81ae0e6c026404f93da013600588fc8097086403182cb009610fc219843d009a012c219843f087a0b2c0318935001603a40548117025e1a4c37681130195013649a800b004203a415780d90caa3d443a08693202e045c536826f150d012e10c801f0016012c0dc8439222610dc78d8ae31f3a259c05e80c501760afc068404b80de007c2098c8d001625dc0b0802103ca09440df8ae30695011600180ce801f06b420a4005848213f401781db001e331402284ad15260a5400283591ede0634766856317ed001629a800500be13b462283e1204e0b4a022c241005e076c0078cc5152612b418e85910bca012c02286c90119012e120802f03b6003c6628295095a16448298a931f1901167f989a4805f087c0678221063a0036041800d005e2694010804b22222fdc026804f044e0a8414a8044809f17045fb404b8a06143c1ac82d100420b2c009812917ee104c025822705420a540ec8999087e02442788935059e03840348094809717045fa402f801a2694041800d005e44440948bf7017201341f8840307de2ba43aa8061044e0a9c1548077047900be22a8b4e801b020c6128219001a013c0258feb22220b441658977082600bc803843d087e193c054893501d214bc05b84d5073624aa025cc2505a20b2c4a580d500c607f41d180a109aa012c73b8db508260f1c36a404f801a0864612806301060b44165804f00ae3fac063850f04720d6416882cb12ee104c20883ef078e01e403e83dd0ae609f4149828b087e09c4054809501d2037c6f440c7836e038202bc2cb05a2013c02b84730aa619047fc850f0432309403180c701ab0b440fe897708260f1c1348096818f09a406382e31d9a061480780e901aa426454281170349035617d852501aa03c4282404f8432018c30d823912ce05840108413082209a426580c700fa3b341d9814c801b020c07184370432309416881fd15c600347f5911112ce25dc02b905b20ba3fe42018af10f0e2494553839d009d00365718f9d04320b4416589672222008401b800d04be098c7fc8591030a12ac807843312ce109c1d18ae9010a15ec13c8ac481c7020c1ac82390cc2115404540c7a29a445c06381430ce103868a6911708be1d0434980c7085a19c2063ca6d018e247a06fced71ff644aa022c045047900fe4b789eb13be27bc0348142806317ac4e8402f8a4200c4017803f0d4604d2053c34b068e100c0534047820a042402340d9a2022af2038c26f00e1035e1cc89ec81ab03a409e850481a329f41378ac4817b002c05e40cb958a439c4f640c58016443205ec021154e0abc08a404782d2067c02340bb9f8227b205bcabd09aa2afa014c029080102d676380b4806700cc2c840b58262106a054ccbf1509028655e8ac3132e050c54340998042444418e808a8123098c05a8090812b24bc49481e3124101de03b8786812303fc1714085924a23f448f892f125a046c47740838a26002202fc4e300bd01e629d816680e713ec0ca40718026002c421401980320d1a02fc65d08a101261d78fb712520e5c54e404584c60b8c0c68f34807f2f4c55e403993d627b407688fc806f00841719110806713f411d8fbe80632f4c4ca402f97a62a12016c92904f22af2014c62502a1008e3aa83bd016d00460088031006e343a008cd2f0066342a004c0090022007e1128002802300240018011054a001414c82ab0012067401184ab003e146c67d853902c200a40548082805310ac06280f480470044004801f033a008c0b084392079008e00882a505960aac004819d0aea086410f81fd003e146c0318967028a3fac12481d105be091c017822f039a1f9c1db86ad09aa034435b90f71d1d0046004801f033a004401480230546090c0048219043e07f400f824900720b7c21381cf0d5a1acc37d802d1dc62adc1ae8078804700240ce801f004610fc21c841302c100e60ba81791b5612646d4402d808a032c72f83571cd5008e00884f90012067410f801f0a36146401180290566091c00281fd0a7a14fc23f822f0462454c146842b005a0f1c219894b010a00e2016c1d10fce0edc04c84d50295008e0ce821f007a008c014c43512cd008e14b80050c5e18d423f803f078e069c31787690275004603982cb0012067410c821f003e146c00882fb04860a4c0b0802900e201bc29c8cfb191a2f3405e825f03fa259c01183c708660f4c208838b07ce024442d82df02ea073c36a86ad0d661c64345867b021a2b2c080802d012a0e4a016ce6b04a63472011c413081e11942128463035e0fdc011885b0786109c0168869012a1f52016c14b0af60282014c51b003e002410c819d0596004417d824300c6) (ReplayFast.packedGroup 6 0x77431e862b063a00ac0219110800f0a8c00a8baf000200145e890db17e230ec1e380170c1e001a017c01118d20132012c01f1e0d00561518001000a2fa45e282a521b63302002c083000a087c5494005810612b41508295038a00541098221000a05b400c8059006e269200ac083095a0a840b78025006612b4041816f0542009402e8015005e24742da405d84b2269202dcacf0ba20132019c26b0063269423785b4800b08840eb84ad05420a540188005011e00cc7df835905e901667a38ae30169012e05880ac8077002c01d40438022154a01dc009019e00ec0224041803e033a00dc4bd0022006a01dc19d009500a67f584c92015009e0fe800280370fd402640198016004400680138c5618f42a94011809a1394270800b0022004c49b8c2701fa074c21c80a680270844272804d00220f7c20780190a9e1544272804d00220f7c27084a5099a002c00985a5013e032400d85130596309c00e80850182149427884ff05fa3b4453f401b809a13940088439126d006624585130c220044026816909ca153c2a884e1094a002c0098317065a01642404017975e0f2c61640118442002c0088c2700810046108854f0aa2002c00980110e3e074c0c68193062a02ca008c50f0a26088427284e1001600442198439002e153c1088551087210cc28785030a26088402684e509c212940058013053a0c5c19681e8802f0c7418d8319000213cc18b801d002e0d441af801916ce3e7461140198aba4534061892f0282247a00bcbb902b63152008c2110a1e144c110804d09ca153c2a881fd00160044021801703e64114279826917c230a401d8c0e802f002c02685510a9e138427282210a26143c1088011002e140c25280130336104420985a5005210fc06481bb003100460fe801300220b5c0134011882610a421f826900220f4c0c583c71e62133404b801d00360bec14e8c2701f9006e1e3807f00362b1c560892f1576088c34e8741017e1c041b486d51dca334a00dc55500362ad455c846d0c32428a00dc1390bb211b455f883912522a7432181a30bfa017402d815f0f02037405f87011ed60d9c1b4801b067e0eb2014c1210051017e0fe80030409016e560811d1569015e3308f64809b013400a822509c2153c02d8844809b005400385510a9e129400580130422140c0cd85a5009a054c1fc4015801601ec00a8844809f1544252800b002603340c8808709d9005600384bd094a13b42de85c70aa2153c00580130222075400a856d009b12f402d812301d500fe10c8002807300f45004031800a336a017c4a9044212f47eb402b8162247200ac4910029009601284ad042600145498f3d00c22fdc1098216804b3fac01282e3060a008429e802f06962a4c2da4025854212b414a8005024d00764b7802513da00744f5802b13e2191c0d6839921621d24379803100ae2742018c01d13d600ac4f88647004a27b41cc90b10e921bcc02f806e804b00744f5802b13e2002c47e8069004a274403380310c8e024c0bd8fa6804b00e44f7802515a900e600e89eb0b5e002c47e804d009e00fc1658030805700744f5802b13a2013401c800b03fe23f201cc02b13a200744f5804d035a27b4328911b0e921bcc02b402b803a27ac02682d113de00744f5865500720f1c2f9837b0e821b643b782cb13be045c04d8143029244ac258802b0932156406d8102807300744f5806311fa01b40ff89d100720194037c2d113dd0196031806d003a27ac4f2837b0e921bcc3a0876f0caa23f401287e50c42039c4f389dd063a1404285809f02a607bc032406d803a01a602689ea80c700744f5804d003a27ac00589ed0ca242c43a486f3035a015c4e88945003a27ac00589ed0ca2009405d82af03d6277c07c90b280bf27b400e89eb09aa017c77c405784ea0c9a00ec05713ba01a447e826d003a279c21989e500c607844f7406980c627bc21989e5003a279c0f0800b00c601bc4f7406380ae018c47e800b017601a403682d113a101a60d5806311fa002c4f6801d13ce291c7c94063803a279c02b89dd023206a4051861500c627b40348b23073a1a02031c0630cbe00942a940638ba2015c30a82d113a2019c0018ce880af00744f3806300ae23f408c802516461a3c34987250dda0ddc4f680b915aa402c4f7908313c5018e02b88fd035600744f3811913a200c4591868f0d2a1a4c39286830dda0df419389e30c260fb48054057835600744f3800b13da015c4e8827502261bb434981191459015e0d5801d13ce046401282af03d607744ef859d20421b6c3968697213e04bc4f180631f2d007602b89ef080e007423488fc803b01cc4f6805713de101c0128ad7030a007438f89e280e7015c4f787e5004a101c2d1865f15ae05640c3808b00e6042c0ce812880df27b426a805f93da192c012806e80af015c012805f13da192c26a806f817609e413a88fd13a20abc0ee81eb1d96277a032c1891905017e00588fd00d2198402b80250aa6133401880650596277a02bc43713e2015c21989e480af193c0d583270dda1dbc012857b05ba07ec2668b4f13d9013e0d480690c9e2eb45aa40258042015c4f7804f004a27b4005853311fa278c052896f00d205da012c05713de135402780210a3e00944b7404f80ae27bc010851f009a013c4f589e30a6627b426a8433086e))) (q (q (ReplayFast.packedGroup 4 0xf403a83df003900ce70b800500a900be00f803b001a01ea014c9b505a22f8a00bc4a509da00442734013845a0e12000c03b123a00bc014800104d200bc24184791fe624740098021169e198402684bf002e1dfc17183e105da0f3462e402f805e00047f9891d1e96015c3aa8268805f3fcc010805a800300bc0008ff2805f24747f9850f00422b3c02b835900f60b4c0028d05061600ba000c02100b6002c48e8503094a00847a580011e8a12ec025877f05c6064c17689a2803b0144029801c805f3f145144007800e0e6c1ce8abc802701c4069400f91de045c84a8ddd001e0bec3a080f70db21dbc009402b855e00fc06740018002013a006c001001900960008046803b00040ef401780020642009d12b029209f42ba8012802b07f400180050415004e00282b2800f43e4495400180260004003835d1851004e319862b0c72004c00480148027001c2668012802b323404c4007802a005c5d38c99000e017c5f4906b04aa3292003c007002a005c8368c12802b001c18c831d180e020c7df40078452001c0008319000a017c1238015186e305c5e88b91005e128c38790e101021acc33d8fc702ae24f41ce8c28802b07cc18c831d049629bc00a82fd05fe00742218a7c802b0c7462d8025005e4442003c015000e005e041802503e6) (ReplayFast.packedGroup 3 0xe001801b0b69004e2378012800f001c00e4017800600c2008c02f17ed002e00585d1002d002e00f80110002002c0358ce8802f007c00b8011000216d2002c0052221003e2898000800b0084000800505a20e8a002c021005a000416580050056009c00780ab004200cc0fa81dd1fd60122013c027123d00ae84e8996804300840154033836207d2013c279150d0096000801d9c5600942e8801d002f12f400b401d803a16d2012ce2d003a269c673401d804e00cc70b801d1a7a0f1c1e78e2f0b92103c00e8d3d003e385c1e580351c51007600e80370a72009201bc003055638bc70b81fd007238a41e48032803b)) (q (ReplayFast.packedGroup 2 0xe001843700122b8c0209113019e3e740084003886e00040048ae300520032000c00b0006000400b400b8012000e00585130002198400180010919002e0058013001e0072009c009004a002e0058045010609a2005c00b010601140118015026d002e0418045094a002c009894a8007000c23781631495) (ReplayFast.packedGroup 0 0x6006400040038012000c01d8005000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23835 : (runProg 6 (evenMask 217) (s23835,get4 s23835 0) p23835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h76 h88 h90 h92 h100 h102 h104 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u32 Z1606 32)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u110 (R u102 Z1958 102) 110) 118)
  have u98 := (R u118 (R u110 (R u102 Z1967 102) 110) 118)
  have u70 := (R u118 (R u110 (R u102 Z1970 102) 110) 118)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s23835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4176,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,Z5124,Z973,Z973⟩,⟨Z2241,Z6282,Z2241,Z2241⟩,⟨(R u118 (R u110 Z3211 110) 118),(R Z7450 u98 98),(R u118 (R u110 Z3211 110) 118),(R u118 (R u110 Z3211 110) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z4490,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1259 u26 26),(R Z5345 u22 22),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2529 113),(R Z6568 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3394,(R (R Z7760 u44 44) u98 98),Z3394,Z3394⟩⟩,⟨⟨(R Z483 u26 26),Z4755,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1510,Z5700,Z1510,Z1510⟩,⟨(R u118 Z2781 118),(R (R Z6856 u101 101) u104 104),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3654⟩,⟨⟨(R u79 Z742 79),(R Z4932 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2002,Z6018,Z2002,Z2002⟩,⟨(R Z2990 u26 26),(R Z7188 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4256 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1011 92),Z5187,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨(R u110 Z2331 110),(R (R Z6364 u88 88) u98 98),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7532 u88 88) u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z300,Z4638,Z300,Z300⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5395 u22 22),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u49 Z2550 49),(R (R Z6634 u44 44) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R (R Z7802 u101 101) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z555 79),(R Z4787 u22 22),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),Z5834,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,⟨(R u63 Z2814 63),(R (R Z7000 u70 70) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3704⟩,⟨⟨(R u15 Z759 15),(R Z4963 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2054 u38 38),(R Z6078 u70 70),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z3049 127),(R Z7248 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3988 u22 22)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R Z4301 u22 22),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R u118 Z1109 118),Z5210,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u110 Z2393 110),(R Z6412 u98 98),(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨Z3264,(R Z7591 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z366,Z4682,Z366,Z366⟩,⟨(R u92 Z1369 92),(R Z5414 u22 22),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2632 113),Z6706,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3519⟩,⟨⟨Z643,Z4835,Z643,Z643⟩,⟨Z1783,Z5858,Z1783,Z1783⟩,⟨Z2855,(R (R Z7090 u44 44) u88 88),Z2855,Z2855⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5047 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2131,(R Z6150 u44 44),Z2131,Z2131⟩,⟨Z3109,Z7296,Z3109,Z3109⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4368,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1179 u88 88),Z5299,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2478 u46 46),(R Z6536 u98 98),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3298 127),(R (R Z7734 u98 98) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4720,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1470 u31 31),Z5504,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2680,(R Z6795 u88 88),Z2680,Z2680⟩,Z3595⟩,⟨⟨(R Z696 u46 46),Z4895,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u36 Z1834 36),Z5964,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2940 113),(R Z7146 u101 101),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3832⟩,⟨⟨Z934,(R Z5076 u22 22),Z934,Z934⟩,⟨Z2178,(R Z6206 u104 104),Z2178,Z2178⟩,⟨(R u127 Z3152 127),(R Z7361 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4188,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,Z5135,Z980,Z980⟩,⟨Z2280,(R Z6310 u98 98),Z2280,Z2280⟩,⟨(R u118 (R u110 Z3217 110) 118),(R (R Z7494 u88 88) u104 104),(R u118 (R u110 Z3217 110) 118),(R u118 (R u110 Z3217 110) 118)⟩⟩,⟨⟨(R u1 Z212 1),Z4502,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u90 Z1267 90),(R Z5350 u22 22),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2533 113),(R Z6583 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R Z7770 u101 101),Z3417,Z3417⟩⟩,⟨⟨(R u90 Z502 90),Z4763,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1532 90),Z5706,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u118 (R u102 Z2789 102) 118),(R (R Z6891 u70 70) u98 98),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,Z3668⟩,⟨⟨(R u79 Z746 79),(R (R Z4939 u22 22) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2027 u101 101) u104 104),(R Z6030 u70 70),(R (R Z2027 u101 101) u104 104),(R (R Z2027 u101 101) u104 104)⟩,⟨(R u90 Z2998 90),(R (R Z7208 u88 88) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3881⟩⟩,⟨⟨⟨Z35,(R Z4282 u22 22),Z35,Z35⟩,⟨Z1023,Z5192,Z1023,Z1023⟩,⟨(R u110 (R u102 Z2379 102) 110),(R (R Z6374 u88 88) u104 104),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u127 Z3251 127),(R (R Z7546 u88 88) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4648,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z5401 u22 22),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u113 Z2571 113),(R Z6654 u44 44),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3465,(R (R Z7824 u44 44) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z587 u44 44),(R Z4795 u22 22),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1659,Z5843,Z1659,Z1659⟩,⟨(R u63 Z2823 63),(R Z7024 u70 70),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3719⟩,⟨⟨(R u15 Z763 15),(R Z4998 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2105,(R Z6091 u70 70),Z2105,Z2105⟩,⟨(R u127 Z3061 127),(R Z7254 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4306 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,Z5221,Z1129,Z1129⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6431 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7688 u98 98),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z378,Z4694,Z378,Z378⟩,⟨Z1393,Z5435,Z1393,Z1393⟩,⟨(R u113 Z2636 113),(R (R Z6721 u70 70) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3545⟩,⟨⟨(R u79 Z648 79),Z4879,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1813 u100 100),Z5865,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2881 u54 54),(R Z7121 u104 104),(R Z2881 u54 54),(R Z2881 u54 54)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5051 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2144,Z6160,Z2144,Z2144⟩,⟨(R u92 Z3113 92),(R (R Z7310 u88 88) u98 98),(R u92 Z3113 92),(R u92 Z3113 92)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4442,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1188,Z5308,Z1188,Z1188⟩,⟨(R u110 Z2496 110),(R (R Z6542 u98 98) u104 104),(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3320,(R Z7740 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z441 65),Z4728,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1483,Z5595,Z1483,Z1483⟩,⟨Z2695,(R (R Z6801 u44 44) u88 88),Z2695,Z2695⟩,Z3614⟩,⟨⟨(R u110 Z716 110),Z4900,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z5990 u98 98),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u113 Z2952 113),(R Z7157 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3854⟩,⟨⟨Z940,(R Z5083 u22 22),Z940,Z940⟩,⟨(R Z2211 u44 44),Z6222,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3163 127),Z7387,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4202,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,Z5174,Z989,Z989⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6330 u44 44),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u118 (R u110 Z3223 110) 118),(R Z7519 u88 88),(R u118 (R u110 Z3223 110) 118),(R u118 (R u110 Z3223 110) 118)⟩⟩,⟨⟨(R (R Z244 u70 70) u101 101),Z4622,(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨Z1287,(R Z5359 u22 22),Z1287,Z1287⟩,⟨(R u113 Z2537 113),Z6599,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3433,(R Z7781 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z512,Z4769,Z512,Z512⟩,⟨(R u90 Z1543 90),Z5822,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u118 Z2794 118),(R (R Z6948 u70 70) u88 88),(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3683⟩,⟨⟨(R u79 Z750 79),(R (R Z4946 u22 22) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z2037 36),(R (R Z6046 u70 70) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u90 Z3007 90),(R Z7214 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3902⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4290 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1052,(R Z5200 u22 22),Z1052,Z1052⟩,⟨(R u110 Z2384 110),(R (R Z6382 u44 44) u88 88),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3255 127),(R Z7554 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4660,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1334 90),(R Z5405 u22 22),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2595 49),Z6664,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3493,(R Z7836 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4800,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5849,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2837 127),Z7047,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩,⟨⟨(R u15 Z767 15),(R Z5031 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2110,(R Z6130 u98 98),Z2110,Z2110⟩,⟨(R Z3092 u44 44),(R Z7272 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4322,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1142,Z5255,Z1142,Z1142⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6496 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),(R Z7698 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z4702,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5453,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u36 Z2657 36),(R Z6754 u98 98),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3559⟩,⟨⟨(R u79 Z659 79),Z4884,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1819 36),Z5870,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u118 Z2896 118),(R (R Z7130 u98 98) u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3794⟩,⟨⟨(R Z887 u22 22),(R Z5057 u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6178 u88 88),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u92 Z3117 92),(R Z7319 u88 88),(R u92 Z3117 92),(R u92 Z3117 92)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨Z179,Z4456,Z179,Z179⟩,⟨Z1192,(R Z5319 u22 22),Z1192,Z1192⟩,⟨(R u49 Z2511 49),(R Z6548 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R (R Z7747 u98 98) u101 101),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z450 65),(R Z4736 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,Z5647,Z1494,Z1494⟩,⟨(R Z2699 u100 100),Z6836,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3618⟩,⟨⟨(R u15 Z728 15),(R Z4906 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),Z5995,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2958 113),(R Z7166 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3861⟩,⟨⟨Z961,(R Z5087 u22 22),Z961,Z961⟩,⟨Z2223,(R Z6254 u98 98),Z2223,Z2223⟩,⟨Z3175,(R (R Z7401 u88 88) u98 98),Z3175,Z3175⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4238,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1004 92),Z5183,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R Z2318 u46 46),(R Z6359 u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3237 63),(R (R Z7525 u88 88) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4630,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5390 u22 22),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u49 Z2543 49),(R Z6618 u101 101),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3439,(R Z7790 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z519 15),Z4781,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5830,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u102 Z2798 102) 118),(R (R Z6961 u70 70) u98 98),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,Z3697⟩,⟨⟨(R u79 Z754 79),(R (R Z4950 u22 22) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z2047 36),(R (R Z6063 u70 70) u98 98),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3024 63),(R Z7241 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3946⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4297 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1071,(R Z5205 u22 22),Z1071,Z1071⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z6391 u88 88),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u127 Z3259 127),(R Z7565 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4672,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1356,(R Z5410 u22 22),Z1356,Z1356⟩,⟨(R u113 Z2621 113),(R Z6680 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3500⟩,⟨⟨(R u15 Z622 15),Z4810,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,Z5854,Z1765,Z1765⟩,⟨(R u127 Z2847 127),Z7067,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3741⟩,⟨⟨(R u79 Z793 79),(R Z5037 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2121,(R Z6142 u104 104),Z2121,Z2121⟩,⟨(R (R Z3097 u28 28) u44 44),Z7280,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4360,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5291,Z1167,Z1167⟩,⟨Z2454,(R Z6514 u44 44),Z2454,Z2454⟩,⟨(R u127 Z3292 127),(R Z7715 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4710,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1457,Z5493,Z1457,Z1457⟩,⟨(R u36 Z2666 36),(R Z6772 u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3575⟩,⟨⟨Z677,Z4889,Z677,Z677⟩,⟨(R u36 Z1825 36),(R Z5935 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2921 49),(R Z7138 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3828⟩,⟨⟨(R u90 Z904 90),Z5070,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u110 Z2168 110),(R Z6196 u98 98),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u63 Z3127 63),(R Z7346 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4482,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u32 Z1202 32),(R Z5324 u22 22),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u113 Z2525 113),(R Z6559 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3376,(R (R Z7753 u98 98) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z460,(R Z4748 u76 76),Z460,Z460⟩,⟨Z1499,Z5689,Z1499,Z1499⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6845 u98 98),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3637⟩,⟨⟨(R u15 Z734 15),(R Z4918 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1989,Z6007,Z1989,Z1989⟩,⟨Z2976,(R Z7178 u98 98),Z2976,Z2976⟩,Z3868⟩,⟨⟨Z967,Z5099,Z967,Z967⟩,⟨Z2236,(R Z6266 u104 104),Z2236,Z2236⟩,⟨(R Z3199 u54 54),Z7412,(R Z3199 u54 54),(R Z3199 u54 54)⟩,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4178,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z974,Z5126,Z974,Z974⟩,⟨Z2269,Z6284,Z2269,Z2269⟩,⟨(R u118 Z3212 118),(R (R Z7469 u44 44) u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u1 Z201 1),Z4494,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1260 u26 26),(R Z5346 u22 22),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2530 113),(R Z6574 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R (R Z7762 u44 44) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R Z484 u26 26),Z4756,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u32 Z1516 32),Z5702,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u118 (R u102 Z2782 102) 118),(R (R Z6864 u44 44) u104 104),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,Z3656⟩,⟨⟨(R u79 Z743 79),(R Z4933 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2022,Z6019,Z2022,Z2022⟩,⟨(R Z2991 u26 26),(R Z7202 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4262 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1012,Z5189,Z1012,Z1012⟩,⟨(R Z2347 u101 101),(R Z6366 u88 88),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R u127 Z3248 127),(R (R Z7534 u44 44) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4640,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5396 u22 22),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u49 Z2551 49),(R (R Z6636 u44 44) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R Z7805 u101 101),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z556 79),(R Z4791 u22 22),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),Z5835,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u63 Z2815 63),(R (R Z7016 u70 70) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3713⟩,⟨⟨(R u15 Z760 15),(R Z4964 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2083,(R (R Z6082 u44 44) u70 70),Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R (R Z7250 u98 98) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3992⟩⟩,⟨⟨⟨Z88,(R Z4302 u22 22),Z88,Z88⟩,⟨(R u118 Z1111 118),Z5215,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6416,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u63 Z3265 63),(R Z7615 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z369,Z4684,Z369,Z369⟩,⟨(R u92 Z1371 92),(R Z5415 u22 22),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u113 Z2633 113),Z6707,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3522⟩,⟨⟨(R u79 Z645 79),Z4845,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,Z5859,Z1808,Z1808⟩,⟨Z2859,(R Z7092 u88 88),Z2859,Z2859⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5048 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2134,(R Z6151 u44 44),Z2134,Z2134⟩,⟨(R u92 Z3110 92),(R Z7297 u98 98),(R u92 Z3110 92),(R u92 Z3110 92)⟩,Z4046⟩⟩,⟨⟨⟨Z141,Z4422,Z141,Z141⟩,⟨(R Z1180 u88 88),Z5302,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2479 u44 44),(R (R Z6538 u98 98) u101 101),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3316 u96 96),(R Z7735 u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u1 Z426 1),Z4722,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1471 u31 31),Z5505,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2684,(R (R Z6796 u88 88) u98 98),Z2684,Z2684⟩,Z3596⟩,⟨⟨(R Z697 u46 46),Z4896,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u36 Z1837 36),Z5966,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2943 113),(R Z7152 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3842⟩,⟨⟨Z935,(R Z5080 u22 22),Z935,Z935⟩,⟨(R u110 Z2181 110),(R Z6208 u104 104),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3153 127),Z7367,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4190 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,Z5136,Z982,Z982⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6312 u98 98),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u118 Z3218 118),(R (R Z7496 u44 44) u88 88),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u1 Z213 1),Z4504,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1268 90),(R Z5351 u22 22),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2534 113),(R Z6584 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z7775 u101 101),Z3418,Z3418⟩⟩,⟨⟨(R u90 Z504 90),Z4764,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1533 90),Z5707,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u118 Z2790 118),(R (R Z6894 u70 70) u104 104),(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3670⟩,⟨⟨(R u79 Z747 79),(R (R Z4940 u22 22) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2028 u104 104),(R Z6032 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z3001 90),(R Z7209 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4284 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R Z5193 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u110 Z2381 110),(R (R Z6375 u88 88) u104 104),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u127 Z3252 127),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4652,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5402 u22 22),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6655 u44 44),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3467,(R (R Z7826 u44 44) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4796 u22 22),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5844,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2824 63),(R Z7039 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3721⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4999 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2107,(R Z6092 u70 70),Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z7256 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4308 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1130,Z5244,Z1130,Z1130⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6439,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7690 u98 98) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4696,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5439,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2645,(R (R Z6724 u70 70) u104 104),Z2645,Z2645⟩,Z3547⟩,⟨⟨(R u79 Z656 79),Z4880,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1814 u100 100),Z5866,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2883 u54 54),Z7125,(R Z2883 u54 54),(R Z2883 u54 54)⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5053 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2145,Z6166,Z2145,Z2145⟩,⟨Z3114,(R (R Z7313 u88 88) u104 104),Z3114,Z3114⟩,(R (R Z4058 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4444,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1189,Z5311,Z1189,Z1189⟩,⟨(R Z2505 u104 104),(R (R Z6544 u98 98) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3321,(R (R (R Z7741 u98 98) u101 101) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z446 65),Z4730,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,Z5597,Z1490,Z1490⟩,⟨(R Z2696 u100 100),(R Z6803 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3615⟩,⟨⟨(R Z718 u70 70),Z4901,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1885,(R Z5991 u98 98),Z1885,Z1885⟩,⟨(R u113 Z2953 113),(R Z7158 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3858⟩,⟨⟨Z948,(R Z5084 u22 22),Z948,Z948⟩,⟨(R Z2212 u44 44),Z6224,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3164 127),(R Z7389 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4206,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z998 92),Z5175,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6338,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u63 Z3233 63),(R (R Z7522 u88 88) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z249,Z4624,Z249,Z249⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z5360 u22 22),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u113 Z2538 113),Z6600,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,(R Z7782 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z513 15),Z4772,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1544 90),Z5823,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u118 (R u102 Z2795 102) 118),(R (R (R Z6949 u70 70) u88 88) u98 98),(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,Z3684⟩,⟨⟨(R u79 Z751 79),(R (R Z4947 u22 22) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2038,(R Z6050 u70 70),Z2038,Z2038⟩,⟨(R u90 Z3010 90),(R Z7217 u98 98),(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R Z3911 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4292 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1057,(R Z5201 u22 22),Z1057,Z1057⟩,⟨(R u110 (R u102 Z2385 102) 110),(R (R Z6383 u44 44) u88 88),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u127 Z3256 127),(R Z7556 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4662,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1339 90),(R Z5406 u22 22),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u49 Z2597 49),Z6670,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,Z7841,Z3495,Z3495⟩⟩,⟨⟨Z618,Z4801,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5850,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2840 127),(R Z7054 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5032 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2112,(R Z6131 u98 98),Z2112,Z2112⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7273 u44 44) u104 104),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4344,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z5257,Z1148,Z1148⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6500,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7702,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4704,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R u92 (R Z1445 u76 76) 92) u96 96),Z5485,(R (R u92 (R Z1445 u76 76) 92) u96 96),(R (R u92 (R Z1445 u76 76) 92) u96 96)⟩,⟨(R u36 Z2661 36),(R Z6757 u104 104),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3560⟩,⟨⟨(R u79 Z660 79),Z4885,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1821 36),Z5871,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7131 u98 98),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3823⟩,⟨⟨(R Z888 u26 26),Z5058,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u110 Z2163 110),(R Z6180 u88 88),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3118,Z7321,Z3118,Z3118⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4458,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u32 Z1199 32),(R Z5320 u22 22),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u49 Z2514 49),(R (R Z6551 u44 44) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R (R Z7748 u98 98) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z452 65),(R Z4744 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,Z5650,Z1495,Z1495⟩,⟨Z2700,(R Z6839 u98 98),Z2700,Z2700⟩,Z3619⟩,⟨⟨(R u15 Z730 15),(R Z4909 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1977,Z5996,Z1977,Z1977⟩,⟨Z2961,Z7171,Z2961,Z2961⟩,Z3863⟩,⟨⟨Z964,Z5090,Z964,Z964⟩,⟨Z2224,(R Z6256 u98 98),Z2224,Z2224⟩,⟨Z3177,(R (R Z7404 u88 88) u104 104),Z3177,Z3177⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4242,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1005 92),Z5184,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R Z2319 u46 46),(R Z6360 u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3239 63),(R (R (R Z7526 u44 44) u88 88) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4632,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1321 90),(R Z5392 u22 22),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2544 49),(R Z6619 u101 101),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3445,Z7795,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z531 15),Z4783,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5831,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u102 Z2799 102) 118),(R (R Z6985 u70 70) u104 104),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3699⟩,⟨⟨(R u79 Z755 79),(R (R Z4951 u22 22) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z2048 36),(R (R Z6064 u70 70) u98 98),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3025 63),(R Z7243 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4298 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1072,(R Z5206 u22 22),Z1072,Z1072⟩,⟨(R u110 Z2390 110),(R Z6398 u88 88),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3260 127),(R Z7581 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z349,Z4676,Z349,Z349⟩,⟨Z1361,(R Z5411 u22 22),Z1361,Z1361⟩,⟨(R u113 Z2622 113),(R Z6686 u44 44),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3503⟩,⟨⟨(R u15 Z632 15),Z4811,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u36 Z1770 36),Z5855,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2849 127),(R (R Z7085 u88 88) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3756⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5039 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2122,(R Z6144 u104 104),Z2122,Z2122⟩,⟨(R u92 Z3101 92),(R Z7284 u44 44),(R u92 Z3101 92),(R u92 Z3101 92)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4362,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,Z5294,Z1168,Z1168⟩,⟨(R (R Z2475 u44 44) u46 46),Z6522,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u127 Z3293 127),(R Z7717 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4712,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1464,Z5499,Z1464,Z1464⟩,⟨(R u36 Z2667 36),Z6776,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3578⟩,⟨⟨Z688,Z4890,Z688,Z688⟩,⟨(R u36 Z1828 36),(R Z5956 u70 70),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2926 49),Z7139,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3829⟩,⟨⟨Z913,Z5072,Z913,Z913⟩,⟨(R u110 Z2169 110),Z6198,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u63 Z3128 63),Z7352,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4484,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1205 u22 22),(R Z5325 u22 22),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u113 Z2526 113),(R Z6560 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R (R Z7754 u44 44) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z463,Z4751,Z463,Z463⟩,⟨Z1500,Z5692,Z1500,Z1500⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6849 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3639⟩,⟨⟨(R u15 Z735 15),(R Z4920 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1993,Z6008,Z1993,Z1993⟩,⟨Z2977,(R Z7181 u104 104),Z2977,Z2977⟩,Z3873⟩,⟨⟨Z969,Z5100,Z969,Z969⟩,⟨Z2237,(R Z6268 u104 104),Z2237,Z2237⟩,⟨(R Z3200 u46 46),(R Z7437 u104 104),(R Z3200 u46 46),(R Z3200 u46 46)⟩,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4184,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,Z5131,Z976,Z976⟩,⟨Z2271,Z6292,Z2271,Z2271⟩,⟨(R u118 Z3214 118),(R Z7490 u88 88),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u1 Z206 1),Z4498,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1262 90),(R Z5348 u22 22),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2531 113),(R Z6576 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z7767 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u90 Z491 90),Z4760,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5704,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z6866 u104 104),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3661⟩,⟨⟨(R u79 Z744 79),(R Z4934 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2024 u101 101) u104 104),Z6027,(R (R Z2024 u101 101) u104 104),(R (R Z2024 u101 101) u104 104)⟩,⟨Z2994,(R Z7204 u88 88),Z2994,Z2994⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4264 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1016 92),Z5190,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z6368 u88 88),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3249 127),(R Z7536 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4644,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5399 u22 22),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6642 u104 104),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3460,(R Z7820 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z557 79),(R Z4792 u22 22),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5838,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u63 Z2820 63),(R (R (R Z7017 u44 44) u70 70) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3716⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4988 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2084,(R (R Z6083 u44 44) u70 70),Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R Z7251 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4303 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u118 Z1120 118),Z5218,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u110 Z2397 110),(R Z6424 u104 104),(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u63 Z3266 63),(R Z7617 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z372,Z4690,Z372,Z372⟩,⟨(R u92 Z1375 92),(R Z5416 u22 22),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2634 113),Z6708,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3524⟩,⟨⟨(R u79 Z646 79),Z4846,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,Z5863,Z1809,Z1809⟩,⟨Z2878,(R Z7094 u88 88),Z2878,Z2878⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5049 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2135,Z6158,Z2135,Z2135⟩,⟨Z3111,(R Z7307 u88 88),Z3111,Z3111⟩,Z4048⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4438,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1181,Z5303,Z1181,Z1181⟩,⟨(R u110 Z2492 110),(R (R Z6539 u98 98) u101 101),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3317,(R (R Z7736 u44 44) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z434 65),Z4724,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1478,Z5506,Z1478,Z1478⟩,⟨Z2691,(R Z6797 u88 88),Z2691,Z2691⟩,Z3602⟩,⟨⟨(R u110 Z704 110),Z4897,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R (R u36 Z1840 36) u44 44),Z5968,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2946 113),(R (R Z7153 u44 44) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3847⟩,⟨⟨Z938,(R Z5081 u22 22),Z938,Z938⟩,⟨(R Z2186 u98 98),Z6212,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u127 Z3154 127),(R (R Z7378 u44 44) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4126 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4192 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z983,Z5167,Z983,Z983⟩,⟨(R Z2291 u76 76),(R Z6320 u101 101),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u118 (R u110 Z3220 110) 118),(R (R Z7512 u88 88) u98 98),(R u118 (R u110 Z3220 110) 118),(R u118 (R u110 Z3220 110) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4510,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1271 90),(R Z5355 u22 22),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2535 113),Z6590,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,(R (R Z7777 u44 44) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u90 Z505 90),Z4765,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1534,Z5818,Z1534,Z1534⟩,⟨(R u118 (R u102 Z2791 102) 118),(R (R Z6903 u70 70) u88 88),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,Z3680⟩,⟨⟨(R u79 Z748 79),(R (R Z4944 u22 22) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z2035 36),(R Z6034 u70 70),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u90 Z3004 90),(R (R Z7210 u44 44) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4286 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1048 u22 22),(R Z5195 u22 22),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z6378 u88 88),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3253 127),(R (R Z7549 u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4656,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1331 90),(R Z5403 u22 22),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6656 u44 44),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3488,(R Z7831 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4797 u22 22),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5845,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),(R Z7043 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3722⟩,⟨⟨(R u15 Z765 15),(R Z5001 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2108,(R Z6098 u70 70),Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R Z7258 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4310 u22 22),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1135,Z5246,Z1135,Z1135⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6440,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7692 u44 44) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4698,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5440,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2647,Z6748,Z2647,Z2647⟩,Z3553⟩,⟨⟨(R u79 Z657 79),Z4881,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1815 u100 100),Z5867,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2884,(R Z7128 u98 98),Z2884,Z2884⟩,Z3773⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5054 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2146,Z6167,Z2146,Z2146⟩,⟨(R u92 Z3115 92),(R (R Z7315 u44 44) u88 88),(R u92 Z3115 92),(R u92 Z3115 92)⟩,(R (R Z4060 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4452,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u32 Z1190 32),(R Z5314 u22 22),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u49 Z2509 49),(R Z6546 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R (R Z7742 u98 98) u101 101),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z447 65),Z4732,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,Z5635,Z1491,Z1491⟩,⟨(R Z2697 u100 100),(R Z6829 u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3616⟩,⟨⟨(R u15 Z726 15),Z4902,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),(R Z5992 u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2955 113),Z7160,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3859⟩,⟨⟨Z949,(R Z5085 u22 22),Z949,Z949⟩,⟨(R Z2214 u44 44),Z6231,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3165 127),(R Z7398 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4230,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z5177,Z999,Z999⟩,⟨Z2312,(R Z6352 u88 88),Z2312,Z2312⟩,⟨(R u63 Z3234 63),(R (R (R Z7523 u88 88) u98 98) u101 101),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z258,Z4626,Z258,Z258⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z5361 u22 22),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u113 Z2540 113),(R (R Z6610 u44 44) u101 101),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3436,Z7786,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z517 15),Z4777,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1545 90),Z5824,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R (R (R Z6954 u44 44) u70 70) u88 88),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3686⟩,⟨⟨(R u79 Z752 79),(R (R Z4948 u22 22) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2039,(R Z6058 u70 70),Z2039,Z2039⟩,⟨Z3012,Z7224,Z3012,Z3012⟩,Z3922⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4294 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R Z5202 u22 22),Z1058,Z1058⟩,⟨(R u110 Z2386 110),(R (R Z6384 u44 44) u88 88),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u127 Z3257 127),(R (R Z7558 u44 44) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4664,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R Z5408 u22 22),Z1341,Z1341⟩,⟨(R u49 Z2598 49),Z6671,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,(R Z7847 u44 44),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z619 15),Z4806,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u36 Z1727 36),Z5851,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u127 Z2841 127),(R Z7058 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3737⟩,⟨⟨(R u79 Z786 79),(R Z5033 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2113,(R Z6132 u98 98),Z2113,Z2113⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7275 u104 104),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4356,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1153 u31 31),Z5288,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6506 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7705 u101 101) u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z4706,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1447,Z5491,Z1447,Z1447⟩,⟨(R u36 Z2664 36),Z6761,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3561⟩,⟨⟨Z669,Z4886,Z669,Z669⟩,⟨(R u36 Z1822 36),Z5872,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2912,(R (R Z7132 u44 44) u98 98),Z2912,Z2912⟩,Z3826⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5061,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2165,(R Z6194 u98 98),Z2165,Z2165⟩,⟨Z3124,(R Z7343 u98 98),Z3124,Z3124⟩,(R Z4094 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4466,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u32 Z1200 32),(R Z5321 u22 22),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u49 Z2515 49),(R (R Z6552 u44 44) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R (R (R Z7749 u44 44) u98 98) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z455,(R Z4746 u76 76),Z455,Z455⟩,⟨Z1496,Z5651,Z1496,Z1496⟩,⟨(R u49 Z2717 49),(R (R Z6841 u98 98) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3620⟩,⟨⟨(R u15 Z731 15),(R Z4914 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1978,(R Z6002 u104 104),Z1978,Z1978⟩,⟨Z2965,(R Z7174 u88 88),Z2965,Z2965⟩,Z3864⟩,⟨⟨Z965,Z5095,Z965,Z965⟩,⟨Z2229,Z6258,Z2229,Z2229⟩,⟨Z3184,(R (R Z7406 u44 44) u88 88),Z3184,Z3184⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4250,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,Z5185,Z1006,Z1006⟩,⟨(R u110 Z2327 110),(R (R Z6362 u88 88) u98 98),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3241 63),(R (R Z7528 u88 88) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4634,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1322 90),(R Z5393 u22 22),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2545 49),(R Z6630 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R (R Z7797 u101 101) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z550 79),(R Z4784 u22 22),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5832,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 Z2801 118),(R (R (R Z6994 u70 70) u98 98) u104 104),(R u118 Z2801 118),(R u118 Z2801 118)⟩,Z3701⟩,⟨⟨(R u79 Z757 79),(R Z4953 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z2049 36),(R Z6068 u70 70),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3037 63),Z7245,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4299 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1074,(R Z5207 u22 22),Z1074,Z1074⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z6410 u98 98),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u127 Z3261 127),(R (R Z7589 u98 98) u101 101),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z353,Z4678,Z353,Z353⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5412 u22 22),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u113 Z2623 113),(R Z6687 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3505⟩,⟨⟨(R u15 Z633 15),Z4812,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u36 Z1771 36),Z5856,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u127 Z2850 127),(R (R Z7088 u88 88) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5042 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2125,Z6146,Z2125,Z2125⟩,⟨(R u92 Z3106 92),Z7291,(R u92 Z3106 92),(R u92 Z3106 92)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4364,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1176 u88 88),Z5295,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z6534 u98 98),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u127 Z3295 127),Z7731,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4716,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1465,Z5502,Z1465,Z1465⟩,⟨Z2669,(R Z6779 u88 88),Z2669,Z2669⟩,Z3579⟩,⟨⟨(R Z694 u46 46),Z4891,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u36 Z1830 36),Z5960,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2930 49),Z7142,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3830⟩,⟨⟨Z917,(R Z5073 u22 22),Z917,Z917⟩,⟨(R u110 Z2174 110),Z6200,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u63 Z3140 63),(R Z7356 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4486,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1235,(R Z5326 u22 22),Z1235,Z1235⟩,⟨(R u113 Z2527 113),(R Z6566 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R Z7756 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z472,(R Z4752 u22 22),Z472,Z472⟩,⟨(R u32 Z1503 32),Z5694,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6851 u44 44),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3641⟩,⟨⟨(R u15 Z737 15),(R (R Z4921 u22 22) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1999,(R Z6011 u44 44),Z1999,Z1999⟩,⟨(R Z2987 u26 26),(R Z7183 u44 44),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3874⟩,⟨⟨Z970,Z5101,Z970,Z970⟩,⟨Z2238,Z6272,Z2238,Z2238⟩,⟨(R (R Z3201 u46 46) u54 54),(R Z7444 u98 98),(R (R Z3201 u46 46) u54 54),(R (R Z3201 u46 46) u54 54)⟩,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4186,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z977,Z5134,Z977,Z977⟩,⟨Z2274,(R Z6294 u88 88),Z2274,Z2274⟩,⟨(R u110 Z3215 110),(R (R Z7491 u88 88) u98 98),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u1 Z207 1),Z4500,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1265 90),(R Z5349 u22 22),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2532 113),Z6580,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,(R (R Z7769 u101 101) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u90 Z495 90),Z4761,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1531 90),Z5705,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u118 Z2788 118),(R Z6875 u44 44),(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3665⟩,⟨⟨(R u79 Z745 79),(R (R Z4937 u22 22) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2025 u101 101) u104 104),Z6028,(R (R Z2025 u101 101) u104 104),(R (R Z2025 u101 101) u104 104)⟩,⟨(R u90 Z2995 90),(R (R Z7205 u88 88) u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4266 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1019 u88 88),Z5191,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u110 Z2377 110),(R (R Z6372 u88 88) u101 101),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3250 127),(R (R (R Z7541 u44 44) u88 88) u101 101),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4646,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z5400 u22 22),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u113 Z2569 113),(R Z6652 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3463,(R Z7822 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R Z586 u28 28),(R Z4793 u22 22),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),Z5839,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u63 Z2821 63),(R (R Z7019 u70 70) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3718⟩,⟨⟨(R u15 Z762 15),(R Z4994 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2104,(R Z6090 u70 70),Z2104,Z2104⟩,⟨(R u127 Z3057 127),(R (R Z7252 u44 44) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4304 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1123 u70 70) u88 88),Z5219,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2401,(R Z6430 u44 44),Z2401,Z2401⟩,⟨(R u63 Z3267 63),Z7631,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z375,Z4692,Z375,Z375⟩,⟨(R u92 Z1376 92),(R Z5417 u22 22),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2635 113),(R Z6720 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3536⟩,⟨⟨(R u79 Z647 79),Z4878,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1812 u100 100),Z5864,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2880 u54 54),(R Z7097 u98 98),(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5050 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2136,Z6159,Z2136,Z2136⟩,⟨(R u92 Z3112 92),(R Z7309 u88 88),(R u92 Z3112 92),(R u92 Z3112 92)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨Z158,Z4440,Z158,Z158⟩,⟨(R u32 Z1187 32),Z5307,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u110 Z2493 110),(R (R Z6540 u98 98) u101 101),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3319,(R Z7738 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z437 65),Z4726,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1482,Z5507,Z1482,Z1482⟩,⟨(R Z2694 u100 100),(R (R Z6799 u88 88) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3613⟩,⟨⟨(R u110 Z710 110),Z4898,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5974 u88 88),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2947 113),(R Z7155 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3848⟩,⟨⟨Z939,(R Z5082 u22 22),Z939,Z939⟩,⟨Z2189,(R Z6214 u44 44),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R Z7380 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4128 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4194,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,Z5168,Z986,Z986⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6322 u104 104),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u110 Z3222 110),(R (R Z7515 u88 88) u104 104),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u65 Z237 65),Z4512,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1274,(R Z5356 u22 22),Z1274,Z1274⟩,⟨(R u113 Z2536 113),Z6591,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3432,(R Z7779 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R Z507 u76 76),(R Z4768 u22 22),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1535,Z5819,Z1535,Z1535⟩,⟨(R u118 (R u102 Z2793 102) 118),(R (R Z6910 u70 70) u104 104),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,Z3682⟩,⟨⟨(R u79 Z749 79),(R (R Z4945 u22 22) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z2036 36),(R Z6040 u70 70),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u90 Z3006 90),(R Z7212 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4288 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R Z5196 u22 22),Z1051,Z1051⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z6380 u88 88),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3254 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4658,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1333 90),(R Z5404 u22 22),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2594,Z6663,Z2594,Z2594⟩,⟨Z3491,(R Z7834 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4798 u22 22),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5847,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2834 127),(R Z7046 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3724⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5029 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2109,(R Z6114 u88 88),Z2109,Z2109⟩,⟨Z3071,Z7262,Z3071,Z3071⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4312 u22 22),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1141,Z5251,Z1141,Z1141⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6494 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7694 u98 98),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z4700,(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u92 Z1429 92),Z5441,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u36 Z2655 36),(R Z6750 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3555⟩,⟨⟨(R u79 Z658 79),Z4882,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,Z5869,Z1817,Z1817⟩,⟨(R u118 Z2886 118),(R (R Z7129 u98 98) u101 101),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3774⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5055 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2156,Z6172,Z2156,Z2156⟩,⟨(R u92 Z3116 92),(R Z7317 u88 88),(R u92 Z3116 92),(R u92 Z3116 92)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨Z173,Z4454,Z173,Z173⟩,⟨(R u32 Z1191 32),(R Z5315 u22 22),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u49 Z2510 49),(R Z6547 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R (R Z7745 u98 98) u101 101),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4735 u22 22) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1493,Z5643,Z1493,Z1493⟩,⟨(R Z2698 u100 100),(R Z6832 u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3617⟩,⟨⟨(R u15 Z727 15),(R (R Z4905 u22 22) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),Z5994,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2956 113),(R Z7164 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3860⟩,⟨⟨Z950,(R Z5086 u22 22),Z950,Z950⟩,⟨Z2217,Z6244,Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R Z7400 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4234,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1000,Z5178,Z1000,Z1000⟩,⟨(R Z2316 u46 46),(R Z6358 u88 88),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3235 63),(R (R (R Z7524 u88 88) u98 98) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4628,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z5362 u22 22),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2541,(R (R Z6611 u44 44) u101 101),Z2541,Z2541⟩,⟨Z3437,(R Z7788 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z518 15),Z4780,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1550 u96 96),Z5828,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u118 Z2797 118),(R (R Z6956 u70 70) u88 88),(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3690⟩,⟨⟨(R u79 Z753 79),(R (R Z4949 u22 22) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2040,(R (R Z6062 u70 70) u98 98),Z2040,Z2040⟩,⟨Z3018,(R Z7238 u98 98),Z3018,Z3018⟩,Z3927⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4296 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1063,(R Z5204 u22 22),Z1063,Z1063⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z6390 u88 88),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u127 Z3258 127),(R (R Z7560 u44 44) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4668,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1355,(R Z5409 u22 22),Z1355,Z1355⟩,⟨(R u49 Z2610 49),(R Z6679 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3498⟩,⟨⟨(R u15 Z621 15),Z4809,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1737 u38 38),Z5853,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2846 127),Z7062,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3739⟩,⟨⟨(R u79 Z788 79),(R Z5035 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2115,Z6136,Z2115,Z2115⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7277 u104 104),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4358,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1154 u31 31),Z5289,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6508 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7713 u44 44) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z406,Z4708,Z406,Z406⟩,⟨Z1452,Z5492,Z1452,Z1452⟩,⟨Z2665,(R Z6765 u88 88),Z2665,Z2665⟩,Z3572⟩,⟨⟨Z671,Z4888,Z671,Z671⟩,⟨(R u36 Z1824 36),(R Z5915 u98 98),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2920 49),(R Z7134 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3827⟩,⟨⟨(R u90 Z901 90),Z5066,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2166,(R Z6195 u98 98),Z2166,Z2166⟩,⟨(R u63 Z3126 63),(R Z7345 u101 101),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4468,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1201,(R Z5323 u22 22),Z1201,Z1201⟩,⟨(R u49 Z2524 49),(R Z6558 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R (R Z7751 u98 98) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z459,(R Z4747 u76 76),Z459,Z459⟩,⟨Z1497,Z5683,Z1497,Z1497⟩,⟨(R u49 Z2719 49),(R (R Z6843 u44 44) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3632⟩,⟨⟨(R u15 Z732 15),(R Z4917 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1980,(R Z6004 u104 104),Z1980,Z1980⟩,⟨Z2966,Z7177,Z2966,Z2966⟩,Z3866⟩,⟨⟨Z966,Z5098,Z966,Z966⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,⟨(R (R Z3198 u46 46) u54 54),(R Z7408 u88 88),(R (R Z3198 u46 46) u54 54),(R (R Z3198 u46 46) u54 54)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4254 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1010 92),Z5186,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨(R u110 Z2328 110),(R (R Z6363 u88 88) u98 98),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3242 63),(R (R Z7530 u88 88) u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4636,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1324 90),(R Z5394 u22 22),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2549 49),(R Z6632 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,(R (R Z7800 u101 101) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z551 79),(R Z4786 u22 22),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),Z5833,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨Z2806,(R (R (R Z6996 u44 44) u70 70) u98 98),Z2806,Z2806⟩,Z3703⟩,⟨⟨Z758,(R Z4962 u76 76),Z758,Z758⟩,⟨Z2050,(R (R Z6074 u70 70) u104 104),Z2050,Z2050⟩,⟨(R u127 Z3045 127),Z7247,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z3986 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4300 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1075,Z5209,Z1075,Z1075⟩,⟨(R u110 (R u102 Z2392 102) 110),(R Z6411 u98 98),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u127 Z3263 127),(R (R Z7590 u98 98) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z365,Z4680,Z365,Z365⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5413 u22 22),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u113 Z2624 113),(R Z6688 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3517⟩,⟨⟨(R u15 Z634 15),Z4834,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1772 36),Z5857,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u127 Z2852 127),(R Z7089 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2130,Z6147,Z2130,Z2130⟩,⟨(R u92 Z3107 92),(R Z7293 u88 88),(R u92 Z3107 92),(R u92 Z3107 92)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4366,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1177 u88 88),Z5297,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6535 u98 98),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3296 127),(R (R Z7733 u98 98) u101 101),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4718,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1466,Z5503,Z1466,Z1466⟩,⟨Z2678,(R Z6793 u88 88),Z2678,Z2678⟩,Z3589⟩,⟨⟨(R Z695 u46 46),Z4894,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u36 Z1831 36),Z5962,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2932 49),Z7144,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3831⟩,⟨⟨Z922,(R Z5075 u22 22),Z922,Z922⟩,⟨(R u110 Z2175 110),(R Z6204 u101 101),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u127 Z3151 127),(R Z7359 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨Z194,Z4488,Z194,Z194⟩,⟨Z1247,(R Z5340 u22 22),Z1247,Z1247⟩,⟨(R u113 Z2528 113),(R Z6567 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,(R Z7758 u98 98),Z3392,Z3392⟩⟩,⟨⟨Z474,Z4753,Z474,Z474⟩,⟨(R u32 Z1504 32),Z5698,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2739 113),Z6853,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3652⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4922 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2001,(R Z6012 u44 44),Z2001,Z2001⟩,⟨(R Z2989 u26 26),Z7185,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3875⟩,⟨⟨Z971,Z5115,Z971,Z971⟩,⟨Z2240,(R Z6276 u44 44),Z2240,Z2240⟩,⟨(R u118 Z3208 118),(R (R Z7448 u44 44) u98 98),(R u118 Z3208 118),(R u118 Z3208 118)⟩,Z4174⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23835 ok23835)
