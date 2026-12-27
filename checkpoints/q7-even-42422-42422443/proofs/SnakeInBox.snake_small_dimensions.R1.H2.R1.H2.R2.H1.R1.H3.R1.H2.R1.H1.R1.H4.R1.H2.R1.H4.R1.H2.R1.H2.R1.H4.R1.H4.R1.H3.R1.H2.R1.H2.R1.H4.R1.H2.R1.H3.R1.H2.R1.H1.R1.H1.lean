import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s32400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 270359) (lf 756690508969115664) (lf 270359) (lf 270359)) (node (lf 1564859) (lf 8855301948771138011194) (lf 1564859) (lf 1564859)) (node (lf 16175145191) (lf 666609716033650700) (lf 16175145191) (lf 16175145191))) (node (node (lf 11342520455) (lf 3539287) (lf 11342520455) (lf 11342520455)) (node (lf 127005338443943) (lf 6715317487938654404632) (lf 127005338443943) (lf 127005338443943)) (node (lf 129206509461643) (lf 1004418174752014344) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990771) (lf 103359462211620) (lf 1990771) (lf 1990771))) (node (node (lf 5435957263) (lf 878304191582781456) (lf 5435957263) (lf 5435957263)) (node (lf 167133284139024) (lf 7084333436405832597532) (lf 167133284139024) (lf 167133284139024)) (node (lf 118211661586583) (lf 1044940128319766570) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284712) (lf 101162318168120) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10330428900450345598996) (lf 138549740404803) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136901614297257) (lf 1080977171541786702) (lf 136901614297257) (lf 136901614297257)) (node (lf 140752589668512) (lf 14967079004) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445859000902036996286) (lf 120960372670546) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335431) (lf 3326259) (lf 1335431) (lf 1335431)) (node (lf 1826971) (lf 981877087407915024) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 8855401031261475225664) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 9395896332) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3342691) (lf 5033517067) (lf 5033517067)) (node (lf 127555698237606) (lf 1080956279747117080) (lf 127555698237606) (lf 127555698237606)) (node (lf 100949364644900102929465358) (lf 81370236092436) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 134148203872292) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 878287699444989976) (lf 1543675923) (lf 1543675923)) (node (lf 12685090995) (lf 9150449837458353291292) (lf 12685090995) (lf 12685090995)) (node (lf 138003542139083) (lf 1098983325056270396) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 12617121852) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302635262088) (lf 927848738104918074) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 67624059232307) (lf 8264961095818015064110) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892547) (lf 76974940848136) (lf 1892547) (lf 1892547)) (lf 17249018097))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 6510092321) (lf 7896026197850478526480) (lf 6510092321) (lf 6510092321)) (node (lf 12027736546106338197510) (lf 9298140911126400680014) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211051) (lf 7748380189865518874644) (lf 7584211051) (lf 7584211051))) (node (node (lf 1206980094170578948) (lf 3375481) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 129205167055019) (lf 7084387477402337886232) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271052884099088) (lf 14966489108) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121147495) (lf 108862791794726) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946329107) (lf 783712100156727324) (lf 1946329107) (lf 1946329107)) (node (lf 31339772796967) (lf 9298275991627431346204) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 1098986074036666436) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672121417788) (lf 990899676335702084) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 1008919577168183374) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 8855364992568851546158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 97865662087176) (lf 7852564517) (lf 7852564517)) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (node (lf 1368227) (lf 9150512881256066826256) (lf 1368227) (lf 1368227)) (node (lf 15570878600) (lf 9298240000213807661152) (lf 15570878600) (lf 15570878600)) (node (lf 1974385) (lf 134150351650836) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (node (lf 61026049810471) (lf 8855401009271242670104) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241804357) (lf 778276) (lf 6241804357) (lf 6241804357)) (node (lf 66528440393785) (lf 11946033202) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282175639) (lf 105564391104576) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 1116992774421282870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 111057922941002) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 990902974870585418) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230797) (lf 1117024662070427760) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091067) (lf 8265006136212335362102) (lf 16980091067) (lf 16980091067)) (node (lf 15638257831) (lf 909801896888844296) (lf 15638257831) (lf 15638257831)) (lf 3440925)))) (node (node (node (node (lf 548869) (lf 3326251) (lf 548869) (lf 548869)) (node (lf 516123) (lf 7600761199080276983824) (lf 516123) (lf 516123)) (node (lf 4362575929) (lf 8265105217603160948794) (lf 4362575929) (lf 4362575929)) (node (lf 136905372803301) (lf 76971182948364) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11342520453) (lf 3490139) (lf 11342520453) (lf 11342520453)) (node (lf 100617059360903) (lf 8264843990133075312664) (lf 100617059360903) (lf 100617059360903)) (node (lf 13624713357) (lf 74774039224328) (lf 13624713357) (lf 13624713357)) (node (lf 8255332403) (lf 13153894436) (lf 8255332403) (lf 8255332403))) (node (node (lf 5435957257) (lf 927848735286345744) (lf 5435957257) (lf 5435957257)) (node (lf 11289920813158002606098) (lf 6863008536317934354460) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108007568553853078) (lf 12819251250) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 12348915768) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 84122774184073) (lf 1080959579020197934) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 1080981569588297814) (lf 16711688377) (lf 16711688377)) (node (lf 876647) (lf 1564780) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 14764834908) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 1826959) (lf 1134999474738790416) (lf 1826959) (lf 1826959)) (node (lf 1614019) (lf 9298167925027583557696) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 1098955282677628940) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3309929) (lf 13624254603) (lf 13624254603)) (node (lf 127555698237576) (lf 6862972505321892069400) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405532684431) (lf 882810540257738772) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566565) (lf 884772) (lf 8389566565) (lf 8389566565))) (node (node (lf 10134659219) (lf 864780748853870616) (lf 10134659219) (lf 10134659219)) (node (lf 16443220147) (lf 8855364982673246896156) (lf 16443220147) (lf 16443220147)) (node (lf 8191345281055680184474) (lf 945863686705791044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 115461338054716) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 927848738507571264) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949035) (lf 7084387489496965791790) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990851) (lf 7231790284410349322248) (lf 1990851) (lf 1990851)) (lf 17248952513))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 15100813469) (lf 7084387473004291375120) (lf 15100813469) (lf 15100813469)) (node (lf 13893165191) (lf 9150666037728258162766) (lf 13893165191) (lf 13893165191)) (node (lf 7449927727) (lf 107762072190996) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537246859) (lf 3506553) (lf 10537246859) (lf 10537246859)) (node (lf 1540266) (lf 8043645190834743672856) (lf 1540266) (lf 1540266)) (node (lf 7718264915) (lf 105014769303588) (lf 7718264915) (lf 7718264915)) (node (lf 7986667575) (lf 11140956198) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 927848736091652124) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 927837192024866862) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218715) (lf 1004418178912763974) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 120959433146436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537050976269) (lf 1135020368882270286) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 8855446057362144362542) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 846751502105542664) (lf 16443547845) (lf 16443547845)) (lf 3244301))) (node (node (node (lf 13355901063) (lf 3539279) (lf 13355901063) (lf 13355901063)) (node (lf 160535408844834) (lf 8855401004873196158992) (lf 160535408844834) (lf 160535408844834)) (node (lf 58829174300683) (lf 120959097626716) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129722695761) (lf 11140382756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956871) (lf 3539327) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 9298239960631389061144) (lf 131403384938639) (lf 131403384938639)) (node (lf 5570600981) (lf 7248535588) (lf 5570600981) (lf 5570600981)) (node (lf 13872528070710259515496) (lf 7231970454783723536440) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282159239) (lf 119859855032410) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 1080966176425508922) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 1564752) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 120959835799626) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638221) (lf 756688309945827344) (lf 103914654638221) (lf 103914654638221)) (node (lf 16980123837) (lf 8265069186607118663734) (lf 16980123837) (lf 16980123837)) (node (lf 16577781927) (lf 1044909887320621064) (lf 16577781927) (lf 16577781927)) (lf 3359007)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 9150287701274697891856) (lf 1319067) (lf 1319067)) (node (lf 106115557171361) (lf 7896134310629814681664) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638241449) (lf 7305739392490930634764) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342651529) (lf 3408225) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 783718704340123672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120959836651660) (lf 882810539720867852) (lf 120959836651660) (lf 120959836651660)) (node (lf 16443662547) (lf 13288128548) (lf 16443662547) (lf 16443662547))) (node (node (lf 88520417976457) (lf 1008913528579162128) (lf 88520417976457) (lf 88520417976457)) (node (lf 16308953267) (lf 9297978754052024352796) (lf 16308953267) (lf 16308953267)) (node (lf 67626206978123) (lf 12348809272) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615723) (lf 107764756545596) (lf 8389615723) (lf 8389615723))) (node (node (lf 101715631349909) (lf 864791194952532022) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288604825) (lf 1080987067146436704) (lf 106115288604825) (lf 106115288604825)) (node (lf 106994141370981130044981282) (lf 16375513183) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 16375513196) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 2214830097) (lf 7895990169053459496976) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 8043744299713359953998) (lf 1613893) (lf 1613893)) (node (lf 68727060930667) (lf 134149814779916) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624369291) (lf 3244397) (lf 13624369291) (lf 13624369291)) (node (lf 10994736881380117200906) (lf 9150368770466037219352) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998018190) (lf 1004411578487455764) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549875) (lf 101166210285606) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 963877532842246168) (lf 12013723795) (lf 12013723795)) (node (lf 16443187349) (lf 8265105201110486532124) (lf 16443187349) (lf 16443187349)) (node (lf 1810525) (lf 13154115652) (lf 1810525) (lf 1810525)) (node (lf 68727732084829) (lf 134153036005436) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537361547) (lf 1008913531800387648) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 9297996778346138517550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 882780298319003656) (lf 7315726437) (lf 7315726437)) (lf 3187075))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 12953329809) (lf 7896071233846752313360) (lf 12953329809) (lf 12953329809)) (node (lf 15637995717) (lf 9150566962934502342742) (lf 15637995717) (lf 15637995717)) (node (lf 16175194319) (lf 9932767252) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537279629) (lf 3375485) (lf 10537279629) (lf 10537279629)) (node (lf 1540236) (lf 7896134288639582126104) (lf 1540236) (lf 1540236)) (node (lf 120410953375891) (lf 122608834625572) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 107763548586026) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 95668786282531) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 1116988376374771758) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 108858899685446) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606779068) (lf 1044942872938086468) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127537679366701088780) (lf 1135024766928781398) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1423205656064114716) (lf 9298239972726016966702) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7986815079) (lf 7453367386077380771848) (lf 7986815079) (lf 7986815079)) (lf 3490065))) (node (node (node (lf 13745036271623) (lf 3162451) (lf 13745036271623) (lf 13745036271623)) (node (lf 1368103) (lf 8855446040869469945872) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 74773166325768) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8657969233) (lf 11408850980) (lf 8657969233) (lf 8657969233))) (node (node (lf 13892706443) (lf 92369916657680) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664227982) (lf 837761900137103388) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852498965) (lf 1004413778718703654) (lf 7852498965) (lf 7852498965)) (node (lf 13872528070710259417144) (lf 107764488110136) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1253401) (lf 131952670957680) (lf 1253401) (lf 1253401)) (node (lf 1405158271937331224) (lf 963875884648546368) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12987084341976450695200) (lf 12818677840) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 15570108496) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 7084234350616960499728) (lf 121508719730829) (lf 121508719730829)) (node (lf 2072765) (lf 8855401025763917086774) (lf 2072765) (lf 2072765)) (node (lf 66528037642343) (lf 120955406614536) (lf 66528037642343) (lf 66528037642343)) (lf 3522847)))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 1335429) (lf 1335429)) (node (lf 1826977) (lf 837761899331797008) (lf 1826977) (lf 1826977)) (node (lf 9445602264933595545760) (lf 9150512907644345892928) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9150666052579048063144) (lf 107761535320076) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812045835) (lf 3514795) (lf 1812045835) (lf 1812045835)) (node (lf 128105521160359) (lf 927833892416241688) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 14966423564) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 655396) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662170764) (lf 1134986279256350736) (lf 87970662170764) (lf 87970662170764)) (node (lf 102816619585683) (lf 7600923335263932383260) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 945860937725395004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 108864268189756) (lf 8255135803) (lf 8255135803))) (node (node (lf 720660063086346376) (lf 1080963977066709046) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9150449853405433495704) (lf 1135039058768003184) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1876163) (lf 5460866824533992112136) (lf 1876163) (lf 1876163)) (lf 17249050873))) (node (node (node (lf 2483134469) (lf 3326269) (lf 2483134469) (lf 2483134469)) (node (lf 4362346521) (lf 9150368766067990708240) (lf 4362346521) (lf 4362346521)) (node (lf 15369543813) (lf 9298122896727891165262) (lf 15369543813) (lf 15369543813)) (node (lf 1639378441600868458) (lf 909808493555646484) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 15944059559947) (lf 3457393) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550758539) (lf 8043600154838469885976) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434513) (lf 945837291984273428) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549861) (lf 7748515307749944885286) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 1080971123154092056) (lf 14161436819) (lf 14161436819)) (node (lf 134152768077972) (lf 8855446047466539712540) (lf 134152768077972) (lf 134152768077972)) (node (lf 8389369947) (lf 1044942878508122180) (lf 8389369947) (lf 8389369947)) (node (lf 68727329235005) (lf 108864805060676) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111123) (lf 1116999922857476160) (lf 14698111123) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 8265006131814288850990) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 747672310303211528) (lf 7852630117) (lf 7852630117)) (lf 3293443))) (node (node (node (lf 4765048839) (lf 3227975) (lf 4765048839) (lf 4765048839)) (node (lf 303139) (lf 9150449830861283524624) (lf 303139) (lf 303139)) (node (lf 15570878660) (lf 9298167937122211463254) (lf 15570878660) (lf 15570878660)) (node (lf 16040911055) (lf 115458653700116) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246853) (lf 3506557) (lf 10537246853) (lf 10537246853)) (node (lf 7449468971) (lf 9150512885654113337368) (lf 7449468971) (lf 7449468971)) (node (lf 981902380672499858) (lf 14965932068) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 101167015591986) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 107214598897718) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669479) (lf 927841590071377974) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 13556768842) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 127556637229126) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736230924) (lf 1080987066810892384) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548475) (lf 9150422830154240180278) (lf 1548475) (lf 1548475)) (node (lf 6912794663) (lf 8560172030501967134728) (lf 6912794663) (lf 6912794663)) (lf 3424537))) (node (node (node (lf 1188963496839159812) (lf 3359063) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 10847144907794593103878) (lf 9298239956233342550032) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772377291) (lf 909801897895477256) (lf 15772377291) (lf 15772377291)) (node (lf 16175186152) (lf 101160438923300) (lf 16175186152) (lf 16175186152))) (node (node (lf 7600842263877932630150) (lf 878297594512916496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583686673) (lf 1116985077034582044) (lf 7583686673) (lf 7583686673)) (node (lf 1531287651154952212) (lf 860290894329774122) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 141303956283625) (lf 111063023042616) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31337759285257) (lf 136350717468792) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622839) (lf 1116998271979421760) (lf 16711622839) (lf 16711622839)) (node (lf 140752589668572) (lf 14966997074) (lf 140752589668572) (lf 140752589668572)) (node (lf 2023663) (lf 120953527566416) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 8264825971336519286800) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516155) (lf 9298239977124063477814) (lf 516155) (lf 516155)) (node (lf 1621361843598311524) (lf 990866692060708872) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3260709))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 90117) (lf 90117)) (node (lf 778273) (lf 6420169578360718196752) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 9150449853951027707962) (lf 1564855) (lf 1564855)) (node (lf 16712016103) (lf 81373255860236) (lf 16712016103) (lf 16712016103))) (node (node (lf 9731907717) (lf 3359067) (lf 9731907717) (lf 9731907717)) (node (lf 100616656707719) (lf 6862891440528599253016) (lf 100616656707719) (lf 100616656707719)) (node (lf 129207314768011) (lf 12818907144) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679251) (lf 12616957988) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140957193) (lf 864780748316999696) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 8264925057125391384604) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 93465736896554) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360888) (lf 115461069619256) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428896601853558792) (lf 864786796906020910) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136901614297241) (lf 1117005968560816206) (lf 136901614297241) (lf 136901614297241)) (node (lf 843877) (lf 15570821224) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 14093746258) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 1237135) (lf 1008898685172187152) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 8855419045659984740416) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 990868890010124300) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 127554691580040) (lf 1116985076766146584) (lf 127554691580040) (lf 127554691580040)) (node (lf 100949364644900102929432590) (lf 1004393986301149204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566579) (lf 14093533220) (lf 8389566579) (lf 8389566579))) (node (node (lf 3422724115) (lf 107213659242520) (lf 3422724115) (lf 3422724115)) (node (lf 12416606357) (lf 7896134290838605381660) (lf 12416606357) (lf 12416606357)) (node (lf 121510733373595) (lf 909834889686761540) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 990895278289190972) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 981891933633462330) (lf 1269787) (lf 1269787)) (node (lf 33539064422427) (lf 8855256906177794457646) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892515) (lf 8117197971152999383048) (lf 1892515) (lf 1892515)) (lf 17249018081))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 10805813401) (lf 8855256889685120040976) (lf 10805813401) (lf 10805813401)) (node (lf 12027736550504384708614) (lf 8855446074954330406990) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211047) (lf 91269397528596) (lf 7584211047) (lf 7584211047))) (node (node (lf 1206980094371930116) (lf 3408249) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8633913991695749628042) (lf 9150422813661565763608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890756624) (lf 1044916484390510612) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8121147479) (lf 11140726822) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946361877) (lf 783712101566103580) (lf 1946361877) (lf 1946361877)) (node (lf 31339772796951) (lf 819750800967778350) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057693) (lf 1099000917779185732) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 1044942872669454404) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 1008919579315667022) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 828737103596027912) (lf 6778560549) (lf 6778560549)) (lf 3211529))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 1400995) (lf 9298086833846011674640) (lf 1400995) (lf 1400995)) (node (lf 15570862216) (lf 9298276037806919712880) (lf 15570862216) (lf 15570862216)) (node (lf 62129856946281) (lf 8560280123490093989908) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301739535) (lf 3441023) (lf 5301739535) (lf 5301739535)) (node (lf 91277957943849737030778894) (lf 8855446045267516456984) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7852499027) (lf 1826852) (lf 7852499027) (lf 7852499027)) (node (lf 66528440295481) (lf 120958225186866) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429659287) (lf 107215269986368) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361651826838) (lf 1135007172930797622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 122609103372362) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 1044946171204337738) (lf 974943) (lf 974943))) (node (node (lf 121508719730843) (lf 1135039060579942512) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021021) (lf 8855301946572114755638) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 111059801817096) (lf 16040911047) (lf 16040911047)) (lf 3473693)))) (node (node (node (node (lf 90119) (lf 3457327) (lf 90119) (lf 90119)) (node (lf 778267) (lf 8043483056850111528976) (lf 778267) (lf 778267)) (node (lf 8657575997) (lf 9298167921729048674362) (lf 8657575997) (lf 8657575997)) (node (lf 16175145189) (lf 9395535884) (lf 16175145189) (lf 16175145189))) (node (node (lf 92919001391241) (lf 3539291) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875364007) (lf 8855139800492854706200) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832722061) (lf 76972189581324) (lf 14832722061) (lf 14832722061)) (node (lf 7718199347) (lf 1044942872669356068) (lf 7718199347) (lf 7718199347))) (node (node (lf 5436088337) (lf 963877532305375248) (lf 5436088337) (lf 5436088337)) (node (lf 11289920815357025861650) (lf 7084369465202851627036) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798001593970114710) (lf 882810542673657912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968632) (lf 134152767569976) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 101715094462613) (lf 1080959575597277230) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416524441) (lf 1008926174573494362) (lf 12416524441) (lf 12416524441)) (node (lf 942183) (lf 884831) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 134155183489116) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627507527822) (lf 6715398548333900709904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630403) (lf 9150666030031676768320) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 115458116829196) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3342697) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 7084333434206809341976) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 882786897200971796) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250681444) (lf 16375513124) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 878307490654584856) (lf 10403094675) (lf 10403094675)) (node (lf 16443138197) (lf 9150512887853136592924) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956933029675162) (lf 945863680263340100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 120958896275516) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 963877535526600768) (lf 6107144219) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 8264979110216524578862) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990819) (lf 666607517010395144) (lf 1990819) (lf 1990819)) (lf 17248821441))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 10805780625) (lf 8855274904083629555728) (lf 10805780625) (lf 10805780625)) (node (lf 15503909063) (lf 9298239990318203011150) (lf 15503909063) (lf 15503909063)) (node (lf 7449731119) (lf 8560172037099036901396) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 3539321) (lf 10537246859) (lf 10537246859)) (node (lf 1392780) (lf 8265006119719660945432) (lf 1392780) (lf 1392780)) (node (lf 63228026183699) (lf 107764957872164) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130803) (lf 101166478721066) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321931657349) (lf 1008913529384468508) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258023) (lf 963865989043896366) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709890977949) (lf 13288333382) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975708) (lf 127556503011396) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129237020685) (lf 1008923975214694486) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311901) (lf 9150593962542034059310) (lf 68723839311901) (lf 68723839311901)) (node (lf 134155989721284) (lf 103363220307976) (lf 134155989721284) (lf 134155989721284)) (lf 3293453))) (node (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (node (lf 1315106069256880132) (lf 8265123208911926280208) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12175328519692063694914) (lf 860268901815189512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584194665) (lf 91266713174052) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745239183) (lf 107215269134371) (lf 11745239183) (lf 11745239183)) (node (lf 855780147877691534) (lf 9298275989428408090648) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852417045) (lf 14966161444) (lf 7852417045) (lf 7852417045)) (node (lf 113643749955258445950943288) (lf 103366441533496) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 123156577935456) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023607) (lf 1116994973444538426) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 778320) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 127556905664586) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682637) (lf 6420151563962208682000) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559197) (lf 8855364996966898057270) (lf 12953559197) (lf 12953559197)) (node (lf 15503777959) (lf 74774039101448) (lf 15503777959) (lf 15503777959)) (lf 3408159)))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 1319063) (lf 9297861653864642740240) (lf 1319063) (lf 1319063)) (node (lf 141300197728417) (lf 8043708263219759530048) (lf 141300197728417) (lf 141300197728417)) (node (lf 16712081641) (lf 828739302619283468) (lf 16712081641) (lf 16712081641))) (node (node (lf 6198790635083801870468) (lf 3440993) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 819747501359153176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13557596300) (lf 909832137485139980) (lf 13557596300) (lf 13557596300)) (node (lf 16443662515) (lf 111056043720740) (lf 16443662515) (lf 16443662515))) (node (node (lf 720655664502898824) (lf 1080953530431176720) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550824083) (lf 8264979100320919928860) (lf 12550824083) (lf 12550824083)) (node (lf 51133398212635) (lf 14966784056) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 8117450201319434911804) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715094446217) (lf 878307492667850806) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184553) (lf 1117015864165466208) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892581) (lf 16376389748) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 1044956067077619804) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 2483101701) (lf 2483101701)) (node (lf 4362346525) (lf 8043564121643404345360) (lf 4362346525) (lf 4362346525)) (node (lf 1459221259480481796) (lf 8265105228598277226574) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930661) (lf 8560280119092047478796) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624500363) (lf 3309933) (lf 13624500363) (lf 13624500363)) (node (lf 12550791339) (lf 9297942723055982067736) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 909808494965243924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 7231970444888118886438) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 981891931351760920) (lf 14161207443) (lf 14161207443)) (node (lf 16443220117) (lf 8265123215508996046876) (lf 16443220117) (lf 16443220117)) (node (lf 6510321755) (lf 14966882372) (lf 6510321755) (lf 6510321755)) (node (lf 70926889558125) (lf 8560280145480326545468) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550643867) (lf 1080969474624847936) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648939) (lf 7600923345159537033262) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852597349) (lf 74772159692808) (lf 7852597349) (lf 7852597349)) (lf 3219847))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1543577607) (lf 1543577607)) (node (lf 15100813457) (lf 8043645186436697161744) (lf 15100813457) (lf 15100813457)) (node (lf 13356277897) (lf 9298140915524447191126) (lf 13356277897) (lf 13356277897)) (node (lf 16175194287) (lf 990873288056635412) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537279629) (lf 3391869) (lf 10537279629) (lf 10537279629)) (node (lf 1433647) (lf 8043708241229526974488) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 111063492804644) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 8560172049193664806954) (lf 16577880279) (lf 16577880279))) (node (node (lf 702645114753925252) (lf 95668787241006) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957911) (lf 1135002774884286510) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 122609103142986) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054572732) (lf 1098986069003436100) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127663781805736280084) (lf 1008926174237950042) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559227) (lf 9298276001523035996206) (lf 12953559227) (lf 12953559227)) (node (lf 7047274567) (lf 882780299124572168) (lf 7047274567) (lf 7047274567)) (lf 3522833))) (node (node (node (lf 1188959098322862084) (lf 3375445) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 30239724199943) (lf 9150593946049359642640) (lf 30239724199943) (lf 30239724199943)) (node (lf 14698537163) (lf 860288693024784392) (lf 14698537163) (lf 14698537163)) (node (lf 111225898279995991999184976) (lf 97861903990820) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745222791) (lf 92368640958480) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 864783497901375516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852302357) (lf 122606687223846) (lf 7852302357) (lf 7852302357)) (node (lf 13872528070710125199416) (lf 891813886658396216) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13745439023113) (lf 131952670539843) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 981890283158061120) (lf 12953526455) (lf 12953526455)) (node (lf 106390194929471084095471648) (lf 14966161488) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 884816) (lf 2056431) (lf 2056431))) (node (node (lf 6936696433977169445004) (lf 7600743184681767469072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 8855446061760190873654) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642341) (lf 127552476479496) (lf 66528037642341) (lf 66528037642341)) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 1597573) (lf 1597573)) (node (lf 1269911) (lf 864783497096069136) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 9298086860234290741312) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925227) (lf 8560172032700990390284) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3539297) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402121) (lf 963862689435271192) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523139655) (lf 105012756578316) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 120952453726244) (lf 16846315699) (lf 16846315699))) (node (node (lf 87970662170760) (lf 1134996725959720976) (lf 87970662170760) (lf 87970662170760)) (node (lf 133602945163411) (lf 8043645193033766928412) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825607806998102042) (lf 12819333180) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599027) (lf 909830484191166524) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302635278484) (lf 1116999922186387510) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1531963) (lf 1135043456814514296) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 630578717038575624) (lf 1876131) (lf 1876131)) (lf 17249050865))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 6509830169) (lf 9297942718657935556624) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 8265123242996786741326) (lf 1630279) (lf 1630279)) (node (lf 1639378441399517284) (lf 81369229459476) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 15944059559941) (lf 3482023) (lf 15944059559941) (lf 15944059559941)) (node (lf 15772115115) (lf 8264961083723387158552) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192721) (lf 1004418175557320724) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135043461982863588) (lf 107763280150566) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7748434236364146507923) (lf 1116999920173121560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134153036513428) (lf 9298167905236374257692) (lf 134153036513428) (lf 134153036513428)) (node (lf 6241869853) (lf 1044942872669577284) (lf 6241869853) (lf 6241869853)) (node (lf 68726792364093) (lf 111063828348996) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627467) (lf 1135014321366990912) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 8855301942174068244526) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 7231889363602151653384) (lf 7315693637) (lf 7315693637)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 3162443) (lf 9597689991) (lf 9597689991)) (node (lf 319523) (lf 9298023783451228373008) (lf 319523) (lf 319523)) (node (lf 13289160840) (lf 8855446081551400173658) (lf 13289160840) (lf 13289160840)) (node (lf 16040911023) (lf 120956211920916) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 3154436111) (lf 9298086838244058185752) (lf 3154436111) (lf 3154436111)) (node (lf 1089988771729391762) (lf 115461539381284) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 846774591849726002) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 107214867333178) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 963870387090407478) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 14966931530) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 134153707094086) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 1080987068958376032) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 9297996782744185028662) (lf 12685107357) (lf 12685107357)) (node (lf 16040927463) (lf 882780301003620360) (lf 16040927463) (lf 16040927463)) (lf 3490073))) (node (node (node (lf 9731907719) (lf 3408215) (lf 9731907719) (lf 9731907719)) (node (lf 10847144912192639614982) (lf 9298275985030361579536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698504331) (lf 1004413776705437704) (lf 14698504331) (lf 14698504331)) (node (lf 17181843694) (lf 12348489764) (lf 17181843694) (lf 17181843694))) (node (node (lf 1187857) (lf 819744752043212816) (lf 1187857) (lf 1187857)) (node (lf 7583834129) (lf 1134999475544096796) (lf 7583834129) (lf 7583834129)) (node (lf 12618104422856248672278) (lf 882810541734133802) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283577) (lf 12348686392) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31338296188937) (lf 136350717116483) (lf 31338296188937) (lf 31338296188937)) (node (lf 106115288719529) (lf 1135012670488936512) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709958095008) (lf 115455969452114) (lf 123709958095008) (lf 123709958095008)) (node (lf 2023615) (lf 127550597431376) (lf 2023615) (lf 2023615))) (node (node (lf 8117414155484147122316) (lf 8855121781696298680336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516151) (lf 9298276005921082507318) (lf 516151) (lf 516151)) (node (lf 1621361844068098150) (lf 1098953083654602760) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3309861))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 155653) (lf 155653)) (node (lf 221207) (lf 6862891436130552741904) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 8265069188806141919290) (lf 1564847) (lf 1564847)) (node (lf 136904835915945) (lf 8559955859918876213260) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92919001325701) (lf 3391835) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875314855) (lf 7084252369413516525592) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 9127583752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 990895278289027108) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 878307490117713936) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289668611578869858322) (lf 8855220867485170778140) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 999917328870719638) (lf 882810542271004722) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 120958627840056) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330428900450345598984) (lf 878307492130979886) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526441) (lf 981902377785966678) (lf 12953526441) (lf 12953526441)) (node (lf 876645) (lf 15570108511) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 134154512400466) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1204363) (lf 3424567) (lf 1204363) (lf 1204363)) (node (lf 1564823) (lf 1080956279210246160) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 8855446067257749012544) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 1044912086343876620) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3211625) (lf 10403029131) (lf 10403029131)) (node (lf 1044936279962468488) (lf 1134999475275661336) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644899552838074382) (lf 828743701672427540) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727597867109) (lf 14764703780) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570207763) (lf 878301993096364056) (lf 5570207763) (lf 5570207763)) (node (lf 16443187379) (lf 8043708243428550230044) (lf 16443187379) (lf 16443187379)) (node (lf 120410684874907) (lf 1004413780731969604) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 1044938474622943292) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378259) (lf 1008913531397734458) (lf 1946378259) (lf 1946378259)) (node (lf 67624059232299) (lf 9150404811357684154414) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990891) (lf 8559919828922833928200) (lf 1990891) (lf 1990891)) (lf 17249018049))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 10805813393) (lf 9150404794865009737744) (lf 10805813393) (lf 10805813393)) (node (lf 14430101703) (lf 9150593980134220103758) (lf 14430101703) (lf 14430101703)) (node (lf 7584211023) (lf 101165002326036) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720907) (lf 3424633) (lf 86321394720907) (lf 86321394720907)) (node (lf 12684976269) (lf 9297996766251510611992) (lf 12684976269) (lf 12684976269)) (node (lf 1728595) (lf 81371108990996) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 120957419880486) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657363) (lf 878301993364799516) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 837765199477293102) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369885) (lf 909835989198389318) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245789) (lf 107759387934788) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569883) (lf 1080977171206242382) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026781) (lf 8855401021365870575662) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 101164197019656) (lf 16443580645) (lf 16443580645)) (lf 3293449))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 8043744265628499492880) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 105013293342740) (lf 1663051) (lf 1663051)) (node (lf 62129856946257) (lf 1044916484659019796) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5301985295) (lf 3473791) (lf 5301985295) (lf 5301985295)) (node (lf 96218744414351) (lf 9150593950447406153752) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241804309) (lf 127556167467044) (lf 6241804309) (lf 6241804309)) (node (lf 66528306077753) (lf 11946262578) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 113262785265742) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 864793394311331898) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 122609640030288) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 111057922818122) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 1135043458626453624) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581245) (lf 9298023804341949300790) (lf 1581245) (lf 1581245)) (node (lf 16040911015) (lf 9127460872) (lf 16040911015) (lf 16040911015)) (lf 3490077)))) (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (node (lf 778263) (lf 8264843985735028801552) (lf 778263) (lf 778263)) (node (lf 8657575993) (lf 9298239979323086733370) (lf 8657575993) (lf 8657575993)) (node (lf 16712016101) (lf 91268860657676) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268844169) (lf 3318163) (lf 10268844169) (lf 10268844169)) (node (lf 6715398561535624495238) (lf 9150287705672744402968) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832672909) (lf 860280996711710732) (lf 14832672909) (lf 14832672909)) (node (lf 16577896691) (lf 107759387836452) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907356971112272592904) (lf 981891930814890000) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12550856883) (lf 8855256896282189807644) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 105015709139000) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 1044936275868319800) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462601) (lf 1080971124630487086) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622825) (lf 1080983768611553370) (lf 16711622825) (lf 16711622825)) (node (lf 942187) (lf 1826924) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 15570141288) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1089541) (lf 3326265) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 6862972500923845558288) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 9298239982621621616704) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 127552744914956) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3178861) (lf 13624270987) (lf 13624270987)) (node (lf 10994736881380318601250) (lf 8264925054926368129048) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 999912930287337614) (lf 1004410478975811604) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028083) (lf 127550597431332) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013707411) (lf 927848735823216664) (lf 12013707411) (lf 12013707411)) (node (lf 12685090965) (lf 9298086840443081441308) (lf 12685090965) (lf 12685090965)) (node (lf 9224371956933029609626) (lf 1004418178778546244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 127555966140476) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 981891934036115520) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 8855274920576303972398) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8929278100447367282850) (lf 81372987424776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9482761497348356702400))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 12953329817) (lf 9297996761853464100880) (lf 12953329817) (lf 12953329817)) (node (lf 14430036103) (lf 8265123247394833252438) (lf 14430036103) (lf 14430036103)) (node (lf 16175194347) (lf 882786898073387028) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155211) (lf 3187075) (lf 1155211) (lf 1155211)) (node (lf 12617859212) (lf 8855301930079440338968) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020456222074355730) (lf 122608700391460) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 846770193803214890) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537345173) (lf 1080971123422527516) (lf 10537345173) (lf 10537345173)) (node (lf 93696104730989123407855638) (lf 1008901985317683246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 14966898758) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975676) (lf 13154222148) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51131384569877) (lf 1008923977362178134) (lf 51131384569877) (lf 51131384569877)) (node (lf 1423172670715281436) (lf 9298167915131978907694) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1892455) (lf 8117414143935113560072) (lf 1892455) (lf 1892455)) (lf 3326221))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1315106069256880132) (lf 8855419019271705673744) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12175256455500754599946) (lf 666607518017028104) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194641) (lf 909820588183601188) (lf 7584194641) (lf 7584194641))) (node (node (lf 13892722831) (lf 734172510832263184) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260774) (lf 783718704608559132) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852499013) (lf 134153237332004) (lf 7852499013) (lf 7852499013)) (node (lf 13872528070710259515448) (lf 882806687403638840) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429905047) (lf 123158389915744) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 1135009371954053178) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695248) (lf 1826896) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105567) (lf 14093533264) (lf 2105567) (lf 2105567))) (node (node (lf 121508719763613) (lf 6715299469142098378768) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980123837) (lf 9150512902146787754038) (lf 16980123837) (lf 16980123837)) (node (lf 9076870068535266164902) (lf 1098953083654373384) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440927)))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 1138821) (lf 1138821)) (node (lf 1319055) (lf 783718703803252752) (lf 1319055) (lf 1319055)) (node (lf 869299194305118368) (lf 8265069192104676802624) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175145129) (lf 101164465455116) (lf 16175145129) (lf 16175145129))) (node (node (lf 1138699) (lf 3473761) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 837761899868667928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14765605004) (lf 12818939916) (lf 14765605004) (lf 14765605004)) (node (lf 16577880275) (lf 13556596772) (lf 16577880275) (lf 16577880275))) (node (node (lf 720655664502898824) (lf 1080971122617221136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16308986035) (lf 8855274910680699322396) (lf 16308986035) (lf 16308986035)) (node (lf 50033349713947) (lf 882810542942093372) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 8560172059089269456956) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349897) (lf 927848737836482614) (lf 101715631349897) (lf 101715631349897)) (node (lf 136902151184537) (lf 1135030262674980960) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925349) (lf 127556167499880) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 9003056064037875679324) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (node (lf 6509830173) (lf 8264925050528321617936) (lf 6509830173) (lf 6509830173)) (node (lf 1876165) (lf 8855401038958056620110) (lf 1876165) (lf 1876165)) (node (lf 13429788193594314408036) (lf 9003056020057410568204) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7453250302387237781643) (lf 3342701) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 6863008534118911098904) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192783) (lf 1004413777510744084) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980582645) (lf 846767994779959334) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013756563) (lf 1008913529116033048) (lf 12013756563) (lf 12013756563)) (node (lf 103366442500244) (lf 8855419025868775440412) (lf 103366442500244) (lf 103366442500244)) (node (lf 68725987057755) (lf 990899676537126980) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 990895279363031100) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 1080971125838446656) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 7896071250339426730030) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 9127100424) (lf 7047258181) (lf 7047258181)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3162439) (lf 2617319431) (lf 2617319431)) (node (lf 15101075617) (lf 8265006115321614434320) (lf 15101075617) (lf 15101075617)) (node (lf 15637995657) (lf 8855446079352376918102) (lf 15637995657) (lf 15637995657)) (node (lf 16040943823) (lf 1044916484390387732) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187981) (lf 3416479) (lf 1187981) (lf 1187981)) (node (lf 3154468903) (lf 8265069170114444247064) (lf 3154468903) (lf 3154468903)) (node (lf 133605361344659) (lf 111057050353700) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 11409162282) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 95668786454574) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 837769597523804214) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353181) (lf 1004418179181199434) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609204125884) (lf 13288210502) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127663781805736280076) (lf 1008926176385433690) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559227) (lf 7084387493895012302902) (lf 12953559227) (lf 12953559227)) (node (lf 7047274535) (lf 107761266884616) (lf 7047274535) (lf 7047274535)) (lf 3375385))) (node (node (node (lf 1188963496369373188) (lf 3391829) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 56628540137479) (lf 9298167898639304491024) (lf 56628540137479) (lf 56628540137479)) (node (lf 15772278987) (lf 1004410478170505224) (lf 15772278987) (lf 15772278987)) (node (lf 140753663541480) (lf 11945787428) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706439) (lf 107213659176976) (lf 13892706439) (lf 13892706439)) (node (lf 4362461201) (lf 1008898685977493532) (lf 4362461201) (lf 4362461201)) (node (lf 1531274456344330260) (lf 12819152934) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 136905775554793) (lf 108863999754296) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759301653) (lf 131954482937968) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639145) (lf 1008911880922333248) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450596896) (lf 14094426194) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056415) (lf 16375513168) (lf 2056415) (lf 2056415))) (node (node (lf 8117288054694580748428) (lf 7895891089861657165840) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564735) (lf 9150593966940080570422) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860044900) (lf 9127690248) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 1138823) (lf 1138823)) (node (lf 1269903) (lf 927833891879370768) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 8043744292016778559552) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255283307) (lf 9002893890470824935436) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033271307) (lf 3162467) (lf 5033271307) (lf 5033271307)) (node (lf 128105521160329) (lf 981877087944785944) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523139599) (lf 76973062479884) (lf 44535523139599) (lf 44535523139599)) (node (lf 16309182643) (lf 127550328799268) (lf 16309182643) (lf 16309182643))) (node (node (lf 87970662154376) (lf 1134986279256612880) (lf 87970662154376) (lf 87970662154376)) (node (lf 133603213598867) (lf 8265006121918684200988) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 990896933999181884) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 8117477222917199183932) (lf 16980599019) (lf 16980599019))) (node (node (lf 828746454143238280) (lf 1135014320695902262) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064487979) (lf 6863008546213539004462) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 6789032397843495747592) (lf 1925351) (lf 1925351)) (lf 17249050849))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 4362346513) (lf 6863008529720864587792) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504854511682) (lf 8855419053356566134862) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441600868452) (lf 9932406804) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1206973497100812292) (lf 3277173) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15771984011) (lf 8855256894083166552088) (lf 15771984011) (lf 15771984011)) (node (lf 1513271053890756686) (lf 12819005460) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023543) (lf 8560172046994641551398) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1135014318682636312) (lf 1220629) (lf 1220629)) (node (lf 134153036562580) (lf 9150666010240467468316) (lf 134153036562580) (lf 134153036562580)) (node (lf 68725718605853) (lf 107764958199876) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 9002920942854914785348) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 9150449847353957941294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 8117333079141820743688) (lf 7315693605) (lf 7315693605)) (lf 3326211))) (node (node (node (lf 10134560903) (lf 3195211) (lf 10134560903) (lf 10134560903)) (node (lf 352291) (lf 8043708236831480463376) (lf 352291) (lf 352291)) (node (lf 127556637982856) (lf 9298167939321234718810) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040714415) (lf 127553281785876) (lf 16040714415) (lf 16040714415))) (node (node (lf 1286285) (lf 3359103) (lf 1286285) (lf 1286285)) (node (lf 7449468967) (lf 8043744270026546003992) (lf 7449468967) (lf 7449468967)) (node (lf 1089990970752647314) (lf 516132) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 7748515314347014651954) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893331) (lf 105564391079971) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 1008906383364194358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 1044946177043005514) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 1098987168515063878) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 1117015865977405536) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091067) (lf 7600923349557583544374) (lf 16980091067) (lf 16980091067)) (node (lf 16577798375) (lf 9002893888271801679880) (lf 16577798375) (lf 16577798375)) (lf 3375389))) (node (node (node (lf 92919001325703) (lf 3424599) (lf 92919001325703) (lf 92919001325703)) (node (lf 100617059377319) (lf 756690509505986584) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772246155) (lf 122604673957896) (lf 15772246155) (lf 15772246155)) (node (lf 140753663541480) (lf 1098979471933243428) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9346855575561) (lf 878301992559493136) (lf 9346855575561) (lf 9346855575561)) (node (lf 167133284139054) (lf 6715398554930970476572) (lf 167133284139054) (lf 167133284139054)) (node (lf 12618104422856248573974) (lf 891817740988891178) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641238713) (lf 990893079265935416) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84626873552489231146975240) (lf 136352529449080) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184567) (lf 981897979739455566) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564941984) (lf 14765514844) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958111) (lf 1099005860212703312) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615890572) (lf 9150269686876188377104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516143) (lf 8043645209526441345082) (lf 516143) (lf 516143)) (node (lf 1621361844068098148) (lf 666609713080860684) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3326245))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 221199) (lf 7084252365015470014480) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 8043744288718243676218) (lf 1581121) (lf 1581121)) (node (lf 15638257833) (lf 666609717912698892) (lf 15638257833) (lf 15638257833))) (node (node (lf 10268778629) (lf 3440987) (lf 10268778629) (lf 10268778629)) (node (lf 127004935774343) (lf 7600761203478323494936) (lf 127004935774343) (lf 127004935774343)) (node (lf 14832722117) (lf 105012488142856) (lf 14832722117) (lf 14832722117)) (node (lf 7986896947) (lf 1044938474622779428) (lf 7986896947) (lf 7986896947))) (node (node (lf 5435957261) (lf 927831143100301328) (lf 5435957261) (lf 5435957261)) (node (lf 11289920815357227327522) (lf 9150368772665060474908) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1108007568553951382) (lf 1004410480989077554) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 127555697705016) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10330428900450345582600) (lf 1080959575597105187) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953526425) (lf 1008923975550238806) (lf 12953526425) (lf 12953526425)) (node (lf 942181) (lf 15571083368) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 127558113624156) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (node (lf 1564815) (lf 1116985076229275664) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 9150593972437638709312) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 76973062357004) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3228009) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468488) (lf 6715398552731947221016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 113813078204559) (lf 860290892853379092) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599349) (lf 15570108452) (lf 8389599349) (lf 8389599349))) (node (node (lf 5570453523) (lf 878304192119652376) (lf 5570453523) (lf 5570453523)) (node (lf 12685041813) (lf 8265069172313467502620) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956933029675210) (lf 107764957970500) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 103361341423676) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378251) (lf 1135014320964337722) (lf 1946378251) (lf 1946378251)) (node (lf 32439015923739) (lf 9297978763947629002798) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 666607514057605128) (lf 1925315) (lf 1925315)) (lf 17248952545))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 12953329821) (lf 9297978747454954586128) (lf 12953329821) (lf 12953329821)) (node (lf 15503843527) (lf 9298167932724164952142) (lf 15503843527) (lf 15503843527)) (node (lf 7584210991) (lf 103364025614356) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940491) (lf 3449251) (lf 9731940491) (lf 9731940491)) (node (lf 12617859212) (lf 7600923333064909127704) (lf 12617859212) (lf 12617859212)) (node (lf 6107619411) (lf 122605479493652) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 127554489745446) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876947) (lf 878307490923020316) (lf 10268876947) (lf 10268876947)) (node (lf 65424767508519) (lf 864786797241565230) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305051) (lf 1004413780866187334) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719069) (lf 115461874925636) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537319477269) (lf 1080977173353726030) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311931) (lf 8855419035764380090414) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241477) (lf 7231970428395444469768) (lf 15638241477) (lf 15638241477)) (lf 3178765))) (node (node (node (lf 11208417415) (lf 3490127) (lf 11208417415) (lf 11208417415)) (node (lf 160531180961796) (lf 8265105194513416765456) (lf 160531180961796) (lf 160531180961796)) (node (lf 50033081278475) (lf 107764958093380) (lf 50033081278475) (lf 50033081278475)) (node (lf 70926084186217) (lf 91264834125860) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956875) (lf 3506559) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971431) (lf 9150666008041444212760) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852417093) (lf 12818677796) (lf 7852417093) (lf 7852417093)) (node (lf 70926621024313) (lf 8560280139982768406578) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14429642899) (lf 117660831776854) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 1008908582387449914) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 655423) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 1098989367538090058) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 5756068777307456864272) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953559197) (lf 7896134305132256542774) (lf 12953559197) (lf 12953559197)) (node (lf 16577781959) (lf 990866690986868744) (lf 16577781959) (lf 16577781959)) (lf 3522845)))) (node (node (node (node (lf 155659) (lf 3211569) (lf 155659) (lf 155659)) (node (lf 86441664369572614215221262) (lf 8855139796094808195088) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 9298276008120105762874) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835899561) (lf 7231925394598193938444) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11342585993) (lf 3375457) (lf 11342585993) (lf 11342585993)) (node (lf 8486322024707362447522) (lf 9297861658262689251352) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14765605060) (lf 860290892316508172) (lf 14765605060) (lf 14765605060)) (node (lf 16846332147) (lf 1098986069003108388) (lf 16846332147) (lf 16846332147))) (node (node (lf 79724190736521) (lf 1008895936393117712) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 9150404801462079504412) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278219) (lf 12819300408) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615731) (lf 882808886426894396) (lf 8389615731) (lf 8389615731))) (node (node (lf 88520954912905) (lf 878304194132918326) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 1117012565630582874) (lf 16711622809) (lf 16711622809)) (node (lf 942147) (lf 16376127604) (lf 942147) (lf 942147)) (node (lf 8658034785) (lf 134155988795496) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 2214830105) (lf 7084333429808762830864) (lf 2214830105) (lf 2214830105)) (node (lf 1728707) (lf 9298276011418640646208) (lf 1728707) (lf 1728707)) (node (lf 1126030764498567338) (lf 9396125708) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476885643) (lf 3195245) (lf 11476885643) (lf 11476885643)) (node (lf 10994736874783047434250) (lf 8855220865286147522584) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998050958) (lf 891794096455729172) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114419) (lf 134148204101668) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161191059) (lf 963859940656201752) (lf 14161191059) (lf 14161191059)) (node (lf 16443220153) (lf 8043744272225569259548) (lf 16443220153) (lf 16443220153)) (node (lf 9224371956382669815962) (lf 13154902084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 12617351228) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361555) (lf 1008911880586788928) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 9150422825756193669166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 846751500763168776) (lf 1876069) (lf 1876069)) (lf 3162371))) (node (node (node (lf 882786900221427845) (lf 3227973) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15100813465) (lf 7600923328666862616592) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 8855419057754612645974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 909808493958610964) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940485) (lf 3219847) (lf 9731940485) (lf 9731940485)) (node (lf 12617859212) (lf 9298023787849274884120) (lf 12617859212) (lf 12617859212)) (node (lf 133605361377491) (lf 108864469516324) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 7453367404769078444074) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876933) (lf 1116999920441557020) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407757334) (lf 1080959579355742254) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 108864469827654) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 134153572876356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85835946946058649289785356) (lf 1080981569252753494) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1423205656265465914) (lf 9150666020136072118318) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7449944167) (lf 8560136001704948105224) (lf 7449944167) (lf 7449944167)) (lf 3457297))) (node (node (node (lf 1122313) (lf 3293521) (lf 1122313) (lf 1122313)) (node (lf 1315106069256880132) (lf 9298140877041540218896) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12175328513094792527882) (lf 1004384089891045384) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584161873) (lf 93463857414180) (lf 7584161873) (lf 7584161873))) (node (node (lf 11745222795) (lf 878287698908119056) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260750) (lf 819747501627588636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241689621) (lf 1004410480183771174) (lf 6241689621) (lf 6241689621)) (node (lf 13872496543863466164280) (lf 7748515317645549535288) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7896026202252887867526) (lf 131952670539811) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524816023577) (lf 927847087629516864) (lf 66524816023577) (lf 66524816023577)) (node (lf 12986944728738600452128) (lf 127556167467088) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105535) (lf 14764703824) (lf 2105535) (lf 2105535))) (node (node (lf 121506572181645) (lf 6862873421732043227152) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548445) (lf 8043744286519220420662) (lf 1548445) (lf 1548445)) (node (lf 1908841) (lf 115457848393736) (lf 1908841) (lf 1908841)) (lf 3490079)))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 1204357) (lf 1204357)) (node (lf 1564833) (lf 819747500822282256) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151800) (lf 8855365002464456196160) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16712016041) (lf 846753701128798220) (lf 16712016041) (lf 16712016041))) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 101716168335497) (lf 864783497632940056) (lf 101716168335497) (lf 101716168335497)) (node (lf 14765555852) (lf 9396019212) (lf 14765555852) (lf 14765555852)) (node (lf 16577880243) (lf 115454224498724) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724123619464) (lf 1116999919636250640) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308920467) (lf 9150422815860589019164) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357961242) (lf 909832140706365500) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266875) (lf 891816085681651772) (lf 8255266875) (lf 8255266875))) (node (node (lf 6789122479188201341064) (lf 1008913531129298998) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614182553) (lf 1117024660258488432) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990885) (lf 127550597431391) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 1099005860212736104) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409392645) (lf 3277117) (lf 1409392645) (lf 1409392645)) (node (lf 2214797329) (lf 8855220860888101011472) (lf 2214797329) (lf 2214797329)) (node (lf 1613957) (lf 9150548944137946316878) (lf 1613957) (lf 1613957)) (node (lf 1639371844329750628) (lf 882786895388770324) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 7600878297068635340824) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412305) (lf 122605479264276) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114405) (lf 882796791798988838) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161240211) (lf 1080953530968047640) (lf 14161240211) (lf 14161240211)) (node (lf 134153036562610) (lf 9298140883638609985564) (lf 134153036562610) (lf 134153036562610)) (node (lf 53332555816989) (lf 1044942872669356095) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 1044938474891575356) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 1116998271643877440) (lf 12550627475) (lf 12550627475)) (node (lf 138001260044443) (lf 8043645202929371578414) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258149) (lf 990866690986508296) (lf 7047258149) (lf 7047258149)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 3211591) (lf 4764803079) (lf 4764803079)) (node (lf 8265006124671490523280) (lf 8855301925681393827856) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15637979273) (lf 9150593984532266614870) (lf 15637979273) (lf 15637979273)) (node (lf 16040943791) (lf 81371108868116) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246853) (lf 3441021) (lf 10537246853) (lf 10537246853)) (node (lf 3154468879) (lf 8855364980474223640600) (lf 3154468879) (lf 3154468879)) (node (lf 1089990970954113218) (lf 12818448420) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 120957688315946) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 107214062026798) (lf 3691192343) (lf 3691192343)) (node (lf 101717107859607) (lf 864791195288076342) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520860) (lf 13557555274) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056891) (lf 120959567364166) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663780156267462668) (lf 1080983768276009050) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139101174472891) (lf 8855274924974350483510) (lf 139101174472891) (lf 139101174472891)) (node (lf 7986798663) (lf 8117450172732132589576) (lf 7986798663) (lf 7986798663)) (lf 3408153))) (node (node (node (lf 1188963496839159814) (lf 3424597) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144912193109418018) (lf 9150666003643397701648) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13893197963) (lf 891817738707189768) (lf 13893197963) (lf 13893197963)) (node (lf 140753663541480) (lf 846777889042399268) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892968591) (lf 783715955024183312) (lf 13892968591) (lf 13892968591)) (node (lf 7583834159) (lf 1080956280015552540) (lf 7583834159) (lf 7583834159)) (node (lf 1531287651155066900) (lf 14966636582) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 136905775456441) (lf 891813888537444408) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31337759301641) (lf 136350717116451) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 1080969474960392256) (lf 12416639129) (lf 12416639129)) (node (lf 141302345474209) (lf 14093639762) (lf 141302345474209) (lf 141302345474209)) (node (lf 2056383) (lf 1044956066809086032) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939732) (lf 8043465042451602014224) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 532543) (lf 9150666024534118629430) (lf 532543) (lf 532543)) (node (lf 1621357445551800420) (lf 134149546344456) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 1204359) (lf 1204359)) (node (lf 1564827) (lf 963862688898400272) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 8265105220901695832128) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 9002920912068589207564) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885902347) (lf 3309923) (lf 2885902347) (lf 2885902347)) (node (lf 101166412513416) (lf 1008898685709058072) (lf 101166412513416) (lf 101166412513416)) (node (lf 100948774286038799349235726) (lf 105013292859412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224480056519836713138) (lf 7248412708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 1135014318145765392) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 8855301932278463594524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 105015977803836) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 8560199080687033729084) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302635278472) (lf 878307492936286266) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064487963) (lf 7084369475098456277038) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990887) (lf 7231754255613330292744) (lf 1990887) (lf 1990887)) (lf 17249050817))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 6509830161) (lf 7084369458605781860368) (lf 6509830161) (lf 6509830161)) (node (lf 12027664488512300269574) (lf 9150566958536455831630) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 7231871355800711905300) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094371930122) (lf 3252619) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102816082649227) (lf 9297978751853001097240) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513262256791076880) (lf 9932890132) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147507) (lf 882796793678037030) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496403) (lf 107213659275292) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 9298239962830412316700) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 107759388057668) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658288700) (lf 13153992772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 981897981551394894) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 9298023799943902789678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 7231925392399170682888) (lf 7852564549) (lf 7852564549)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3244363) (lf 11208302727) (lf 11208302727)) (node (lf 417827) (lf 8855364976076177129488) (lf 417827) (lf 417827)) (node (lf 127556637982856) (lf 9150666047623862812768) (lf 127556637982856) (lf 127556637982856)) (node (lf 8855513644349823500462) (lf 9932996628) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 8265105198911463276568) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 1564708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 107764085456946) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 105564391891008) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 1080963977402253366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 111063493083210) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 13556645962) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186381) (lf 1135030264486920288) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107357) (lf 8043645207327418089526) (lf 12685107357) (lf 12685107357)) (node (lf 15638257863) (lf 891787498379329544) (lf 15638257863) (lf 15638257863)) (lf 3391773))) (node (node (node (lf 10268778631) (lf 3490135) (lf 10268778631) (lf 10268778631)) (node (lf 96218610196615) (lf 6420169582758764707864) (lf 96218610196615) (lf 96218610196615)) (node (lf 129207314800843) (lf 945830694914506760) (lf 129207314800843) (lf 129207314800843)) (node (lf 17181843688) (lf 882808885621522468) (lf 17181843688) (lf 17181843688))) (node (node (lf 1140973581) (lf 837759150552727568) (lf 1140973581) (lf 1140973581)) (node (lf 167133283991568) (lf 6862972507520915324956) (lf 167133283991568) (lf 167133283991568)) (node (lf 135804116164807) (lf 12819185706) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185273) (lf 1044936275599687736) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330320810210796666888) (lf 138549740404771) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 101717107875993) (lf 1008919577503727694) (lf 101717107875993) (lf 101717107875993)) (node (lf 1153045214564941984) (lf 14764728412) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 134148204101712) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 9297843639466133225488) (lf 270363) (lf 270363)) (node (lf 1581247) (lf 8265006138411358617658) (lf 1581247) (lf 1581247)) (node (lf 136905372803303) (lf 7231790286609372577804) (lf 136905372803303) (lf 136905372803303)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p32400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x137200dc01b0046024a838c04502a641be00f8092a0db3a8c2708e88a0d70c7c01582bf03760efa834c05f0525419e2b2856709ad41962f485e50f01418e15983ba8613097c18450618486065a82fc2f917794176217812f09b5416e39083bc914b1e6c4525059885e136a82bc8a90f8b22343e2505584c21784147505387fe09341f48418877f10041df505188021c841df504f836607e2826c24501a20462178c40505e1412e1ff82470829412617690478cb6195c2d645818f4e1602822ce1502f2380a20ec7ab0839367608381091b39410e3b887670e1141063c3873ea07f058c283503d8422086c0cc4851911a214281dc2110436067a7d7c5eb1f5d40e61ff87ab04aa106281bc7ab0afd40d63cf8750a0671eac12a841aa06303ac08c502f8f3e106a816c78b081d40ae2ad8793097615ca814c2510835409e21085bb086540960198fa49f8716e47e1502390061fca6e9c66d1ba5408680487990f01407e21585690ace113a747c7ab1d1d407637b86ff0f01205e05082ae823b233440b4117823a085408b4e8f8ac609542c041a1834217042de8f5283433a342dc8e8e833b067410981a089bf04e426f434d87f60d323d8c7b11099406e01a84329fe310ac03280f7089d33ce21585691fe233ca80cc3511f5d405e0158fb306360d8280ac55b0ae60744809c8910fbf23543ef5011849a403e0b1819ea0131c7438d85ac9ff30944075811a852309841484faf84c23eba7f9c3ff083921862b480f710c112be21582f1095e3fc6035844e9f7b211444bc899112d3b2e0248fc7005522c638c81ad075d2296326878083fb1594200872b0f0107ee0fd821103f9110e2ec805908851f0e7d287bb80e61ed63fa87b1919e1f0a137c6530cf509b62d7826d1e0e171c73d8ef104b20104137826d1e0e1fec3dd88510b8e3bc42108e7b00821ec2136c26d1b8a39ec7de8ecb1df216bc784861f1f4a1fdc3da88b1114a19ac31a48a584da371473d8fbd0b5e22947848fa50fee1ed43e48ecb1df23fe478587351e0a405404e8ff48e1701ac22f47078e161da43834fbd806639ea765cff91e1616bc76584211f793b2e7fc8f0b0b5e3b2c7decef11cf63c242438f051df61cd43348fa50c723b667fe87f69d971ec442887bb0ff616bc7d28e7a914b09b42f784628f6721e446f87d48f6316bc219458f805e041405e426d9cf63c243d8826d1e123fe478587b30d063c0c2c7858d012a00942d785990b2e137477d850d0cd211c47de86368f673c2473d8ff90bde16bc12c85cb0f62109430f84531df63bd433485d30c6e164445688cd11391ec61368ef9015238540598ecb0c4209642d78ff11fe61fda136ce7b0f62391401e8ff91e1609642d7826d0fee1ed445890091de23c24278900e8f6322942cd85991ff23c2c73d90091de2011c015811f1e1209642d78595025a04bc76c8f030d0a09a43f987f50f621ecc2718817101e3c14185839b20223b2c1619013202b123470a501385a619ac17f81071df540467fc8f0b114a166c2cc90091de2011c015812f1e06138c78282ab091a0b2a134c25904d13fbe12c8feea01f3c142438efb1df24036334900b8c3e18da804cff91e16402402284f31c8940264528ff91e16166c2cc802b09e63914273812f1e05401e3108636a00b1cdc31c50038486066a452c05f1d62096c2d78e7b1e1222941345001886618ec7ffc84f1ffb22fc45848a58b5e1fd43d988a500c23bd42e98ffb8cd617da7fcc5af0b9239ec778842100823fe43fd87bb10a210ca7fcce7b0b923bc402085af1f493fde36d816d06c13fd608180bc9fe71ed44588fec9fe339ec7f7c03904dd3fb6335863684d700ec12e85c304d53fae0c7818904553fa62e0826e9fcf1b6c0b685069fcb08d410785710fd2237c4474fe38dea1be43c04fe18396030a7efc1590d863f760c286f11fb71f6c44c88c89fb3194433d4fd7842a084c178877906c53f5632982f09fa70fec0ab86c5069e1bc441188df118119fe2b185808c7b178414c835700ce0a4a31cc63d0b0a18e233cc6790ed619fa7e8c61f0c753f3e2d6865f0d1e1e027e6c5890bed3f1e095812904551ffe7e387fe90c3197425742ef880a0bba3aac5690cba12ca3a9c7530ece1d52004c009000621827e5c569095d216e466885a90ab1ec442a4fc9800e00042ea82789f8f23344514e6d8c42187c7364803919a200a42bc85710b93f1600380030c420aba7e1c7370c7520b60b1822a8f7f1efc4164fc18e6e3cf2767c6210c3e3b3a7dfc0090002174c220481d8f6622923dbc7b71039215e3d9885690c3187c23748019002233c40c480790c2201a7dec85b119a22b27ddc8cf10010bae20282ea90c31eec4304fb98f1a1bb240dc8cd0ffd201640d88bf10093ede44a87cf91761f3a7dac16702d600aa7d9c16902ca00aa7d8c15f02ba00aa20dc3ff08353ebe03582929f5b159423984ae9f5720bc46f88d09f533bc42708f029e1b19bc3368f0c9f4f084c10d81f89f4b09641354fa38ede1d9c0d983bc91f323e44da8905131b0be44c248f991f2263417a89149f430bdc17d8a2c9f3f19b43378f3691f30bdc17d88f89f3b018c033822a9bfb0bdc17d8a389b33366c6cc802f006637f26cccd9b1b4e00e46cc4d9b806200dc01e8d9a9f3716ac2d48081011200aa7ccc241081d) (ReplayFast.packedGroup 6 0x5841b1510b80be0a42869d0d30ae544262f08290a20f15442bf51058c8a1282881c4730a5944062de90ffa18a43f676c863aa1d708d487550fb88e62182866c249219943e623990f7837e1cac29650f5888a12b2879c14303a543c622284b10ef21422877c3b105560bba3e8c7d1108943b607582eea1d740ac874d01303a9439e07590d8a1cb3ef42b950e381c61282870c2530afd437e3ed8844a1bb06ac38984c70a2d436e2a384d6a1b3194c17747e38cba0bba3e7c7cf0fc5435e3898516a1ab088c0cf50d38e82434645e8890883b0ffc20e50cf849e19fa866c5530afd202640487f0a1971ef444750c9848e3fca85dc05b00ba08aa85bc24d1fe542ce10788a0a13319442585093803a024a83bc6510ce941d62228508a0d71e24831c543218d41261788fd50cb6186281bc65305d940b641a889aa037194c16282eca02f1cfc2dc8740a02b101485d500184ca41aa257c405095d0ba620282e89fd314ec84c4fe584ba41da7f0c403202d3f5e2ad8fe49fa710848004f99880a4122679c23520291f0e01987c291d3098485948e79d723d3a2b8c78f0ae1239601b8fe091c70db47e948df880242da452c55d21251c7638e88a491ab101483148d3a10e41d2467c563206d23361fb902c918f159c67948bf8842406a40bc623102d22ee3d4867a9133085c7eb488d807a3fa2444c5c11f4921262db8fa4860b097c182426784b2099a156c25d05590ac612e82b0855f097415745738ab615ca21ec42308790d3e1fd834e84f7096c13d427784b609da13cc25b04f111be212846e875b0fe41d642e387fa0b8a185c25f06150c1e12f8306899b0fdc7cc440f87ee103a219c421086510fe211843e8883108c2204427884e133228cc55d0a3112862b084a08fdb21243f648479092211a41ac849106920a642488288fa721243e9420f9132083a3f2c8990fc9219e44c88669077226444447d191321f423edc8990fb5004641d8010907320ec41c4815907620523fec83b0ff91f3641d87cc904320ec41047b9911a1ee2437c88d10dd1f2e44687ca917322ec45c486591762192405c8bb101521de463887690fb231c43e48bd91aa234a442c8d5110921d646a887490632354418489d91be22723dec8df0f79220e46f888290f3237c43c486391be218a417c8df105d208e46f8822916f22dc45e4837916e20da436c8bf10d9217e45f885e902322fc40847c9917e1f22435c8cf10d520ae467882a901f233c4074591919a16423d7c8cd0f5d21c646688708ecb23943b248e191d21d9246ec8e10ec922864738764913f238c3b2489d91ba1d922c8c89d0b211fc645085908fdf227c2c8420f8fde083a3f6c7f1041d1fa63f6820e8f7b1fa410740118f7a00423dcc7b900211ebe3d7801087570fe41d543af87f20eba1d8c3f90761146e2ae851a8a2f157428b44fb8abe13ea27ec55f09f9127e2b0849e894b158425244a38ac2128a236c42508d911c6212847088d7109423550c78ab615c22b6c55b0ad915be2ad856ea14f09048535091880242422c0c5630b01107612a841c8afb158c2be506984c241a281fc567207d41ee131907aa0b7100482d5073885e41ca829c38720a540662f59018a05708fc815503184a240c226fc69d09bd43162de8fee91630fe445844438846110a7eac4051fa90bb620282ec85e7101417944b38ad212ca293c5650a4d12162168484895b15a425644ab8ad212aa258c56909610d7e201835e86c7100c1b1436588060d9226bc42f09ad0f0620083c0877710041dd43b988020ee2149c26105250a3e130828e852b098414a44d9885e1362146c2610519142e2b3850a8a13159c28445078ace141a1aec40306b90d862018360863f099418f42c384c60b0a227c42b089d137621784dc8a07159c28145058ace141220bc3ff082d10661ff8418882b0ffc20a50c38ca23eb2297c5650a5d14ae2b2852a8a531594294452d8aca14b22bdc5630af515e62b185788aff158c2bf50af885642ba854c3832151419e21790669fcf159c7f34ff788063fda31ec2610c7943060318290a17f060485ec8930fb3231c3ec47eb8fd6083a85dc12f1f8e40fc7f8487f913221fa412c8c7104942e63298676a16f0acc1dc50b5848e106a859c063215a0a42858c24f033d1c2e02f870a85d31e04174822aa15f01ac2f5844ea15b03cc077802aa15716840118290a153100c368816106c1429e2ad87970ae142963cb854102864224809909ca147193c33a4eb99d7213ac2738e489d7339642798f4689b710bc26d4e439d7613cc7214e41a14639042798eb8a14713ac2738e3ea14310140758fd4a13f058c83f509d84660f1484dc1a903a542660d4855f2126131c441888511be23543ee887b03a6080427d50978f1e15048449095846a226c0e987e790921f9a849c1ad0e32131c28b50918e420eea2bac55b0ae9193e327864d0b59423e201816106b942362ad878f0ae21ba4845c893118b231c46250898ab608d42a08570a10f421c54b836b1525421e1b7836d16ad421661084c71845420e2f0861889b71a7426d5075a0ea2a8a840c79b0e9941fe2b386d70896142283ec24f0335136e09c84daa0f710b431685ac877b10041de50798422086c0cb457d849e15f283bc6210136164415788a1101320ec404507596f20da45b05073825e)) (q (ReplayFast.packedGroup 6 0x178414a80510ff6321c3e292668f6b100c202905505320a6c6398d0d0f6a488a635c03d22aa31aa93ac69120b13436201840520aa45542f0829500a20a646868072990733d420184050bc20a540288c8300663e943fd87c500e604246b44c83880633d420290550536320a669c40319ea101482a8299044a085c14d85e1052a004c0cf801f19a603740a952738e764942669c40319ea101482a829b042e0a6411285e1052a004c0cf801f05a20fbc0a94cc99992498466952718b4a0b0a937ccfb24c2348a686c1091a1949b6200840324d704b418f52699fb6060282ec69120b9499e0bc8074a4cb029c161409b813602f263bd255080610142e685d3052a017c63b52638b3a0a52930c401080a497e31680b3058549760198848a4b7456c2fb5155806600c464f4827a2aa209a8aec5b722ba212292cc56101ca083a92bc9ed06d627c23dcc7b90ff54956201840524a717ac0358294a4a316f47d28ed91fa1493e3f987fb0fee216c3e58ffd08de02f425c8636a49b170c919c041246510f62e9843ca49719a431b52498142188c2385247904e1f6c0c052458ff222dc3555243973e0db455552418d221aea91fc401080648f609c869d063d48ee05b9110a4733ff431a47c98f9202f2402c003000a0ac4402830aa46f30ac1b68be2a46b16c47f647c98f921fda919cfa50ff6214421952318cd609a43fb87f51ffa207431b85890be948be048819ea45b1a44839522b87f21c5444e5229904620f2913c26304c20bb234dc4d30a151a5e34d86968e831c543a05225862e04ec3488338a35700ac85691aaa44700f4133522185de0bc415b82810b59487e3b5867ea43b431c84586f2a437058c0cc52198ed2485e3bc8676a42b02b40518492a427034c12281f8a423093420a520f80ea48363da8fa4a1a31e2486840e98f461c12073c0e701d200aa883c24f0f3a441a467c1a90e2a0eba12ac255119d482e36c8364a413094c33f434f8d92056c1a751ff872647fa903c54303a948160ac86c309f5480e18186a1067548061c491ff8f4a3fca88dc3c9223520a6414889aa3fb0f9420a51fb9f6600ac1878360a3f30f9420d51f786260ef28fac0d520613b2e05382631d9543a687490c6a2730db489c5143905e450a8f9c36d02ae1b141a751cd83520f2438a91cca3e308d42a086a7211947be1fc87150c8a22728f6c16d0a1547ae11d8184a3d31b0c376513982ae44e28f3c1af03e5479609b81330455478e5b48b9922862bda8f0d12902c20c9c0cd51398f1e08ec89c502f87d240ba8efc7130a7241028eec1b523b711e429651d98ece19ea8ebc4b7183131268eb8c5f14ee12dc62451d7a3ae12ec25c8c44a3af29cc25a8a60a3ab197407b84b0a3a703640a881faa383056c8e051d188a6114415451cf906220fa8e6c82f0761445638c9114a39703cc14482f0a197156c0ac90cb0ae9470e32e91c2a3630bac1118364912b46c40e9486590ca2252827c0dd07be413a8e4c16d0a11471e0b18508a1a3431c868873ea1a71e2486951c5a15a0bc28e1c0f705e14706364834ca37f11ec0de852ca37711cc8dd51bd837208aa8ddc7670ed614b48dcc21d1f9546de1bd8ff3236b1da43b591a2a367236c0ea51b18fca20ca88dc1a90e2a446c0ea51af8fb21fa28d6c8db0e7d46ae15a82eea3530fe441787bd075e05548d3c30306c1469610e852ca34309f417682eb0ef246828d1c27d05e246861118362a2ef0f548bb519f85661f8e07b87e2a33b214c219519b903a21328ccc06f04e217bc1535197888a12c28cac72905760efa8b1c40122c542ee02290bb0055464e22284aaa3233cc472384f31e21463e85d8092a31b434486351038e3e440a8c5c449095945ae11a814322d642228c4c7df03a9461e0b0819aa30b06d42a581f8a30706fc1de5181828607428bfc885112145f63f28844a2f71e9c13751798f3609ba8bbd1490566106c1088215228945d63b99122a2e721e44478574a0531ea48145171855645060d49140a2df06bc0d8802aa2830f248a0516d82ae0612817c251205d45ae85e8186a2d31da43b88750a2cf1f3445a51658da61e028b1c725077a1a5e34b8780a2c3091c8afc7a9083545762fc915b903a1fd28acc76b05e1455e4229155912e15d28a9c729077d454638f85490ea141461599123043a41428a7c1a9078a07528a6c2312296044e1e48112a297150c3c48572a2930acc3b3876b077e087489151478aa21d428a2d1230ee60efa8a1c1a922831c541d8482d8ace20b289fc8bd107d44f60a58145005543be2a98249119d081e06f820721dd44ee0da9102a27315d485e8184a26f2074457513580de09c415150e18f3a154487051338ffa214a898c2b70c5d437e20790df030944be7d98362a25b1cac297512b849a0e447f9501782860602067c0cf018e00aa363cfb306b91926364824b82b613f2089c71503520fe42a18789046a156c4478891105e1f7c45e83b1075e074c0ea87410e7e405c04d86210d0a048c31b88ad100604742c882af06121b1c324889c8117022c1258112a25305841b050e38c8a438a893c0e902354496075912385660bba890c7df0fd5447e30a8678a23b1214249511b8e82236e3f388daa23303b408d5117835a1c641d85115835a1462889c2c30595444615582caa21f08541118198a21b) (ReplayFast.packedGroup 6 0x27431d4115822a13246c3877d0eda19dc017803b226e36341148d551a5a32042298d4910ae3592114c0b70452086408c8d6d0cd2041c2b385650fdd31ee093830a8883126c2204c6f98020be45d444c9899233aa183c11d060d13263be876d0cee361c08a91370992355433580b70452159c10c85651aa6046408387ee899344dc26444cba01a126c456885b19f113266c385b10efa1db466c8675201a132c26488ad1166216c4288cf90866126c666845319a118ee2b185650ff61fdc3e58ffd018218ec52fc1c30e5a155a3f7ca6d098e29a2265c09d0b6240348b3858e899316c42b1856718f6320463e809d0c3e19a480688ad1166216c3e58cf908e2345c25b84c718a9045665a8115196e126c65b80b71b0e1df4114876d043215a452f4115996a361c6588115099232b466385690ace42bc651845318de015401792791976096c04e84251a8e16c430f84cb1146339465b44cb8f5e132c2c844c9996a04542b48567196242bc651825b084a361c6a385b5007610cc4288cc70c3e1fbc3409067099232ea08accb11a9a32b42298c6f016e361c3be82290eda08642b28cb7022a331c33a81050cd229b26a6cd87013a16d401d84331096216c238861f198d351e2b385690baa174c65190af196133c62b385690baa174c67890af1a8d144e3ea887909f914462898511216533de2b3856919ee42bc6a6519d8f9a467293ec0b7092949ee2db8fee888301642ec8440a4f3159c2b284d920ce007c2cf901ea4ef217c67c526f8f1e431c936d08b0de1124605b84909fa716ec7e952678f961fec7d252618aca15a4927c0b30c5a121290bc7490aad48361b0836306220a142d651ed8efa1db433e519ba41a01e289bc5670aca44da8aac69120cd44de09784d8a1fb10bc26f47438f121d0a82bc72b037e0efa7fdc3cb07922b027f6c24d072a3fca7dfc26105413eee2ad853f0d4e15c484586ec9b2b0f7482d4d6fa33617da6a7c05904f134e62f08cec9a5f027430f924e9a431e8490b87009a3f1c7c2934d1d87e60b4268cc2cb05a20f641614d17813a02f268ac1b50a5d33e604e8cf899fb174c02b844099f3187c2374ced86a20a4a66dc7210e9932a63b88769194f1ae43a64c918db647b2647c44f00c2118a402c0390066367a3dbc2b903760ee22c3c12706160fd47d243058f6e161c13487f31006047418247b7860e20143db87f904cd319e7dd87f495ff14748394305860e0c142c6800f05611a260cc829d03351a1e3c8840f1aba1bb204fc09f1a5d18d62e086851f4a17d618483f5823a1fca13bc3f50fe63e942c385830612200413b43f59036047466d42e19a9e33ea04fc09f19be325417084ef19790f3e87e8fa485c335f417085c300823e943f988030f6a096c16a88170916355a170c2c519fd0b7e2e182ad80823e9204fccdf193e027c68a8c8f1a3e01042e18ca71f4a1fdc7fe84e909e634646908691055a33e467e861b0b2a35bc19a42ad994e01042e18fa50fe6200c3da825b055a345c16a8816855b13bc2458d1c813f337c04f924d1921027e66f8c9f249a32a401e8d050f6a0cd419d809f1a7a16f47d287f30fea200c40e82ad19f633f42ca85a50d761b7c37e8d390baa17d2156c7b5073a188416a82ac813f32a4396809f1a79071e0e68afe813f00f463385bd1f4a1fcc3fc87f71006047441b8ffd013e33b467d409f82461ed41fa839d0c420ab4158830b079e0f44182863505c20b7c04f86870d121e540e38349216535c63fd88511abd35be31d872d0d761bf47f68d829abf170c02084329abb211c4654821861620843f84aff85aa2bfa6a7c2d50f6935162ca85a50d752c26200840307fe2f545ed83cb161133d6310863a99db33f430d863a99b709dc2c58308993f48fc67a8ccb19b63514676832b193d351667a8ccb247e139c66d4c9f89d2327a67accf50b8634ba67ad23319e934a61e48bd499eb33d46488ca91a5233ec67e8d3d0c36335c693c66d1a4d34a691f8d29055613ac6a08d0186520b2267ad26d0b4a0c9c67a8c9119fa0b2267ac32b247e33d2553c36b06de2a9a67ec401080a499267acd8f09ce35d2667c5b704d21fd440e8cce99af09a4664ced90c6d323664688aa98ef18dc45a87fd1f491ed663b8cc90f6a16dc67a925519ae3e9468087f71ffa48d4310861f19fa49846a24d018f6a174c66b8c77199216dc7d287f5103a3fea673c5d319cb19a42fb4cd799ea49546a78c7719921ed42db8fa50fea20746b88ccf8ba6324a64dc07320ae17da649c66f0bed32363fe826898ef1ed466485b704d2332401c80410f6a1fdc7fe8c9318ee323464d4c9399921ed42db8d3d1fda188430f926e98ef1fd440e87f310aa1ed46648cf5006631dc2db84891ff633d43da8cc9006631dc00092551a9e35c46af849b08811ed666487b51b2a16f466782690fee3ff46498636999f188430f8d0124c23572664c7b519ca339c66786210c3e3322667ccf519ce49546678c8719ad323691a86210c3e323242bc49b0012215c7df4c938cda35ba646cc8d24c2324a2fac66b0be934362d88ffa99a7174c2fb4c878b62174c33485f7190744dc31b4a5f8cfa0464337810714bd31ce42b846e98d70be417d8aaa8f6b337c6698cf50806101482a829b18d6099c65e8cf519a6100c202905519061ed42de829b18d6))) (q (q (ReplayFast.packedGroup 6 0x4c5e98b8bbea65b093c2c0532b87160aa2994c3c70e2a4c9e353873ea64b0e2c991c09105514c8607c822aa63f08d450352df8a124b7c281531d9d860b5476a531b8476055c98153198e2606ac46dc73f11b6074a98bc6a717794c560ac90dea6270f2c95553118c1619e2987c7d907862104207530d8286061a461c8c30dd94c2e93486eca6131e3c2ba530790ee13da982d0130add4c0e85f856ea603040c8b552ff861a3fda8c6c16d06c945861f391608e8746343a152fd82b613ea97dc76b0ef21c0297cd1352271425684a857296b7055c0ac8b5aa5ef09f415052f5847608dc51152f3a026431a978c78f172d4bbe18f8338a5db018425652eb82ae1e3489c91eb0cde1f6c46480c2a5d31e2429f90c6a5cf151c2bc52e5898e13ea971c36f06d22fda3d9c7b303094b862a183cb1f794b7e0b384dca5bb0dd415052db840a33ca96cc15706994b5e296852703724162872c79721ca133296ac78f104d4b4e36184fc918722f446148278476209c8f952d18d8a0db43784df39be619ac6fa519b8066466a8d7d1af03014b3e7d98361259b04d41154fdb9fb60612965c72f11394b263c792c7830a3f6c37652c582da0d8a633cc671a9d4b0e1c282a8a583187c66b5239a4721fda95fc6210c6e3f1645688b510061ff47e28fa49f6f3edc0864d4f8bb2353a933c2130a11203e40787f51f49080611983cb119907fe442883e83b3091408c41d78072499c05f418783ae07fc0ec4183830e08040c152bd8352425a95dc20503a54ae62a190532026076295bd0af1fe20baa95ac00108654ace0598492a563023446952af96ee0dac5af52ad90460d3a955c79121bd4aa629884969e1b289450e8f01896a288a77fcf0d1e0219ac77f52a780ce0a4a952caa116ee0da45af50df8472437a951c54d0e954a860358290a507019c94147ff8ffe17da914c791047248a260bcc17096e309294fc239253b103c6ae86f097e305640ab8bf0a5371b147dd4e658cd63d1272ace651ca94a667b8866b1ee53996337866d1cc9395672b866b1ca94a5e0838e0aa52b1b140ab90b2a52718f4115529180be01741b24e099c12040c6d9528f8f1e08ec2ba528d9f5e116a941c35705253f4e01a8fd2a2af09048ab5229a3e648a42074db1806236c293cd27925063ab293cc66b24f14a2e85f85749f7b429c7de84cca2af1e5c8ab84cca51309447f952878dca3e42942c7cb1a2d030e36286f0817f030c00180bea50719b474e47b1806a01cc3d888bea503422c2ba527f83660ef293ec0eb05d549e63378e9ea4c30b9c32f525b848a07ca92cc5892469492e2ea85f7114622a440d88511f9210ca910c68502460c2a6b7cd6f0865481e2ea85f6a3db048c2344ca78ee61dac6534ced8b2e164c1a88ced003e0c7a0d7c1af027512be7f884ae99af16f466b45878d16161a8d5d227235547868239220a3b31dcc8ec50cb8476432a7f0c5a91fc1358e3698d6295cb14cc5724ce58b6233928eec03b08653eee3c28fbaa39316c492551bd846a481a8c2c37723c145ce01e8fa499cf16c4673500d8b6240328a7c3fd24b1437629d90dc8ae3156c2b8514b8f1e238a89dc7a91fe533c60b48cf0900b0104402469b8da61a6a89bc3c9119d440e2a791dca0cf09248c25053846a452a811c54d22053fb62a7913a902f097440b488d84b22232266c7970999364e3cf90529af3084410e81189ae708f446687d1021935962da88be9ac716ac2d48fb5005611342844d5588ee03c42564d538db647226a6c5db0bba1e021a6c6c50699352615990569a8f029c05182ee9a8715cc43284a29a5b06d42954d25849215ea683c7790ee61a7c3274cfd8e4633f20fac21b042607d267ec1b5099e153c29546258c4a121267bc065045533c61418362894b039432584a499df33bc08481071b4133be6f281031c4109e62ea82788ad315a4076822a926308e40c0492f925e24c42d64ceb846608f411c89e699b3156c2af8c5699a3150472d4c23984614dc58f84b51631308e60984b51845333632a85ac998f151c23991bb0afe084410a852d0ee63f2a65bc0e3097219142514cb58d261aea658c7990e0132b62b291bc99271e947f64c7584a60462572c8a522fe15ba31ac23503a5143e11a81d489bf08cc8a744cb86d60da457244698d0a0c2208fc78f047645cc90241158bde11a464c811f022911a6234848d0912455467b85650ad217bc6ad8d811af2143c8f68d8d1ada19a424d8c3c88d333dc21d85ef08b1108e12c888d2046205a08fc11f22aa108c2748d788847132c699411f995a00f4265813d19ee324c2b385650ad232c46778d4309d634b421784df09b2419c683811f004a167c34085a5090a34942118c750672323c19f8634884716dc12c842300ae3e943f988550f5e16442348cfc995b132c6568d33196313cc6c94cad995a45546bc4cad899613a466644cb99ee32b4246848719c616dc6ad8c991ada132c6c64cad995a45546c084f11b2532b66c08ca389ca35e2649c5d30baa33da647c29720d132062db8c9298fb16dc9194857991e11623f7cc2d17a20bd453c409b820e026a31dc0550f85132692d8fa4822b04549308229816e0b2a08acd8724fa045401c927b0ff61f2c1148d63013a02f40838d728453361c2db803924f61fd440e866b045233c42fb42298c3e) (ReplayFast.packedGroup 6 0xb6c6fe88f906ce176c2f787730ed60e2c1ba8c6b046e4c4c17c82f5163e26cc5f1861127961e1461683f10e9a0b24358935ea797055c2f793caa62708dc16d8dfd27ca2eec5d1931316094f9611b82fb0f1a2c049f28b9ea78b0b6c211876b278a433c63553c585b637f42f7817106ce0dd498793fd14ae290c50793c526271e440ab9313266d4ff617b878d140e28fc11793e582ae4f2e061931391921f6c80b530f82e228bc5018a2b212e050c9875097945e28dc5018a2b14764f9482fc6c507964a72528cbc5146329445184a69a0be29a25e2cbc505f20bd4610442388460e1416d86152795417e82f82fb27f92f165da82fb178929a69898a7094a3294417b8a68a0bf309417a8bc89bfb425c6fe8c2b05ea2f3a6fecdfd20bd425e84b8a76a7970e2c635d3cb18d627c417b89eaa7fb0be45dc53df84824c7a520c6c314814f2e56689fb05ea2aba9dbcaad15c60be44fc5313946a0bdc52a50979bfa296262fc2c90836029c10893e088470a7421193cb054601ac2304423870a0dd41b380b702e20b6c31f861505324edc1e183d907e20b14196832f18be4c4c2448423212e04246fa866d0389425e9ef866d27d2283c84b8a70a6274f64989866d038a04245078a7114ae4b8453c53b785b6185447c8611276e0b241318627014e4f3c32f85ad062a4f8410d821d036e4f7406d802aa7bb112403653cd9bca4f3477d53d99e7e4c767b993dd1d31108e74c931d1daa3d7c72884231ee9452e337914aa62737d408493d898f71a1463d51eb87de05240f94ac18796437a171c0e505c52a06542836b15012ad6560836b1569380e9c1836b1249266e71e80391c051fa64dc836913350b6e04793b8838b4fa49da8157038a309459c931318c107160ab86c507f6156c11d91eb25921f543ec8823113a224c8f990c70e6230b459f8bd125560b6c0e287e8a7f70f6418687b6a7f30fbc16851cda39a20f29fbc795081d4fd61b0829706c94fce05793ce9f2719b47c953d7808200f47244c5f98be4f5a9f8c791081d2ffe58e8bff079230a29f7c12f02a54fb69708ae8a6c31dfc3b9877d0ed60a8c164826126c14f8e2f1844ea7ab3c9c3358f24a76b2f8c5fc8b0d25c22fca62fcc5f27a6317c9da879327aa30bc9f18c02a7d703b425653d7a7ae30aa9f4c78f0f2230929f3cc2d163e4e3c5f1529d8f224a729f2c2f7047208cc53f53e3835246f29f0c773058a0ef49e753d99d523d342e193d8a5c72af41b58acca46f4b8c91b529f8f224a7a9efcea91f2217049ec47bb80661eec13353dd8b7a48ca9edc06727513b06039805700aa3b0294cd2990cde19b47c653d99bea3aa431d8ec8a7af317c9da92e118c54f5617b92e117a54f4e120823504762a129e8ccf123f50d362af834ca79f189c16153cd82f239429d9c59327654f2e15182a906ea4ea29e4c62705914f1e6168b1f079230029dad3b516414f16119823915160bdc53f53c387e21ac484053c199e23f82997d345265d046e109811aa77f175476053bd959608bc58e53bb84c60b2a9dcc0d5022d4ede2ed85e505454ae611a92b8a76b2c1c17b8b3ca767165432f53b18b761ec29d4c77f0ee61df43b593a898bf317c61382f717954ebe3bf877d275b0294051822aa757135429553a9a0ca0a529d3c5411f794d764dd89a91356251c4cf87850d4e1584361935ca74b0c346ca93a384360d820b6c16d26860d929d0c02502a54e7e1b6938ea6cb050c2a2878926c94c261099308a73b0dbc9bd539b9f561d029ccc54126054d8e2639362a72f0e1420b53958a6e06ac7eb539380de0612979c21306c146f62a192f3237946661c29198a723224410287df03a149a693486f0a71f1e141178143271b1a9c9bc538b8d624e263b9876b0e994e1e1ed927ea12f42fc1029096a4ff0c5493f413f827e4baa84bc143212d4e161b69198a70724ac1b68992a363098c130826523614e064338844a66b0ddc99a4d5d84660f2c4668d5d26a14dfe2cf85a50cbd4aee11792bb081d4df62a3852aa61f08e43c887730ed6055c9bc89310d424c3a9bdc14304720f2c2a288cd2577210442287d90fca4aea9bcc1570d8a4c2a9bbc2130a0d460e18a9182a6eb0d841af816905214c261118118a33308ec984908b0f1e46629b9c21108354dc60aa850a91b7151446d536f82ae42fa08dc22302350d36361922a827f08ec2ad86c502ae0fec3c68543218e224c44787d9104a48ac44e8181069a47cc387813f00620c2c02a80730f8a207a9b6c1b307b64dae18683bca6d30984132835ea6cf422c3775365845e431c44988910fb21f7c95dd2bb03014d8e90284f710ea21ea9b0d06526bf189c2d6535da4561c541e4935b91a21cfa9acc55f21ba1c4c44288dca6af176c30c5355a26e0f240d48894999b19646665353862a0ef29a8c7850d4e1bb29a7c541028615bc85e817ea69b1dfc3be8fc702a54d2e1c686af01d14c3e987874ca6930e1420e52ada55a23029a3c04902a52006400830aa68b10bc2158502a6870994217869d0b594d062188492a36f0dec8db889984fa226299fc6170e114cf61c28ff2a333209c89c919901854cee1c283e9082d4ce61888360a66f0dac0615335862244a285fc23b028642fc84453338e3206b428b533184c6098493e532f9f6a1422379c3030d3d1bbe37987590ddd)) (q (ReplayFast.packedGroup 6 0x6a42a190531066041c3f2850ea3d31dac0e9912b23d2447ca0451e985ea0bec88f8bd0978b447c09f82d107b20f0c83f93f90ed6074c89582db1bfa29a497c93df178a1c548b8c6a70a7e43425e2cbc51495384e28589aa83a7447c0e94dc39c26040c6e1405980b209ea89ad25f05953f6e8d4888e91c717bc06146e182b23f6c8f4434d85ee28ca0e9c1d3027e4fe20e9c76b146204fc83f82db18d61b84471823705b637f41ba930f03a64e5c3c2834d278e4f2c5dd8c0103524aaa879c54521e5418e3c29062869b0bd49ce8b0483a70dd4987823705b637f431f82fb0f1a0be4a0493cb175215140a181a907924d540e983030fba3fdc1a68a508dc304fc370907f87e20b42370c2db18d6238c97c82db271e37f484b8375261e07143708a57141e28dc525836f119a473c8b846e185b60dd498781c5271e37f484b813f0c7e2f1495681a920fe44d41b78a2f22e220cc41788310fca23443708a4f229e05d492b46e1a55a1b8429e93028dc31c541fc90410dc223742ae9303998e294a956cfcf140d44d616d8375261e2f140e2938f1bfa425c09f81a9226a28bc955c14322e220cc3f292578a8a074a8b8c1a90e2a0fe431f8779226e450418182d71fee0d8452881550abe1b0c8595135838a4e3c8889134a0ff29a42a190c7111e0b2c4179170978b3e8452441c5838a281c1e48a4891c71dac51882db11c60f0c6fe8c6b084641fc1f8823706da2b049f382db1bfa41fc47183f118d62f142115147a736450289ac2f7119a3e848e68a02a0ff0b6c47183c307e231ac9c78dfd08460db45609402978b0db49af4ac18d8a0db494e85ef02ae0db489a92aa940b41fc2d648e3827e0b42211cbc527f907161e383cb140904fe92b93b301ba1dac51882db027e451c16d876b2606071421188e318d623e406680db255a0d9c1ba8bc526be4e5c06d88f9019a4ab41ba8bc502ae1b141b38109046e4e2a471c2db18d61dac98181c50846033406d938f212e4be447c92ad06ce0dd49fe815711c619bc5078a5715820f2c89a48e382ae238c061827111924e4c15141c5838a4ece16d876b225604fc8678a68838b037409f82db038a451e3b58a31228e29a29c7c239045e281a0e2c76b05b64c0c211938f03894e5ea0482f517a14e3e3b58a3111f231ac06680db255a0d9c1ba8bc50d8a4d7c9f382f527894d7e17d9409271e4f2a0e2c76b14621dac16d813f2606108c53488f90ef24d7c0e253919df64d867ba86e51ee14d7e635837527fa055c1b3909726be0f0ca0190df226b44d4914535f98d64d7c9bf93b326c14e2e0c287db11924d429b0c37527fa055c1b392f911f2425c9b0806f15824f54a0182f728014d7e164865501b6033447c876b04c649949af8ccd062a4f8410881b70afe00ac7cd848d089211729afc43527b12b065078ac114ad4c4e1ec83bea60728c46fe4bfd8e262ff2413c153066904fe92b82db027e108c981876b2256209a981c38b027d4be69898a5a827f1dac518813e838b502c0e252ad9f7e1de49e881c4827f04fc16d8423104f1de4a0681c585520a8402f93a8827f03741ba88270c7e0b6c21192ad027e0d9c47c8c6b038a2f165e282fb27fd209e1ba863f05b6108c956813f06ce31ac47c93fd038b1b140ab83f104764e2c9c494110d424d8403792c8827f31ac09f837506ce15ac97c8827021212ec0e252f9978a0bec9da413f86ea31ac1b392f9027e4ff43378826a5f3295c9af8a36904f1e3c97c88268adf08ec2b7939126054ab63b58a3105b637f492bc4230cf13ede7db8572a3e31dcc9e194110c9d1f3e3e7810ca0bf07a412b4fcf85ee280a5f1c13909b92f16a038be288471dac2118a3187ca4e5a211c42320be024414f8a31216205849ed4a318846417c048829f05b6185447c86110bb617bc3bc8a69281609c447c8779052a4f6c03591c720c23f3c6fe878f146208fc5e2940f27961b0ca048543218e224c46286a70dd128c63c78a310d86495c52d91f1140d41860a69060a4af495c1b592ad266d504e09e8338a5df0f64977540f85f60bd411e8ba317a2504c58253e5913a1cbc374505f88460b6c3bc861511f2502c82f53cb963e4e8e17c8b00a61f1dcc3bc83d924ff0c349d183bca0bf0b6c30a8c6b1bfa23e430885db1f9e49fc82f930f281e4f2a933d2670cfd4f2e2ed8fcf28121e1411b85ef27ca0be45f193cb163d4f969f28bbaa81330b417c8bbea61f0bec17a836f17462f449c78b04a0bf176c308861511f249fc7e78c6b2812500c30a8c6b0c22417a93fc77324fd417e47c85db0bde1dcc7e7931324fe08e4a04930f05ee290c82f8a0ea82b0c5419a541387961b141b5929ca28f1dcc3b583f1228d4e4e3ed9392a8230fc4653540f86da501c91b53c9a49a3bc293fc3ef279249faa06c8f928174da406680db27a14ff651f9257a7fa290a522ca4524ae50261b7836d147d291652c89fd06d22912a03c2f9173d50161f69034a80728fc52d938f140d500650183cb1475425e3c8878d14ad3f3e3bf87730efa1dac3bc83f105921d3413186b1199a189c7e7413f98d6425c9af8a57140e28fc09f8a5aa7ff0bd45d153fd85ee28aa9e2cbbb160a35745e8535fa6260bdc9708a0e88470374211527f87de49fc164531394760bdc53c527f84c6499493f85ac884718542118e8f278a) (q (ReplayFast.packedGroup 6 0x13c469a4c898ec6080c106875b24d131fe3b18203041a1d6c7ee4c71802a4e8257fc5dd0da616b2457cc3f0d4e3102435cd911b1631c469886690ac2156c57f84bd1ab221ac24388af1afe31e639a863898e319a4a2d8ce08b5f15842ae85ae90db21b442c4c6d8ac215742af855b189a111461d41d985a6494a062c0c503b12bfe2b0855b28de12f442ec86b10b9215600f815284d710d41358d308b5f216442a885f109611b40018432897f19bca2d426b9b22165c13585af1096214c64e885b0ffa12fc6448c7128de139c63c8c7f0a3a41cc4468c6c897f2134435884b10b615842ad8aff28de12fc08291331916122c66a45af8b5e22fc6448c710082409a64ec4ed1afd2bfe674810928ad09ae6c8826b1096357c670426b89ce09ac42d946f0b2e32742768d7f1aee2bfc6ac4c9d993a13cc6504c9d84d619b4a2d426b99d2139c6af884b10a6216c3fe88551af63544135888d198909ae2cd85990ac21574022812f005602542368d61015202cc64e826b1a0535462b0855f00a2018421f8d508ad304442b45475815200aaa39c0a7005551c605180a91f9551be2b0855d0c3e11aa21ec5610abe10f2a36c12f005528162148435140951ae3d38578a8af15842ad8d5f28ae12faa34c86d0fed516e2b0855b28b5519e3458308a8cb1e7c20b54218a3e137426c86d3238d20262289420860f1e8c2be43058682099c18287f30b1a0c1a12ec25d1011439612090e4a8c7100c3688780a8c3093c2bd545f8ed612c27cecf9d0529517636b8508912b06a444a9140a5274a4c7ea46998d321a543c0545b9abe515c25e480f901e0bf2a2cc5e105253eae3c2871522823eac39f545790da213aa2ac68f0d1a1e02a29c7130a721cf2a28c6130ce9344e3d0826e9a1f344c687822aa89f1b3436585aca89b185c1c682a8a1931e941c490c89e073c0c78584e71de11bc636186f0a897111483a9449844612c2969c15925a5511e3019446a8871e4ca2154478c1a4022a22c44523a9510e11f84bb0ae932c63568cb0a8831b3c284407989aa14ba03bc079000201daa1fc7a30af13e9e284932f01963e9aa1ed439169e289417a8b76a877179c3c05439a8720bec17b8a14a8732d1c17c8a1a8297052c0a28405215a08ac0d8913ca86f489c01590ad00be0bc2a1acb79144e0bec5cb543384c20bca92dc5a90b56489401547d1847a04343e8840ea3d7154c69240d1842a0874068925b23d6054407354318712105a529c7730ece19da510c6010c1640221a6c71f069a294c3b38a31144129b606e81fa869b1c7c8ec834d14d9361e1f88752822b04546c3542f849e50b63d1867ea8571e8433e47b98f72099aa14c61f24693b765768af705ee2bca092c12502463b72578c3c715e147de059925f23ee00aa5ffcaf316f60f245b24b3f878e2cfa589cb1317fd509e1739416a84b1e4c3c48c2c966b15042998b34a8230ae4a0852618c4e4982756c5c31d594f2e0f793caa71f08dc9c753e98f1a4fa29e1c71b27854cee3cf933aa6731b5499c52d986da4b628c1c72b23054e1e3d19208a66b1b5499a52c58e4a4e1a950c6db2589440e2f592a08d37059c34d48218e4e440a288c55d0a21097e12f882096b30dac5ac5423885a31baa10c48727d5507e24682d082db05b47f3541d9e224934741465f8bb6197aa0dc4451aa55066022934ca82f017c9ed541183764c4aa07c3f1210117962f2828ea81b0acc98948098c46202440b53bda77a2dd2a05c30d212150269e28b76a4c3179493052bb82864aea9ccc23502864e62a03cb7516ba0dac5c9540184825002a01cb7504662bd2a00c23515e544ce89982dea7e74fcc1cc53ff867a4aac19b53fd867a4fce1a8833aa7cf16dc7cb4ead8b7616d475653df8b6e16f42e18f50a7b7179414853d38a0214ba9e5c04927dd4f165b483c515ed4ef65c882f716994ed68f281c0a7671ae49d94ca78ee61dac3a68ca727671ac4327539ba55e2e5a9cbc6b519614e4e72481791de14e2e7d8819ea7073d347c884e71f054de606a907e97c71a745f1535f807a36a2987c5bd1f494c0e19a87490671494601e9250a5df16ec0d04e038d72172a544ca891c054a761b68bdc951b0db49bc4a8195022a32701d3d327792b0e8f284d895771b0c94e4a8186de2a02265c4cb15860dbc55d47e99c061fa2956c1ab0a6e18d2701ce0306de4e0a955c12d02a533460a18cd0a4af08bc8c0520d86ea4da490651e9885610a422d502d856a031c1654a89a7a608e41198a88962740b41e383cb162540b660583c5167531be06a8492981f0acc0d983df077d2fee15983e105912c3e38981ab0a7a145a546cb0f06d22a325fac2b307b20b225ecc12f0d3d2f161f887730ed61d34a0886b1208d2d06829902d22812b0e2658bf492772b0c1b48bd88fd31fa449d4b1796820f1c1e58b1696832d041e28c0e95d74bbc19e477f95d60da45fd42a78c2a0a9a3bec1c514b5143e3bf877d0c4e0b0c9f980ab0455074e9cb82fb281104fe0e9813f0efe1df41c582d105960f6431382c327e602ac287824f045605849ed8091053d143e09f82cb05a20f6415583c320fe074c9fc876b22560b6c5e291e924ae447c53493cb0a8631bc8a081a91066225c3f29053020e143a92bc76b03a644ac16d911f05f60bd4534898b130e2c145d681132282) (ReplayFast.packedGroup 6 0x80c3ad86bb0d1e1a44239854f0a5e34d4598821d1812430c1e48c55090641040458ade93ab15742ad855f04d63134099854d0aba156c2af8c4d0e3e11cc96b86910a51274e0df89cb8e560ef21cac39514c907f6435855f04d6156c4e98b3103fa2b7c66c81330d6a0e3c62c854513aa272c1e58c1f14cb093420c49cb84d621ac66c855b0abe274c59881330d6a31642a289cd0d5e272c35b8ccd0aba313435087610416080c3ad873f11b21f9423981d51f9603b40838a6693ab157c2ad81330d6a316435087610416080c3ad83c30e7e022e46c87e503aa02dc2af855b020e299c5c380ed0115274e435855b04d6157c66c89cb139a157462689d3026507f6135886b19b204cc2af855b03fa2cc44e589cd0aba31344e9c6b70d5e33344e589cd08e63fb425584470e4d07f62af855b139627342ae8c4d0d421d8410582030eb61adc35a86af18b2333424183c3079230240fe905690d709ac6638a6483fb0aeca2781fc8de70f2c241426b8de609ac11181330aba156c43589d513a611146c585c90b8a116233ac5c50ce921ae1358809842a19fa379c6f308e6464a379c26b04461de42548508890715148d690f288d7171435d426b826609ac8cb846b0d2211fe2228c9c88d71de422292de887f10b4695426b9f5a1dcc135821b08e64f4c256426b8ef241d2099c13304d64b9c21f826b026621ac6c887690ece11ac2bd8211042614b42848e43195511ae099854704d5110e3b58769289510fe13581330ac2157c21f84430f46331c61b444384d64b9c099443f84d604cc6c885610abe10fc35384430af219fc2a482151f5a30e2221cd910d4e09ac09985610abe1e7466a443f84d604cc3b592e684d704cc435826b1b22157c2ad843f08863614655886108fe10bc241844517861bcc7e5865118aa202462b86a718b24de417c846a901311142af855b0c2e2e1a379c26b026610fc23f842f01da11ac241886b1b0a11540848c84890711fc217843f1b2204cc2218cab04d6157c2ad845b095612b43bc822301e241d44e58ccd09aa3e6c5c3447f9b2204cc2218cab087e3f746c88133088632ac21f85290a6232e409e826b0abe156c2158445088e272c39388af1a2a2cc46bd855f0ab6272c1018d351f9630243bc8ccd0de64d52221c86b08fe45f4221447f826610fc239886b1b0a114425584ad0ef2088c07880f520ea10fc214813304d6157c2ad89cb199a135421b802a88d7157c2ad890f14ce1114267847e888704cc21f84730a52123464b843f10d6157c2ad8d85190a11444048105193a299a21fd2691aee120c93484510ac2156c135886b0266157c61989c11386110c698855d0e4e46e426785ad0c36352c6428d5900ae10fc42c885f08d549a64358d84a37314bc10d85051c8711446c24d7f837200aa698c86b1b0a09ac2b0855b138627042af8c33026634c42678d7708f216b26bbc55b0ac2181c5bf4d3184d604cc24184510ac2156c4e189c10abe30cc281847915fd120e0998d91090632ae69884e709da35dc28e8d7e99170e3c0ce44838ac2156c4e1844308b6118c2ef89c104d6157c61981330906133c2d68d91237215842ad86a70b5d31b630b8b7e8b5f2dfc30b8c44890715842ad8d9104d604cc221846308b6177c2af8c331382270c39385270a5e086c28386cf188a1a9c9d08c4688873644135886b026645f42b0855b138627042af8c330ab2361422a85af088614142818cb90436084c112816715fe14bc24190ba8887156c2b0844301122dfa221cd9104d604cc2b0855b10d645f422c85af0abe30cc6a98be9099e270c4e092690436058c7da8ad50886322c29684830b5a180c62286a986da32222d7c5610ab6270c4e0871f0e4e311c3018c6c8887157c2ad8561186649a40b18d9110d604cc8be84591aa6134428e93a1188e1a9c3548c450c06185c953854f0ac2156c56a8d910abe2c9c0a981431c8632ac6598caf0b5e110a9d0c54d026549a66c8826b10d604cc8be84590abe156c2b08c3313862704284944115fe311435391b9988e469623c854d091d45f622b8d8498db1a9c622447f999a12ac258847f044651742d648af843a129c29741338ac215742af855b026622bc6268c3b18da3276282850304461de425848af8aba157c4578c9d18a21e8c5324c9d8abe157489988af18a61a9c6c848afa26604cc4358d91193a2e1422288ae970b50b4367937696fb45f420741338aba157c0998b7d170a44cc6294b858abe2df42ae8d91026629943d186a718a12996747855f0aba30749048a6505f62e1488f8c4e96fb04cc4358d910ac2157464e844509fe469445787a30e02185c5be51a5826644ce3ce85510af130f617d8c3c993b3a3c2b0855d2266084c10a824f04921424a2087790962304c61f8ad3164a050c64e5133a85a19fc3b4876b0f3a1424a2488ae89bb01149f7413384d6156c2ae8561187631b42af8c4d13a610bc6aa8d8b02663ed426e843708b63e6c5c54d8ba8ba41d43bc86d3095634ae23a85ac9973362c69584f31971362e2738d8aa25b088c2854fdd895612b43b9821d0a5d362e2758caa9af7153462c4d61895612b43b991a48a53149c29487732371354669790c49a6b06fc8964d038a9a149a66accc7187122be2b0855d115d1c9e39187270b5932863288fca993b0dbc6444c8b89e6))))) (q (q (q (ReplayFast.packedGroup 6 0x151c099846d0b8a07d422c846300c2166c2cc85790ece14b42818496897f07d42488e8f011604cc35087610ac2082c101875b0abe304461c86f315a111b60fa85af09223a3c04581330ec2158410582030eb6157c23684bf1822156459145af8a9634922accc390d42151437983cb15a250bc61b93350dd60dac5f344bf82661a34348868f03ea141c10d937c88db07d423684918f3a15242bc446d826607d435d87a325cd10f629587670af107d604581330ac215742af855b187630cc4e089c3097e07d421e844d0896124422a846d15aa15640de814f207915662b0855b011604cc25f81f50abe30cc21e844b092211b456a81630b5e141c4e089c315fe157461d87270ab116be2af855b0ac2022c6198133097e10f4225849108a2270c4e0855d18761a442d685af234a1aea2d7c55b0ac2022c636849088db15842ad8b27138627042ae8c3b0d421d8410582030eb611b437e85af0d2216b442f86b5188d16be2af855b0ac230cc7f38be90b5e34422acc4790a5d124635481330d5e15842ad808b0abe30cc35486cf087a112c0fa8b27097e270c4e0855d187604cc35087610ab2082c101875b0b5a124456a81430df63194661885f188e1c7462186691989217e24183c30792301415d90568df72b5459386a10d6a0cc4623870909061e941e58c14892315842ad808b0abe30cc35486cf097e157461d89c3138210f42258727089a07d459381330d421d8410582030eb61bec09e885f08c601340de86b5071e0cac1998c472022124242fc13d164e270c4e086a1008a064c0de87090d6a0cac19987a50922311a37dc55b0ac2022c3548c8b01222dfa354c43d0abe156c2b0808b186611340fa8b27138627042ae8c3b02661aa410881bd08da2b54043814f243511b62b0855b188a157c61986a10ec6080c106875b028611b41b385af197e2fa41958ff68d5315842ad808b188a12fc2ae8c3b138627042af8c33087a112c39381f5164e04cc354852b0a9a311c35d868d1fce40fc37d8be88d5315842ad808b097e157461d89c31382157c619843d08961c9c09986910b5a476c09984bf0d221aec2ad8561011615742a68c3a837b06f46bf4503808651d221ec55b011615842af8c33026610f4348868d0a0510f62ad808b0ac207d425f855f1866157461d81330d5210f40b191c728821da435d87710a9a0fc43a8443d8ac2156c2af8c331aa62fa459386a10ec6080c106875b15aa10f42d78c4508db050c985443d8ab615842af8c331aa62fa456a85af164e27042ae8c3b0d9e51040b38143139632bc65286fd08c2330c023843d265e216404a847b10be11b465949cb809a054a2d7c36706da0da42d78c45182a1b3c3d287088d53156c045856103ea2c9c25f855f1866116422d86a91396058c8e3809128821da43bc867b0c31272e25f808b0ac215742ad8c3b138627040fa8b2708b21aa4393845b00de157c6198d5317d217bc0998ad50b5e272c3678c7f1889272e2b0855b15aa17bc593855f186615642848213044608940a18c89188a1bf47f19419194916be1b685ae8d5315842ad855f1866354c5f485ef213e180c56a8c4502861aa20fac08b0ac215742ad8c3b0a9e07d2294c243033107d6099808b0ac215742ad8c3b0abe30cc25f89cb1382270c4ea8529104216b436b8437089614247d3833303e9275641085290096032c7da8a049397037424b44bf826617242e289cb1b2e34fc25f8ce8939719b404581330b8a15842ad867918851bee9cf8ad484d746cc39f408b8116110c135449191b60ef4589426b94ca09ac248808b0ed61d9c09986a10ec2082c101875b0abe156c4e591bb08e63fb43a38fcb13aa2cc435d8c59042a088c82e87a50df6066c60f86f315bd272e532826b011604cc3b0820b0406157c2ad85c90d4246ec3a38c591396315488f8b8694cb331c135486b84a21052135c08b0aba157c2ad826b08863132135c55f01161e9c2ae886b189e19b40998a650b8a09aa532c08b0f3a299436f84910d7604ca532c08b10d615742af855b189a1e8c628486b8886022a3d5c7ab06de0dac55c47ab95920db45ef449181162b743d5879d0f4e1e8c53281330d261da435087610aba080c3ad855f10d6314c60e8c51092251842988b2f0dd60d9c1b5912917dd2cbe2ae855f07860f2c1e38b2f1f46301a375c73f227e4fc2248c55f0aba313c6288c1d18a604cc350876304061d6c2488bc30bde1bac4658847119a0f2c1e38b2f258a301a5e1c66f1b0921ae04581330d221dac3b4886a95bb2994099869101161dac3b4855d0abe156c626886b888a21aa532c1330d22022c3b5876708e6275625588af1f9521ae89684b08ceb11cc2228d60892315742af8c1d06de2b72045c86b011509ae3378d9683fb0dcc81c408b83fa1b7c13581330aba157c2ad8c4d13aa022c2488b310a521aec2e48473091d14a634786911a5912462af855b18b215642a28c6909221944a2a86750d7512462af855b0aba31343b0820b0406315462c86a108e643e42948c090d220f2435d8a650b921242045c26b0abe156c4ea8c590aba313409986a10ec2082c101808b0b92171483b8c55139714c4239854f09262cc405b8a6507860f2460481bf1a6a136c4e54a65a3664102045c53103fa1b7c09989d504d6157c2ad8c590aba313435087610416) (ReplayFast.packedGroup 6 0x17dc2c585d50612321473441c9878631a464582af007e04f42da8e99066a0ac4705810703922b22158c26500c210ac021802b027213a475142af881231a401f8c8b0dce1b8c2da8c57012a10cc4258853109a200c3df87cd102a20743b185f70b1217542e78e0b014e3a640458cdd1ce239a41588c8506020e8c1b8810b02ea0aba645c4551d4d31a622a8c6908a63d2a1d2c26305910abe1d282af05ae42ca644cc8d190131a62298c691d1112062408fca990b0cfc1b58c7fa4a631b616982fc98d316dc2298f3f1e9a31961348c598fee1fd47fe881d190216248e445858b0a10ca62bc45308aa314e93c8c41981619bc9268f4a9817493479f4bb1896e2b5a584c373049a46149084a5d82b21ecc9694889a70e50bc04948378ca24f8a416c0eb05e11dde0b1875b8d9e141a30ec2350a6e15ca206c26d0c323c1a1a3c405049e20b4058912323d631021a2c161254d0b7636d918c81330adc7cc4097a18a1fdc40887fb0f961fcc40d85bd0072041c33681d7017a0bfc18087610016025c04c82dd046610342c4861d04f60d141a390b28e9f297485745878526415403182ee88d3093c0b0837f245d100618690a887a30e44908439583520f240ea43058f4a0e5213bc0150086444a13ac36922d908a651482fb16f508962de82d50cda4afa0e3c0dd03f100360068d09247e35d40e38d7d045232f4195822484530034684923f1aea071c2728d7c844b138c6c741c78eb608a42468c9519be121c6c482771aad003666f800d08d2071c3ad8229091a0b3a0e3c1c7060a089401c8c94838f35f410b800d1a3611a467f839d0f6a100410f8405197a07dc0e34225801a346c2348cff073a1ed41128777044e1dbc10b821f07a20cc43a88d0f01ba09d21e8cd7d0ede003468d846919fe0e743da8777080210146c7874f0e720b545d843059afa085c3b7857f001a346c2348cff073a1ed411287770802089c10f83051a1e0cc46c7874f11121ce43fc8c0b106e15041e84469801a346c3ad82290802101492f8d5708d200e464a8d890b7a09a43fb8ffd091a35f439d8fd088d31014200925f1aae362430f800d1a3616f49398fa51afa1fec3fb87cb1ffa11a47e18d8e88d316f43ad8229091a325404e87630b0e32f213bcab91ad1003666f87b5042e087c112822704ee0cb468783410666363c2e0875b045201341f782690fe6206c08e8469001a049c13d8d750baa4fbc6c18457033d09de5848c9519be32f401e8d89218a16f43f982cb02461ed4200840524be09dc6ab8d8f084a187c04e825a9613337c65e803d0eb608a43da82c519fe362416a930f0fe6200c40b84891aad1d6e9268cde8b0f027430f90c521fe1fcc3fd885b0f9611c4060850d079248b42c38d7484ef0b1464a84050802497c6ab87b5044a089c10b821f065e337c68783410eb609da13ac3411611096e08e825b0d0a048c2c887af04ea11a2628c56722c9313e573911f1545313606e93f8988b1e9c33d4c4387b20b1a1d5c1a907553106110821f043a086c108867f0af61da42a393b50a0d30fe1ec8d48987b02dc26f4c3989124faa61bd23715cd30ce022946c98630fec0ab87ec983f3a942788eaa8d4b1a94319873c90eb086c1de44f9a18e13e443a8890983b1b54188836498270e245f44c098f4a0e4c603c3e5082d2fbe3d2943097d31ea420b4bdf896e414a5e1c72526a52cc61f69464965f1ea49444b2b86e61052592c3e520512c8e3688708957316f455c4b19824e519a1fac12707ea519a56fc5b704d12b76302860f0b592b4e3b883bc9593467405f4ab980723542543c59d0b2a18622cdc5a30b361862532c263286529767f38fae940b354c88192a093ab10143d386530f01272e2018165259a217e3688360901f0c3c1ae4759a2de07ca170c091033908a61148759013e0b241968d3d199616f43ac82c90452027c64f8d0519f6188417087b51a160d0413487f30666200c08e8d41055e003c23442298eb208a23b1c037039203023b0c5bd199243123adc61f218a00e466b87fb05f24a123accccb1a7a1014200925f1a46187c6938cd68eaf397c7a684e91f051d0e11c823d13f11bce05b84968ab31e243a1454b837204ea28bc5b10cd6203a25fc03d099112460da82490a9607da236c539114910f61098ff2841b1d643ab84c709f6145c105c88510f5080e11a90e883eb0e1481c40d181a24132099c3291fed022e0fa8133041a022c2a384910b9215ec2bc82110f46490421e408b826608342e481f501161d842b0855d0416080c3ad855f186211b47478c130d4215442a98c41164a12fc379867f285a2b4c3b486bb0d2240fa106c1f51d1e022c09986a10ec215842ae820b04061d6c2af820d1862304c23685310ab2310425f942d187e154c59283cb0de6236c3758ad30df704f41b386a982c641f22acc55103e912fe1278ad304921bcc592446d8ac2022c2ae81f51d1e304c2bd857904a61e9c61e8a5c841b07d4099846d0b32166c2e2820d0ab20844109824f0d5215e421e87690ece14b425f84d10a12125c231844d0a051aa62a381f48ab315640fa420d83ea08342acc5470af50836099846d0b8a022c2b081f50b5e118c0378e8f1632157c59186a10ec6080c106875b0422093c54385591fce2e1454092c7165515662af81f50b5e022c2b08b2309a2)) (q (ReplayFast.packedGroup 6 0x18421580970542005c01288890d5a325c7d88243028a066a64bc45508a60ab4150842b004e025c012801719551ab62158027012e009400b8c9708aa0a8415684530902085411188e91592025a240c413004f098401380968827000c24084130bd61ab2209c45505aa000c20982ad08a619e4215809705e250f400b808d1957325c474c67925324a9425248a382ce1d6a440d25f07b247da356c45505aa1c1c215910305de18b4356448188aa410c16a8003055a228c240862f11020adc881488188aa19e422988809147115433c84530bd62202240c45505aa3f2c156867908a61204440c2f118de50f2240c061089e11543838faf0e9e3fdc35b93428827114c2158015004a025c2f5910311d2351c95982ee85ab1de43b58708814b03c4240400388aa1c1c1508271022a17ac92a82ad0122023c12b8fbf2086114c2158003014a1e64054870908fa1de436886cf095e494a001c4551f7e022404890430e0e114c030842b005632ac30d86df0a021ad416a924d24f23a9c2fe88a31152216c4288433000600fc44085570a1a06e423c852f08e2124c9e58e3885ab140465282d5082632be66b8f5085ab140474682d51d1532ae22a82a10bd63efc383842b0d5b1abc35b85ac8a034f7c7568e8d0b623a2a054c6ad0d6616b2052c025195602a49d680a5091e155c297850124e932ae24b849308f6155a634c4af05de1adc83d476387ca0b42209cc8d0bf90e7e3b48a30855b31a422a84530826314c5988fbf1d5a0ab491984551d5a477404480911d1e114c030842b1d52382c813803f1c7a0e7c0158c33025622040f785571462122c3b3852e855b3ab442987fd055a3ab475387631d513296652866f1cc932967a1866d1ea12c2675386e51d5519f69438f8c894b19f47784413894a01842158413012e005c0128027012609347d88ac9828e066a209c4130ed2301a209cc0700c23ebc2528413002a2c240494413894a2b2402191fd08260b42564c0610bd6407c7d7910304c210ac049802b1f66093480a819a894b3a3c1ff842b0106023c12892890ed21dac3b6879f0f4a2b2413091031f5e03ac81890ed1a8e4b3c2524ac98106115433c842b012e0094013912f2532023c5648b9717222e645af8c9f84761b141b68fba993b0f944354c978da244ba0a5c2430296066a64ac2150335322e2528118990b3e7c9ea45138a260612641c679253203445bb8b9925c23b72640c09318ff0e1ca1e4c7d96a20be45134c6d82ce141a610c79f19b51b1e0138025002e1b1a426ce5f09e63e42210ce2b09ce38c216acc830bf9001e04b84531d12001c42691dc800f3a2416a8433007e2204754803f000e1082564c08f011a2a82210c4211cd2382c71e85d5025e04b42fb8ea31cea228c34585910c3e122c74a48819c7a3a94097906c909b22044268e6b103a481a455c503172d0b56426881d0bee17543b18e6a812f115494c809718d216d416a8ea91d920104264c5d509910b562da9233110239a4705924b05aa129473848818cd616d43b191dc909f179c367844e909732048ad927a9057228c455881b0ffa3f247d244a584c60184215804328e50e8e3fb83a30fe9025e22984550876322c9ef882b24663d0c75e8d371a763d4470d81070cda025c01c90c503ae1fec3fb8d2f10de20447fe84c105fe0c0431c84a527020802415c45308aa322c030842b0086212c01582631055212e053882b90563d0c75e8f51044a3b4a415d3df2465207e19982c89033010c1684815870e1efa409c76906c902662d28098901b085417847bf87ca4842373c3e7209519f67838c7d1cf51466215844b02ce1462185c6850615146628384d30b59140e0e48c69093b493473d43a18ed24dda0e4cc69249a07221cfc0c918e10e761f28be886e3286c1b58a1685fb3a3c5c8427b85a2029c16441c998ae322c37281c9055e102413d85d51cd20e7417e8c6d22050bf61ce8c8b04f6175473482610b161b9475581c91c7a0cac73a804519ba338474c82af08120f0c62b84550dbe018421d842b011e0bf4169813f24a60cfc7fb905d1d46049c184881910560dc41d0802b23f604ac0a487690ee219f420b83bd1842295c600938f25a604041cf888102b21fb21d0cc8b0dca3aac0e48e3d065639d413d85d51cd21b7c62b82af08120e7417e82d324a60cfc2c58ff720ba3a8c0938309103e2144857813f04c231a42da80610856009407884331f9600ec2818e0a873b322c13d85d51cd2173c2c585890dca3aac0e48e3d065639d415786e70dc631a42da880d1026047442883a106120d0c19f839d24a50e866458c690b6a0014219439d901a21c408e826119ba338474c845300c210ec215830b07420e7c1ce889f114239c443e883b05ca092c24e8e95016630cc751842720da146224ec81310a2203442d8cdd19c633840068433000600ec2378e0b093a3b2c116820e84f7322c3728eab039238f419582af081231a42da8c570bee228c455811d102a09ec3df833f18fd1efe73a840905fa0b4c9298ff720ba2c64751427b9916315c63485b50bee22a442888a310361b9475581c91c7a0cac73a8e6906824ad413d4763909a213c1d1c81d1ffa0ac692c85f6855f3aac74183331c79072664586e518d2315c0e48eab1d060ca473a8123007e16d4219884b10a6213408e8815103a) (ReplayFast.packedGroup 6 0x2894080810b00c217ac64780ed08a6059c249804306ee024a0b3c4550cf20a5c51285eb191e022c229806108ca059c8578b81096e2e4412582cb0086122ca30809284970ad417294270c5a0d1c24280930a8e010c24b4167888a197407b90fb1712448c5c68b69035a1c640b3888b098e146a0b3cb6907f21fb40ac837715410006076845508a614040008007800e3a9a000c2d324663d2c919816707463e94000803d1c7e17543ff827882cf3afc1258e4c805b000c22a8453005a0a5c62981668497175425f416781da0b4c22a84530a02059c9198eb71e86175441585f682cf11542298501000e3a72016c455005a4a640b3402d8006018401680170496024a0b3c061005a005c04983590822059c076800306ce115433c84530876470c5128b8105a2038c1e1838716ee08f49f8884510ce127c23284928823115433c9299172d0d660018061005a005c049816706ce115433c84531926222416883c325322ddc5c892a921c900b60b380ed05a6000c013845508a60184215809704e217ac80c8c8f118e12bc0498015005a0b2c1ac82b306f20b44208822d05960aac1e183670cf250d41f783f10a061e44207883d105e4a648f145039ee63a6428b8f7086b3323c1ac9283080a0b2c15b82b305ca509c115837305a219e41bc83ef07e20cbc0e085cb0e4e16b43c0869f0f5a147c2bd44af81da009c030842b010e00ac156c2b50595059e00180610086024c0b3824b8bd60ddc6474167800601840218093016e03b41b384550cf201bc8e19299144a2e04071816722ee0acc5fd8b7705922e641e18d7282cf115433c806f071e2e0407180b706ce2e5c40a8b770f221f4406e93c482972e0425b8b90821b3e347a6924b1d9103b622a80ed24f2114c62040ed800603b404b801708aa19e4030810d01220234640410d800603b404b801708aa19e403082ad021a024c0a58b911d1e4e1c1cc414b88aa19e4001810d1542052c1568b5f06ce10ec037816704962e220b3c00301da115433c810d15420ab45af815700c2025c00b8093169e0d9c013842b00de11145c0864b02ce2ddc1cc87970d9e4e5c64183c321bd059e550814b002e024c037816707122e5a0b3c55b15422d7c0ab83fb06ce1e3c3628185258e40bc3ea87d91732227444987310ae1043600184550cf2114c21d806f011e12bc0b38ae1155e31ac4fd844501c23a3c1c98ad7276e2b9c32584b7047e1e3c2518d4310d214c43e986f30219059e001838502cd0bf675592331e9d059e22a8679011e0bf425782ad000603b404b802506ce114c280806100de108c5288157088a03e42818a69030a1f544118167071a37f436292d925920c0c35086ad163e1b1e50782f516091ab60a4856787de0cea0b3c1c304ae070c53481670ace00340c28cad23ca3f1c3ec875b0d5a224c6fe8571251e4fa40e690df1845140e047800308aa19e4156842302ae0bf41b3806f030a1f6c46485031bfa1b141b3935122661fba356ce3d24663922289c2110cfd140e1c68002895f023c156800306ce115433c843b00de12bc1c98c6b08460bf4125c6c902b21ecc12544af811e0ab4001836708aa19e421d806f095e0e1463544af82b20bf452e8bf70d92144a17ec239047608dc5388e8f14ad0ab600180ed012e0d9c22a8679087601bc0e482ad011e0dec1c08a511bfa31ac52e8239046e295a156c00301da025c0e4836708aa19e421d806f15422e240a5837914ba2e5a0e4c2dd02723f9a0a5c23904760bf45bb40ed852e440a001c4550cf20ab400180ed011e052c076809108aa072415044a58af615e418cc2150ed60bba076c0ed088a000c156802708aa19e4030842b0632440c3a78faf1fee04e428194350106104e816802a863303b400182ad08aa19e422992a1095d03b600182ad004e115433c845300c210ac076877927c6197409f9103012e50f400b8025011a44bc47440ed855a009c22a845300c210ac20980970542005c01280ed094a02344748403225e1b1c0b285e7063204d422791c30ad244d2252c41308aa0a8400182ad0cf21292076c413012e009400b84550542000c15680270cf2114c030842b01da113c2f3912f095f12bc47440eda3863f2c076943c8827000c22a867908264a6445544af811a129628194348827024420981c984fa000c15684550cf2114c94c84a5039230da209c08f00060ab422a86790297140c6fe41158f464332001c4130296022422a87070d5a09c408a85eb05aa009c63480251396000c3d187090af21b3c24584ae8007052c20980dd0005322e15b82c8939710ac4e54c698826052c04484550e0e1ab4138811505aa410c0138061085600ac8d580c924a6000c3d1946288274fe420949cba4a61b449e844819d123a8c2748e3c88271154383814b0d5a09c408a85eb24aa0b548218003285a1e8c10a870928aa518c3678c6924a5052e22a87070d5a09c408a82d52086009c8818faf28c61e8c0a5804305a20b2c17283ef082509164f48a9705f62a820a5c14b0d5a3ebc88184550e0e09c408a82d500c2024c07590ed090209144e58c8a89031ab4881845505aa01840a5809301d61c1c138811520863ebca3187a30901052e22a87070d5a09c408a82d520863ebca3187a3220617ac01380610856021c1a290a9029646ac096819b042a104a356c02708aa))) (q (q (ReplayFast.packedGroup 6 0x24f47478bdf12690e7e1fd833f22ee08c42d480230b32169c2d0842b085e20d43f6815502b60e7c14988e9102a249c49791410a160aac3bc82ec91d324f446389d08a0b10ac2178504873f16a42cc85a70b4210ac2178815125e0e7c285456f849a0e1c89d437d805223ac014879f07da106c1098b3106ce364c8bb826b0aa2091c1188531105216a42cc85a70b4210ac21788e9016e153447e855b11120df42b789331272249c57287190f26191481583f911dd15be0a1856e91fb08c44e189a5126a158407183f9035223f4480d121230123f6215842f02ae05644cb8c91139923be497888f0a161af444e437d885610bc4d089c3137e24b45728143137a4c6c6488994848f091c7478910848f091c4758914848f091c47782351052242429886450f2612d42b98897123e245c3d2882912121584215842f22ee24041fc890d11421af41f2837d083623f410986c90a16242a48fc7930a62091c47782351052242425a8573112e19142b0842b085e45dc48083f9121a228436286c311fa3244485490d885a10bc38687150e32247c486879f07da4dcc297456d84221062123c82912121584298842d085e091c47e83fb2192245c3c786c522c2245432284b50ada223c44e870d1a2a24343898555123d15b63c7856c848f091c4a749cb939627743c989e093971e343c789da929f0f9c5954921848e0e141f3841491d71ea41374889896e12ec4e347af9812253a233c8151241107e1b6919880070f24001425d8226414a0a0c79f07ae4dcc82d4029885a00a4214848e805300a432989b5120a1dcc3bc88291352038c2b0842b085e14c412e89b1047e40ac447889b110605044a3854f181e26b44cf83f9035a229452e87ec828320a44d480290ca626d448284b901c614c412e89b12056223c431910511221f7c11f863f0f26350c475841f111226ec2a689ad08ce06ac83f80b71f6e46040e880570062050403ac7af0f8201d2444c9050a6200a432989b504ba26c481588910fbe08fc505425d936a20a44d482d3083e22242a98551128e26ec47480b704ba272a59fc6cf26892c56215842f0d8a1b0c570c993192226aa014c429085a00a424746a3861a0cda014c8f50051175e3d09450805314c441489a9120a00a48bd89b1096e08fc4a3826f22f21e0c4dd8ae10ae509ae214842d091d00a648285d7005109761e481a90e2a0fe43c386450972038c2b08545072a446c13587dd0c6609722ebc889136a20a44d486450972038c2b082d3083e10a4216848f092614c42a385530aa202dc4d68947137606ac3898787162a18cc5fa899f07f20e541e487dd04d609764178863113a1a8c8a09105196e175c12e4b15936a1e1c88d89ca95cf0e2c1704029936a24144b18829135212e44d8823f11ea251c01489bb20a62b8644887df14152b5e7a08a71a49a3a6a505c543085210b45058492805326d43c9823f105226a425c80e30b5200a4214842d091e124c298854d016e15cc4d68fb7112206ac03787df21d633cc8c083c3027a24ac828838b26060a7c13e831e94bb05547094a0b816e0e544e5cbf5133d255e15982c691eb0374474c429085a124a463c42b085e22ae0b185048e830f243a04889846247ac4a34869885a10bc38f8d0290531974414482b933e1c4c69a89ac905310ac21680f709651ffe47a82f512ad1fbe7c08f4909ce3e2a3eac65109551d5607b875483ef090c0a681f686fb0df420b45ff8b26167c2ff90a28fa71c4c86e87850d4e220c9ad43838706461a3e8c23b20c620a496c47b387ca0dcc5f44731878e45c2379d141239e080236dc66d16811ab617d8b748c5b1adc383456988262e42101c5410405146e79f8f7509e6394228bc543046a434a281c97112a60bdc4af44af84522e6224fc7a507ca50c2209ca2305f22d32208d2e114010e8e4af88f105ea254a1acd3ad26410d1e54882f913d10bf6406841a84f3084c1119159083505b636d816c849712ec50541c9a52e3a620c1c2b3188505f61f781fa821b2e445508cd115ed03b63b3869e818b1e643844027983e38f2003c51d0aad000e3c48543228d0006030842b004e03b40008083082603b400080eb011e0234001802708a6115403091f5000e470c93e82f127c60adc3bc81c90a320e6404bc6b70b95001e00185eb191e0de4030901f0002023c941901901da47d400380eb080a009c22a867908a610ac06a8d79023200b416582d10276094c15b832f07e2172c3d686990b5900b617382ca800f03b400080eb011e020c04684050006009c030842b000e04bc094812b02920cb416881110ad24d343a782f0800f00ac06281528003315c0038455000600040c9845301da01840228093052e025c1c28679025a04ac016810c82cf0cb4168410d865a5072016c3c305a2237c016913302174f1c0808b1507963032080c3c5167d00b60f78d24800f115400180ed005a000409e819300c201140498297012e04b41c2812b23860d9c33c806f0202042c0b387d91082305c0be8003052e03b4169845508a6140419882fd021a401445a87fd04d2001a0bec36727e20e34624416782ce12dc571817d02b2055c62a81c917e5059e56b817d02b2055c61a81c917d5040652b8a7113f6040426688410fb2060a080c3c305a2237c06e8a4b078a283a000c02d08aa19e40018001052e) (ReplayFast.packedGroup 6 0x255a1e8c3d307a113ee26384fb040a435a1f0c72107c242023d7c6c506d61bb2398c71504821cc2236c5a7041611b230ec79106de4aea2d3c4c725f916163cd867a8abf1e7c895451584764a2a237c13f0955119e85e8570885b0f64186833488570f2484d417d81ba05f2214c21b033510861cb82e0848f1e4c25a86451142225c30e403b84421e02011c4211c31006e368835e8013006c926842b1d2210b474a8e990936006c00480fb01aa382c01d809d017a1f1c3e6885b10a61614237400988563a442168e951d32126c00d82471212008c3308ea90b76187c31b88ad1166216c42880090865008e2158e91085a3a5474c849b138e22244e18e8f05f6008a123c42b085a20a412384ab095a1dac10a91f911f1006e8f4806f0a2a10a41f288151d1e006c814825110d648041b3837312fa2564491896d25d625d2214c429085a3cec2158f3908ce20a42af4467804610a42168f3b08563ce43ff84670abf259424d8f3e8a2b10a4744842b1e7247a428a8ef1052e0a741c28ebb1e96008c2ec85b704d21fcc3fa881b103a353c17b85f68a2b10a4744842d1e7647a4047911f0abe008c47c85a71c3200e413387fb0f9614547a645a78852008c2048f1105a647a40488367085a0b147a68ed11d9e46842de8fc5246a1fa430b8f4a8abf0d9c214842d1e7610ac79c8a3107ca1dac20a821509663cfc7a6849b0cda271a28ac0390c3e1d8417d8d168a1700cc282c5bd18ed10be3c491bc883f1e9420b43e3861a0d7c1ae877110e90df62dd88be84d716ec31b8fff117d08363b887670e0901662ec805881a739842748f8480531dc43a64023883e26c42ad837d004626ec014898507fa10a42168467135203941f1826b01a6251c11a820d092626ac05b88c7085e240449540d3885215540698496841b09ac285888f041909ae01189bb06fa21a44d6841f136210a4298853704d6125a106c41f13621414495815907c6008c4dd8869135a0834863450b86fa119c1f18029130a26a4072841f1362156c1fe85050f7a056449543e3804626ec43489ad06fa068c0d581ad128e267c2aa83e3242514161be808d23d1119e215842d27d510be215842f1922231c285441f86fa008c87089ba86fb00a447c911f12c5008e01188f5128d09ae0698946804710a42168023046231bc48240238a2a008c4dc878508ce0df4014898507fa2c5420f89b10abe23744189137060623840d4826b085a10bc3f681550a0a26ac0ac815b1256264c2d389ad0a8e149c3b8912906ca0dfc85545a7805226141fe802313722c543c2846706fa107c4d8855f11c214540d4826b0fda169c282839b03861cb429e935c8b4f107c4d88505135614541e480231372331c4d685a18a7a1f4a2afc55d0ac226b466389a88a2b1454117892b0abe231c4d5455f804626e43c2837d005226141fe8b15085e10b44cf8d3526b226b228ac467085e10b44cf8d35135a06ac01189b90f0a2c54014898507fa0df42ae88e104d61fb42829359135514160aa85048a17264c0ab892a88cf10b421787151055107e1be802313721e1458a8029130a0ff4216842f0ab608d42a190c7111e225c450922b10550df60148985085610b431f864b095626a2135c029130a10ac21680e101ca24149f589a8804709ac4d88543046a1e24014802308521684216842f06fa34d44cf81a907921c5486390d1111e224441787df226e43cc31a8303125604f427584f321520e3c777829513260d04720437d84d626c44d68279167e26aa13cc543046a1e2486e917f218d09ae13589b504f24e1c482427980522632135c029130a0ff4214842b085a10bc123942f135224ac2b080e5045e09ac2988547135a124c0d580b7028607443ee88830f7a43740ab8ae0848f10ac21687d4823f1af49b84029805210a4a114029805209ac1be855f023e458449f87a91461047e1238467023e253449f8829129212e41c2841d1296107c3d7411f848e14c41f390c902ae08dc1fd833f1052008c2d0842b085a10bc819904b216a272c1c287690ece1dac1498d1504f20bc428580df12da156c4448573111e218c3de897512ca259c4b4897d220a145408f446788ce0f9c1cf904b070a248a2afc37d0052157c8db83730dce24fa2afc94507ce412c1c28958873f0f9c1c3904a86fb00a413582470a620df41cf855f22ee20a4215842f1d1e169c4e489a7133a277c07183f9035232443d984b713a2278c3c990ca8b4f20a42d38995236e25922d3c5a71d1e0f944068997236e25b2406c231096e414c5a0889105561f7c16685a9816e0e522d3d177131e46dc4ad455f873e45dc12382310a6220a401185a1085a10bc19f83fb02ae0f94747855f0b4e26844d2856101c612dc829888f0f7a068c0d589a30a5e1d9c3b98a3108360a4c40645a782ae0fec1188531105206a41e485a713861e247eb80ff2379169e0d4815707f608c42b080e30f7a083c3ee8833072a450405b859985560b1a2afc3e5046227244d389df0ac2038c0d484b71862226c815928f13c6304c4f2439f848e20a41cf80e3102a24b21cfc8290abe45dc12382310a620e7c40a893d124a249c38a83c903520f9474787b306e6105c49a89390ed23f6c815439f9052157c8bb839f03522054493455f885610bc2af8561125a22ac4de439f90520e7c44d8815125a)) (q (ReplayFast.packedGroup 6 0x272603a9064938f01d480e493380ea24ca4e2c0751fc5270e03a8fc68f0301d43c0422b80ea08aa4e0c785264d26fe0a18a8c937b08cc1e28b7d2139003e336850a800b003c00280bc9377365435d49b98b3e1a541b293f5221526de02f829b221126d625d8b7e8f93431401c87c890b3110424d927710b11dd608487ba80eb26d46998d6d19c601d46c08775193226dc2438d5a936f2ae46c64775936a1dd469949b5a49a338a4d9c7f5103a334a4d8c45b0bbe1862400c5970c311dd603a848d1b011db6019915c8e97017c14c8d388d93042452245658bbe113a2b1c057044304243e141c78c0e16b203ac1c700ea14c43ba876d0ea208842728333198108860e3915500ea08843ba876d0a621d441998cba8443071c8aa8ca2838f1db43ba85310e9601d60e385630aca21d403a85330a722cea03ac5650ac621d459b853f1665014e0298074843301fc01541c787de14c410c8221038d1a2e29f8a6e89fb1b248e0856d09fa1a2c4008d4e935f08e456049ad9ff62a0c1e38a8482670cbc09948d791b220ec46b887d09f515b636492fc87270dcc2b6927f06c21d9c1c949ab8086463a4d4c6b70d5e16b24d3c79b134d03461f780d0934f254c33d49a585ea2d3220fd1031aa50e8e1d183a507ca447c20f49a3829a06721d1c3a507ca0e8a4d0c71f254507fe29e81fe87470b6c16983a2933f24ac0cc406980d233da4cec60d0c0616b24ccc1bf0e560f649b54997848641e40f9499581ea00aa4c9c377230d264611f9170931f0f7415d8ca90b5926361e0822b05ca43020ffc1ab21ae07fc10047b989723c022d1c5a30bc2177c036802a8bfb1c7c3a642e38c960b8a29ac7130a6a227444787e884b309643dc45fb8bc209842e286f91fc6515431585ac8b0717f42c185fa8bc7178ca1d4905920a169a440c0912899002600488808153002405445ff801217fa4c4c009238926160048bc48133002404c4983801230ca4bec00915b91c9e004872692eb002457f41bd801206f23acc0090eb125b6004943692d700248b749698012511a4b3c009289d2596004912e92c70024510495f80124e2a4adc009276525660048ca692af00249064953801247c24a7c00927a125360048ccc929700246834949801246aa073c00901cd251e00491e0928b00248fd493f801244f249ec009208d24e600490ba819f0024067464f8012193a49bc009200124d60048f9892670024810492f80124022496c0091f6524ae0048fb0925300247da402b801200aa2d6c0090b5923de3d088f6924f099413083790035097e091868504bd140e28184928077087c01d442f846a10ba492c36d25d5248e05393e0920716ac48148fb8b5623ea3a1c2410e85247e2b189d4901f05944074079837201e2365c6cb1961246e3cb94248cab0f74a0540a58caa0292045c08b1ad5245e00482d305b642b248ac3fb2529244e11a9094922308bc9a7490f8a7a4c62486c4071501242611790f2920f0dbc94f49038daa4f02480c78b265123fe2de8fc491f71b547f048f9845e418a478c0f527b923b6365934a91c70da4914463f8f224cda288c7e3256d140e24b854f0909128e1b688e71125107e20f82db05ea0bdc489441f85b6240c17c89b287531e748a843a785b60b4c2814393842610621a5c393083d0d260b1944086871dac10a8ff285b70b6c1a583432662241c1d384b71222244a1a1c34b05b60ea4132826104c64cc4913903705d623c43bc863f0ed61dcc48980df043a08548d883c1267a1e4c481824111fe23ec2ad84a306920fc448d834307de23b21a1c71504820fec2ad81a920a6150c44790e5105e1ef41a183ae86930fec132826104c63b6c76683491d69128e1e188f912190ea61d482db04c2098c91382eb0ed6085425191f912bd128e16d83a9244e1de48d8826304c20bac10a876b09464cf44c844a385b60d2c1d4826304c240dc28889b30f26128c130829f1f7e024403789292272185c4db44a384c20d9c1c5838d1252128c4db4511a44e098c13082eb042a1dac99e44a3a2724a3c03788930546231447143a986960b6c17d8263074e24444b883a907860b221d4c0e3047e0984131922705d61de431f8773043a088c8d8899907520d9c1b4829f012224da1d4c79707ee133487288450a62219c25184a108761194284852d139e275c364815b0a210e9e484826104c640dc4e2434b92020b6c4b5891113b209841319331244e0bac487876b042a0bec99e89ae86930e9c1d48349069642ca488c26104c640da483c90105b624244888907121d244648082db121212ec25c89c0921b240c47f83c511d9241e25a8906921714ec452490981ee1974532490584162292480c2db244e098413182eb11fb085490f446d8d9211b216dc2db223e254a47bc61320ed23d606e906685b723d44c1898905f6254c16d88f691f3098c06e82ce91eb0f941d2443d86be0d743b4843c91df099413183dd212115b63b8876907a615b41de48e987de0cf2068c00901a1239e36281570fb22094462818125b21bb4463c13d240522b62f0829b20d1222600487a10c26428a069ceb901a6239a43ac53b0a8a150462e486b846a08cc1188a5490d31e8485c45a78d92169a415c7a5180d20a613e92dc901b1b443ffc7a3267d073e3de87dd039d1fa63c490c68fa70f4c90847cd81ba) (q (ReplayFast.packedGroup 6 0x10c16582d1056e16b40928fd50446338c1abc39911a61272092c1eb0126010c16582b7008a005420288ad05ca0d5c19f868106220ce43488757090249342de8edf1c9204942fa826886af4fe41ab8c7398e6124a68bc6931add31be1b093691259045e06a8116964b34ec130835c822f19e49dc8d77164a4c2408b8c2306ca0d842f08d792216439c15a8d172776115c168832d1a962b7422a860b23aa16b426a848518dd352e08b9309164a308c6bb83650bc2352c88590e7056a020c4b6411781aa045a1d9c2cb07660b4208bcaff04ca2c949848117184619e41b189b700be439c15a8083128935ee5ba8b9306de2a7a425cefb1e0e38544258e7a9aef35dc33c46eb8f0a1baa6bbcd7f1aed25969b489649aef035459286791af635da592d11f16492f8634c8506957f0dbc1b58abe8997132c5f04d8d87e232621dfc2bd05950c761d2831d077d362e09a822a964b2c949dc4d17856e439a597cd1722ce402a592cb25165e362c6ba92b09b1719e45928d8988ae127257dc00108b12bc657d8af097ff2d945aa836b16d52bee5ff83cb078a2db2578cafb15e22bca6c2c313077136065ca8a9f16ea4dec57a4b259b024ee40468b24863b0aec18e83bc9b07497c5e1907a925324a4283462f8c9e18ba6c0c6791aff0a749dc4d7d815e0b0a665c0d52775085e10b8d7919952c966ba8b25073135ee13e90a09aef045c98489b718460d8a24ec49d1de135d630986788daf1b5c3c045ff8f4217fa6b9c79b0ea135be348813a9adb182c2d64d6b8ee61d420a8c22f202d05260a48151005534866d7924d1b8d342e3b88d0a9393053c0a3802a91131a4c32747b58f6a2722359cd210d6622226b4ce511d323dcc9288f5e883f107c16e4c5d8b6631726b1d401280502d610d80b5125935869698b709ab70cec6acc4db01a5355e4e181529aa30c3460c4d4f8a8214fc57d4d4d8a8615626a5c653282d35261878adc9a832be4577836b15e52cde2998b369a7f24b449583989a472a645c1836f16dd33e62c9859f0d7531ce2428523092d21b605881bd0909188e691895e8883110424d886c8143188c050849b18e6110242ec92b0056270c0cd4703893633e442e84c08cef1e842ff92190cee1c0c32689a896c72d8c5bd836b17352a3e4d68a8e9a7b18541544d3b998a0d8269cc157248e47ca64ac2231929332e34b8cca9a6f088c31e82f09a6718f40cc4d318a8e44724eac547249d18be31785ac8d37275414f45199ac6146434d4d2f8e521c944ce4d2b80f6449a693cb670e2a2e52691c0490339170e3c7878518c116fe2df85c325de3aba4eac5e113a9346e173829e9a2b1de43b587049a231c94394897c855f3a2415784e71d45343e2ef945c9a1718bc4ba43c18e4a0f02684c7710c5e3312683c493092e11e42ab46cd8d9a0a52682c4ab06b117b62f685ac9a071a6482c4cff88ee3f2a67dccc50f0101d6186807499ef0de44d4870299d3018c14941eb803a07aa671c36306420d9265fc9a925f5043694c810c98a3057c0364c11982227a260cc377225130461b48a1686af095c1cc8357045507ae00981ea8daf314436b85ac958f24ac92d46e198322b1c3708c109947328c6174be197c232fc613468b8a661a2a670c23b13e1337e39485ac99bb10142f18ff099b741146d04a838b4a2a0a66cc51d249d33564e69058999b001c2494ccb8d3204ea664c6e51f0d331636c86d50b5914b639381bd0a590b0616085ac909b21347a6416f845631440b744ef9d1238f42778ea4998704ec48b4cc1a2964b5265fc36d159532f610a82231582065a65dc0ab01f132e67758f2d0dca3cc25d2c24303e52ac65d28369156132ce79584ef1c8d32c620a8417195708548ac4ca782124ec264dcc9b1e11031664c8771018932062ea8c8099472f941b68ace993705e472f4c998d6a325e3cc874c83d7007c4b641e183d607841154c9189a2155a641c2992105320601f8c8090db21b4260431d863a16b217ec79f05f932062da8d6e98ef06540c6822a98d30dd49294c5d80aa175464d4c57a3b20efa5eecc1917ba0db45634c55825a00aa629c05b25d9310e7bb8c418cd63de261bc21d044604ea61ac92b2005089e0de852a842f085c1138118986702cc1654c31857618ba293c7270a4d308e3b487790cf5307e04c85ac982748dc9718c3697db30641b48bec981f19b408390c528d2130a606ced918f12fde33692c097bf19b463c4bc58072345a5bfc61f0ec102b605880ad13a12df6165907b09292d3e17a8b4a8c5318a42424b3f8e7618e2595c7270a590ede1db82c2962b02743e440e7823235e409d80e695ff0c8416841bb83762b860db802a805f00bc7fa4add82ca04ea561c40302c208aa560c147029e245a55cc975265d0e4e18683d307252a0e83d849295030afc0dd9144938315144e04a6f922e0bca532c06700c608aa52ec4b513f128863678704941703dc84c49e5815e08aa4f1c3970339253e1ba894e93c30b9c9e7498d8b7a09a203ac075131901a603a806893bf01d48c749ab80ea26aa2fdc0750bf5178e03a85e286b301d41ac49dd80ea2b0a4edc0752525276603a93ac8d3301d434c49d780ea51524eac0751f39274603a8fea939f01d46a6469780ea1a5a4e6c07523c924e603a8938939701d48b142e980ea0ba238ec0750e39) (ReplayFast.packedGroup 6 0x1e8c5914a8387da0b421a3c3471541000600091d5287929769bf89d693e7493c165451d8a3a13621a1c4ad068612aa4dcc9fb14ba27ca287c4ad0956475410a82230a1d246e1cc8aea9097024c02f805d07460e6460e8e4c905b100c67d45db8ef23092209c14b082626e2206c3b5074f49c418f42af856e38aa075c6d11289020e2ce85951505001e00382af1056020c003845308ae0abc16a8047013e3094984929910961c1c95280eb05a10abe041804708a6115c003809f055e4a6464e841d00de024c02e805f00b60f9420b8b970ed21dac1b184b1029626e2157c08308a6115c003809f2532212c068caa11c822dda041c00701a21dac603809f000e034457d82af0bb617bc041807b27761de416882cb0516189c15a8945074e26a468a43a791a61032157c09f0ede50f432e8657092e34c408cc14b27b103463b180d081d70ca442f40d1813e0e9c56e80d100024c2403d808308b2001c168907f05960f0c1ec828b05560adc15a80eb105a252408c8c75115a0c3c116885f164a171413683391af604f44c18497123614c4863888f105e0abc92691e31e9a19b479f4add8002116404f943d184a10148ea907f0596125c249804519b2493c29080d3138a20042354007800e2b3619782d0800f059c003838906f20d9c6bc845725f62a2404f8047184a000422b83a700de4e1c56e8d8d01a24a6459c891b159a45ac5f88edd224a042a566ca8b27da2b325f8cbf122d6437c58f4e6b9e9639742798f8e9af3034c57d800706f222b416882cb0516470c66c4add8d9e510499793090edd2a263b887670e0126e65af8b9122722a82003c00705a1107e3bc87730d3e2532073cccd092d001e003832d06420f0c1b3809f15ba115c023821726124eec1f28d9507de0f641f882cb083e0aac92f84950a624a644dc825301cd26e69de8a891236431c7de888f180230b48a18b1e81cf039c4dc90da95bb001c145c3d90bea0b2a10bc3e52879001e6bf832d013e001c03d808301d647d41cc8add261231d41f882cb205a0adc3d6802b086a3314671802d0516085c2d64add8002001c8fa8399010601ec6bf832d064235e48ea82cb205a00ac56e8cd98926336424b40078642001c0238e6b1b29001e000832d065e0fbc1f882cb23aa124c24b89d5000e034a735cdaf0ede024c4b687792521399669884969003167c40044e189c23e120ebc5b703ad3936a1e893d184b1dbc6d7896d28792ce66128b3915c64dec6304e4984c604e491e82b9005531f67a4924d1d49301625d84b91809104e1a38413124a285c594c2f9168526d65948a0f096e2ce23dccc7d172d052e786814b1e1a1ee44da4e43929a12c241cc93d05e10f3641c83cc9c830dbc5cb4e39a39625226c8c7911b21212e7838ef50ba6212a718cfaf08b138ae14585ac9c370d7c36a86ba9c273f9c5f1841e9b5f005c8374225804e49341124511a20617ac2884037933600dc7054807902e201c9244d97a43225926cac3e5073126fe11789be9b230dbc98a48d78a72235a69dc7851a751d661d2875893731a744dc4cf58b7a33d23d7c7910f5d26269138988930b35fc4c240998b2a02624a3cd7f128d24d66bf89348b871e342e14a81846a41aa077c0ef1501363e3c790888e4712e487140798e4601e2665cccb074535fe99883a29aef0224040808f074600aa3dac2710f69120e1178482848f15741234d3b86da4e324edc40513b51a963c686a49a0b04dca104ac787923eaa44ac3c9112925169b4894492b30e944ac40a19dae3d5c7628f6f01423da23b7c0152125027e08b83a3134e027a18ec0a7058a49940158277836e0c72112cf491e9e13c47244125a47a0aec9a1409f8cf2115c22a860b0c02184c092932d010e01fc13b89b71a761dbc0c98195031a045c1d180b7013e276401591d9158e08941648d0506761aec34885a5027606dc1614d05822e0e8c18b81350c9e41ec6824225a3b20b14112848b0aae01e43174225844a49342774225844a3d32563c3a313b200ac1f7896b05920d6418e8d83279e12aa3b7cd3b0cf2049403f808708ae045c1d18ac7031e06240a3802b275e27643b7867a958f35dc16486790c16184c64a80cd158d18be08b83a30c5d2b1e05b809f022e0e8c015885d04222b1c6bf86bb067135fe194813901a535de33c860b0c26045c1d180a7058a00ac0a38d6f866a32d419e4d4b8f5242da69dc2cb05a219e413b868188ae1a02242c377221909de33c84551846049403f808708ae182c30081170746194c5058949004a057413b81931a76026481b8fd50b5a087418b813b09aa1a44242833b058a124a69dc1250cf2308c13b8377115909de329807f010e252408b83a304ee22b43abcfd506af2b0464a4277804a2512092c6790c16045c1d1812504ee22ec326864f07ca457c16882c904222f0c93242259d123aec79f82251da109de13b867908ae184c1ab42778f6619e409289b708ae11543058c23022e0e8c13b87570f4e160433d8213183a193a3abcd531a761d5c02182c501264a4419283231ab534ee20182c90596417c67180430436277a3abc2d10d030f642fad25f092509de33c8403136e115c30586011846045c1af83630436084c4d589df05960ecc5418276824b19e422b84550c1618043098c2323b2045c1d1891f0ca607ac4758a0b0126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122c65040ab815627924b6c9cb12d9304631c8ed913192c5e24b8b170925032e06c80cb125530361b68bd48edb17343b64be19822286a5a7c6210a092c8606d8944961736b42798df6934f37540818e18926f286c8ab8a228823286c51184111451243650d8a01079628a23bac90d16162a141b68b2088673ffc21940b5844602d234cc23113f1196e11f823513cd0a9e46086e8801f0a9c007867888830c7c91e8c6c86c7045c1d1892f281d003e309800f0f4e045c1d1841d06c6171c2c0932d0882084c33d88d32672193a220c36308a2171c00787a7022e0e8c2c0821304de19ec327844126724152220c7a70af2123433084871d623bec77a8ef919de11022ffcb4f16e10d8e007917b0bfe003c20e8581265a084c61188d30cb60d8a2ffc00f22f6196c49b44139a1e16b44ba8be0873b1a6426b429193ae11aa007c4130bfe0e7420985e10bde30342e382912076312c08b83a3134e308c0ce8345033e090c116813d1a962c8c5788775266a44a42d683270c363c846e58f2f001e3a0a3bac28f1a82501c5b190d90a862a041558893112a23145b58b650c7e2d52148c39d0826178460685c71646329c99a8c570eea0a42653c41328b21dd60288dc51cf61dd477d4c0d8c16303264ec6531c713036209839d1646303499a865b18af045c1d182af21b1303694684138c26104a4b1cf311e22139c794488985764c4a1e0c3c1058a0ef2209c39d033a04f481d8117074619840a68889193a171c22886010826315c6e28f091df63bd44b18c0c993b24dc444839d033a053409e903b022e0e8c30586010826315a63ac27b0055315e6a58117184644346a0940716c621ac2a18a8111221f7c2158bff1897045c1d183d91786315c15d85ac926f37147588055126d22261ce819d029a051c0a78d4b164640ec08b83a306560ccc13d892b005601b422891d9134e0ef4578941c8c130cdc935833c873b184c1ce45ff8c12045c1d185ff0f42344c611867b20aa4dd44448704926f3bc47848ca71df51cde5bc82f516a10e7608b839d0e6e26ac469800d0c02182c6118cef18ea11440258d5318964dd4187830d00960e8c06e80cd0912123426d825712ca2514293893698eb234c63a845a8e6f17bc6e28f09073a045c1d189a71df604245118a2713d2286c51492e10f124bd450083ef1dd61cec39b921c9897194c8e58c4a98eb036c066894500d62592027c0db009d195e6a98656989725140128948988f194c4c44c25952e27a417a8a90981b37147848e7b1e163c140198bf18b7a30347d24b1788e6155a4b1c48d090e38544b18ef8959f48e47d24ac59dd2493473b4a8f81f2270a4d6c9ad151e2b3c1e28ac4813f2c5c04f4bb186661c1a59cc24d12bd2cde22884929647085486a437186e2289a575c44d00d92b860898a80951312c407a910894cb36746e14a6384c6246a502c5c72105277e6628362935727a4513836f143525b68a985ac8b0f17842c34963820a1c0a2f1c7810bc61b7249bc01d0382299248dc6f90d5e246c4e289cf0c4e26a248dc2630c562672425d37520a920ae2e286188edf2674380c6270c56271232ec131063d196e881845a8caf4a9c284462993864d1a2f6c4890955176e53291088a4b28141469103051e05aca2e4521929a12aa15fc3bb077a0afc570450390ea14fc59b409f813e300c1e48c2e89931ad45448d8c887f125c24985210c51039e28180e6883713cc750441392c6503a1ffc5b70991085e15b8cc483db24f417982b7198a17b20f4cb13021612ec0e241e597e2079453a84b9188d079625a84bb14c5078e3808699133904462e08f96821f493474b84e71d41031e0988936813f2c5c590407b85e619749f14061888e10fa003c1ed03c608aa000c001000e027c06a840507fe50f2000c007000203541d14001800e035403080010b8a001c04f804300f6127c3578e4c80f7001c021809300b6017c00085c5013e11544008e43107239340378007013e010c063809300be085c209807a80c3001c087811103ca001c08781110002115403082132882085400380430126017c000809f08ae127ca1e82eb058a356a087c00701aa001c0f4800108aa0184003804301260174a2089df1b5e115c06984d90a4a147c2474061800e0184088810f03cb0794838441386e6312a087c00700c204446d78001013e200422b810f20b2034a087c007008604446d782150426000404f80c708aa01bc6a9932f21e21de4612896d00f73a3c2094061800e018408789c300f607a659c9070821f001c06a8007008636bc0308001013e200422a8457021e335406940c7818e1dba0efc1bd0a5d033e4dc84bb176101ee03d80ce821f354c575891b1b2a106c19d87690ece0c7ca08932e80c3087408789aa800301840ef80011056077c1c4800083bf027c00083a3000e010c612943d0cb6195c65f410d83d2077c11540018002018606a8006800301840008e8f000e027c591848d20e20432000c00700c2114c04f80010912212c2ed88d31dfe2e0477d8ef509363be2425c0070086018404f8435109531863bc8d0898972594603c769082d2fc653c8c61096e312a030c00701aa0182098c1311b15104e20987b880c3001c021809300c2116259cc04303b607944ef45db800e010c049805f00ba1dbc1b18d970bb52c8e06e800695bb) (ReplayFast.packedGroup 6 0x37468e4d11a5be388a26bc6dd09ae3522567c5bd159d33d6150800091ff23fc67a4a6f8b8249147d2498f8cd210ca221cf01088521ee537862d12cd07be0f78628901334444c74443888a110c40484b084131b0c38984c7240a21ec43e8885113e082486b4f01888a3bc63b5877924cd325e64b879325e1325e5c8878d1725119e11d8467030115962b28462938b25a464b4291938a0a42777cd1526ad3bb67d48f049ad71dac6b542fd87da0bf2700c29719d51556353936725d107ee019920e81f315540fd405b80b603e22ecc5d9277e3d626c8c21d1c012d2e6c88b4a9d8f291c52d8a7b11c627fa625cc4b16ad03b63b480ec9d67094c88c4dc7891a1d4a681ce7f1d6618ec6e3469b8d36389262ec75d26a11a6e74e869b1ef503be077802a971f19ac17f4b158cde3e4a564c03118b917662e985d91d8d1a5627f85e70d2a1b720f3c1e71d110ede0ae8ac8815f2e3c57c403b815e00ec31583b68d372c547b1421f843e087468145bf8d360aa20d0c5bf0341340e4e68d029d8b0984035802a9a0733549bf8d0282233e94987811099c3198c96547438e863382565c743159608dc52a4a418d8a2902700c2230276265234cc22f0d31379e5b48b4505f228626d1c2bb05912b2e3a18ce11595305e32d926e95ab09f48e142b98572305c25d8ad49af3126425e4ce1847e338266ecd8b08c52cee66e82f0906f1de416e836502d220da596cb2d167612dc5094ceb83260002051c0a301f12a166758a8497bb304c52282fb09722f726a7c1d30d4e37f2694c1a911b533f66a78cfd1729267e03f899e8f6b1ed414a4c7d804a09dc161487598fa140e43a85029a17181c14082a099ef1abc4ce4cc9852e31a414c84608e7b1e1439e44e99ca23cfc2748f6c9977040c7004c8d9b46379a62acead0aad30de1728cba8acb159422d4a6f8f461c22179c2f3186e29ba2fcc5b7191a17e2610c6170e0d2a3e6388a8f02a52f961b78be5180b1dd41b78d28931f249c4c747558eaa3b121e0c72507811036057840c81d70de407548399afe20e207ac0f52315170e2b585c291131ca444443d787ae308204ccd7f01312fb604693b892e30dd46bc48e784ca315227ec3a3022e25c20adc15b09f9100e3c293e4863b098c18e4075880601d22aec36d11cd14662cb85188a6b157429a400984c600225ebc7791a152cce2788cc8931f1b4467b48ef91de263a281c5031665190632086430b212e3e5c7853717252b6e29084ad062e265256ccb35096902d666280b495a3312455bc6a703c91eae3b58d9688db2b645228c130f5612e45eb8ab5156e2b442368ada97af0dbc94e4ad9948a304c25c8bed15b12ac65588bbc966b112475a4319882e0c6420a4b278cb615c22bac65b0ae928f68bb87b894132f5c6028a3c936b26d459384bb136a2824593424b966a1504299824a9dd3132c52284bb182525ae787924d1d0107e64b581f89b4704240838da29cf339e49268eec8cb708ec32d4edf84fa4a8276ec59f0daa4dd24abc93d05dd02d605a89569db7472c144877912c93b6617c8a489daf021c10c477b8ed21dea769d083100224d2768ca9116a20dbc5a34ecf8d4e50d24d8c9b108c5293611f931e8efb33144ab4659863e03bc14a41c58efa071452683c51425111e223865909553b3617d93a29d970bec9e244b39f5e1d542594d9d90c2440c6ce4ec9929a3f2a762c4ab095a018c9d44ebd9cb63e2c2758f80994f329c7144eb995e23caa73bc27f1ced13e629f84f894d709fc4a4468b8d1629aa75bc949052932ae2bc8cab0af5362e1c68d8a9d6b26542584eb18d8a055c9634ead837a342267fc2b51d1512d6015899519fd0ae625a8a56811f0ae41898d76811b023c04680008ac315848f74e9796a62e6417c8a2883a7074c97c497592ea471a746c109020e367a287d25f0a1d12d625a8a5480cb019407c4def8aae08922edc5c10f85139e6fb84e71bdd0ba631e82e90bb531b6636802a9d17245c1754e7785ce252273acb9b1726150c57c4a6b94ea14e45354b2996522d7a711c4d701a5379e71181031bcd39363c786ec9c833fc41784e3199c60e62715cceb27e130be6318c2f05f629ea6d3c2490aa6413a01ac035007e369a5edc15927312c465ed8be5078a2c426f6c2e718d107760ee88549b87032406b802a9b5f032406b8dae98d331a48814daf848624fc4cf4d9d895a12ac07a93da99870bac10e822319852f66176893505d61de43b98917025a2f626cbc91705dd36561518c15a4a6117a25ac4b50976293a259d103051a179403184b295ab12e460a49b993722b5425c8ae29143191c45045c38b861e243c98c62932b03c44ca4d5b9b2a2802504c4b51411079e75184e71d5507760f381dd04551fbe496836489c313843f746d79d0a493478944e189c213b46ad44e189c23d3a0b1c1630a0e1da436b4b33967614e459948558026215236bc7710ef21b5a6caca29079228626c5c38f00012c9e4da8a0d09722c9a3bdc7710ef21dec36b4d7986ee00026adc4e31e8d352e4568e308c6f0c346a88771077510ce21986369a630f4c1824d0f85ea2bb2684c7270a5d33f62a28af499f71e9c2be4821904233f42d64cd98f1e4a0465fc78f0dd11d36497874c994f040c6f649598f36256433d4c6d925601b262bccc52219312e3248b7093cb)) (q (ReplayFast.packedGroup 6 0x94424481fb0c0e098c24686172482149c053804b08d6240c346868f08a2351455c8cb50c2a014435082c501ba035414f8d6f104e2a143aa813d04ee49843c0878308da26b404f8a8d1622301473d8f091df62fdc77c446d9e4211b477545779e463c7479a8bf71d0909460fd8617001a11ac346868f0b8a490465a8d4519f207ec02886a1014e098c30a82c5053e35bc09e804901ba31bc4138855025204ac39282771a360b943c0822b04a240e461b852b10e90946128822d0f061eb42bb85fb135a027c5468be51dd917ee5628d210d9225aa128c25304a21eb2147c6af0edd07ee00682c5051e298c02880a71a8a11ac0fd92c524c90a3e06e828e878300341e0428f856e0b1402880a7051e07ea1e0c2e70bf50a3e1318cf683f7171467c8d6f08d61864024885511f651640074051814e098c5f682c5242203744e58049125619dc4e483c1051e0acc03f90b100a211ac99a81fb15e23484562896b02120dc20fdc46b0d22171467c848d0912149c2818eb880a3098c05389cb009224ac16280dd17da27241e0828f056601fc8588051242205c457886d719fa12347998e851b9a16dc0fd428f8782272c13180a70cee2724162807f00920cac495921119f22fb41478cf917da4ce49ba846b243250f21e0c9cb04c6029c33b89c91a8a0cac03e932b053e11ac13f926520760f0233bc6772646003413187010d5e25f233bc00d04c6246c4348bed058a48441318677287921a606e89cb058a0acc434813d24222fb405b8af11966122c430942f190a052c57b8b9125722e62659c6df060e33f47998e851e6a2bee2db9230939706740538263008624ac83e82c5066a010c05389cb04c61a4c03f802b0ede0c4c57d476f801a098c3b74afb814e010c131807f005604e44e5842117da037436f82c52422410c16a85d7287a0adc4d485cd15e22bec61bc5570916077a57dc2271966140c61b85f91d09272e4e580dd19f235141628d6f0b9217141278afb058a48445f6932b0dae4994216828f851e3d0236bccfd058a0acc57886d70aae43ec33c814b12d5272e06d80a704c624ac0cd45ab8a8608d48299013072909d611c82748583194c4e5860b0c020b042d547d1802a1f4267fc36f27e11586362856094d722443ef888f105e3e6c1ca48a18d621ae42d647d1804a33fa2adca6b1311097e5408893118a191c44b888f0a86156c3c6836d0fa21b140ab8cc125a248ac7dc88a108ce17542f9871104bd3e7e7d493fb13913e6e91d91408d470e341ec86a29d93018476442198746086266fd2531fce42ba544c65123aa2a222c7c1050b1e002c3e14c7d9f36456c862481785a6205a392c3a50b5a0b0c3928c7c8d470e9436883e30d4649fc14286b70d5e337a0cbc07d032d32662a3946091430ff445043b985660ee410e8c9896132c2473d4f8580fa02140dd4ecf84fe3a2a32fc2b30576197a726c6e51cc12a167cf938f1509389e3628e4c9b0b01f4042802a909717844254995932a12b26bfc1030212389a61dc679144901de0848076986f3c542468f32802302e40388010965f040c59745c39d7a13c42728f848ae7170c2b94093811a024a59ad1032212117256dcc3b1c7600c46d94acb86ae0bc2526c59f266a0a4a4abc38d0e0d249e3b9848b275618923f4cecf095d14662d285188a1b1ad42864709924e1c222ddc5bb201500860108b348e8714fc3f4415d8f4e3f620a2c15d028906de0db8d848d332b2c2b58742881b08d434c406380c630da202c13508190a36149859f04c2164c4ab828c869f09045f68a4c82b7056c1a740e79cca039a063c405018d196600e865885d30a6417441e98e5a07a20f6cd7f03d925b61328ada8b570e944b645198b56146229ac7890a692cd60098b3483f30e940fc4d3986da34e215fc3a5057d0abe13182ae95bb06fc39593128c5f15443a944798b5a11e4317450d871a0fc428647098da2253a366c7a30e122b743664fab8a8616a68298b4111220aac3ef85a905953ea61ba842c8fd308ec3f44fa79846471a0e3c611038d3e7e1178231046627c26d5c04927fd316e3d48fd8987700cc01e8daa8d17079429f85390d1630ec25c8c5a9f3b25c419c4f9b8b6e19a47cccfcd0ec133a640a8f3a980f088c1b08ce886bf42bc1af43a1882a0e8420b416982d20d721bdc37b180e31ba7c9cb29142d3d6606683a300fe27223d0c7a10e093d5e06688e69ea331848944d6ba2d235ac4994f47963e3b345034f43853a00027a0c00f28793cee5f6943c9e73498c1614c898b6e32226d7cbed074636ba798c38f05593cae1218bed07462e948f38ed720790ab6210819d17da0e8c121819b010e24ac649943d01920ab256cc3a315b2052a794c4871d493c3e283844e995332a46624edd86223b7264cd17511a9297e05b82d090b71ad41f980c48a1b1814062447199321322060d0c50ff61f2c3f9885b0072187c04e8471220203042868a5e9afb342410e82f11a6a35f2786c29700013c2e2e09024991f25c46474d0da4b23432780c2d305fd26ce2db89b322e5217e1bc885e938b1f2c2c744338b7610ca28bc7150792145a3a6c27b1aed183e17282c88c0b0e943cc86050c1e1d320d7c02b05060c7a0a2c145035d00a63b4802887e70e944e240f987e603e26a4c7470e8a1ad44e7861899330e944b48c989a3b) (ReplayFast.packedGroup 6 0x4e619d81cf02722f8c34e84db21ee354c18f41db827a02842e38dc7091a122430b86150c0e0e8c174804b01464fbc9ff8527070a0dd414c8277271e140c2bc857b0ed6085417881d31bfa34ec21140a3874634940ed8c4916562adc3458f8a8143028430383ef09120fc41d184570b8e1234051838b28c2087e81d8b2b08d9028e2e3804b08a20e8c16283ef091203342f2848d0142185c303861507ca0fc41e182e9014615ec252857904221da4595894f04ee31ac21181d31bfa14e49cf89af1635028e1d182570f5a028c2818f6f15a23e2a051cb2b0a5a149c0dc8ecf043d028622882c507de122405183e5091a0fc405084a5093517965eb932e814333f405040a38b8e114422b85e1083e012c17483ef058a0f94244848d019a028c1f8802719fa3dbc7b48bf71f11107e246943f1ad5028e1d1832d064e028c20f88551ea2161c2f286531ddd107ea2c8c6114c9028e1d18bd9083e007c0a380a3138e095c24dd46b2879107e015815312562c8c03642e98e96126c1d184510096171c1f883ef058a1224255896d132a12b429087790ed61dcc20f84d5043a0854111812f091a19fc912850305d202823a5c49b0b8e11443a582c90a1e0aec3ab8489088e1f5430c475788a2143c1d191d50096171c6978603063a122407a474b8c0e0e8c22891d50096171c13d82c90a1e368c39284891329143e8ea850e8937114461c43459c5200e47be88490fea20747bf866b0b7a3e620f5c6530c2a00040f58d5704da045c1d1860b0c020d143a58317183d0d1630a84550ca609b469b8585141600043008025068a115c0c98c8f05e240dc04c821d058a039c09d43458c2a194c40c86010c16045c1d1826d05920adc2d681eb129200040c9834507630c5c19d43458c2a194c300860b022e0e8c2d68001032634dc68b821d191e3f52136c61504de1ea424d8efb04da0ec43cd87a70ca6045c1d18acb06ae17841a290d9056e16b499c88ad1b8a4184084841089370ec43ab83b106ae194c24d81eb076209bc3b490d9056a22b4043894489370ec4137879b0f5218546898653022e2c8c7ea90d9224617841a282b5033e090c24d8cef033a0e8c1b891cb13912f56762845a89370b145788dcb1d063cbc79085bd249a158c78884511e310ec65ea80db0ca62f546a3861504de1ea43b48d130762127413786531a2618543b487a917aa351c1d88efb000211448ea8ef5093630362448ef8893737140848615022e126c50e4bd58c2a000413787a91a26045c67789ab1b8a38547848efb001639ea1d8c8d323962512107c1a9041e20cc1d843f787f60fdc1fc8bd49807324c00042b18cd60ac24e2c83111b9179e084919a8a530dcc598425182861504294410580920944762400b820a16f47f787c30ff6002c4e2435f9fee113c2f3835e956b2ad41b78c0c927724ec60144eb9eda3dd42758e50956305649724aa78e8a1d1c1154169850605a24d2cab1154e490a3f5d1890fd510a6108842889b30fc44ac439d934a288a0b2c4d921fa0e7400f816527b60d926b5d46b0c3211826abc087129100b6016813e9a930f6418a833a9a670a240754d219c7a13cc7554cf79e523a22670c117074612d21dfc0cd077d3356019935e9977430c2ab4cb39e4e3a0470b80c11e3532b60848cba9587093c56143f587ea263263bcecd1f9d30d6a1e82b3059130164a6805a97fb11d42904be580660f3a3dac1170746193a16dc2d305b624f20bbc2a10552017c3da408b811605da104c08b04112c460458ce08807022c2014ac5811646ba48ac08b12292ae6045922a951f022c8d4489f8116227a3f5c08b0fd5083e045820e8f7b022c3de47ed81161fb23b2c08b0ec9238604588e091bb022c46e489d81162272546c6b10d72253207cc0dd01f129964738c6e94c722b4699419988ae0662062c38d018914a63c992db2731032e065852894bb171441385ac934b26945ba49dd8e2a2ff249fc08700fe24fc61a47bb94ca12742288e7b1b8a277477b80570f75277601985bd0f863e9400580570ff63bcc4e28e10933f004c00e899e93b32fb41d18917056a24ac0fd41f3829a14a40af903d04860fbc6d781f28d970e2459846b38c261b2c35949d7812211824e8c13d0a6226f24e7c3f1266a18dc4778d50939b02b44c149cb8d721ac44a348e5869e42321e7c5bd079d044642481108aa315446c345c382062392271c1a9075d073e2e18ebd1cc2138c72c4179854631a4154417782ee05e40e7400d801a31da32ec00d0cb9271e0068d56938700346b540ad801a02b20f7c00d03dd02ae00680aa935b00346a44291801a0a42314c00d0c5116fe00685be92d7003454742e9801a0ba20eec00d03b9058e006816288270034209439d801a0e720f0c00d03c1178e00685e28e0300343804131801a04c2003c00d000d24e60068cd4821b00340864933801a29720f1c00d03c505be006816e90bb003442e4069801a01a21acc00d06b1246e00689dc90d300344ec4827801a275a3c1c00d19591e0600689d08eab00344e74697801a1a5a38ec00d13991b5e00689388d93003438e4677801a271a2fdc00d1265094600689c2845700343c041fb801a08aa028c2a904c617140fd8251091a122430b86072482149c16280dd00a240e4236c50304ef3dbc7b48f8917ee3a92028c00d0b8a))) (q (q (ReplayFast.packedGroup 6 0x45c1d182b7132a1a440f586010b8a194c30a848d03c2155c24590fb04c61d3c22d409f838a027c589823f1505078606b856303c12a266458a5c95071bbc8458570947b021c03f8bed074624ac4c1819a944f3abc513845308ae3d747cb8ccf1efd289e9268f5290131c1c05747298b7a4f9a033c067163d0f8e0e0806887b70f6c1f1830d26da0a147d18729101124c67648e428c7f0dbc0ab863f0f5e09d48f98ac912611f5e1b68eb08adb15b40818109260a4c322b6c143122205fc08387d70fbe4c320add1c10ada049c0ad4a218f321ad451045b79d3e49347a244bf8b6e12fa4e7d03b16462b0a4cfc2b510d20b3a216c3770859263e108895292f703741f7814d03632e940d88f2a83770f641868fa927f605a402481bb15a625124bcc8d3073212724bbc45b01421182273c4e71ba925ae04381f292a72fb41d1899e88ef11dc249467d8cfa12723f6c7ed11350aee15d8d5092671ca461848ef8ca23382416c0131db51e5e0a68f30832f1854544416b82d62baa0afc15f032d1b4e0098ece8a331b4c28c43bb8e520eea10fc795043d1cde0208cd48db308e467f4021803e008236ac9330b59098e1318d7c88f3332c23c45b590aa25aa104c539041109962da898e835f09940d746678cce2c4232cc0250cb1193e1d28ca88c730fc442d45e5861a0d722ccc4731b390b0652686ba815f02bc5c98e8f0c56045c51380af172645ec39b40af989a2be40578b9b0ad639d41608b6b0c72193c5cb85e503520f2487584bb016e2d041f285988c9f18e46268af905822dac0578b9b12f625dc33087a91706097231cc2c116d62de43158117144e1cdc31c836714150b06160864f0c56045c39b8a268c9f0f541608b5117da289c17c8b9722be08444bc931111762f0c32742c1a2ee18ac08b82c0815f02bc3cb86d5147a50d236ac797015e2e5c8178b7905ee2fec5a84655a74a195436c86d511dd1e5e0578bed286a313457c854116d602bc5cb8bed144e40ac44887df0352364c5519257016e2a0a259c4b3238518e66268af90a820f147de40af815e15bc08b8a270f3609bc39b43ed8c7240ea15dc6d9139d02be08b8a270f36313457c8979154602bc5bc90a516d60f8439089530d7207444698655057620b20e8c7972112050c2a0823522d6040c0e840af8f362e0c626856b165602bc1f68be906ce2d825c1c117144e12dc7ec8b8296c32a8c6268af902864c6c3d98b6096571c7c2a6940487d70fac529c0dd05a1282e136867883a3224c44887d90fbe060410281d0858350d44bc82b321b208741ec940d22920b04529462b972e2de417d85e597da289a28ec33d002a4ffa21fcb23213105be2e085bd1efd019e59e836f1515008e236800e80333f9c2b240178c4e18ac33b4015808a01340248019002e005400989c90292282c168833307ca0fc4033829f17da05bc15482cb0c2e34f43dd829f05a20f9424b80831cca124c68c84430a3a09f46098a4503ce008c9c1924d0206374a0b7c2a917da185c01682cb0c2234f412b87ad01062c5c639843f038e018c416816e80cf01245058013003200540a489c9008a04f45f682d107e20f941ec82cb05562c74007867928b2182c03385e522112c7654284af15a22c6c5798af705f6280258dc54511292b4650c8b6505f62da255ac27d053d282e0248166938f01340248b1693730a34175499b886a11624cac6011ad913ce72d8f8b09e63d221ddc2bb077525b66968855044d24f60c5819103f524ee9f583a3132900f605689c8806f266c01e80368163485405881fa91873ebc71c910291532e445bb94091f7918162a18174818b1ad430280c4914f1dac62f48498f0a230c39f475794d62a0236ecd8b12e21b723a5c21528bd1ce622b86788e07148425686910d26364234ec45308ae3c8478c8f2d0ba63a0c6448f2c8d1702ac167466f936a050c067463980fe021c0dd4635869e21ac58e4175840a05d431a4563843a245c68b83b089870e8c49e8c04893b39ec9e48f09093a371477d85631e0e130c2448ef90c3e321c2298ef48987385477d81070ac63c1c337849d1b8a114c7848ef519ce1c0c45488a71df21f2c4378ffd090e02fc26186390a863c122b1c49d1b12371224ec68b1e0e01bc2b1849c8d173c2477d85ef00de118c73d8c7d24ba38543fb8ffd201a30322b1cefb1b8a114477a8e7b0ac616f478445e5a6720aba067c0cf1371126e17289cb00a1019e033863d0c2a11b61369108883f0a6c00043538cda0bfa18fc2db05dd00d60208034807f00fc01e8db085d3136c950923c843f1e443c58c6282630cf419d813106a60c7a0edc03d24e504e685784ff19bd032e65e82f08143035405040a3956a24ea050c4570746028c2e380cb091a51840508dc7091204e4303838b043d04e622b83a30146032c24694610142371c24481da8197053406540a3819a03740508dc7091a122405183a300960b249ff813903b733f413b41398b8e123422b84510096095420f943f0af60e6469f859d0b3e178410a920b061a20e493240a38146028422b848d09123c847b78f731d323d7c7ba87391bca187c5f240a381421144244848d0272076c05085c71b8e123424486170c2a181c1d182e90096028c9ff93ef25560e1429382770a0615e42bd8c6b01da08544a341db81421234244845103b6) (ReplayFast.packedGroup 6 0x1f5402d83a300020964611848523b224ac1448339247a086422a83a3003e04d491281df1a210a26a1e8195001a4cb414481c10a3e034a144c7830aad09e600087e3206e0bb43b590cf0295096602f89c90bc222b402f8c8f128a0d6c7ce4237811a3d6400042079c5a382c1ff8e0c82bf28045118543145102160a6824302be265c0428758834b02440d241fd87e211c20fbc38f0c7106d67478398835b033424a41a7802a29920d2c14d13c505fe03484a9089d03a637185d122b90346601943c80eb3dfc7148ea116fe3d9a038c157158900460fb81b500ea2a840088af7034a03445af80e9015e1a9c3628c9f00e20db45c88b8d04f21c4c42440e980ea03440d2801115ee43245bb92a5036a01d45508bed144a08dc4668845112e1d0c08a8b9081a306940da807501d22e4429f817f16ee3ef41b380d100222bdc5f690c90da250f414493f901af035c06480ea81d306940088af703ee06d45f68a2500ea2a8411b81fd16ee1e2c0d38b690e2a09e41d4836701a21b4407486a10d5e1adc39f88d1105e50f416d8207151e06b412c43a9836a1c540fb81fd16ee1e2c5f68a2500ea2a8411b88cd107e22f439f89010d4202bc1bc86d101d109e60da853904b323d45c641a5836a06945bb83c716d2004457b81f717da1f34a1e41a78022369c57b41a580222bdc0da8bed144a01d45508237219202bc0bf8b5f06da4a6c8778b9082ff004457b81f706e6412a038c1b517da289403a8aa1046e34ec1b6929b027a12445c84011836a01d4550801107960f245bb8b6907262d7c9cf849f015d00460da854500ea2a840a181c303ee2fb4512823712e625bc27e8e4710aa31c413c8e8f17221d0c9b28ae1112622445b487d90fbe0e4c484930d255a18145af81a3034e069405d8b8d02fe4e7c4448bc313a601c400880af133a239c12c8853009a3a1c6b28e7e84f307dc03a8aa10286391c0e18bed04f22da4a1e801525560ee213cc1b500ea2a845bb939d015e1e2c0e18c7110aa15140a189bd254a005407541f7836a2fb45128075154208dc1e183e507de0f645bb8af716d21e2c0a18545273a06a438a8b1b085626f405782ab0fba0d9c952943d0fc61b445c080e3151d06d65cc83f1036a2ddc5cc8d1d15ee01d45508bed144a07dc5c890a503a22da41b38655254907de5cc81f70d6a18ba0fbc07515422fb451281b516ee2e6468e8af701a202bc0e88b91287a293430e83a90a762e320dacb990f3e0fa436580af082e0d9c5cc8d1d15ee3a3c5c8854100ea2a840a1846702ae0dcc5af407580ea2bdc8f58b91036a2e342998bed144a08fc0a681f716ee09e45cc8401015e15c439886a711262da446287af085a2d7a200c0750f2e2bda13cc075094507de03a839f15ed06d603a8af7036a09e42a781f684f301d41f78af680eb2fb4512897312de08c420080af00ea2da413c8b910a8215c444887df15c22e646c98b7709be0eae05b907e84f301d45b483ab1712100405786c303863a3ca0484a106ce4e6c0b08279171a15247f4427989c6100474784a1273605841b380af16ee1e440e1807528122da40d48bed144a08c413c8b990e2a236c2a4c13d20f9138e20080af0d4e2e643508550894310040578e8f16ee1e440e1807528122da41d58b890d862fb45128231081e35744228b99107609e44858b8c84f31e742a4857c80eb0eac5c48401015e1b0c5f68a25046212845cc8075172209e47dd8b8d06ce2a0a03ac4a117320eac5c48401015e1b0c1278e8f16ee35741e58367273616840b08d510bca2e343b885e9037e01d2250cd9317da2a22200c3ab171250bc5c88541094234c42008b7716be429c449887d0b4e298c5c644a196d250bc5c8897312de0e3c570863917310eae1d5942f015e2fb4512823107563a3c5bb84a11732151435384e319322e32271c3cb0f161c4c48786fb0dd5128688383ab8fa62e646c98b910a822fb40e1889b14420eac9cd8a8911510eae3e98b9911362e446c98b770a82429c44887df111e218c41781c317da289415d8ff716d2502418184df05ea138c1d588b1287a03fc083875f0556201c3f184a117012a265fd943c9137364c5c883f10a822fb40e18367186a22a23e9cb911502226c42387d306ce0e1c1008b768fa72e445f68a2512de08c44b98ae116d24bfc5af8a89098a1ddc057929b0fa64e6a544ca81111e220c5878b8d15071f4c531cbed14c518de1ec82b30c6d298e61f943c855b05341564a4d83862fb45128bfb1d95128e68e8af6845f1e1411784a311f11a2e03f818f03122724434868a92cb427480990a68513004c00e828912c9229e8e38769219d15de2bb8f468d8f2b7c16f92231c9515de63b86c68ac73e845d682f5149511be8ea846e842f468c10b91a08a97346c8d0451985a2229c45d41e1a7de1382082c2d101ba0b4404f80a1022e0e8c16482b7132a09ec16881eb0c0223ac04f865308b6078400a85191fe2390408282638322095a0f0c6531a6e344c30a81e1221e3f540358a4c83c30e640bed3f31839027e16482d109b2194c69b833103c205f41b384d91a26194c69b8325022e0e8c3008a890f520b44164833103c20adc4ca869107721a842f78263013e3a149268f13091215da131c7a90ece136419286531a6e344c30a850301b614ac2a58211193a311c531839883c3)) (q (ReplayFast.packedGroup 6 0xb54a15942f085b2fb40a540d185e20342213c2d50e0e50ac156942f0803485c42d8556818338947bd8f6301823a7209ac3f10c1e272a07fc0ff039604d2001c6db00050fce1e2836705964fdc15591cc810b0e2c1f78084836f007c03e855b1a361b4a077c2b307b206dc36980ee874b0fc41c58337066a2b044e542c79616375207dcd211d11005e37f86f7002e078a062d1c31a3102a679f80e9283e1d4a02bc3a500ae03142e3860307e6270c054848d0e020b1a062c0c5074a1acc07d405780ae3a0434e8dc90dbe3c94793803322ba16246428ace81f7321400840579e4e3a042de869d1b92114430b861317de3c5c02b84af01f61f0a1e0cbed095d049e09380e91ee63c8439d8f6e824f3cfca0f80e9865a016679f8059080203a422983331ee23d542e98e99078217e2074c3331e7e01642008f711ee616c42308de5093a359c1e1813d1eea4e4474c80331e16457407487f30ff21fd42e783271006047443888b7103a3b842c181270b161aac333873510e613d2093c43b0d0629bc39a872f0e66227c46e8c7b163221f44188885024e0cfc324842724a6445440b911688033a6419984571bca11447aa80571eea176c0508cee87c3178423686188783118470093908683115c38340599e7e0164199832d0e0e4e4415080ae80b30cb4199832708ae3b0c24e8de51eea3b8474c8f0b06821fcc40d805908a23d521d4c09f063f0284168431da7de215462a42938dea1abc1e08c07063d0a261b08b2510be45a46a2427799f20a52131c01511cd09861ec925e82f70b142fa408b82f6022a12cc72310ca40aa129c5790e9615ea115c5790af61da49794205846a1d5a0f7c56317523b642b18c00836b31744e0419986261c84a088d8482b7011442a809282a3417426d8336828b1cdc7d24141a79a31aa08dc6c319b1046604f849c81e7185404f800f04da212a04fc1190b8a1bf404f80f3071626b440086ba82330cc40798119071603cc37e85c5013e320c5f68801107231fa08cc6fd0b8a0c9404f80f317da087410a8223221e1a240cc8455065e20042bd89bb0592143c08c409f8c0203cc0a08cfb02360cc419786fd0b8a0b24168827b013e476406d8d450d760b0c18e898f17850506079932d0282046c19786fd0b8a351435d8557059209ec04f91830585050608d8331064a0cbc0798bed07461bf42e28243248205144b5895318e9046e5f683a30f36256c33d40f382820cbc37e85c51e860b24168815b01e6045c08d8607136103ce19782c905a2056c7a181410dfa116c07986150f4e06d433d83251bda20da079cf43065e0b24168815b08b6177c05b814120660e9462686fd06ce17143508c83066205448e18c8b056616b4348868d09d2228407982130a0e07bca0e40f39e86050437e85c50cfe1dac1788d3701e505462e286fd065e05047a1845b0bbe320c1158531206631341b386a10bde15dc6fe8c6b0dde23243f287db24ae08140a8422b8af632ac1088d83091d056e7a181410dfa1714228804b091a51ac2bd85791906084c10a87670f3a32ac0368cf91a8a0c72079c0f3238619fc2b287690f3a4904283411ba1c23acc904825308b6046c3b492411a563c3a0a0c32f05a2056c246804b08a20504303861505920e9462686fd0b8a0cc41c28bed09121c0c13b8259248208aa12cc72d114235a415b89b5019e3344534422b8a4e140a0adcbed02820a7422d86070c2a0cbc16483a5189a1bf41b385c50bde0cc41c2837502b61ac449788a120f6189c15b848f0e8e08ac12c869509d1096611585e30ea21af4222853104b1056e0a083850662181c14c8615065e0e9462686fd0b8a351492087ad14ba13a409f91c303ca26d415c80cf273a31220a0c32f189a1bf41b386a10bde050408b84d9013e0c9428c80af19fa09846c04141865e09ec16883a5189a1bf41b385c50d4217bc641861926ae2a1c2ee85df015e1bbc46488c1112e21fc411882f04c6012c9978141064a1fba0a0c001192e004416482ab06ce0e6419281411ff2470c0a5815a828309ec16482c3028233e20adc57514462bd45c38b5d05f2056c5a6914105fa2e52131c0010dfa17144d842618dde422c59342599892305c53441ef950a042c0e2867109720bec08486e083bb1b143618be6807f00fc71b41c1996a386a0d3cbed0746188a041c083059503561f886110ea600a49c482610b2e16542f08d1d05a20b2413d926505ca153431780d5034e18f4676833b03ba051c0e0893c83bb07740f782930a52098a0d3c6092396069c12c426197da2fec13085950b2e071c1eb83e1287909e6368905484b30fc49fe42379a5e410a10cc1a90fd9083e43480ab059504d60d4820f24761faa046c6170c59010e05083d907de0fc41f282c5016e0234021800108aa0e8c11b8531026a0cb4193848b028e063c0c4886904b2272436b8c531d16423c6828f03287a09e410c8370826b04d411bc0a1046e089213ccc230f4104d606d80cd01aa0e8c000825901420f641f783f107ca0b14245813504f24f6210cd43d00de08641d48b7b1aea0a243c280ae87530bd411e8d0f16922d145a9839501c61f3a144c3f715e62dec6ba8b4716de2d5c5b28231072a02bc32587150fba1b1444e4219a87a000410c82f516de4cb425b839c843300045a484b7265a2d3209ac455287a) (q (ReplayFast.packedGroup 6 0x14820f4cbed03d119765f689aa838b2fb40e241e597da07920f1cccb03c519265f689b48c87332c5eb463d999624a231ccbed0f7114b6665852c8c5f332c697462799963312311cccb13511886665899c8c3f2fb4435435997da0d62122cbed04891876665898284532fb4114460f999625f2302cccb0e4d06f666581bc869b2fb41a645fb999625a22fccbed287117a6665895e88472fb421145e597da425a2edcbed1489175e5f68a508ba72fb463545d197da29a22e7cccb265d1736665894e8b832fb46fe45bb999625322dccbed25e916c6665894a8b5b2fb4624459b999617ea2cbcccb1259162e665892a84af2fb412b457d97da27ea2bdcbed145915e65f688f28aeb2fb448e456397da2462015cccb005515265f68a1e8a772fb450a453397da285a297cbed140114ae5f68a1a8a4f2fb4525451f97da2922285cbed1f41141e5f68a1889fb2fb44f744f5999616b2276cbed146513a65f68a0289c72fb451544df97da28ea257cbed145d12a65f68a3489472fb450e44a197da2982248cbed149d11f65f689fe88f72fb4539446d97da299a233cbed14ad113e5f68a2288672fb44f4442797da27aa20dcbed147110065f689f887bb2fb44fa43a397da27b21c1cbed13f90d265f68a2886832fb4523431f97da29ea183cbed147d0c165f68a0685bf2fb450742ad97da279a152cbed14210a4e5f68a0c85172fb453b427997da290a137cbed14f109ae5f68a3684cb2fb44f8426197da2952126cbed14b1090e5f68a12846f2fb453a420d97da296a0fbcbed13ed077e38e927483971a9c24141ad8b362a1c84189de833719ac63c419983321784149419984f2212a0b7c679002101060208264822f1a9c361868681ef162466b407187f601c2079ce8701ee1a7407940f79e6e03dc6e78e87190a142c168861f09123c7a07bce8701e7493478a40e79972202204acc1b14b612dc61440758f36268201cd11f000100be48f8104800f001c16880391e7e00bc9268e9e805f00e479f802f0916198403a85bb116a1ff416f8e9880eb4934749402f80723cfc0178a70807300bc2468f6e805f001c0178531223e4764a358d7301ba33f2017c2d1000f19e4330802f00ea388407380f3000e3a7c74d8db31d4231e445987cb09da170c01c40078cf201d407980e71c4249340b78fef0ff61f2c0038039039602fc2788ca6800f01d4710867901e605bc7f787f71ffa00bc3308f7920163d8403a800704c20b2a03ad31d0cf23cfc22b82c50cc23dcc74c8de51daa188428540398cf23cfc22b80e915b600bc3308e531c76395c5f88e60805f00bc03a848d181500be03a802f0cf2198471080f3249a00e40b78f3f01d23e9472b87f71ffa402c2438e4e80eb00bc71d80e9086201d4003828a80eb00bc71d80e91d3e039c1628e6f0c4219841358db2805f039c09e8661005e0b1456d848d09163cfc6058e9f1cda10ca017c6791c4203cc0178deb1d3e3dfc926888d1e7e1fec24387cb1eca35fc5e2402f8cf203cc0038e210cc203dc79f848700ea045c3b090c50c36187c3fd8de10f9600bc04a8d18822f16e46cd8e210cc236cc5978e9281ef19e4079924d0835039e33c80839d32115c605400791d6045c33c8615000e115c8bd82d104da0f0c1b38cef126d001e8bc867901e6194c08b83a323b2308c13782cb0106125c48f82b505a226541368d3701ce03dc0038cba81cf020c0738aff01d903ce16881990652308c079419985a20b2c04f826d0d01054638a89c082970c341ee83348183190c7f2405d97da0e8c7cf405797da0e8c7c2819920b500f601e821517da0e8c02e85c90d5e24c4199818f03ee051c121832b0322093410880c102960544a1e88df00ad0546183842c82970134060861713ae0a948218ec5215e46fc839877680af10c4093805680bb00f40c880c10e0e11445f683070422308410682151a2a12c41a4843100ba14ac0a8814b00b1017601e8191031e03043838451042a3454258897713e6125201ec38f00ba00f40ce804712a603045f683a3192a06b442e405d807a0674023895317da0e8c64a885d091230ca01ecbed074601340cd848900ba1c1c0ef807f0079077e5f683a312be02cc19982ce80bb2fb40cd804d00ba0e8c2e3860308ae2c8c807895f08f611f448d8967133a26a40768704833701340608bed0746066c22b81ad12bd066e383804d06662fb41d180c704f6257a063cbed07461a2a02ec05d064e0cac1c7831f0e0d01761c781df0d260e0c5f683a30336067464a805d008e19741948d31046e031c210943c83bf0e3c1a0819c81a3170439440c1871e2fb41d180c10c26171c228860308ae0ab4a178349033a40ec246848703be345406841dfa0ba0b44684921681a303042288457033a171c026848720762fb430986170c060d24a1782ad08620e8c0a386390aae1c9c297815115b2016202bcaf100ad0306991870701820c1416a85d7090e1234195814d285e410c2188bed01a203a4a1e8cb311aa07f457840d185aa175c243942f01a2077a182c70706660c120efcbed16463f2c0a540d181821c1c0268487029a50bc8218bed074601fc229834920ba077c20040c1833a109c2439043085214bc17084530692136c85482d52856123401b8c95096250bc5f686df01a241a42e6844f018200448ae9278889f) (ReplayFast.packedGroup 6 0xcf41f883c111d2060c00887830302000c07fc6ad089d03ae06588e9093e35d419e83f107820f0c0c1801b00220604888849f1aea1e0c0d48715048a0c0c1d688330fca2422065c01b06520b4200dc49f1aea065c0658339066a171437c86af03320f0c1ec83ef05b620e449a809900362b2c148822305560b141fb80010e66091438684130232336c00887830efa2d6c34480ff02f9032e0cb849f1aea032c07585c50d5e0ccc0cc82db126a0ee456580dd05560432075c1970196005419b82c501d6051c68a8d9681d7065c0658337058a0fbc00a819f004a007c07594590c1a2f620cfc01502a5065e35a83f1066d043609e877c81970b2c15a80cb0002051c3e640cb85a20ccc16582ab27f2060c09e849f1aea0434065877c830b34544c440cb9a2a032a086c2cb056a0aac9fc8183002a127c6ba85e11a664a9c086819f027a08b412783c100221e0c67e8895030314bc0bec2fb15e5043642a945881db001c79d40d9893e3cea056ce4d1c8901e630a85d10c221f8c056809f05320b2c16487d105d60bb449a821d01b603745ec8917124e01e41f880a11bdd02b630a85d12342185c05680d90c2a17443088617012206745918015128e0bac177827f0ef21dcc01680ed0d3e04bc066802a81db00547ab40d981b2024440f819c81b318542e891a10c2e02b6265849c8127185404980010c2a09b4292800e8127182c30a826d0a4a024c007807f08aa063c45591c70db628f43b082bd0c85024e0ce84551f4d008e33c810d015a008c0ce809f021a0364305860106c6024a06cc60b015a008c887874a81271944010810d01b2008c02784b5006a0d9c0568c5b223e4cb400383170ace0cec58b8fd9058a03b426a85030aae024c0848410821b036488f80ad265a008c32880870cf2115484c87d50dae325404f84750ef604341d883ef00862c5a086c60b0c020d8a06cc739015a008c8878185213102b633c802311ee194401086150c1602b404f8c5b1e860e640cb845b030251c410680d903e20cec187875881b30e6424780d9094e01842cb810d02f90836056809f032e23dc30a8c5b0732506c1068181046e3d0c22d860b0c02008c121848f08e6140c27942438aae32ec3028599044622bc7ec84db102508dea358581042a27920c0c15d015a185447b8c5b073208340cb809f004606043bd831106760fbc58b41818b4a0602106c6510b09065e30a88f7015a316c1cc809f08a2028484c8197044630740c040ad8c16185447b86510042000430a83e1001d024e3308df91b6e2d3c6de4023815a00e40568fd911ee1ea43b486510042008c02688ef025204b433c861508a225e40cb8364804702b47ec88f701261ea43b387690ca20084231845b0c2a008c4bc802f18d2005413d83230e4106162288678815b3f643d3879b015a1944010814711dd02b60a689c681270054049865100421c8c0788ca10ca200847ec8093223e061439180250f561b5c881832d015a003a0c2cfd90f36024c0a6832d0f4e0b1433c8185162d024e19686510042447c049820d1fb21ea43b488f70cf2182c22883e12132088c6718978841b447c3288021001e282c59a418588ae114421f4093808a024a0c0c60b0ef61ddc23a8b368247193432987b50b620c5419082d124ca0b22061c01512920094532407380e63a3c018407380620d04172831f00e611f41a48391093901ce11b81570f1e0f9c85f824280631cdc23e831f0ac615d41a082e5099a08341e187050db2210441292d90fb2055c11c879111961b141fd8181030a030c376863f0246015401885d50b661a1403987c1023a19042c8830b0e2e238239bc34105ca12741c58348899b0d04172831f0786211c1f2820d27e21334119823723d6090a172c31f06d60f94106429385ca251a01fc23d052500d601a8737007d1f6e5868b1f1516238c59e47d38cf2310400847cf86ce0d3c7de857116f62bcc5358b648f9b332c76b409597da025200bcccb002d03be66580ee8cdf2fb4337431d99960c7205acccb0169092e5f6824a83df2fb40f7414197da0502032cbed00c90fb666583ec8f87332c59c415f97da057a1edcccb07b51ee65f68bdc8f432fb46a746d599961b523cecccb11411e5e6658c6c8377332c0dd42179996085a3c5cccb12d91e0e5f68ad08efb2fb458e470399961c0a3bdcccb13291dde6658bfc8c6b2fb431a44c397da130a3b0cccb13991d7e5f68c348eb3332c6e1439d97da0e723abcccb15191d46665893e8e97332c498473f999630da399cbed1509052666581488e5f2fb461d41c79996071a394cbed0fd11c9e5f68f928aef2fb42bb472399962722390cccb0fdd1c76665887a80b72fb402d470597da3b1a380cbed156d1a665f68698881b2fb420646fd97da379a37dcbed16591bd65f68a408b6b2fb42da46ef97da282215ccbed05711b8e665877c844f332c113406397da018a370cbed1dd1074e5f681d28db7332c4ba46d799963ad225acccb09691b4e6658eac868f2fb41a346b797da3a5a2b4cbed0ad1033e5f680ce8d672fb471541639996058a355cccb0ef51a565f68c2e8d1b2fb46ad441197da104232dcbed0cb51a2e66588208827332c2094061999601821b8cbed06e11a265f68be08d0f2fb461246839996315a340cccb1a1119c65f6890c8ccf332c43645219996))))) (q (q (q (ReplayFast.packedGroup 6 0x3cec8198569002e18e401d80e5001e0dcc2808727124a330413987b1194900ee01d800f1e76027c00b8a8700520b2413d82c307ae1adc40a8373206618e409b801b002215a41a3872705f208bc2974065889a18f4648802a8077003c01482c905a200ec19180650f4e3114289892280cb005c0578029001e00ec19184d9026e17bc1b3851901b20e746b185548077003c01484d904f60b2409b809f0bde0d9c19d8065042210141da915f06ee0d549e781310e6600ec3d3839d0aaa0362032c029001e027c16882c900ca49946a4877a8263005c05740658052003c04f813104f604dc072864d1b4622ec0324131a7fa4152032c64d0cf61e9c61180230b4a027c19d81550262016c032845a826304c40fd415584ae12142208d58826f00a452940e5801e00a4168810d0cf200a416880dd026e00a41688489283e0394819804b002215a42168b15088e10d407a852d049504de014941f01ca40cc00d8137002215a417c815f0a5e40d429b834c826f1f4c7bb40e5801e00a416880e5021b027c050400f8036003c17c80110cf2024e00d800f05f2004401480931b46008c3bd92c51786505410883ed002a16d2049c029059209ec9e7801b001e0bd401482f900222fa40118b6f01da311425b839c801f006c0148017015e15e4007840720662fa420b94650dce48440aa856902be00443b487670a5e0d1c12f872724fe081437e400f9e7604dc00b800f000226dc611910d06e21272007c00f016e3cec0ae80d9189a04343388093265a06741ce815f027a061c3ef88911501024e79d815d189a043406c852b002e02bc9ce8686801f04dc79d802902ba036400d8017059a0aac01184a3015e14ac3c88c2323b2024c2a486c3001e192c1fe827120aa0b8c93f880b0a0e1c543b2415d8052256209bc017015e05743968137003600a42bc86790a56004481984170dce484420a85690ed21d9c2978347042623e412f888f0e4e20bc93f83610dfa1a3418188ce82bb04dc0aac349166214aa09bc40701cb19e479d401b80362d3429d8029002e02bc0728137002212ec40a8347251e223c417813b16520dcc2948393082e1b9c20a86b70dfa1da457682130e2a06a41e491a7075d04ee9478893118a20943c7836d02ae4b6471388c70a2904de3c7853b047e15bc26c916115222d4c57688f911261ecc2ae8b4281cb006c5a6853b1e7604dc076401b8a76005c057802920663cec5a38791047a4cb433c8a911da217bc00381091fbe05b400d402981ca0f9479d8029169a2d1c29d8017015e0f0c9968a91000e04240b68b4a805303941f283f101b217e479d895512a214ec09d8029229a04de25b8023169103961f28029027604dc07282f507e22dea09dc3e507de0432014c3e507b200a209bc0e505f2004417a81370ade25844ae813b073a453425b802316dd04ee07282f900224cb409bc3e503521c540728017015e0bd41e1817f152d039600b80af07ca0fbc1ec83f1021a14ac01480d90f220394227813b026e1974208413b911e2a02072c3ef07ca04342958017015e1e441f880d907b200a41e180e5027604de00b80af105e04dc89b86bd0d8a0c0c60c853281cb0f9479d815d0946039432585f90e5e17bc1f7810d07b200a40d483f101b21c542958233002e02bc3c883c30866197435989151082211441e8533118a453c09b86f102aa1af400d8ce32206178432b416d8f4e005c33c91d9265a19ec3aa864d1de2182c049910302da0e620bfc785039504ee4688150826f1c541fe882f113a0b648a0410d95da2bcc17a852e81b32dec5a982f5069100a65b28b4505ea141a00dc5ff0a91005e6ba80d9189a005c24f801b1aea00a41c78bf5059604ec1224029a0fe005e0868029026e006c6c580170dbe0b246e59191056e027c3118e830eda03ca09bc01b1b160de400b8321058a036c22d8faf0132330c74582eb05da118c301862109a604dc10a817e8053006c5fa8379021a127c00b83c315e21e6435a84c91b1a00a49c485fd0e3634dc0c08d10821b127c00b801b06ce35d400a8379071e2fd4198832d048a0b449f7815303c2258c451848b15e212cc2a8810c83033ebc2ef80991c82078c3ad410d802206040cb842d17b603fa00bc01b06f2005c6ba81990036067c08680eb093e004404f869917ea028483f93f90f060b2c1e0818107e60aac5a08b74802f066400b8d750ee6006c0cf809f0dfe19fc747811504220914a0680a120fe0b2c09dc2ab0309005e6ba801b0332067c2e386f70cee04ec2f085870b3618bc15580171d1e04541228185830a004200bc1990b8e006c37b813b0bc2166c6ba810d23aa10c40f88199003604ec2c38d75013e005c08680eb09d504ee00d81990dfe02646ba8431021a027c8ea8d3705e2085433f86210d2e1bdc0f186770bf6087421b8989027607c62168d75024e127c1e0419f871e006a0ccc01b071e04340008460832f2dc417d8548821b114408641858efa050c0c0417d8302004208cc54f14d900f60ce803d08bd006e00d810d9aea4a6400840eba3aa10b2065c33704c60cf200dc01b01960c9c164801b01960c9c096832b002a0ad41598263105a18242cf82d10142061483482e71186116a065c0cb01d60b14147833c81d7006c68080cb1a2a351c176858701b634ca065d1111aea03aca17849f0196) (ReplayFast.packedGroup 6 0xeb6003882a874b001c3af43a1800e197a1cec0070ae50576003815c8723001c2bb4381800e0f021bdc007192d0de600387008573001c15c4363800e3b4a1b0c00713610d7600386e083a7001c0e940cf800e033a1acc0070d290d560038a0483cb001c0f2434f800e19221a6c00710010d1e003842c8683001c6094101800e04020cbc007032d09160038244863f001c543431d800e498218cc00708450c5600385e48623001c91b42f5800e175a177c0070ba50bb600385d08217001c08542e5800e4fa2171c0070b810b7e003935685b7001c95742d9800e16b2166c00721090b0e0039082857f001c30c42bd800e1eb2153c0070af90a2e003852684f3001c5dd4277800e2aba137c00717d509b60038bc084d7001c5f94261800e2b8a11bc00708cd089600382de8437001c61541fb800e2af20f5c007151507160038bce837b001c1454195800e09e20c6c00704dd05f6003826a82eb001c5d64165800e2f220b1c0071609048e0038ba2822f001c4c5410d800e261a082c00715d102c60038c2c8157001c5fc4095800e2f4203ac00718c501a60038bc680cb24ec09b91d5088e009202dc3e3005500e62cb835c805f001c0858b1309760712011c00702f9006600385d30b8234e4211400d9b161c1a003c6790032182c300800716fa016c136800d000e1dec61186c9223e006416883c308a2471c30587b5189a4cb42b7803f06ce184c2988487126602bc01c8064801b001c3bd8c230d92016c9968c4d0032341a003c26d00b6008c00c85a5000e115c03f818d010e06542498667016207ac00640078b4a016c136809f012a01d4305806908a21b6c626932d0ade00fc1b386130bde001c011801905a20f0c677802f04c211b455d847a80d309b404f809500ea169402d932d0c16313401180190926125c22d8ccd0a46058c2b28069032208da04ac023003227cc02d932d189a006424a93c30aad016e04a86130c16447c02d809f073202ac3d3946b22f6151c7098c451846059409140ab989a095c300860b00b6027c88f861306c600041cc801905960b4457f832d07b200a4055821b0446276c00740ab9846008c00c83650156018c4f081fb020a1254927925f239606f2082cc4d223e155c0de91cb001d016e24e86130c16001c011911f11a60af48bd8edd0f6a3112021cb6316822ffa006c05b001900e657887ce803319e413686790032447c04f8043013e0064011911f12e200e467581eb059201fc0ca818d067610141ac40198032025688f88eb001d01965c38b75015e045c5ca402f807e00bc2aa853f1f7a09da017c095274e1bea00cc2a7021a00bc11b802f021a116c1538679013e008c00c90af09b60afc19d401981ba136400c932d0cf20434082855708b6180430584ff099e05d405380db00c90416017810d054e19e404f8224805f0a9c33c8019265a0cb4082401981ba0a9c33c810d0c26008c88f8399005e01249f78855003100be153911f0cf2184c1cc809f05860cec1aa91d9005e003a161c2a7223e19e43098321021a116c1cc80dd013e008c26c8c23019a036c16287211d8a1d3c288910309a245ec6f7410d8cf2043415342bfa23e406c0074105a23e041400742bd8cba35ec25b8d22854f447c505800e85232aac4bd8b0084ef309c8eb824c816b10dc21a8487016907a639d8c1082d30f945988d6e825f0cc4097829100770cc4097803b0b26172442b899b02d20004040832b066618b41af849d0f72248426e83a0807705a4000804504ee00ec19981e90b6a0d2c12b41e98666294a01dc33314a601140b48277025e410c01d86b503ca056c42a92ab02a60ccc15f88a3069607a434e8d0b10ad09de0b480cf027a16b4195849d06de0db421682b9066609dc8db9465082a248420b831903ca08b432491490556151444a86ee84ef05a4067849d0b5a0ccc1b782b9085a1b9c0408169025e31c4150804528ca0dec13b416982d20cc40978291855210b20b4c091085904be1478169025e200404888010d1e16942cf809f0b8a1ac419988150f5a0a441648d1b0da905a61478169038e10b2147c617002d05a604f812f077e1674195849d0b5a11ac41588150e460e9415c816906d6108a097c09f0b8a033c147869120ba48b409782a70b5a490424e836f16620ae2153c5c50c061dbc345934705950a3e153809f093a033c2e285ad065604c4216836d0572181c490933b066619240f28545051e0b4400a848b06390a9e30b842c8077417491693ef0d16153c22591bf00750a3e7528f891dc60fd47c04273807e268c34c426d8c2a09b400742638aa21e8212fc487287d092e169800e82df0aa40b742438002372a11bc463013e034a0aac7850d862ac40aa88d728a621e433182a68467123471042138842005a106c6b50f324a8a104c013003a215412785e883e30e3400b401b87b2006a0a8c3c902a1078e1c0880c83970e041ed41bb86ea06ea06ac5c501a9067e2e49240826f165409b4199803a20b20cbc0170c5506165138dfa827f04fc00741818f760aa2012c0250e4905d6302847882db0dd455a415d802e1ca20aac785041104de2d28776807f187c1a7803f0c6904c62d6836f019d03962a081750ad9036613d826280771b3c2e74029886e013a007c03b0cf2003a00dcbc3111213d2007c01b00220be467483470052)) (q (ReplayFast.packedGroup 6 0x4429584bb047e065c3c68b6f01c619146a1843b01f3065c09e80030786004407c8a6d16f6153c5b986a702aa327c5b88d5316ad0306008852b2056224c43b8003078612ec11f81970f1a070c0608af1023e2dcc38f81b90a9a2dbc8b4875301c6191412c8d430d421ac4232843b25ae347c8e384c5152e050c27b411f801e0044295902b111e220c0608b652666131488a84650e320fe425d823f032e1e344308b6f114a038c3228d43048e4e545b8843b023d03f621d84451ac1030600183c301820b22029c0fd0f7a05cc09080528007000c2958197059203045b281f71a3a2dec38a899083ef000c16480c116ca00442958af30352150452f90ea81830acc007400387b2004429584bb047e065c4b08b6507e20fbc5bd8af30a2e414c44788910fbe22f417c85430c66030400183570b5507568ea80ec837f12ec5de8aab02762d1c1ba8b9e8307511454c4159904e1abc15e41518d8613ea07ac20d04aa44cc23e815104ca0a9c6268733037e03d40fb82ad03560f2c86b81ff1116220c1b387e7106a23440ea91df016e0bbc350818302b213f2106c255041a03d40fb84c5098e2e141ee425582a206fc07a81f705de091412a80cf15aa467ca2283a309fa24141ee425582a20bbc200820d189a1ccc0df82ad03fa2fd423e85a909f908361c1815104ca083423e91330802313415683f11b1e223c41780f503ee0a9c12a84fd17f60bdc2134255878a445c15582c8841b31341568265079603d40fb871307061ccc0df86a70b421bac1ee82ef072a09120a8c1511d1e10020a8c0f503ee083423e82a7189a196c0a884fd22ee0e4c21383a307fa191c24f837907050546106847d01ea07dc3898c4d055a196c1f283c922e20542106c79f146210ca0dfc0f503ee313415685370a7a1004899847c82a32fbc1c140f584aa0f941ed825507ca05441eb847d189a0ab4067847301ea111c10683c909fa06fc56e899913a634d400d8e49086a036c249420d82a20a9c2008c4d055a0f5c23e8543081a083421383fd07c20e0c97486a722e2224c44785590eba0b6a1f0c49f04a90546106815108020bbc1f283db83ea10ca0a8c20d02a20bba181d053112222f43ef888f105e150c38a83c9226e10ac8208303027a1a841f2833a82a3127c1eb847d189a0ab48298891117a0e0c0a8843309fa0f941c282c90e56274ca0882d10a3a0c4c6bb805087af1c7c2a6940504ab083417741b98a9a46ec0dc420d84aa11f438f854d280a0994899820d0706100462682ad0a82363c44887df187e41fc61e84fc84ab0f5c2008c4d055a151c12a943f04ca0f6c10083670cba176c44c91b50afd0f6e41e882f07ae10042a38c4d055a30fc27e9141055612921ebc56b07ae43ec06743d7989a196c1568c3f1f5613f21cac3671dbe176a1bcc6c50a690d5e36086bf1fc903064178793072a1c5489b874115720f245a086a520821a1406042518f264c0412840e5847e4ba40e888910fbe03920dcc473204626842a68d1f037219d493a43119d5249347a642e5819a11da146c8d7110e514c462828c85b72314334866508050a3633486e8846316ec312421b85a6086a10ecca3157e1dfa10dc5db134a0be41a0414982920f9413d40ad9ee23d544d98e50808301045848707093a49e405780910159010694c8040830b39ac335884c80831274383801101220104056c21b06790106068849d04d21fd440e867d015a087473584bf0dca16240c280410a350876068843126c22fdc10e86e5030908767c78f6b090e2cca10dcc4f07ca0c4497b82e2830b01bc0c2866b19a63d6c2298f4e8433005c824800e83e70ccc06341b585f614ba03dc4591a9601ea056c0ad1cb905260a48a30830f27541a3416f819a1c8a058ceff02dd02ae0e980b106b204140558bf5021626ba0b5c37905b104c609882b882b344dc2158303282501f6009801d00fa17a2077c3ef20cd01d61b3838d071603bc399810b07ae01d42a281870fc21f7c3f288c5107e236446681b5043501d608280751a7202aa0a5c34f0a8a07920a4c7690b9904be17d801081e30d9c0ce8147029e2c8c40a81f30022005c0578d4106e203c43cb858b005610ec858816b0892501c6c78893111e21f44318c4b196e2d62078c367033a03c409e881504f60f0c1f88011002e2d8c1b880af17fe1e1c38a86a7046234a2078c3d904f5010e40a800f06ae005c043807f01e226e43a8858b0e460aac159802320fa04bc56591c3093a501c1a38985008504be03f881528b212740cb929905b503c63e882b5051902960088af5097614ba02dc12f0e8e1d2429880f100b61ae435880f101ea111c43086b5065616ec27a8fcb0662029406f821d042a10640a4905b0cfe1a641c882e305da0bbc17a81ef05ca431c0ac83f9043103c687a844508fe03c422c845b09561a442e284c280b704bc358805b08b21714290405b8eae04bc2238aa700b6027c36e846280b71d1c0978fcb042a03c410e87450d6a178c55384471a3a153424986b50296135c06d805a825f122c83f4007800e04ba01dc0070075098e003826287af001c3ed4131800e04c201ec007007903ae00380ea835b001c0d64067800e019a1e0c0070cdd0ee60038c8283df001c0f74141800e0502008c00700210ed600387b88763001c3d043af800e1e0a10fc007043d) (ReplayFast.packedGroup 6 0x23141ec82d103760c6409d82ef07621b140078cbf014f17bc9924009801e0e1409f8a310ec60f943b380db059210541088215014e018c7e584b108920022053c00f070a0f9420a821114621d9c40a8543047e1e24396839d0b52224c05480a7155102a6007838507ca10541088a310ed209ec3b180db0b9a1d9c11f80a90aba029c5ce40a9801e0e141f28415042228c43b38baf014f368c1de8bc306261d340e382a88143003c5d483d9045e0b440dd831880c712ec0314073891a1162031c4b704d9016625d8302807f08fc11d80f480732fbc057402b80560f9401f402b80560a3c18f800705a20f641938015092e124c92f80b3238600e4639897915821e04078811e805700546268007058a029c0158723018e162c10488f1068e4f62015c2c5002a3134147800127fe001c2e28360800f001c1f2802a8097152c10b402b80c6185c003802b08ae0164199819d00e605b402587bb013b33bc2ed404b88ae018c039816d00560a7c13f845123aa001c02c8333033a0fc430b819f07de0f6430385c7016e012c1628489091a1b4c2528503013a04c4051821d0eea16ac265409d8056115c0ce8e4507823bf2039c02b08ae001c02c8333033a0ca4031861708a2171c0a080730596012c244848d0e06127404cc13104560ed2039c00700b20ccc0158457033a0504031829f07e20fbc1ec861708a20aac162850f00da1eea02cc02b08ae018c14f800707e20fbc1ec861708a210c405082cb0f760aac287831d00e601641708147009a03a40b5855b05b20d3c0f2814b158e07ba02cc2cb053e0f641f883ef00b101ce165829f07b20fc41f7805905c240ec0a3824f139e01344ec85be80b3143c155843100da01649e68cef01e901b639983b504fa0bbc0e9839103de01960a18b1a80c7171c031801706c6003a031c017000e0b1401585c708ae0c7c16187bb00c61a0c07840638b8e115c0158007015e0b143dd82c300c606b4111821880c70f948434007851e001a01fccb1001d001e16880dd01420b240158457000e014406040078056115c2e3845100960284246848905920194036833504f61a842f79133166245a401f80070b9e31bc0318b230e4631441aa813505c60bd408d82ec80c7095c314849d00c60a7c469406d865632d40ce872d22662cc424e81311ad100ae2288457013e07dc04f845108ae00ac4bb81b0805702a410681ff013e114422b802b05c625dc9fc907f07160dd41c881d305de4e7c18c402b8152171c10683b903fe02fc04f845108ae10c4015897705a603a456d82cb05560acc9fc907f06ea0fdc036824d0922147c11b830500e60c1c18a864522821c5436289c480db3884704810304ce36e46338dde805702a41c580a90b8e08341dc81ff017e115c01582231a6e0bac1d082ab058a0d9c9fc907f06ea02f46778f731bca3a6476180730c6618ea015c0a90b8e08341dc8099038e1f441e1836708a2115c2f780df013a0bac178806d058a1de401593f920fe33bc07a81190dea241a015c365063610dc015409d8b8e114410683b90152026406f81c7013a189c1b2831b086e245a04ec5c7041a0ee40ff80bf013e0d9c22b85ef014206e49fc82cb20fe0f64155809c81bf1aac284409d843e0f0c399840f108622e442288671c42037c21880e915b602f417d809d01ea12840ee8906817b33bc0c6409d843e0bec882864500e6109404e86730c6602f43e486310f8e3a847338e7304b638ea054c5c7041a0ee40ff80bf013e115c21880ed057e000c2ee80a9044a0754111910f1c6102a6008812701520bec1a44225813e06e419d420d83fe1b7c30b819683ff0f941d441f792ee0b420eac3b920910556169925e817f027c050843108ae11442e3828f077205540dc80be831b0894145818d0de608da05fcd9919de02fc7558ea91c1639a47488e3d10b213c467b8e94817f099c3f987fb0fee04743e287cb1ffa3b046d08df71bea370400280bf06162f7c3368c0f040a30420dcc09f01422bfa0d8c2cb07b2143a0c3c253090e05ce25688fd09550556050816682a31c8c0ce4121976a4c5c9b18bbc8227058c086811302e9047e0c38e788233101c1ac937b054903f607e800282170acc08540fd8046065c1c0939d048903e61bb933507e20b240cc82b5056e193c886894501aa0abc21c8e0281ab035416140efa4da363a071c6a702a903061a6846a8007000c5ba91eb15e6000c5ba8011032e1b7c8998b7b0d4e03047ba8cf9075a4a62060c19700062dd48998b7b0d4e03045b980110f1a14ac25c8b6f08862dc4361828d21b903060018b75018214ac0088cc70a8e2dbc25c8a7100062dd42a39461152e00442958cc716de12e4060913316f6049c0a18e528183000c5ba913316f603042a28af28183000c5ba913316f6037429c80ef16e5000e00180c10a7e2dea060c0030a823474579400381822bcc68e80c115e60044295902b112621f425d819701c6119412c8b6f0006053454b80fd03a9000e295801101c6119412c8b6f16f60304579902b111e220c449887d00060f0c25d8197023207545b9844501f1038e0718b7a81f305445b840e381822bcc06e819701c60044295823f0f1a1a9c9a084f881c70304579813d01c62a5c00183c301ba06c2071c0c115e60044295902b112621f40cb80e301fa03e2071c0c115e6))) (q (q (ReplayFast.packedGroup 6 0x91202bc3e5048900f61f88d8713a20cea010c815001e008407a82f90011008699d8e8f04c2041401f83e518120fac3b183850592313c0f580db0a8605240fd86c527fe0144353908d19f202042f7829505410026007803d001200841e981f4801300f4004805722662efc13c84af00b2110c5d984b91ca24c740934059801200f48998bbf04f22ed402c8b01052204542d78bbd01c62eda02cc009176a00f402b827922662efc257854500b22aac02e8bb70a8e331c5d984b91ca62b5c218812680bb002401e9133177e15145da8057001e048486e84c70c2e221c04a930680b3002401e9133177e003ca3084690a8e2e7c5db90dd0416169a02bc13d007a002400791eb1602050c5738aaa807b00f402b805d00b100f601e805680b3015c007805900c60d2c16880dd0012015c02c872d0152018c00782d10d462e7c1c684af04f212ec05b8b010a86414c44887df00d22aac12b815724ae24440d180b080d3016402b800f1102018a02cc0570012016401e8bbe80b3003c1a580570166016202bc00f00122ee401083d5069601641e88aad070a0e4c5d0836d0939002600480a700b2021402b80bc80130284004840700d20bba042c009080e0bba034c407001e0e2c234849d06d60c62004c407001201a489981d280d3029c0b8808500d212a205ec40705d900260538171010a101c176800905f608e4053841b06de4e7435384e90b5e13b438985390dd60f1c6d3857a8143029c20382e280b32f2c0508058810b021402c40b180de16fa053c00905f6029c23880b1095202a400780bd034a03d4007838d0d4612741b484e2817b029c23884df001e185c00484e907963212058c00f03c61e8c30b838d208605da053c00f0c2e00243ca83c303fa01a426f809507de0f644ab833309d2037c21081a90e2a120c07a40958d42255a034c2fb001101761ec80a88013002404a913302ca00f600783f10a1a03b405340098012058c1f7805d0012058c01e827702fa08f405881c506de1a9c6d380df0e2a0f1c37585390b5e01a2058c00f071a00240b1805d001e02c409186d119e2035c06040b1817a01760048163007a09dc396800f02ca02a403183df036646543a188930fb24b140e5838d0c1e048c1b4827500de02c2004c03d04ee05f41e5800901ca0592004c03d04ee0024091939d017a0712004c00902ca00f413b800f06ea003c24e836f101a0712004c1c30e5a05f400780a90d46002201ec00f007a048c396805d00b211a40b2405d807a048c368800f06fe1cb4a178165015233c402e403d801e0cfc048803d001e07141b5838b093900f630b8397007a494c15040bd8f460454867816304ee0da49bd40a98042074c02c802101be3134054817d021a045c13c810102c609740d48107085d02a600786172531016605e80be8043037c010881501522acc02c811902262ab202cc00f04ee03d474791ff21922ab4116805914fd02a68998d93155a1b2c08c4021804203bc0548113179903be0b880ef023302cc04280be80430084089800f02360464581411b81be044c38a81a9079203bc031817f179503be3d280ee8233302403140ef9462003a06fc1ef01be2ebc07780bd1756044e9a4800e81df037c5d79133175603b602b808481bf127c0f740c18492154c8e981f8817f018c5e940a788e2028617180850abe003a042c085001e028499d8bbc8143029c04280a1016609e41f881bf0939029e04280a1001e0d9c68e933b04f22c0455589a5288641fc32a8891016e2ea43ef81a90a82495a042c40705c6028420382ef06de0bec68e81d102c5015e02b80b3017a02141f880c0810b09e40078d1d02c60e2c1f8833d1b0e04f4298896502ea0aec091836b0939015e05e8d1d01661e3c350805702c609e46c78893118a1ebc09182bb02ea0eac0424057817a1a840078d1d0166028405f854105f6015c5da86c3014e239202bc0bd001e015c03183f10122427c6e58e831e5e1e74019861b079d015e1e18057018302f43a980a10976030424693d8818341fc05e4057801e024400780a1016602f402b838b0339015e00783c307160cac06087b700ae0eec391829f050e1e72060c0bf0a8204f4060850b1751030625d878f03520eac67940bf9a3a0e4205ec0b300c6074a059c063015202cc40a8ab28167003c1c2800f0142018c054809509764e145d380b3001d02a699d800e8143106c03184df001e4cec2578d1d09d208d40be878d001e41fc1f880b7010a15ec0dd84e30d8a0dac6c780ef112617bc2ae932501e902161e281a90405018e031841b017a12bc04280f506de4b8462684e8810b018c00780a109d2037404240a180c6106c05080bd095e02a41e5817d0d4e19b46a640bd817a205407a40bd8f123134274800f014223e44498a3107ca1d8c2ae827b0ed2036c2e684e2814308d4120803f09d20e7c2574063989a0022010c921001d00260048b07047e0084031800f0d4e14fc050908d0d8a2bf4059c76301b60522050c53f0d4e224445e84071282250c0b185f30be219ac39e85590e221c3c38a83cd0fe1018ea21816280433b340b140098a86003c00482e300420d9c1c582ef040a4b84050402180120b8c09f8543047e003c05484bb00c6045c13c849d00420dac1b7812305de017408985708153003c17185430e5a0e742d4889303de) (ReplayFast.packedGroup 6 0xee0c781470312083c3e64039804200dc022924d189a00ec8998e8f27de00e414e83311c020cb44b88d8b05a2015ca0f806680af034413487f71ffa3294270938312c6122c8058fc1182100e601b804500423134040803b02a604a49558e8f2266493424e8057000e114c21a8187054201ec03088290071018689980610a3a507c67c8289052901863999133027a0f0c19983d901d2026417781d303de0b8c13183910a8e0dbc4ee81a90f0a236a02bc49d006e01140108c4d010200ec95581531d1e44cc2b5924d1e7e011c02b841f08aa203c1da91d500d9015e9268f3f0a021164652826906821fec1af886f1af1011e14780470d9a0a8201dc021189a493401b803b053a0cc419689711b160e1406882d1059209a4010829d00e2371c34e806d2532042a01dc037008a00840408043093a31349f78057000e114c21a929900c22cc43b183e5146236ac24684890ece089c1a1850300763dba030c1530252095c1a092f70dc604dc2da4057806e01140108c4d01024fbc9268f3f00ae2cc43b183e5146236ac20a87670ed600ec10a873f1f5a21d202bc037008a00840408043249a017414d85011e9a31947a54043989a0a3c0fe8c091842023416a90430542054c63892ab06660564034812b05920ef402b4039843a0ed40934037808600dc1c5801100724a6201bc021008631340308385052e362c4b88037091a018c8998067995601b2031c061006e122422980210086362c01c8c4d091a11bc1c2897100de018c033832f0d3a4a647b981e91edd019e0378039008625c46c58021070a31340308037091a114c244846f00c6034413487f71ffa4a647af900b1ee5018e3998063069e0f0415c82d9019e0fc46c38cd11caa391c20586a10fae09aa01bc0610042010c2298385052e00e41688acd07b2034413487f5103a4a642ec806705960aac94c80370052041c103406d85de0c641718391273e074a033c5f71ee1018e1a782b905b2033c9ce81e480c34934010804300720a5c79f80611e95011e22c80970ffe23b4023884e80c34f5c7a68ebb0cd20ffa023c06110c1010e01c804100c6172402380432266019c12786a905c201fc2148c95219e50bc00783b70582077c3b58cb513b20bca033c06308a6010c0c380390082011c20e849d0042020467a807b01521724899807b1ade0f6465a86bb1a8a10748f5802125ee23ec11580cd016a0aac010929900ce01b417781431ca101ee38e825f05aa410c89886cc80c7010c01c8063049e1aa4170808700fe10a464a83b71326003c4ec807a80c700e436387f5103a1fec4378043093a01040108081011233d4010841d0ad6493403184591e7e32941a084bd25ee126409c90af128a04cc13d4043807201040428453086a02940488c95002e010c048800f01d60b4c99a81ed055e1aec76a872d11fe3dca052c085086a114c023849d007201040528169014e02a694c8340814f10d401081692532029c09880ac814f10d46aa8703012a240c2398230814b0084626803919ea02142298047093a010436f8c0905aa01a404a80a11ee62bec7b840a1819e0ae41e083691caa09ac0ca84b704dd02568ea8d55026e17b468c408580721b1c92680719e7e3d2c62c8f4c80d31c2414283bf0c45018e36f924d08b217ac65286230b06186c657405d893a04c41ae82e5101e35da02bc2931e7100e601c8021053a015c19e8339053a0a6c00383d905d2034a02bc03900ae0174147802105360a740418063101e115403481311aaa35da034c29b053a203c21e83290e99018e041803900ae01742e2828f00420a740b4835c80bb008414e849c80af00e401085c5051e0a6c14e841d0106115424e803f076a05cc1298d55026e014e24580c4807f44cc0e040398122001c0418455051e003c1a680eb22665184453854708d6388a014c36720fe4fe40c64021801e0174010800107ca0dcc16484171962066415a82e70ed2251406180288043017424f8021015e00e4031805d07ca0fac02b403980c600fc0e18cfd00c600fc01c8b95069200440348b6d00a60f0c0d484bb0f2601c452f8cf280e3050c0104053807e018c0e1805d19fa0f9401f803900d22db40d483f900220d240318b9509761e4c4bf8981004216e481590eb1226223c05c80bb00a6090a034c05d22ee003a01cc02100c601a401f81c302be113c00887870b720174844814311221f7c215850707aa0e4c299939f007101a601080630b72017401f8011002e003c057917700d212ec1818c9f16aa0f941b982c9082e066415a876916420b42034c00f22ee005c0578b671a4e06a41e4817e80c7017481983e500bb00fc62680fc807f347401f8003004200440da800300ba000c899801105f6113a01fc03f06ce008489985b907d22cac1c4837306f602bc02b8063089e2e2c5ae81ab028634e44df807104e21a84070938905fa0022031c38906f60dcc1b3801100c612ec9b7853280c70e24057837306ce004409d82510a65015e57a80a502762bba01fc011007e14bc17d8056807f00fc598802100060176852800f00b32fec1d740579662000a01fd13303fa12745988d7a8043015c54f8011048a017453e80f5004245dc54a803f09760c0c55283f900b202bc5958529153a2a4c57287190d8a2a6c123818280bb0fac1224059893e091202bc0572066)) (q (ReplayFast.packedGroup 6 0xcc0058019006e004c19b829f0592126c00c8031003e00cc0058035006e004c19b829f059209ec2e28049009a01ac929835f0e46165c028805b0511013600f803708b500ce02682d3003e00cc98787f71022493479f810906a5013600580310666007c9268f3f003200dc14f8033261e1fec437801312ee01ac929835f0932042433684c08017007c926800b1c3100c600c80370062007c0ce8c9b01ea04242db4035803200dc1544031a49a16f400f8019006e0184027401f803200dc00382a88033493400c80311e7e027c00c8037003e376c14c8ebf00aa06841104031803e006401b8ddb006600c4133401f803e00dc026833100320e2c01a804901ba4fbc273404d809a00cc02c404d80664c3c3fb8ffd003e0cc419685bd00323cfc01a804901ba013414c8063091601d43368bf7200a3cf203ac0370212340a031c01f066200641c581e0809b006401b8462806b059c00fc037003200d498787fb10a2357c026801f006e006401a930f0fee3ff479f8063013e0cbc6ec8dcb0cd24034038cdd109162cfc6eb40638032013401b8da9003e37742788dd709162fdc6e840599ae24c3a026c04d006e006401a930f0ff621442de88be809f179c79f404d8026013404f833b078600641ba838b071a0e1479f81090cda03d411b81bd135e0652026c037003200d498780318fee204400c803708ba3cfc652817902123c0200fc2d1249a0cbc01b8019006a4c3c3f9811d070a004c00f8da91b7e00c46ee401f806e006401a930f0fe60474197801f009a0064005c00b1e7d013600c8385002638747078031a4420b2c1cd82ab006e3cfc746866d0051007e00f85bd0032392c6ff8299020618ec71f401f806e006401a930f0fee20441ba85ef054649342f789a7171e006e1698c14803300dc00382a304e2006c09e832d066201341688c4d016e371c1c583850e660dd41c6929900ea006200dc01b009e006c00f8031006e001c6d2838506ce0b449fc907f05960f641558df31bd2041c0c64031803600dc6d68031091a372c244807e806300dc1978df7091a018a00fc98d0fea20743fb8ffd0b7a0ac200dc01f003600cc13387fb0f8a1fcc08e8007006e0a8c1c680131dca397c018833b091a3e242728f83033e04d46644031800e0e341c283c3065e3e448f692991ee6042403b8237135e06f200fc01b003e001c72e8031091a01c40794031800e0cbc7c7848d00b1007e01982670fea20743fb8ffd1a19006e003801b05a23e3400f80310716040c07a81030286075a018c01b1c5d007e00d8007070a0d9c703810327f241fc16583d9055639540c6401b85a2001c00d8031003e121c11981030d3500c600d838506ce19ac9fc907f05960f64155818d02060424119401b865e00cc13387f3023a001c1c28013003600c47738e331f2a398c910810307360b2c15580290cda310a018c32f003600cc13387fb0f96001c01880070b8613c471a4031865e0dd41c683851c0a3984081873520fe00c200dc385006e006c33582cb07b20aac64680288037006c197803304ce1fdc7fe87fb0f9602142e1866b065e0dd41c5838d070a4fe483f80ab0e6a50a470f40858336398200dc03705960f6492f82d30066099c3fb8811003632345c7401b865e0e141c6837520fe0214197803304ce1fd440e801b09e2001c1a240859cc21cd4656803080ff00dc6d68df103b6378a038c0071cba3e1c0ed84891ed5018e01b84f11be101662788f86809f00dc6fa401f865e001c19680371b3204443fa881d0ff61f2c068801b0b1e38b200dc66901ee3392009c01b00262054010401d870e0082009c01b0026001c01b92c28037007400d832b064a00e200dc01f002600740018007001e065c5fa801b189a32e41d783c50045006e009804f003a003c5fa8323003648f424681ce809f0b4400fc01d006e0c84193801e807300dc00fc19d004100760098007006e0aa4192832307160e3400e82a306a2507c3a9801f17ea3134036401fa47a073a00ec013000e00dc19082a8802700e400f802100260c8c1928377070e0e940314013803e008400e8013007200dc0ce832b051e03645fa834d0332182200fc01f064a004c1ba832317ea018a00fc01d002600e401b829f0502007c34985c5191613d200fc039067a00e40098037053e09fc06c401d803a004400f8323064a061200fc01d0042004c01c8037033a48444d1832b0006039c011812f078a0164338401d806e004c15483250b960a8c191803905920a4c18b804f1ced004e009800e80370ddc010401380260c94191803906ea006c16486070c220494069401b806e3652009c00f006e006c154829f0bc21a4c2e284f50072007414a86590026007c6d181ae803b00dc00d832b00e20a7a00dc039067a04b401b82a9053e178403f8295003a00e41648611080a006c1d3407f80720cf401b829f05060362038c30d007200dc0278057019a17d41674039864e00e2037c28f069900e6194803880cf171414782c280730c840d08037028a1fec4288039058e0df44264039806e067401c806100420b141ec83e500c646841774063a47a034a030d3931ba9015e1ad85cc80730c849268037033a00e49c989a701e900e60d08037006a3e9401b8ddb1b3e1fdc40887fb0f963cfc2498dd301363a346dd82ff0766055201bc0370072) (q (ReplayFast.packedGroup 6 0xcf4009829f0055004e006800504f6032c168806b12ed0046002800d00060a3c003819d028e053c13d81510b162c8c2d1801117aa0a7a008c06f01260e941d680b10c1100360068005064e005c0088013053e423c078401787e20f641f78003051e1ccc00a8021002e0b1400d8775043a028c00c807906ba3eaa00dc017058a02dc0018015004218441ec83ef0786001402583fd00c202ac05c81a9007200dc16b808a8033005c1628015001a0ccc001828f000e086c02a8099076a4f2c0878f3e802f0054001828f013a0b2c00180210c220f6400280070182012a00ac0050939004e001800d06660fc41478013002e00540598032802b00140068015017605ba00bc00500060a3c00683f106661784009814707b20fbc00a813d059600b41558087003e02ac05c808d04e62c6a009c15d00650046002800d06660fc400a8003051e008c059815d017605bc0c0400d80060a3c00383f10012171492080848013003400140058022000c0048f43013e001c0c980048013000c1478013002e000c16880dd002a027c003800907164fbc052400984960024001834d00260c8c00b827b002a001c00c839905ba1c843b487710ef2026c22d400980060354004801705a2037407e40198006027c003818b0322051c0a7807d016a1e5c391844d1272029200bc32d0027000c04f800d800e0012004c003000e0ddc94640038006003400486e6801b004c006804500060f940638017083a056c518933b0ec6020413d87670c3a1cfc01a878b0a05005e1c28cea8027002400183e5001a01043df83351662127c1648cf5103200046b7805f029217247248084801b0024154803080130044001c0090006005c006801519ba004c3858021008e010a006c0090036004c00682c9002e000c13d833d066a025c01086af289a1d34040808f017e0c3c053400d8006006c004801307de0f6400b81fd093a025c010944d01120034357801d004e01a403f848b00e6006405081d9009d009e0018009004251340408017008d007639982cb055602fc03080ab011a019405c40178012000c00b8015003a006c1688c4d091a008442a943f008500761968bb0802f005c00d80030012004c16481fd05a2003c19a802101ba5134040808f00f600bc00c401b83e2000a00bc00303e2002400983ef0e0e0b5424e8021289a020404491d1012a01ec03480a10031002600180090e0e006c0f982a9002d006e109800280130e3c001c00906ce000c01380150036004c125806100b231341b7836d015e0aa4031833306564fbc14282c90e9a0b447fb812b0376016c0aa85952532007434082cc804f0024001801b06ce004c12582a90112018402c836d00c6012401393f907de032402b8334804f01840a180aa8037000c992824a80070024013801b00120d9c9928003032e10240578333001d006e004801b004f008403a80a8803700241b393250006065c09783710e5e058406180c5045241f42838731089d0026004849c80270a840104009819e002400a8331065a0b4416480dd27de02940078dc7019a4a641ba80288013033c013832f159a0b24036802106ea03740048f0d253200f4024801319020132004c2c90546003c00d80bd25320022036c32f001e123406e8489253200841ba80292266012401a801907820734055804e805301b4004402780520014a0f802680530014014848d004d00a61ec82cb05564a640388028819f4c9401840cd801e371c1d28af08013042c004406d85a601b2062c6370011030e07c80088097012c00440c185a605ea049c2d3012502fe1498008800b001407d40bd826a002205dc1b7001102e616981ee816b267c00440b385a60ec2058c199001102be0028b08804b0b4c01240ad95960022055c2d30721029e1698f38814b00140f3409b9676002204cc4a50011023616981d2810f39dc0044085800a1202013c005004d01fe00284ee80fb2b0400440779962002203ac829001101c600281c880c70b4c18c406185a60bba02dc2d324c9016616982e280ab1f8c004404f90c20022026c0051cd101260028e3c807b00147444039800a36d201bc0051ce100d60028ea4806700147554023800a39f200ec0051d4500660028e98802700147534011870a0072007c0051d05002e7548005800a00dc005800f002e02bc01080110f1a004c09e8015029a006406681a70f86093c001802301fe04bc0a88bf503320ebc2a083711379006601b8013000a002c010814d002a04f40088017015e003c16882cb07860acc15a87c30bd2008c1d7824f257a03fa009c0050072002e1b3800500260084008801905a20b2406e82ab070e000c3ca803306620e94011800b007a0eba019c01900260cec04f800500634a640084019800a00841b3801901ba0b141f883e507b20ddc1c780af0022000c3ca800f0702008c1d7812f0fc6080429984a30ac220f200cc00506ce0b2c155907f27f20f941ec800b80060e0401186f3075d001600c80370552001c002800b249a376c2de898d0fee3ff401980311b9500ce6e9900b00e100c600382c51b76374c8034005806e00d4003880504ce1fdc40887fb10a21f2c3f9811d0032002c24e8013051e357c79f8ddb1b7e367c3368e8d0a0a00140de83010b1a0dac184401f828e273c127807d1d6d002e0058019006e0aa400383108017) (ReplayFast.packedGroup 3 0x180070016000430886070102107c002800916620a3c1f2874d059201dc13d80251a8a032a003c007001200140068b3107ca1d8c02882c8800f000c00685c5051e001c1b0400d800a00241f288150dce1472005c8150013002c001808300121714002849d08aa0a3c003800d01220a6c02e803f076a094c09b82e500a605ca006c00b000600242e28005051e019c00082df049602b2004c00b0012000c003803b189a1374052400b801a0b240088003000a0a3c00382d1002a004c0108c4d002e016403080ab001e0db403181bb0172016c1e4861b0072002c7e9803c802f0a7c05e80508027000c00680050592)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32400 : (runProg 6 (evenMask 217) (s32400,get4 s32400 0) p32400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h44 h82 h86 h88 h90 h100 h102 h104 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z727 15),(R Z4751 u20 20),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5660,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2679 100),(R Z6894 u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u100 Z177 100),Z3724,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z950,Z4908,Z950,Z950⟩,⟨Z1913,Z6008,Z1913,Z1913⟩,⟨Z2912,(R (R Z7241 u82 82) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u24 Z363 24),Z4004,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),Z5091,(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨Z2230,Z6338,Z2230,Z2230⟩,⟨(R Z3118 u108 108),(R (R Z7671 u104 104) u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4251 u20 20),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1429,(R Z5289 u20 20),Z1429,Z1429⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6676 u44 44) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3263 127),(R (R Z7833 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3561,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z750 79),(R Z4779 u20 20),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5740,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R (R (R Z7017 u44 44) u104 104) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4934 u20 20),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2001,(R Z6103 u82 82),Z2001,Z2001⟩,⟨Z2965,(R (R Z7277 u82 82) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z408 1),Z4052,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1315 90),Z5146,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2329,Z6530,Z2329,Z2329⟩,⟨(R u127 Z3154 127),(R (R (R Z7713 u44 44) u104 104) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4484,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1454,Z5439,Z1454,Z1454⟩,⟨(R u113 Z2532 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z768 15),Z4832,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1788 u36 36),Z5831,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2808 63),Z7062,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3858,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1064,Z4991,Z1064,Z1064⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6152 u44 44) u108 108),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3023 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u42 Z466 42),Z4129,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1343,Z5192,Z1343,Z1343⟩,⟨(R u42 Z2361 42),Z6566,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3201,(R Z7750 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z669,Z4634,Z669,Z669⟩,⟨Z1499,Z5485,Z1499,Z1499⟩,⟨(R u49 Z2550 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4881,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5870,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2859,(R (R Z7166 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1142,Z5044,Z1142,Z1142⟩,⟨(R u42 Z2141 42),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3075,(R (R (R Z7613 u44 44) u104 104) u108 108),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z544 79),(R Z4211 u20 20),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1390,(R Z5245 u20 20),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7799 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z706,Z4724,Z706,Z706⟩,⟨(R u86 Z1535 86),Z5604,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2624 113),(R Z6856 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3525,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z733 15),Z4760,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u24 Z1617 24),Z5694,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2684,(R (R Z6910 u82 82) u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u100 Z183 100),Z3739,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z960,Z4917,Z960,Z960⟩,⟨(R u102 Z1957 102),(R Z6023 u118 118),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2930 49),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u24 Z372 24),Z4020,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1259 u26 26),Z5115,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2240 u108 108),(R (R Z6430 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3122 u108 108),(R (R (R Z7680 u44 44) u108 108) u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z593,Z4358,Z593,Z593⟩,⟨(R u90 Z1433 90),(R Z5300 u20 20),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2514 49),(R (R (R Z6682 u44 44) u108 108) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),(R (R (R Z7844 u44 44) u108 108) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z755 79),(R Z4783 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5749,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),(R Z7021 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3799,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4954,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2022,Z6130,Z2022,Z2022⟩,⟨(R u42 Z2982 42),(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1321 90),Z5169,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2343,Z6546,Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R (R Z7718 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4524,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1465,Z5443,Z1465,Z1465⟩,⟨(R u113 Z2537 113),Z6738,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),Z4838,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1798 100),Z5835,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2824 63),(R (R Z7132 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3863,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5007,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u42 Z2089 42),(R Z6174 u82 82),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3037 63),(R (R (R Z7390 u44 44) u108 108) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4160,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1355,(R Z5214 u20 20),Z1355,Z1355⟩,⟨Z2377,Z6580,Z2377,Z2377⟩,⟨Z3222,(R (R Z7759 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨Z688,Z4648,Z688,Z688⟩,⟨Z1510,Z5503,Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R Z6832 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4891,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1887,Z5939,Z1887,Z1887⟩,⟨Z2871,(R (R (R Z7183 u44 44) u82 82) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z331 79),Z3886,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1174,Z5055,Z1174,Z1174⟩,⟨(R u42 Z2145 42),(R (R Z6227 u82 82) u118 118),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3092 u44 44),Z7633,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4236 u20 20),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1400,(R Z5255 u20 20),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6634 u44 44) u104 104) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7808 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z711,(R Z4734 u20 20),Z711,Z711⟩,⟨(R u90 Z1539 90),Z5628,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2635 113),(R Z6866 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z742 79),Z4766,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1644,Z5726,Z1644,Z1644⟩,⟨(R u100 Z2689 100),Z6973,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u100 Z187 100),Z3759,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z966,(R Z4922 u20 20),Z966,Z966⟩,⟨(R (R u102 Z1972 102) u104 104),Z6062,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2946 113),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z390,Z4036,Z390,Z390⟩,⟨(R u90 Z1265 90),Z5126,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2303,(R (R Z6475 u44 44) u108 108),Z2303,Z2303⟩,⟨(R u63 Z3126 63),(R (R Z7692 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z603,Z4426,Z603,Z603⟩,⟨Z1437,(R Z5307 u20 20),Z1437,Z1437⟩,⟨(R u49 Z2524 49),(R (R Z6687 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R (R (R Z7848 u44 44) u108 108) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4807,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,Z5823,Z1712,Z1712⟩,⟨Z2755,(R (R Z7030 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z238 65),Z3813,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1048 u22 22),Z4964,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2028 u104 104),Z6136,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z2998 90),(R (R Z7338 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1330 90),Z5179,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2348,(R (R Z6551 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3183,(R (R Z7726 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z646 79),Z4540,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,Z5453,Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R Z6754 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3318⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨(R u79 Z792 79),Z4853,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1847 100),Z5855,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2840 127),(R (R (R Z7153 u44 44) u104 104) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3873,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5030,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2122,(R Z6200 u82 82),Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4193 u20 20),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1369,(R Z5220 u20 20),Z1369,Z1369⟩,⟨(R u102 Z2388 102),(R Z6595 u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3227 u118 118),(R Z7766 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z693,Z4692,Z693,Z693⟩,⟨(R (R Z1525 u22 22) u26 26),Z5507,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2596 49),Z6840,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3397⟩⟩,⟨⟨⟨Z146,Z3697,Z146,Z146⟩,⟨Z917,Z4898,Z917,Z917⟩,⟨(R Z1896 u38 38),(R Z5963 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u24 Z2879 24),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3982 u20 20),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),(R Z5061 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2155 42),Z6264,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3096 u44 44),(R (R Z7647 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z565,(R Z4242 u20 20),Z565,Z565⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5262 u20 20),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2477 u44 44),(R (R Z6646 u104 104) u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),(R (R (R Z7824 u44 44) u104 104) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z717,Z4740,Z717,Z717⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5640,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2652,(R (R Z6874 u44 44) u108 108),Z2652,Z2652⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z746 79),(R Z4772 u20 20),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1655,Z5730,Z1655,Z1655⟩,⟨Z2695,(R (R Z6996 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z199 1),Z3763,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1005,(R Z4929 u20 20),Z1005,Z1005⟩,⟨Z1977,(R (R Z6084 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4045,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1273,Z5140,Z1273,Z1273⟩,⟨Z2319,Z6510,Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R (R Z7700 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4458,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1445,(R Z5311 u20 20),Z1445,Z1445⟩,⟨(R u113 Z2528 113),Z6713,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3604,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z764 15),Z4811,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1754 100),Z5827,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7045 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z249,Z3829,Z249,Z249⟩,⟨(R u86 Z1057 86),Z4986,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2040,Z6147,Z2040,Z2040⟩,⟨(R u90 Z3009 90),Z7356,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4112,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5187,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u42 Z2354 42),Z6558,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3196,(R (R Z7736 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z657 79),Z4548,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1494,Z5460,Z1494,Z1494⟩,⟨(R u49 Z2546 49),(R Z6772 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4857,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5859,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u127 Z2849 127),(R (R Z7158 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3878,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1133 24),Z5034,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R Z2131 u106 106),(R (R Z6208 u82 82) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),(R (R Z7573 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4204 u20 20),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1376,(R Z5239 u20 20),Z1376,Z1376⟩,⟨Z2401,(R (R Z6611 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u63 Z3233 63),(R (R Z7788 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z697,Z4710,Z697,Z697⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5596,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2610 49),Z6845,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3434⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3716,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z4902,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1905 102),Z5999,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R Z7231 u82 82) u104 104),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z349,Z3992,Z349,Z349⟩,⟨(R u24 Z1192 24),(R Z5071 u20 20),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R u42 Z2162 42) u44 44),Z6306,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨Z3108,(R (R Z7662 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨Z579,(R Z4246 u20 20),Z579,Z579⟩,⟨(R u90 Z1424 90),(R Z5266 u20 20),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6656 u44 44) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3257 127),(R (R Z7828 u104 104) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,Z4747,Z721,Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5651,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6879 u118 118),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z730 15),Z4753,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5661,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2681 100),(R (R Z6896 u44 44) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u100 Z180 100),Z3733,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z951,Z4909,Z951,Z951⟩,⟨Z1917,(R (R Z6010 u44 44) u108 108),Z1917,Z1917⟩,⟨(R u49 Z2920 49),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4006,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1235,Z5098,Z1235,Z1235⟩,⟨(R Z2236 u108 108),(R Z6343 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3119,(R (R Z7673 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R Z589 u44 44),Z4326,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1430,(R Z5290 u20 20),Z1430,Z1430⟩,⟨(R u49 Z2509 49),(R (R Z6678 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R (R (R Z7835 u44 44) u108 108) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R Z4780 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5744,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),(R Z7018 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4935 u20 20),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2002,Z6108,Z2002,Z2002⟩,⟨(R u42 Z2971 42),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4056 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1317 90),Z5166,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2330,Z6538,Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R Z7714 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4496,Z618,Z618⟩,⟨Z1455,Z5440,Z1455,Z1455⟩,⟨(R u113 Z2533 113),Z6727,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z785 79),Z4835,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1789 u36 36),Z5832,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2811 63),(R (R Z7063 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3859,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1075,Z5000,Z1075,Z1075⟩,⟨(R (R Z2056 u36 36) u38 38),Z6159,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3024 63),(R (R (R Z7378 u44 44) u104 104) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4131,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1344,(R Z5209 u20 20),Z1344,Z1344⟩,⟨Z2364,Z6568,Z2364,Z2364⟩,⟨Z3203,(R Z7751 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z671,Z4636,Z671,Z671⟩,⟨Z1500,Z5495,Z1500,Z1500⟩,⟨(R u49 Z2551 49),(R Z6822 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4882,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5872,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2860,Z7167,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1155,Z5051,Z1155,Z1155⟩,⟨(R u42 Z2142 42),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3080,(R (R Z7623 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z545 79),(R Z4212 u20 20),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1392,(R Z5246 u20 20),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6624 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),(R Z7800 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z707,Z4728,Z707,Z707⟩,⟨Z1536,Z5605,Z1536,Z1536⟩,⟨(R u113 Z2632 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z734 15),Z4763,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u24 Z1621 24),Z5704,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u100 Z2685 100),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z184,Z3741,Z184,Z184⟩,⟨Z961,Z4918,Z961,Z961⟩,⟨(R u102 Z1959 102),(R Z6035 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2932 49),(R Z7254 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z373 24),Z4028,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨(R Z1260 u26 26),Z5116,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2241,Z6454,Z2241,Z2241⟩,⟨(R Z3123 u108 108),(R (R Z7681 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z594,Z4359,Z594,Z594⟩,⟨(R u90 Z1434 90),(R Z5303 u20 20),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2515 49),(R (R (R Z6683 u44 44) u108 108) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),(R (R Z7845 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z757 79),Z4800,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5750,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z7022 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1023,Z4955,Z1023,Z1023⟩,⟨(R Z2024 u104 104),Z6131,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2987 u26 26),(R (R (R Z7286 u44 44) u82 82) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4080,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1324 90),Z5170,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2344,Z6547,Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R (R Z7723 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4532,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1468,Z5450,Z1468,Z1468⟩,⟨(R u113 Z2538 113),(R Z6741 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z789 79),Z4846,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1799 100),Z5836,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2826 63),Z7134,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3864,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5008,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2102,(R Z6194 u82 82),Z2102,Z2102⟩,⟨(R u127 Z3045 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z496,Z4176,Z496,Z496⟩,⟨Z1356,(R Z5216 u20 20),Z1356,Z1356⟩,⟨Z2378,(R (R Z6583 u44 44) u108 108),Z2378,Z2378⟩,⟨(R Z3224 u118 118),(R (R Z7760 u44 44) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z689,Z4678,Z689,Z689⟩,⟨Z1516,Z5504,Z1516,Z1516⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6834 u44 44) u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4894,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1892 u38 38),Z5958,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u24 Z2872 24),(R (R Z7186 u82 82) u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3930,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),Z5056,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2146 42),(R (R Z6228 u82 82) u118 118),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3093,(R (R Z7638 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z556 79),(R Z4238 u20 20),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1401,(R Z5256 u20 20),Z1401,Z1401⟩,⟨Z2454,(R (R (R Z6635 u44 44) u104 104) u108 108),Z2454,Z2454⟩,⟨(R u127 Z3250 127),(R (R Z7809 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z712,Z4736,Z712,Z712⟩,⟨(R u86 Z1540 86),Z5629,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2636 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4767,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1648,Z5727,Z1648,Z1648⟩,⟨(R u100 Z2690 100),(R Z6975 u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z188,Z3760,Z188,Z188⟩,⟨Z967,(R Z4924 u20 20),Z967,Z967⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6070,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u113 Z2947 113),(R (R Z7265 u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4038,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1267 90),Z5134,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2304,(R (R Z6476 u44 44) u108 108),Z2304,Z2304⟩,⟨(R u63 Z3127 63),Z7693,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z605,Z4428,Z605,Z605⟩,⟨Z1438,(R Z5308 u20 20),Z1438,Z1438⟩,⟨(R u113 Z2525 113),(R (R Z6688 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z7849 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z761 15),Z4808,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5824,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2764,Z7031,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1051 86),Z4965,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2029,Z6139,Z2029,Z2029⟩,⟨Z3002,Z7343,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z447 65),Z4104,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1333 90),Z5183,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u42 Z2349 42),(R (R Z6552 u44 44) u108 108),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3188,Z7727,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z647 79),Z4542,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1478,Z5456,Z1478,Z1478⟩,⟨(R u49 Z2543 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z793 79),Z4854,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1848 100),Z5856,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2841 127),(R Z7154 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3874,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1129,Z5031,Z1129,Z1129⟩,⟨Z2125,(R Z6202 u82 82),Z2125,Z2125⟩,⟨(R u127 Z3056 127),Z7450,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4194 u20 20),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1370,(R Z5221 u20 20),Z1370,Z1370⟩,⟨(R u102 Z2389 102),(R Z6604 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3228 u118 118),(R Z7768 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z694,Z4694,Z694,Z694⟩,⟨(R u90 Z1527 90),Z5508,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2597 49),(R Z6841 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3399⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3707,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z934,Z4899,Z934,Z934⟩,⟨(R u102 Z1899 102),Z5982,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2880,(R (R Z7220 u82 82) u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z343 79),(R Z3983 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1181,(R Z5062 u20 20),Z1181,Z1181⟩,⟨(R u42 Z2156 42),(R Z6268 u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3097 u44 44),(R Z7653 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z567,(R Z4243 u20 20),Z567,Z567⟩,⟨(R u90 Z1421 90),(R Z5263 u20 20),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2478,(R (R Z6648 u104 104) u118 118),Z2478,Z2478⟩,⟨(R u127 Z3254 127),(R (R (R (R Z7825 u44 44) u104 104) u108 108) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z718,Z4743,Z718,Z718⟩,⟨(R u86 Z1546 86),Z5647,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2658,(R (R Z6875 u44 44) u108 108),Z2658,Z2658⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z747 79),(R Z4773 u20 20),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),Z5731,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2700,Z6998,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3764,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1006,(R Z4931 u20 20),Z1006,Z1006⟩,⟨Z1978,(R Z6094 u118 118),Z1978,Z1978⟩,⟨(R u113 Z2956 113),(R (R Z7274 u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4046,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1277,Z5143,Z1277,Z1277⟩,⟨Z2321,(R (R Z6514 u44 44) u108 108),Z2321,Z2321⟩,⟨(R u127 Z3151 127),(R Z7705 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4464,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1447,(R Z5312 u20 20),Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R Z6714 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z4812,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,Z5828,Z1765,Z1765⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7046 u82 82) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z258,Z3830,Z258,Z258⟩,⟨(R u86 Z1058 86),Z4987,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2050,Z6148,Z2050,Z2050⟩,⟨(R Z3012 u106 106),(R (R Z7357 u44 44) u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5189,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u42 Z2355 42),Z6559,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3197,(R (R Z7743 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z658 79),Z4552,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1495,Z5461,Z1495,Z1495⟩,⟨(R u49 Z2547 49),Z6783,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4858,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5863,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u127 Z2850 127),(R (R Z7163 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3879,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u24 Z1135 24),Z5035,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R Z2133 u106 106),(R Z6210 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),(R Z7581 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4208 u20 20),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1382,(R Z5241 u20 20),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6612 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z7790 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,Z4712,Z702,Z702⟩,⟨(R u90 Z1532 90),Z5597,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2621 113),(R Z6846 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3718,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z941 u20 20),Z4903,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1906 102),Z6000,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z7233 u44 44) u82 82) u108 108),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z353,Z3998,Z353,Z353⟩,⟨(R u24 Z1202 24),(R Z5072 u20 20),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2212 u44 44),Z6310,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3110,(R (R (R Z7668 u44 44) u104 104) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z582,(R Z4247 u20 20),Z582,Z582⟩,⟨Z1425,(R Z5267 u20 20),Z1425,Z1425⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6667 u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3259 127),(R (R Z7830 u104 104) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z722,Z4748,Z722,Z722⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5652,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6883 u118 118),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z731 15),Z4756,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5683,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2682,Z6898,Z2682,Z2682⟩⟩,⟨⟨Z181,Z3735,Z181,Z181⟩,⟨Z952,Z4910,Z952,Z952⟩,⟨Z1923,(R (R Z6011 u44 44) u108 108),Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z7244 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z366,Z4008,Z366,Z366⟩,⟨(R Z1256 u26 26),Z5099,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2237 u108 108),Z6410,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z7678 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4328,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u90 Z1431 90),(R Z5298 u20 20),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2510 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R (R Z7836 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z752 79),(R Z4781 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5747,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z7019 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1020 u82 82),(R Z4936 u20 20),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2003,Z6123,Z2003,Z2003⟩,⟨Z2976,(R (R (R Z7283 u44 44) u82 82) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),Z4072,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1318 90),Z5167,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2339,Z6540,Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R Z7715 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4500,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1456,Z5441,Z1456,Z1456⟩,⟨(R u113 Z2534 113),Z6728,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z786 79),Z4836,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1796 100),Z5833,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2814 63),(R (R Z7113 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z275,Z3860,Z275,Z275⟩,⟨(R u86 Z1110 86),Z5001,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2083,(R Z6163 u118 118),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R (R Z7388 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z486,Z4140,Z486,Z486⟩,⟨Z1349,(R Z5210 u20 20),Z1349,Z1349⟩,⟨(R u42 Z2367 42),Z6570,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3209,(R (R Z7752 u104 104) u118 118),Z3209,Z3209⟩⟩,⟨⟨Z681,Z4638,Z681,Z681⟩,⟨Z1503,Z5496,Z1503,Z1503⟩,⟨(R u113 Z2569 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4889,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5883,Z1871,Z1871⟩,⟨Z2862,(R Z7170 u118 118),Z2862,Z2862⟩⟩,⟨⟨(R u15 Z320 15),Z3884,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1167,Z5052,Z1167,Z1167⟩,⟨(R u42 Z2143 42),(R Z6222 u82 82),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3086,(R (R (R Z7625 u44 44) u108 108) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R Z4224 u20 20),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1393,(R Z5247 u20 20),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6632 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7801 u104 104) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,Z4732,Z708,Z708⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5607,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2633 113),(R (R (R Z6864 u44 44) u104 104) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z737 15),Z4764,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u24 Z1624 24),Z5706,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u100 Z2687 100),(R (R Z6927 u44 44) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3756,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z964,Z4919,Z964,Z964⟩,⟨(R u102 Z1968 102),Z6042,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2940 113),(R (R Z7255 u82 82) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z375,Z4032,Z375,Z375⟩,⟨(R u90 Z1262 90),Z5124,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2295,(R Z6466 u104 104),Z2295,Z2295⟩,⟨Z3124,(R Z7685 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z599,Z4360,Z599,Z599⟩,⟨(R u90 Z1435 90),(R Z5304 u20 20),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2518 49),(R (R (R Z6684 u44 44) u108 108) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z7846 u44 44) u108 108) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z35,Z3587,Z35,Z35⟩,⟨Z758,Z4801,Z758,Z758⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5751,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1045 u22 22),Z4962,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2025 u104 104),Z6132,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2992,(R (R Z7290 u82 82) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z440 65),Z4092,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1326 90),Z5171,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2345,Z6548,Z2345,Z2345⟩,⟨Z3177,(R (R Z7724 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),Z4536,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1469,Z5451,Z1469,Z1469⟩,⟨(R u113 Z2540 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z790 79),Z4848,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1800 100),Z5853,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2834 127),(R Z7135 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3866,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5009,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2109,(R Z6196 u82 82),Z2109,Z2109⟩,⟨(R u127 Z3049 127),(R Z7437 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4180,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1364,(R Z5218 u20 20),Z1364,Z1364⟩,⟨(R u102 Z2382 102),(R (R Z6584 u44 44) u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3225 u118 118),(R (R (R Z7761 u44 44) u108 108) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z690,Z4680,Z690,Z690⟩,⟨(R (R Z1521 u22 22) u26 26),Z5505,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2594,Z6835,Z2594,Z2594⟩,Z3380⟩⟩,⟨⟨⟨Z139,Z3691,Z139,Z139⟩,⟨(R (R Z888 u20 20) u26 26),Z4895,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1893 u38 38),Z5959,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2875 24),(R Z7194 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3978,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),(R Z5058 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2153 42),(R Z6230 u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3094 u44 44),(R Z7645 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4240 u20 20),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,(R Z5257 u20 20),Z1404,Z1404⟩,⟨(R Z2475 u44 44),(R (R (R Z6636 u44 44) u104 104) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3251 127),(R (R (R Z7818 u44 44) u104 104) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z713,Z4738,Z713,Z713⟩,⟨(R u86 Z1541 86),Z5630,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2645,(R Z6868 u104 104),Z2645,Z2645⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),(R Z4769 u20 20),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),Z5728,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u100 Z2692 100),(R (R Z6977 u44 44) u108 108),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z194,Z3761,Z194,Z194⟩,⟨Z969,(R Z4925 u20 20),Z969,Z969⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R Z6082 u44 44) u108 108),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u113 Z2952 113),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4040,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1268 90),Z5135,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2313,Z6494,Z2313,Z2313⟩,⟨(R u63 Z3128 63),Z7694,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z608,Z4440,Z608,Z608⟩,⟨Z1439,(R Z5309 u20 20),Z1439,Z1439⟩,⟨(R u113 Z2526 113),(R Z6702 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z7850,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4809,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5825,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2775 u22 22),Z7035,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z244,Z3817,Z244,Z244⟩,⟨(R u86 Z1052 86),Z4979,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2038,Z6140,Z2038,Z2038⟩,⟨(R u90 Z3004 90),(R Z7346 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5184,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2351,Z6555,Z2351,Z2351⟩,⟨Z3194,(R Z7728 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),Z4544,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,Z5458,Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z794 79),Z4855,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1854 100),Z5857,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2846 127),(R Z7155 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3875,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u24 Z1130 24),Z5032,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2128,(R Z6203 u82 82),Z2128,Z2128⟩,⟨(R u127 Z3057 127),(R (R (R Z7469 u44 44) u104 104) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R Z4195 u20 20),Z512,Z512⟩,⟨Z1371,(R Z5235 u20 20),Z1371,Z1371⟩,⟨(R u102 Z2394 102),Z6608,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3229 u118 118),(R (R (R Z7777 u44 44) u104 104) u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z695,Z4696,Z695,Z695⟩,⟨(R u86 Z1528 86),Z5587,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2598 49),(R (R Z6843 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3432⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3708,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z937,Z4900,Z937,Z937⟩,⟨(R u102 Z1900 102),Z5992,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z7222 u44 44) u82 82) u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3984 u20 20),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1190 24),(R Z5069 u20 20),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R u42 Z2158 42) u44 44),(R (R Z6274 u44 44) u108 108),(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨Z3099,(R (R Z7655 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨Z568,(R Z4244 u20 20),Z568,Z568⟩,⟨(R u90 Z1422 90),(R Z5264 u20 20),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2479 u44 44),(R (R Z6654 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3255 127),(R (R (R Z7826 u44 44) u104 104) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z719,Z4745,Z719,Z719⟩,⟨Z1553,Z5648,Z1553,Z1553⟩,⟨(R Z2669 u20 20),(R (R (R Z6876 u44 44) u108 108) u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R Z4776 u20 20),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),Z5738,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2705 49),Z7000,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1016,(R Z4932 u20 20),Z1016,Z1016⟩,⟨Z1981,(R Z6095 u118 118),Z1981,Z1981⟩,⟨(R u113 Z2958 113),(R (R Z7275 u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4047,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1280,Z5144,Z1280,Z1280⟩,⟨Z2326,Z6518,Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z7708,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4468,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1452,Z5431,Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z6719,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z766 15),Z4826,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1786 u36 36),Z5829,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z7048 u44 44) u82 82) u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3847,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1059 86),Z4988,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6150 u44 44) u108 108),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3018,Z7359,Z3018,Z3018⟩⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5190,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2358,(R Z6562 u118 118),Z2358,Z2358⟩,⟨Z3198,Z7747,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1496,Z5462,Z1496,Z1496⟩,⟨(R u49 Z2548 49),Z6789,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4878,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5865,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2852 127),(R (R Z7164 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3880,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u24 Z1136 24),Z5042,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R Z2134 u106 106),(R (R (R Z6213 u44 44) u82 82) u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,Z7591,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z539 79),(R Z4209 u20 20),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1388,(R Z5243 u20 20),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6618,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7796 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,Z4716,Z704,Z704⟩,⟨(R u90 Z1533 90),Z5600,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2622 113),Z6847,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3451⟩⟩,⟨⟨⟨Z175,Z3719,Z175,Z175⟩,⟨Z948,(R Z4904 u20 20),Z948,Z948⟩,⟨(R u102 Z1907 102),(R Z6004 u104 104),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7237 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z354,Z4000,Z354,Z354⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),Z5089,(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨(R Z2214 u44 44),Z6314,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3112,(R Z7669 u104 104),Z3112,Z3112⟩⟩,⟨⟨Z586,(R Z4248 u20 20),Z586,Z586⟩,⟨Z1427,(R Z5287 u20 20),Z1427,Z1427⟩,⟨(R Z2503 u108 108),(R (R Z6674 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3260 127),(R Z7831 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z723,Z4749,Z723,Z723⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5658,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6884 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z732 15),Z4757,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,Z5693,Z1606,Z1606⟩,⟨(R u100 Z2683 100),(R Z6899 u118 118),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u100 Z182 100),Z3737,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z953,Z4913,Z953,Z953⟩,⟨(R u102 Z1955 102),(R Z6022 u118 118),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2927 49),(R Z7245 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u24 Z369 24),Z4018,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1257 u26 26),Z5100,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2238 u108 108),Z6412,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3121 u108 108),(R (R Z7679 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z591 u44 44),Z4357,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u90 Z1432 90),(R Z5299 u20 20),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2511 49),(R (R Z6680 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R (R Z7843 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z754 79),(R Z4782 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5748,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z7020 u104 104) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3795,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1021 u88 88),Z4953,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2016,Z6126,Z2016,Z2016⟩,⟨(R u42 Z2977 42),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u1 Z426 1),Z4076,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1320 90),Z5168,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2342,(R Z6542 u104 104),Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4512,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1464,Z5442,Z1464,Z1464⟩,⟨(R u113 Z2535 113),(R Z6731 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z787 79),Z4837,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1797 100),Z5834,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2815 63),(R (R Z7123 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3861,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5004,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u42 Z2084 42),(R Z6164 u118 118),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3036 63),(R (R Z7389 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4148,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1350,(R Z5211 u20 20),Z1350,Z1350⟩,⟨(R u102 Z2376 102),Z6572,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3215,(R (R Z7754 u44 44) u108 108),Z3215,Z3215⟩⟩,⟨⟨Z683,Z4640,Z683,Z683⟩,⟨Z1504,Z5500,Z1504,Z1504⟩,⟨(R u113 Z2570 113),Z6829,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4890,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1886,Z5915,Z1886,Z1886⟩,⟨Z2870,(R (R Z7181 u82 82) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z328 79),Z3885,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1168,Z5054,Z1168,Z1168⟩,⟨(R u42 Z2144 42),(R (R Z6226 u82 82) u118 118),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3089,Z7627,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z551 79),(R Z4232 u20 20),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,(R Z5254 u20 20),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6633 u44 44) u104 104) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7802 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z710,Z4733,Z710,Z710⟩,⟨(R u90 Z1538 90),Z5626,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2634 113),(R Z6865 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z741 15),Z4765,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,Z5707,Z1629,Z1629⟩,⟨Z2688,Z6961,Z2688,Z2688⟩⟩,⟨⟨(R u100 Z186 100),Z3758,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z965,Z4920,Z965,Z965⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6058,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R Z7256 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z380,Z4034,Z380,Z380⟩,⟨(R u90 Z1264 90),Z5125,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2300,(R (R Z6474 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u63 Z3125 63),(R Z7690 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z602,Z4424,Z602,Z602⟩,⟨(R u90 Z1436 90),(R Z5305 u20 20),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2521 49),(R (R Z6686 u44 44) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3270 63),(R (R Z7847 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4802,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5752,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2750 u118 118),(R (R (R Z7029 u44 44) u108 108) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3811,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1046 u22 22),Z4963,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2027 u104 104),Z6135,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u90 Z2995 90),(R (R Z7292 u82 82) u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4098,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1327 90),Z5178,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2347,(R (R Z6550 u44 44) u108 108),Z2347,Z2347⟩,⟨Z3182,(R (R (R Z7725 u44 44) u108 108) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z645 79),Z4538,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,Z5452,Z1470,Z1470⟩,⟨Z2541,(R Z6753 u82 82),Z2541,Z2541⟩,Z3317⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3635,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z791 79),Z4851,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1817,Z5854,Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z7145 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3868,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5011,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2121,(R Z6198 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3050 127),Z7445,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4184,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1366,(R Z5219 u20 20),Z1366,Z1366⟩,⟨(R u102 Z2383 102),(R Z6594 u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3226,(R (R Z7762 u44 44) u108 108),Z3226,Z3226⟩⟩,⟨⟨Z692,Z4682,Z692,Z692⟩,⟨(R (R Z1522 u22 22) u26 26),Z5506,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2595 49),Z6836,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3395⟩⟩,⟨⟨⟨Z141,Z3694,Z141,Z141⟩,⟨(R (R Z889 u22 22) u26 26),Z4897,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1894 u38 38),Z5960,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u24 Z2878 24),(R (R Z7195 u82 82) u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3980,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),(R Z5060 u20 20),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2154 42),Z6256,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3095 u44 44),Z7646,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z562,(R Z4241 u20 20),Z562,Z562⟩,⟨Z1413,(R Z5260 u20 20),Z1413,Z1413⟩,⟨(R Z2476 u44 44),(R Z6642 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3252 127),(R (R (R Z7823 u44 44) u104 104) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z715,Z4739,Z715,Z715⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5638,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2647,(R (R Z6869 u44 44) u108 108),Z2647,Z2647⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z745 79),(R Z4771 u20 20),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),Z5729,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u100 Z2693 100),(R Z6985 u104 104),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1004,(R Z4926 u20 20),Z1004,Z1004⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R Z6083 u44 44) u108 108),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R (R Z7272 u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4044,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),Z5136,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2318,Z6502,Z2318,Z2318⟩,⟨(R u63 Z3139 63),(R Z7698 u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z612,Z4456,Z612,Z612⟩,⟨Z1440,(R Z5310 u20 20),Z1440,Z1440⟩,⟨(R u113 Z2527 113),(R Z6703 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R Z7852 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3602,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z4810,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5826,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7043 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R u86 Z1053 86),Z4983,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2039,(R Z6144 u104 104),Z2039,Z2039⟩,⟨(R u90 Z3006 90),(R Z7355 u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4110,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5186,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2352,Z6557,Z2352,Z2352⟩,⟨Z3195,(R Z7730 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),Z4546,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1493,Z5459,Z1493,Z1493⟩,⟨(R u49 Z2545 49),(R Z6760 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z810,Z4856,Z810,Z810⟩,⟨(R u100 Z1860 100),Z5858,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2847 127),(R (R Z7156 u104 104) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3876,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u24 Z1132 24),Z5033,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R Z2130 u106 106),(R (R Z6206 u82 82) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),(R (R Z7479 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4196 u20 20),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1375,(R Z5236 u20 20),Z1375,Z1375⟩,⟨(R Z2397 u106 106),(R (R Z6610 u44 44) u108 108),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3232 63),(R (R Z7787 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z696,Z4698,Z696,Z696⟩,⟨Z1530,Z5595,Z1530,Z1530⟩,⟨(R u49 Z2608 49),Z6844,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3433⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3710,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z939 u20 20),Z4901,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1901 102),Z5994,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7227 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3990,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1191 24),(R Z5070 u20 20),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R u42 Z2159 42) u44 44),(R (R Z6276 u44 44) u108 108),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨Z3106,(R Z7658 u118 118),Z3106,Z3106⟩⟩,⟨⟨Z573,(R Z4245 u20 20),Z573,Z573⟩,⟨(R u90 Z1423 90),(R Z5265 u20 20),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2496,(R (R Z6655 u44 44) u108 108),Z2496,Z2496⟩,⟨(R u127 Z3256 127),(R Z7827 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z720,Z4746,Z720,Z720⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5650,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6877 u44 44) u108 108),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z749 79),(R Z4778 u20 20),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,Z5739,Z1659,Z1659⟩,⟨(R u49 Z2706 49),Z7015,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3773,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4933 u20 20),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1999,(R Z6102 u82 82),Z1999,Z1999⟩,⟨Z2961,(R (R (R Z7276 u82 82) u104 104) u118 118),Z2961,Z2961⟩⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,⟨Z1287,Z5145,Z1287,Z1287⟩,⟨Z2328,(R Z6526 u118 118),Z2328,Z2328⟩,⟨(R u127 Z3153 127),Z7709,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4472,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1453,Z5432,Z1453,Z1453⟩,⟨(R u113 Z2531 113),Z6721,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z767 15),Z4827,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1787 u36 36),Z5830,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2806,Z7058,Z2806,Z2806⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3854,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1063,Z4990,Z1063,Z1063⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z6151 u44 44) u108 108),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3019 63),(R Z7360 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z460,(R Z4124 u20 20),Z460,Z460⟩,⟨Z1341,Z5191,Z1341,Z1341⟩,⟨(R u42 Z2360 42),(R Z6563 u118 118),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3200,(R (R (R Z7749 u44 44) u104 104) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4632,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1497,Z5463,Z1497,Z1497⟩,⟨(R u49 Z2549 49),Z6808,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4880,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5869,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2855,(R (R (R Z7165 u44 44) u108 108) u118 118),Z2855,Z2855⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1141,Z5043,Z1141,Z1141⟩,⟨Z2135,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2135,Z2135⟩,⟨Z3071,(R (R Z7592 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z543 79),(R Z4210 u20 20),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1389,(R Z5244 u20 20),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6622 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z705,Z4720,Z705,Z705⟩,⟨(R u86 Z1534 86),Z5603,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2623 113),(R Z6849 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3722,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z949,Z4906,Z949,Z949⟩,⟨Z1911,Z6007,Z1911,Z1911⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z7238 u82 82),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u24 Z356 24),Z4002,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),Z5090,(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨Z2229,(R (R Z6330 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3115,(R Z7670 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R Z587 u44 44),(R Z4249 u20 20),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1428,(R Z5288 u20 20),Z1428,Z1428⟩,⟨(R Z2504 u104 104),(R (R Z6675 u44 44) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3261 127),(R (R Z7832 u104 104) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4750,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5659,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2678,Z6891,Z2678,Z2678⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32400 ok32400)
