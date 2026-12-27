import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s31902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 1319055) (lf 8855301925681393827856) (lf 1319055) (lf 1319055)) (node (lf 15906463885) (lf 1099000914021089292) (lf 15906463885) (lf 15906463885)) (node (lf 16846315699) (lf 7969939272735994298380) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268844169) (lf 1116982327450206224) (lf 10268844169) (lf 10268844169)) (node (lf 3154468875) (lf 117658213859356) (lf 3154468875) (lf 3154468875)) (node (lf 8191327264458147414166) (lf 1004418176765280294) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250203) (lf 1098968476816900132) (lf 16846250203) (lf 16846250203))) (node (node (lf 1812111379) (lf 819750800632234030) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 131955757547606) (lf 31339638464533) (lf 31339638464533)) (node (lf 106390194929471084095537232) (lf 122608834625604) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249018049) (lf 97861098684464) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715094462601) (lf 1135020368882270286) (lf 101715094462601) (lf 101715094462601)) (node (lf 138551351525532) (lf 8043744292016778559552) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315742763) (lf 9002749773083725561864) (lf 7315742763) (lf 7315742763)) (node (lf 3391797) (lf 8707836081472738623544) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3178869) (lf 1335435) (lf 1335435)) (node (lf 4362346525) (lf 7084252369413516525592) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998018190) (lf 1004411578487455764) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980582645) (lf 8707628896098669903892) (lf 16980582645) (lf 16980582645))) (node (node (lf 7453250302387237781643) (lf 1116982327987077144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288637453) (lf 8043708243428550230044) (lf 3288637453) (lf 3288637453)) (node (lf 15101272279) (lf 122606955757610) (lf 15101272279) (lf 15101272279)) (node (lf 16980599021) (lf 7969885242734605287460) (lf 16980599021) (lf 16980599021))) (node (node (lf 29139004497941) (lf 119857706909748) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669463) (lf 927837185984856110) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876163) (lf 1062958370959122502) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 118753161936944) (lf 3326221) (lf 3326221))) (node (node (lf 7969822190145161560200) (lf 1080987068958376032) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 96718788228421268019740704) (lf 8265123247394833252438) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139104396091627) (lf 9002812823478508863496) (lf 139104396091627) (lf 139104396091627)) (lf 3440961))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 15100813457) (lf 783709901536215064) (lf 15100813457) (lf 15100813457)) (node (lf 14698602707) (lf 1004396186398179364) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 8707691946493453205524) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723147) (lf 1008913529384468508) (lf 5301723147) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 14362001460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 6376095792) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 828753594659766310) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237015) (lf 864793393975787578) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 8855301942174068244526) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315693605) (lf 1062972121699680338) (lf 7315693605) (lf 7315693605)) (node (lf 3244315) (lf 972892974139195440) (lf 3244315) (lf 3244315))) (node (node (lf 14698373275) (lf 9150269686876188377104) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259480481796) (lf 105012487651336) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194319) (lf 6789140486433576091660) (lf 16175194319) (lf 16175194319)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 13355835527) (lf 13355835527)) (node (lf 15302172834) (lf 9150449835259330035736) (lf 15302172834) (lf 15302172834)) (node (lf 16376332436) (lf 122606553104420) (lf 16376332436) (lf 16376332436)) (node (lf 16712114361) (lf 6567806592340562624548) (lf 16712114361) (lf 16712114361))) (node (node (lf 44531361882121) (lf 13826023502) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319406406267060242) (lf 131953878499386) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 68725987057693) (lf 122607492628530) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 93463857463338) (lf 8658067577) (lf 8658067577))) (node (node (lf 48929945346069) (lf 981890282822516800) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104751532957909034) (lf 1080963973643681844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892519) (lf 7969624018563054534664) (lf 1892519) (lf 1892519)) (node (lf 3309861) (lf 1098976173398556722) (lf 3309861) (lf 3309861))) (node (node (lf 10805813397) (lf 138548129792016) (lf 10805813397) (lf 10805813397)) (node (lf 1777801) (lf 122604942131212) (lf 1777801) (lf 1777801)) (node (lf 16175194349) (lf 801717702841729036) (lf 16175194349) (lf 16175194349)) (lf 3424599)))) (node (node (node (node (lf 155655) (lf 3539297) (lf 155655) (lf 155655)) (node (lf 1269903) (lf 9150512881256066826256) (lf 1269903) (lf 1269903)) (node (lf 15839346828) (lf 860278798225293332) (lf 15839346828) (lf 15839346828)) (node (lf 68727329415221) (lf 9003074034455920082956) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5033271307) (lf 10939990040) (lf 5033271307) (lf 5033271307)) (node (lf 129205167022219) (lf 136349911810076) (lf 129205167022219) (lf 129205167022219)) (node (lf 1777753) (lf 1099000915765919782) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 801730898994544676) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 963877534318641198) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530132) (lf 131956025983066) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 140752589668568) (lf 122610042732612) (lf 140752589668568) (lf 140752589668568)) (node (lf 9482761497348356702400) (lf 1062947375842476080) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 119307817394325) (lf 1008923977362178134) (lf 119307817394325) (lf 119307817394325)) (node (lf 532543) (lf 8265105228598277226574) (lf 532543) (lf 532543)) (node (lf 15906726091) (lf 8707628889501600137224) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 972886377069330500) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 95667712540696) (lf 6509830169) (lf 6509830169)) (node (lf 62127843434513) (lf 972882532805312532) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 891794094777827348) (lf 2023543) (lf 2023543))) (node (node (lf 9887580933094851559428) (lf 783715955829489692) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 105564793733166) (lf 1433647) (lf 1433647)) (node (lf 136903762043033) (lf 122607492284464) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549869) (lf 972867685371740196) (lf 16980549869) (lf 16980549869))) (node (node (lf 10182836931263069331474) (lf 131954482479156) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7010591510958326464662) (lf 7084369475098456277038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 1004418179181199434) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 108857020432432) (lf 3490065) (lf 3490065))) (node (node (lf 6107127827) (lf 1135030264486920288) (lf 6107127827) (lf 6107127827)) (node (lf 1597507) (lf 8855446079352376918102) (lf 1597507) (lf 1597507)) (node (lf 16175177957) (lf 74772159954952) (lf 16175177957) (lf 16175177957)) (lf 3547567))) (node (node (node (lf 738671712145571973) (lf 3408255) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 303139) (lf 819738698689445912) (lf 303139) (lf 303139)) (node (lf 14698569875) (lf 860285396368900132) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259515448) (lf 9002902902068126203924) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956871) (lf 1135014318951071772) (lf 9731956871) (lf 9731956871)) (node (lf 35737416622097) (lf 16643981364) (lf 35737416622097) (lf 35737416622097)) (node (lf 104576584825608357357961242) (lf 134153237332016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105567) (lf 91265639514150) (lf 2105567) (lf 2105567))) (node (node (lf 10268893331) (lf 963877535123947578) (lf 10268893331) (lf 10268893331)) (node (lf 11511308769138242404404) (lf 8265105211006091182126) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1941733) (lf 1062972122102333528) (lf 1941733) (lf 1941733)) (node (lf 3473693) (lf 1098997064119550000) (lf 3473693) (lf 3473693))) (node (node (lf 51129237069837) (lf 8264843985735028801552) (lf 51129237069837) (lf 51129237069837)) (node (lf 12027664488512300269574) (lf 122604673859592) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911055) (lf 7969732107153134878732) (lf 16040911055) (lf 16040911055)) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 837759150552727568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 56628540137479) (lf 8855364980474223640600) (lf 56628540137479) (lf 56628540137479)) (node (lf 48934106587159) (lf 1098983323445657636) (lf 48934106587159) (lf 48934106587159)) (node (lf 16711884985) (lf 7969759141945038684196) (lf 16711884985) (lf 16711884985))) (node (node (lf 82209907429036952849072140) (lf 15033172003) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133603213598867) (lf 119859653066816) (lf 133603213598867) (lf 133603213598867)) (node (lf 1826911) (lf 1098983324385181746) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 1098971775351783466) (lf 8658034801) (lf 8658034801))) (node (node (lf 31337759285257) (lf 1080969474624847936) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550824091) (lf 1116998268757737524) (lf 12550824091) (lf 12550824091)) (node (lf 16577781927) (lf 666607514862911496) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 9002983983354093436978) (lf 3309863) (lf 3309863))) (node (node (lf 270363) (lf 7084333429808762830864) (lf 270363) (lf 270363)) (node (lf 12175256455500754599946) (lf 1004403881369075724) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 972854491231944716) (lf 7852679251) (lf 7852679251)) (lf 3293529)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 1564823) (lf 9150548910053085855760) (lf 1564823) (lf 1564823)) (node (lf 44535523139599) (lf 105013292957716) (lf 44535523139599) (lf 44535523139599)) (node (lf 13724936103172250681396) (lf 738671707312914452) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9597722763) (lf 878301993096364056) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578863022218) (lf 7600842270470639566876) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526963769369) (lf 1004403883382341674) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366109) (lf 828752496758816804) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 1080971124630487086) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 136354475212896) (lf 65424633159703) (lf 65424633159703)) (node (lf 1153045214564909216) (lf 129757338239044) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227907) (lf 909828284765110320) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349897) (lf 1135024766928781398) (lf 101715631349897) (lf 101715631349897)) (node (lf 1581247) (lf 8265123242996786741326) (lf 1581247) (lf 1581247)) (node (lf 16846250187) (lf 74772159791112) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 1062968266563715140) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 10805813401) (lf 105563317338136) (lf 10805813401) (lf 10805813401)) (node (lf 1513271052884099088) (lf 1062930883168428052) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130803) (lf 1062930883168043028) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321394720901) (lf 837759151358033948) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 123156980039726) (lf 96218744414351) (lf 96218744414351)) (node (lf 2040025) (lf 6375899184) (lf 2040025) (lf 2040025)) (node (lf 1056879) (lf 972867685640241188) (lf 1056879) (lf 1056879))) (node (node (lf 86321931657363) (lf 878307492667850806) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 8855256906177794457646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 1062960569982378058) (lf 1925283) (lf 1925283)) (node (lf 3227925) (lf 972888576092618800) (lf 3227925) (lf 3227925))) (node (node (lf 10537361555) (lf 83572547584016) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 122607895044152) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 8707836055084459556872) (lf 1957999) (lf 1957999)) (lf 3260741))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 1351843) (lf 981868287690702872) (lf 1351843) (lf 1351843)) (node (lf 16443449555) (lf 90166329376804) (lf 16443449555) (lf 16443449555)) (node (lf 13872528070710125068344) (lf 9003074038853966594068) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 13892706443) (lf 1597492) (lf 13892706443) (lf 13892706443)) (node (lf 7583834161) (lf 117659958689846) (lf 7583834161) (lf 7583834161)) (node (lf 1126021967331868874) (lf 105015306387506) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056415) (lf 8707691956389057855526) (lf 2056415) (lf 2056415))) (node (node (lf 12282159251) (lf 1080966176089964602) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184537) (lf 9298140893534214635566) (lf 136902151184537) (lf 136902151184537)) (node (lf 15906676901) (lf 129757338239068) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 7969822200036403380274) (lf 3408159) (lf 3408159))) (node (node (lf 10477894764999764770828) (lf 102264245534736) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15503843527) (lf 122604674056200) (lf 15503843527) (lf 15503843527)) (node (lf 1974385) (lf 747674507178983436) (lf 1974385) (lf 1974385)) (lf 3211601))) (node (node (node (lf 1188959098322862084) (lf 963859940119330832) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 100617059360903) (lf 8265123213309972791320) (lf 100617059360903) (lf 100617059360903)) (node (lf 65426781003847) (lf 105014500917286) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 828752495148138532) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520417976457) (lf 16107462768) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089973376418857106) (lf 138551351017536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778319) (lf 1004413779926663224) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 972870983906525226) (lf 8657969217) (lf 8657969217))) (node (node (lf 84628054144109948558278664) (lf 1135014321366990912) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227823600260169882) (lf 1008923970718318644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2040039) (lf 9002677715489687502856) (lf 2040039) (lf 2040039)) (node (lf 3408175) (lf 1062950674377506872) (lf 3408175) (lf 3408175))) (node (node (lf 221207) (lf 819734300642934800) (lf 221207) (lf 221207)) (node (lf 15772278987) (lf 945860934504169484) (lf 15772278987) (lf 15772278987)) (node (lf 7718199347) (lf 8707664920497642422284) (lf 7718199347) (lf 7718199347)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 8191210140627507527822) (lf 9150666003643397701648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113813078204559) (lf 1004400583371014164) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028083) (lf 8707601874500905631764) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 963877532842246168) (lf 11476787339) (lf 11476787339)) (node (lf 7315267627) (lf 819740897712701468) (lf 7315267627) (lf 7315267627)) (node (lf 15101272279) (lf 122606955659306) (lf 15101272279) (lf 15101272279)) (node (lf 14020102025499227553884) (lf 90165322743844) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161436819) (lf 1135014320159031342) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 138555109113976) (lf 101717107957911) (lf 101717107957911)) (node (lf 106994141370981130044981282) (lf 1004418178912763974) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 101161244229680) (lf 3350935) (lf 3350935))) (node (node (lf 7969714099905612644488) (lf 1080983770423492698) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581121) (lf 9150593980134220103758) (lf 1581121) (lf 1581121)) (node (lf 8389501035) (lf 1098953083654111240) (lf 8389501035) (lf 8389501035)) (node (lf 3522875) (lf 9002983996548232970314) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 10805780625) (lf 123155503644696) (lf 10805780625) (lf 10805780625)) (node (lf 50033618214931) (lf 1099000914557960212) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 7305712375291212873748) (lf 16577880279) (lf 16577880279))) (node (node (lf 702640716170477700) (lf 927831143905607708) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 12214255668) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101272217) (lf 12818448432) (lf 15101272217) (lf 15101272217)) (node (lf 1007711) (lf 9003074047650059616292) (lf 1007711) (lf 1007711))) (node (node (lf 10537345173) (lf 1008906383028650038) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136309) (lf 8855274920576303972398) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929278100447367282850) (lf 972892981051457618) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 118753162035248) (lf 3375385) (lf 3375385))) (node (node (lf 12550627475) (lf 7600743184681767469072) (lf 12550627475) (lf 12550627475)) (node (lf 178127595151426) (lf 738665112055087112) (lf 178127595151426) (lf 178127595151426)) (node (lf 7584210991) (lf 6125057699778824273932) (lf 7584210991) (lf 7584210991)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 734172510832263184) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 7084369463003828371480) (lf 1351717) (lf 1351717)) (node (lf 16376332498) (lf 122606553006116) (lf 16376332498) (lf 16376332498)) (node (lf 16712130745) (lf 747687703466000420) (lf 16712130745) (lf 16712130745))) (node (node (lf 7600842263877932630150) (lf 13087752250) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 138550679928886) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956382669815962) (lf 122607492530226) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 801734195516145706) (lf 1958111) (lf 1958111))) (node (node (lf 14429905047) (lf 1135014320964337722) (lf 14429905047) (lf 14429905047)) (node (lf 136351858475160) (lf 9150666020136072118318) (lf 136351858475160) (lf 136351858475160)) (node (lf 6912794663) (lf 6051162634893771505672) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 1098976173398458418) (lf 3522847) (lf 3522847))) (node (node (lf 86322065875085) (lf 119856431841296) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 860268902083624972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577312605488510795824) (lf 765688907835981836) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3227987))) (node (node (node (lf 9731907719) (lf 1008895936393117712) (lf 9731907719) (lf 9731907719)) (node (lf 1035923583015338118) (lf 9150666008041444212760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 103367511432038389123694614) (lf 860288695038050342) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599003) (lf 90165322580004) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662170764) (lf 16912769148) (lf 87970662170764) (lf 87970662170764)) (node (lf 64325255864371) (lf 131955220676686) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827023) (lf 972882535221231672) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 8707836073776157229098) (lf 17249050849) (lf 17249050849))) (node (node (lf 84628054252200188107194376) (lf 1008919579315667022) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980123805) (lf 8043744286519220420662) (lf 16980123805) (lf 16980123805)) (node (lf 2040049) (lf 6789140484234552836104) (lf 2040049) (lf 2040049)) (node (lf 3162419) (lf 1098979471933440056) (lf 3162419) (lf 3162419))) (node (node (lf 778255) (lf 1080943082922737680) (lf 778255) (lf 778255)) (node (lf 129207314800843) (lf 122604942491660) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 972854491232108556) (lf 16443662515) (lf 16443662515)) (lf 3277149))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 90117) (lf 90117)) (node (lf 1564833) (lf 9150449830861283524624) (lf 1564833) (lf 1564833)) (node (lf 1933514) (lf 860277698713649172) (lf 1933514) (lf 1933514)) (node (lf 16309182643) (lf 972854491500707852) (lf 16309182643) (lf 16309182643))) (node (node (lf 684626317392527492) (lf 1134996725959720976) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884532267569981440010) (lf 119857237147676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9076798002144061571222) (lf 105014501277734) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250171) (lf 6789203550022498926628) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 878301994572759086) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864357) (lf 136353804124246) (lf 64325255864357) (lf 64325255864357)) (node (lf 106390194929471084095537184) (lf 122609103093828) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952545) (lf 97861903990832) (lf 17248952545) (lf 17248952545))) (node (node (lf 119309428007063) (lf 981902377450422358) (lf 119309428007063) (lf 119309428007063)) (node (lf 16912957596) (lf 9150666030031676768320) (lf 16912957596) (lf 16912957596)) (node (lf 7181262891) (lf 8707610875103090622472) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 9002983986652628320312) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3277173) (lf 1597579) (lf 1597579)) (node (lf 6509830173) (lf 8043483061248158040088) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 1004413777510744084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 801722100888240148) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155085) (lf 1134996726496591896) (lf 1155085) (lf 1155085)) (node (lf 7315267621) (lf 11677368366) (lf 7315267621) (lf 7315267621)) (node (lf 123709622509721) (lf 1062942977796333610) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304224719085) (lf 8707755005684329529380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 29138736029701) (lf 119859854393396) (lf 29138736029701) (lf 29138736029701)) (node (lf 100617327796375) (lf 1008901980485484590) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 1062972120894373958) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 6174572592) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 1117015863829921888) (lf 1269787) (lf 1269787)) (node (lf 12953526433) (lf 8855419057754612645974) (lf 12953526433) (lf 12953526433)) (node (lf 16175177963) (lf 828737103596027912) (lf 16175177963) (lf 16175177963)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 15101075617) (lf 6715398552731947221016) (lf 15101075617) (lf 15101075617)) (node (lf 16309215443) (lf 105014366699556) (lf 16309215443) (lf 16309215443)) (node (lf 9150697582724241866934) (lf 9002839851673342902292) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723143) (lf 1080953531236483100) (lf 5301723143) (lf 5301723143)) (node (lf 4362477615) (lf 14630469684) (lf 4362477615) (lf 4362477615)) (node (lf 67626206978123) (lf 14966030384) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105595) (lf 891803990382477350) (lf 2105595) (lf 2105595))) (node (node (lf 3691192343) (lf 878307492936286266) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023605) (lf 9150449847353957941294) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564549) (lf 1099000918718709842) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 1062964968028782640) (lf 3375389) (lf 3375389))) (node (node (lf 8043618171440365453450) (lf 85771570872336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 122604673695752) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 738667309266403340) (lf 16175194287) (lf 16175194287)) (lf 3162443))) (node (node (node (lf 11208417415) (lf 89619861766160) (lf 11208417415) (lf 11208417415)) (node (lf 125355399856260) (lf 7896134288639582126104) (lf 125355399856260) (lf 125355399856260)) (node (lf 1761367) (lf 1062954526426628132) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 6789167521225479897124) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 44533509398541) (lf 14362632278) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816619585683) (lf 136351925076026) (lf 102816619585683) (lf 102816619585683)) (node (lf 1567320846489067610) (lf 1062954527366152242) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658067569) (lf 972870983906361386) (lf 8658067569) (lf 8658067569))) (node (node (lf 48929945346057) (lf 981891934036115520) (lf 48929945346057) (lf 48929945346057)) (node (lf 11585104751532957909018) (lf 1116992771199516724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040911047) (lf 630578720796672008) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 7969939293626715226162) (lf 3326245) (lf 3326245))) (node (node (lf 10805813389) (lf 783705503489703952) (lf 10805813389) (lf 10805813389)) (node (lf 14497136776) (lf 860285394758287372) (lf 14497136776) (lf 14497136776)) (node (lf 17248952557) (lf 828739301008605196) (lf 17248952557) (lf 17248952557)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 9298086833846011674640) (lf 1564827) (lf 1564827)) (node (lf 1933452) (lf 1004393986301149204) (lf 1933452) (lf 1933452)) (node (lf 68727597867061) (lf 6272631656766815633428) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2885804043) (lf 13087473688) (lf 2885804043) (lf 2885804043)) (node (lf 837765199679471754) (lf 783712100559470620) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 66526963769431) (lf 105014769352746) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732084845) (lf 7969795170742057713700) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10403094675) (lf 981891932828155950) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741415444) (lf 136354072559706) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709958062240) (lf 14966030404) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162371) (lf 1098976173398310960) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 1080981569252753494) (lf 101715094446217) (lf 101715094446217)) (node (lf 516155) (lf 8855401038958056620110) (lf 516155) (lf 516155)) (node (lf 15906726059) (lf 801715503818473480) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 972888576092618820) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 4362346513) (lf 10200973336) (lf 4362346513) (lf 4362346513)) (node (lf 62128917192721) (lf 1004421474092253204) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 81369229557780) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321394720907) (lf 878297595318222876) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189349415) (lf 113261375242286) (lf 26941189349415) (lf 26941189349415)) (node (lf 1843417) (lf 105015708942384) (lf 1843417) (lf 1843417)) (node (lf 1153060609606975724) (lf 1062939679261327396) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182836929063844724740) (lf 138549404860468) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651925158) (lf 7600878309163263246382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 972888583004946506) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 1062958370958917680) (lf 3522833) (lf 3522833))) (node (node (lf 6107127819) (lf 1135039058432458864) (lf 6107127819) (lf 6107127819)) (node (lf 565315) (lf 9150666042126304673878) (lf 565315) (lf 565315)) (node (lf 16980517101) (lf 972852292208853000) (lf 16980517101) (lf 16980517101)) (lf 3178821))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 319523) (lf 837753097467363352) (lf 319523) (lf 319523)) (node (lf 16309182611) (lf 1004400584444756004) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955258445950812216) (lf 1098959680724140052) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11745239183) (lf 11678277678) (lf 11745239183) (lf 11745239183)) (node (lf 62126769446959) (lf 16912449588) (lf 62126769446959) (lf 62126769446959)) (node (lf 104576584825608357357895706) (lf 134148203995184) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 1062940778772693030) (lf 2105535) (lf 2105535))) (node (node (lf 10268893319) (lf 981886984287633466) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 9150548926545760272430) (lf 106115288719513) (lf 106115288719513)) (node (lf 2007269) (lf 1098997069152944216) (lf 2007269) (lf 2007269)) (node (lf 3490077) (lf 129749620588592) (lf 3490077) (lf 3490077))) (node (node (lf 18143888187405) (lf 95667175669776) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736546106338197510) (lf 1004411577682149384) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911023) (lf 738667310877016076) (lf 16040911023) (lf 16040911023)) (lf 3359055))) (node (node (node (lf 1122313) (lf 864780748316999696) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 9150512885654113337368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 65426915254343) (lf 1098968476817285156) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445854497302812229816) (lf 8707628904894762926116) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82209907429036952849072136) (lf 15033720928) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 837769598262853778) (lf 123158187999296) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794719) (lf 1099000916571226162) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 6789203553321033809962) (lf 8658034785) (lf 8658034785))) (node (node (lf 48929945329673) (lf 1080971125838446656) (lf 48929945329673) (lf 48929945329673)) (node (lf 16845856947) (lf 1008919572671742004) (lf 16845856947) (lf 16845856947)) (node (lf 15503777959) (lf 6567707497755597504520) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 9003074055346641010738) (lf 3326247) (lf 3326247))) (node (node (lf 270359) (lf 8043564121643404345360) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 105012756250636) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 76971988353036) (lf 7852679219) (lf 7852679219)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 1826967) (lf 9298140877041540218896) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929465358) (lf 81370236190740) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724918087124272316468) (lf 7305649324896429572116) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10403029131) (lf 878304192119652376) (lf 10403029131) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 8264925057125391384604) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1549304248956297302) (lf 105014769516586) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 114852675792889672658419804) (lf 7969822192339821985828) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161207443) (lf 1116988376039227438) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 138553498501216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843877) (lf 134153237332036) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 101160438923312) (lf 3285391) (lf 3285391))) (node (node (lf 119309428072601) (lf 1008926174237950042) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564859) (lf 8855419053356566134862) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 972852292208689160) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 1098997064119550020) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 10805813393) (lf 113259898847256) (lf 10805813393) (lf 10805813393)) (node (lf 1513271053890756624) (lf 1062972117538930708) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16712130791) (lf 1098959680723877908) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940485) (lf 878304192388087836) (lf 9731940485) (lf 9731940485)) (node (lf 131403384971431) (lf 131953073193006) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777817) (lf 14965833776) (lf 1777817) (lf 1777817)) (node (lf 1056863) (lf 8707836070477622345764) (lf 1056863) (lf 1056863))) (node (node (lf 10268876947) (lf 927841589735833654) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 9150404811357684154414) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 1099000918181838922) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 1062960569982206000) (lf 3277077) (lf 3277077))) (node (node (lf 10537361547) (lf 684626311687372816) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 14965833791) (lf 1630403) (lf 1630403)) (node (lf 7584211051) (lf 6051198665889813790732) (lf 7584211051) (lf 7584211051)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 89619861889040) (lf 2617368583) (lf 2617368583)) (node (lf 1368227) (lf 1008889885857579032) (lf 1368227) (lf 1368227)) (node (lf 14564352149) (lf 122606552907812) (lf 14564352149) (lf 14564352149)) (node (lf 16712130805) (lf 747687701318516772) (lf 16712130805) (lf 16712130805))) (node (node (lf 11745222791) (lf 12215148598) (lf 11745222791) (lf 11745222791)) (node (lf 7583703057) (lf 123157516910646) (lf 7583703057) (lf 7583703057)) (node (lf 999919527894007962) (lf 122607492431922) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2023663) (lf 972868784883269670) (lf 2023663) (lf 2023663))) (node (node (lf 14429642899) (lf 1116994973108994106) (lf 14429642899) (lf 14429642899)) (node (lf 105565532897432) (lf 8855446057362144362542) (lf 105565532897432) (lf 105565532897432)) (node (lf 16443547813) (lf 134155384815708) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 8707691962986127622194) (lf 3440927) (lf 3440927))) (node (node (lf 10478164982626875818004) (lf 105562780467216) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13893165191) (lf 1062924286098661384) (lf 13893165191) (lf 13893165191)) (node (lf 62129722499121) (lf 765688905688498188) (lf 62129722499121) (lf 62129722499121)) (lf 3244369))) (node (node (node (lf 1188963496369373188) (lf 963877532305375248) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 127005875364007) (lf 9298140881439586730008) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834326425623) (lf 122606686961702) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255135803) (lf 90164517273636) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 16107724912) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 117661569302606) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843423) (lf 101161445752888) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 1062942977796112426) (lf 8657838145) (lf 8657838145))) (node (node (lf 84628054252200188107210772) (lf 963883580894396494) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953542813) (lf 1008926169741606964) (lf 12953542813) (lf 12953542813)) (node (lf 16712081637) (lf 6272631650169745866760) (lf 16712081637) (lf 16712081637)) (node (lf 3457327) (lf 7969903268128231079992) (lf 3457327) (lf 3457327))) (node (node (lf 221199) (lf 927820693310439440) (lf 221199) (lf 221199)) (node (lf 13893197963) (lf 1004418175020449804) (lf 13893197963) (lf 13893197963)) (node (lf 16577896691) (lf 828739302619283468) (lf 16577896691) (lf 16577896691)) (lf 3539291)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 1318945) (lf 9298239956233342550032) (lf 1318945) (lf 1318945)) (node (lf 1071978770998051014) (lf 1004403881905946644) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712114419) (lf 747678905225494548) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624270987) (lf 1008895936929988632) (lf 13624270987) (lf 13624270987)) (node (lf 2885984269) (lf 981870486713958428) (lf 2885984269) (lf 2885984269)) (node (lf 1777879) (lf 1004418177033715754) (lf 1777879) (lf 1777879)) (node (lf 14020102025498824900700) (lf 972867685371641892) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 7748434236364146507923) (lf 105564055535668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 819750793317351470) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892581) (lf 1004421477447696454) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 1062950674377408560) (lf 3178761) (lf 3178761))) (node (node (lf 7969822190145161576596) (lf 1135026963804553306) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11806492703664705568816) (lf 9298167932724164952142) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8389533805) (lf 6789203534629336137736) (lf 8389533805) (lf 8389533805)) (node (lf 3350935) (lf 1099008059235991632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 12953329817) (lf 131951596797976) (lf 12953329817) (lf 12953329817)) (node (lf 12470512453668972421186) (lf 860278799299035172) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880247) (lf 801722102901522452) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 963877533110681628) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 12482723892) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136904298930329) (lf 6375997488) (lf 136904298930329) (lf 136904298930329)) (node (lf 974959) (lf 765703199339659302) (lf 974959) (lf 974959))) (node (node (lf 10268876933) (lf 1008913531129298998) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558553) (lf 7896071250339426730030) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876069) (lf 1004421478253002834) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 6174670896) (lf 3408153) (lf 3408153))) (node (node (lf 14698111123) (lf 7895891089861657165840) (lf 14698111123) (lf 14698111123)) (node (lf 178125514752004) (lf 1004392885984198664) (lf 178125514752004) (lf 178125514752004)) (node (lf 7449731119) (lf 6272631652368769122316) (lf 7449731119) (lf 7449731119)) (lf 3227975))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (node (lf 3557072901) (lf 8855256894083166552088) (lf 3557072901) (lf 3557072901)) (node (lf 14497235092) (lf 1004418176631062564) (lf 14497235092) (lf 14497235092)) (node (lf 17249018101) (lf 7969741127546529169444) (lf 17249018101) (lf 17249018101))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 92487031319406406334308386) (lf 117660227125306) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 68725987057755) (lf 1004418177570586674) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 828755793683021866) (lf 1958079) (lf 1958079))) (node (node (lf 7896026202252887867526) (lf 927847087293972544) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1116998273120780440) (lf 9298239972726016966702) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1958119) (lf 6272523563778688778248) (lf 1958119) (lf 1958119)) (node (lf 3178789) (lf 9002902918560800620594) (lf 3178789) (lf 3178789))) (node (node (lf 10537361557) (lf 123154966773776) (lf 10537361557) (lf 10537361557)) (node (lf 1777863) (lf 860277698176778252) (lf 1777863) (lf 1777863)) (node (lf 111225898279995991998988336) (lf 7969759128750899150860) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3277139))) (node (node (node (lf 10268778631) (lf 1008913528579162128) (lf 10268778631) (lf 10268778631)) (node (lf 1035927981061849222) (lf 95667980976156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804250415255) (lf 1004403883113906214) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980598971) (lf 972867685371478052) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662170760) (lf 16913031292) (lf 87970662170760) (lf 87970662170760)) (node (lf 29140480991253) (lf 136353267253326) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843297) (lf 1004421476508172344) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 9002983978956046925866) (lf 17249050817) (lf 17249050817))) (node (node (lf 84122774184073) (lf 1080977171206242382) (lf 84122774184073) (lf 84122774184073)) (node (lf 12886425756) (lf 9150666024534118629430) (lf 12886425756) (lf 12886425756)) (node (lf 136355549855972) (lf 738665111048454152) (lf 136355549855972) (lf 136355549855972)) (node (lf 3195187) (lf 7969939296925250109496) (lf 3195187) (lf 3195187))) (node (node (lf 86441664369572614215221262) (lf 7084369458605781860368) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410416439435) (lf 1062926485121916940) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 7969903243938975268876) (lf 16577880275) (lf 16577880275)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 1826977) (lf 7896134284241535614992) (lf 1826977) (lf 1826977)) (node (lf 1654924) (lf 738671709124853780) (lf 1654924) (lf 1654924)) (node (lf 9224480056519836713138) (lf 8707836057283482812428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1138699) (lf 1135014318145765392) (lf 1138699) (lf 1138699)) (node (lf 102816082649227) (lf 123155772080156) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061472918) (lf 1062972118746890278) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846119099) (lf 801730898189238308) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 864786796906020910) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864341) (lf 138552827412566) (lf 64325255864341) (lf 64325255864341)) (node (lf 106390194929471084095471648) (lf 14965932100) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952513) (lf 972875381952888880) (lf 17248952513) (lf 17248952513))) (node (node (lf 88520954912905) (lf 981902379597906006) (lf 88520954912905) (lf 88520954912905)) (node (lf 16913006748) (lf 9298239982621621616704) (lf 16913006748) (lf 16913006748)) (node (lf 16040960235) (lf 765686706665242632) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 1062950674377703480) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3309941) (lf 1335443) (lf 1335443)) (node (lf 2214797329) (lf 8264843990133075312664) (lf 2214797329) (lf 2214797329)) (node (lf 62128917192783) (lf 122605479264276) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549861) (lf 828743699055116308) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140957195) (lf 10940022812) (lf 1140957195) (lf 1140957195)) (node (lf 7315267597) (lf 100067235512366) (lf 7315267597) (lf 7315267597)) (node (lf 16711885015) (lf 1099000916034355242) (lf 16711885015) (lf 16711885015)) (node (lf 17249050869) (lf 9002902910864219226148) (lf 17249050869) (lf 17249050869))) (node (node (lf 29139004465157) (lf 123156241842228) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418983) (lf 1080959575597154350) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 1098987168514957382) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 129749620391984) (lf 3408145) (lf 3408145))) (node (node (lf 3959660571) (lf 1117015865977405536) (lf 3959660571) (lf 3959660571)) (node (lf 17248559289) (lf 9150566962934502342742) (lf 17248559289) (lf 17248559289)) (node (lf 16980484331) (lf 8707691939896383438856) (lf 16980484331) (lf 16980484331)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671490523280) (lf 7084333434206809341976) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14430134419) (lf 90166329212964) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 972858889278619668) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 1116999920441557020) (lf 5301985295) (lf 5301985295)) (node (lf 3288719377) (lf 15033172020) (lf 3288719377) (lf 3288719377)) (node (lf 51133398212635) (lf 129755190755376) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105591) (lf 91264834207782) (lf 2105591) (lf 2105591))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119897) (lf 8265069182209072152622) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852564517) (lf 118753631895640) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 118753430536240) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 6420169578360718196752) (lf 1286173) (lf 1286173)) (node (lf 47834057990151) (lf 1004400582565707784) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943823) (lf 7305649320498383061004) (lf 16040943823) (lf 16040943823)) (lf 3195211))) (node (node (node (lf 13355901063) (lf 107212047810576) (lf 13355901063) (lf 13355901063)) (node (lf 125355399856260) (lf 8043708241229526974488) (lf 125355399856260) (lf 125355399856260)) (node (lf 48934106587207) (lf 1062939679261450276) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249018073) (lf 765702101170208804) (lf 17249018073) (lf 17249018073))) (node (node (lf 44533509398537) (lf 14631067738) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213631667) (lf 113262583201856) (lf 133603213631667) (lf 133603213631667)) (node (lf 1567305453124927516) (lf 1062947375842844722) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658067553) (lf 93464662769706) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143619751945) (lf 1008911880586788928) (lf 18143619751945) (lf 18143619751945)) (node (lf 11585104751532957843482) (lf 1008908577555300404) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040911015) (lf 8707493781512778776584) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 972875382221635634) (lf 3162407) (lf 3162407))) (node (node (lf 10537312397) (lf 6715398548333900709904) (lf 10537312397) (lf 10537312397)) (node (lf 1663051) (lf 1004400582834143244) (lf 1663051) (lf 1663051)) (node (lf 140753663541484) (lf 76970377740300) (lf 140753663541484) (lf 140753663541484)) (lf 3211609)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 1826971) (lf 8043744265628499492880) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 860280997248581652) (lf 1695823) (lf 1695823)) (node (lf 68727329300533) (lf 738671705970737172) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5033385995) (lf 107212584681496) (lf 5033385995) (lf 5033385995)) (node (lf 1053944579064422562) (lf 6715398554930970476572) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53332287348761) (lf 860285396771553322) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727732019293) (lf 8707664933691781955620) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013707411) (lf 1008901984982138926) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (node (lf 1153045214564909216) (lf 129755190755396) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3187075) (lf 101159633616944) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 1117010366271782998) (lf 119307280490633) (lf 119307280490633)) (node (lf 516151) (lf 9150548944137946316878) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 828737101985349640) (lf 16040943819) (lf 16040943819)) (node (lf 3178809) (lf 972892974139195460) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 100065759117336) (lf 6509830161) (lf 6509830161)) (node (lf 1513271053890756686) (lf 122605479362580) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121147447) (lf 972858889278455828) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940491) (lf 89620667072540) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943850287122169870) (lf 117659421818926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16711950553) (lf 122607894986800) (lf 16711950553) (lf 16711950553)) (node (lf 1056891) (lf 1098968476817162276) (lf 1056891) (lf 1056891))) (node (node (lf 10182836931262867980292) (lf 138551552344116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 8043600166933097791534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 1004421477716131914) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 1098987168514752560) (lf 3178773) (lf 3178773))) (node (node (lf 6107389979) (lf 1135039060579942512) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 9150666047623862812768) (lf 581699) (lf 581699)) (node (lf 16980484325) (lf 74772965359624) (lf 16980484325) (lf 16980484325)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 352291) (lf 864774695634239512) (lf 352291) (lf 352291)) (node (lf 133605361344659) (lf 1004403882979688484) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872496543863466033208) (lf 8707836061681529323540) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 13892722831) (lf 13087653934) (lf 13892722831) (lf 13892722831)) (node (lf 62125695688721) (lf 105565330604086) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003407855819) (lf 134155384815664) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 1098969576328527910) (lf 2056439) (lf 2056439))) (node (node (lf 12282175639) (lf 1008908582051905594) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 8265123225404600696878) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876133) (lf 1098997064119607384) (lf 1876133) (lf 1876133)) (node (lf 3522845) (lf 134148203970608) (lf 3522845) (lf 3522845))) (node (node (lf 51129505521685) (lf 9664102416) (lf 51129505521685) (lf 51129505521685)) (node (lf 12027736550504384708614) (lf 1004418174752014344) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040714415) (lf 8707601870102859120652) (lf 16040714415) (lf 16040714415)) (lf 3457359))) (node (node (node (lf 13745036271623) (lf 878307490117713936) (lf 13745036271623) (lf 13745036271623)) (node (lf 10847144912192639614982) (lf 8043744270026546003992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48934106488855) (lf 1099000915631702052) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 9002776810074652622884) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849055752) (lf 15033172035) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1089973376620322978) (lf 131954281152576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778331) (lf 122607895085112) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 7969822195638356869162) (lf 8658034753) (lf 8658034753))) (node (node (lf 48932092846101) (lf 1116999922857476160) (lf 48932092846101) (lf 48932092846101)) (node (lf 12550758555) (lf 1080977167783411764) (lf 12550758555) (lf 12550758555)) (node (lf 16712081639) (lf 6789068426640514777096) (lf 16712081639) (lf 16712081639)) (node (lf 3162411) (lf 101160439021624) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 8855220860888101011472) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 122604942295052) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255332435) (lf 1062926485121531916) (lf 8255332435) (lf 8255332435)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 1564815) (lf 9150593946049359642640) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929432590) (lf 122605479002132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936101522781798452) (lf 738671708118220820) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11476770955) (lf 878307490654584856) (lf 11476770955) (lf 11476770955)) (node (lf 3288686629) (lf 8855220867485170778140) (lf 3288686629) (lf 3288686629)) (node (lf 1549291054346977304) (lf 122606955561002) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 14020102025499227619436) (lf 8707691955289546227748) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12013756563) (lf 1116999921649516590) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 136355548954736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942181) (lf 134148203995204) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 945857082320945200) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007049) (lf 1008926176385433690) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564855) (lf 9150566958536455831630) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 74772965097480) (lf 15772246187) (lf 15772246187)) (node (lf 3440955) (lf 1099008059235991620) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 12953329821) (lf 117657945423896) (lf 12953329821) (lf 12953329821)) (node (lf 1728595) (lf 1098983322371915796) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 6789203541226405904404) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537279629) (lf 864780749122306076) (lf 10537279629) (lf 10537279629)) (node (lf 131403384971407) (lf 136351119769646) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711884953) (lf 122608834625584) (lf 16711884953) (lf 16711884953)) (node (lf 1007735) (lf 9002983975657512042532) (lf 1007735) (lf 1007735))) (node (node (lf 10537312403) (lf 963870386754863158) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 9297978763947629002798) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990819) (lf 14966030416) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 1098989367538040880) (lf 3293461) (lf 3293461))) (node (node (lf 12550643867) (lf 6715299469142098378768) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 118760074371160) (lf 1663171) (lf 1663171)) (node (lf 7584211047) (lf 6272559594774731063308) (lf 7584211047) (lf 7584211047)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 123156241842243) (lf 4765048839) (lf 4765048839)) (node (lf 1400995) (lf 1080947480969248792) (lf 1400995) (lf 1400995)) (node (lf 16443400341) (lf 1004411579561197604) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554745) (lf 6567788577942053109796) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706439) (lf 13087719478) (lf 13892706439) (lf 13892706439)) (node (lf 62126769446929) (lf 131953610063926) (lf 62126769446929) (lf 62126769446929)) (node (lf 1126021967331868826) (lf 1004411580500721714) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023647) (lf 1062940778772955174) (lf 2023647) (lf 2023647))) (node (node (lf 12282159239) (lf 1116999922454822970) (lf 12282159239) (lf 12282159239)) (node (lf 136352328261814) (lf 9150593962542034059310) (lf 136352328261814) (lf 136352328261814)) (node (lf 7449927719) (lf 1099008059235991647) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 9002839868166017318962) (lf 3473695) (lf 3473695))) (node (node (lf 10478164982626875817996) (lf 113259361976336) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15503909063) (lf 1098953083654496264) (lf 15503909063) (lf 15503909063)) (node (lf 13577380161132323242064) (lf 6789167508031340363788) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3293521))) (node (node (node (lf 1188963496839159814) (lf 981874338628845584) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 819750800901554310) (lf 8855446045267516456984) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 103367511432038939215151126) (lf 860285396503117862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 891802890870849572) (lf 16980599027) (lf 16980599027))) (node (node (lf 720655664502898824) (lf 16644333688) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638579237) (lf 119860592590926) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827035) (lf 122607895183416) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 1062942977796210730) (lf 17249050873) (lf 17249050873))) (node (node (lf 84628054252196339615170568) (lf 963883583041880142) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16980123835) (lf 1080987063388209204) (lf 16980123835) (lf 16980123835)) (node (lf 1974501) (lf 738665108900970504) (lf 1974501) (lf 1974501)) (node (lf 3506479) (lf 8707773031077955321912) (lf 3506479) (lf 3506479))) (node (node (lf 778267) (lf 963849490866274320) (lf 778267) (lf 778267)) (node (lf 15772377291) (lf 972882532268441612) (lf 15772377291) (lf 15772377291)) (node (lf 16846332147) (lf 8707691942095406694412) (lf 16846332147) (lf 16846332147)) (lf 3178845)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 2214830105) (lf 85772107743256) (lf 2214830105) (lf 2214830105)) (node (lf 999912930287337614) (lf 105013293121556) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549875) (lf 765693303735009300) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476885643) (lf 1008913529116033048) (lf 11476885643) (lf 11476885643)) (node (lf 7315218469) (lf 1008892084880834588) (lf 7315218469) (lf 7315218469)) (node (lf 16711885015) (lf 972882534281707562) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245805) (lf 1062939679261229092) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1220629) (lf 113262784528436) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 837765192095268910) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925349) (lf 108858027245638) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 1098979471933243440) (lf 3211529) (lf 3211529))) (node (node (lf 7969822186296669536392) (lf 1135026965952036954) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11806492703664705568800) (lf 9150666037728258162766) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8389501029) (lf 7969795155348894924808) (lf 8389501029) (lf 8389501029)) (node (lf 3375425) (lf 9002984000946279481426) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 15100813465) (lf 136349643374616) (lf 15100813465) (lf 15100813465)) (node (lf 12470512451469747699730) (lf 1004393987374891044) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781975) (lf 7969795161945964691476) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 981874339434151964) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260750) (lf 12885426228) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711884953) (lf 14965932080) (lf 16711884953) (lf 16711884953)) (node (lf 974943) (lf 7969759143044550311974) (lf 974943) (lf 974943))) (node (node (lf 10537312389) (lf 1116999922186387510) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023607) (lf 8043645202929371578414) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852630117) (lf 122609640112210) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 129749620490288) (lf 3424537) (lf 3424537))) (node (node (lf 12550627467) (lf 8264825971336519286800) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259480481796) (lf 860278797419986952) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194347) (lf 738667307924226060) (lf 16175194347) (lf 16175194347)) (lf 3260743))) (node (node (node (lf 13355786375) (lf 13087408144) (lf 13355786375) (lf 13355786375)) (node (lf 6778429477) (lf 9150404799263056248856) (lf 6778429477) (lf 6778429477)) (node (lf 134154915823764) (lf 972882533879054372) (lf 134154915823764) (lf 134154915823764)) (node (lf 141303956283577) (lf 8707610890496253411364) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 44531361898509) (lf 13087801408) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031301390908245950482) (lf 119859250413626) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332555816989) (lf 972882534818578482) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445859000902036996286) (lf 93463052156970) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1253401) (lf 927848738507571264) (lf 1253401) (lf 1253401)) (node (lf 136352328261784) (lf 9298276001523035996206) (lf 136352328261784) (lf 136352328261784)) (node (lf 2023655) (lf 630578717843881992) (lf 2023655) (lf 2023655)) (node (lf 3195173) (lf 7969903264829696196658) (lf 3195173) (lf 3195173))) (node (node (lf 10537361549) (lf 131951059927056) (lf 10537361549) (lf 10537361549)) (node (lf 14564253833) (lf 1004392886252634124) (lf 14564253833) (lf 14564253833)) (node (lf 13577380161132323012656) (lf 8707628891700623392780) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3293523))) (node (node (node (lf 9731907717) (lf 1080953530431176720) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 10469408796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135804116164807) (lf 122606687125542) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 90166127886372) (lf 16846315739) (lf 16846315739))) (node (node (lf 87970662154376) (lf 95668450787374) (lf 87970662154376) (lf 87970662154376)) (node (lf 64324987412517) (lf 138552290541646) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555800657) (lf 1062972119954849848) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249018097) (lf 9003074050948594499626) (lf 17249018097) (lf 17249018097))) (node (node (lf 101715094462613) (lf 1117005968225271886) (lf 101715094462613) (lf 101715094462613)) (node (lf 16913006778) (lf 7896134310629814681664) (lf 16913006778) (lf 16913006778)) (node (lf 1925227) (lf 7969732104954111623176) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 8707809059874974351416) (lf 3309875) (lf 3309875))) (node (node (lf 1319067) (lf 9150404794865009737744) (lf 1319067) (lf 1319067)) (node (lf 129206509461643) (lf 1098983321835044876) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880243) (lf 76971988615180) (lf 16577880243) (lf 16577880243)) (lf 3375457))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 1269911) (lf 8043708236831480463376) (lf 1269911) (lf 1269911)) (node (lf 15839346828) (lf 1004392886789505044) (lf 15839346828) (lf 15839346828)) (node (lf 2007157) (lf 9002983962463372509196) (lf 2007157) (lf 2007157))) (node (node (lf 2885787659) (lf 878287699444989976) (lf 2885787659) (lf 2885787659)) (node (lf 129205167055019) (lf 131951865233436) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798001593970114710) (lf 1098983323579875366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 7305712384087305895972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 878307492130979886) (lf 5570453523) (lf 5570453523)) (node (lf 64324987297813) (lf 123159932829786) (lf 64324987297813) (lf 64324987297813)) (node (lf 106390194929471083827036192) (lf 122609640030276) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17248821441) (lf 97862709297200) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715631349909) (lf 1008923975214694486) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564735) (lf 8043744299713359953998) (lf 1564735) (lf 1564735)) (node (lf 16846266603) (lf 7969759126551875895304) (lf 16846266603) (lf 16846266603)) (node (lf 3408183) (lf 9003074058645175894072) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3342709) (lf 1597587) (lf 1597587)) (node (lf 4362346521) (lf 9297861658262689251352) (lf 4362346521) (lf 4362346521)) (node (lf 53331750412305) (lf 1004418175557320724) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135043461982863588) (lf 81368424251412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946296333) (lf 13087506460) (lf 1946296333) (lf 1946296333)) (node (lf 7315169293) (lf 102266258800686) (lf 7315169293) (lf 7315169293)) (node (lf 14564384921) (lf 105015306240048) (lf 14564384921) (lf 14564384921)) (node (lf 17249050861) (lf 7969903257133114802212) (lf 17249050861) (lf 17249050861))) (node (node (lf 10182728842672787832836) (lf 123158389325876) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 1135002771930906670) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990887) (lf 1099000917913403462) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 134148203774000) (lf 3457297) (lf 3457297))) (node (node (lf 6107144219) (lf 1135030262339436640) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231119008) (lf 9298140915524447191126) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139104396091621) (lf 9002839845076273135624) (lf 139104396091621) (lf 139104396091621)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 1335331) (lf 9150368770466037219352) (lf 1335331) (lf 1335331)) (node (lf 16309248211) (lf 122606552743972) (lf 16309248211) (lf 16309248211)) (node (lf 66528305946681) (lf 1098959680724041748) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956875) (lf 1134996726765027356) (lf 9731956875) (lf 9731956875)) (node (lf 7583703087) (lf 16107044916) (lf 7583703087) (lf 7583703087)) (node (lf 67626072694859) (lf 129749620613168) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105583) (lf 972868784883105830) (lf 2105583) (lf 2105583))) (node (node (lf 5838921751) (lf 963872585778118714) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023577) (lf 9298086850338686091310) (lf 66524816023577) (lf 66524816023577)) (node (lf 6778560549) (lf 1062968272133914712) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 1062968266563715120) (lf 3440925) (lf 3440925))) (node (node (lf 51129237069845) (lf 7084252365015470014480) (lf 51129237069845) (lf 51129237069845)) (node (lf 12027736550504854511682) (lf 1004403881100640264) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943791) (lf 738667310071709708) (lf 16040943791) (lf 16040943791)) (lf 3244363))) (node (node (node (lf 13356032135) (lf 819744752043212816) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 8265069170114444247064) (lf 1368103) (lf 1368103)) (node (lf 65426915254355) (lf 1062972118612672548) (lf 65426915254355) (lf 65426915254355)) (node (lf 17249018041) (lf 765702101975515172) (lf 17249018041) (lf 17249018041))) (node (node (lf 82208726765350394861289480) (lf 14631329882) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 133602945163411) (lf 117660629778496) (lf 133602945163411) (lf 133602945163411)) (node (lf 1567320846287716380) (lf 1062972119552196658) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658067521) (lf 1062942977795948586) (lf 8658067521) (lf 8658067521))) (node (node (lf 31338296188949) (lf 1008913531800387648) (lf 31338296188949) (lf 31338296188949)) (node (lf 12550824107) (lf 1080969471201902644) (lf 12550824107) (lf 12550824107)) (node (lf 16577781959) (lf 6051198663690790535176) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 8707836078174203740210) (lf 3211559) (lf 3211559))) (node (node (lf 720662262378037388) (lf 6862972500923845558288) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 50033081278475) (lf 860288693293219852) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990771) (lf 76971183046668) (lf 1990771) (lf 1990771)) (lf 3277145)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 1237135) (lf 8265105194513416765456) (lf 1237135) (lf 1237135)) (node (lf 44535523139655) (lf 1004396185324437524) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250681444) (lf 6789140490831622602772) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5033517067) (lf 819744752580083736) (lf 5033517067) (lf 5033517067)) (node (lf 1053937981793255562) (lf 7084333436405832597532) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526426882073) (lf 1004400584847409194) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889558125) (lf 828752495953510436) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161191059) (lf 1008913530592428078) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 131956428636256) (lf 31339772796967) (lf 31339772796967)) (node (lf 140752589668512) (lf 129749620613188) (lf 140752589668512) (lf 140752589668512)) (node (lf 3219847) (lf 891813885987192880) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007061) (lf 1117010368419266646) (lf 119309428007061) (lf 119309428007061)) (node (lf 516143) (lf 9298122896727891165262) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 74771354484744) (lf 16040943787) (lf 16040943787)) (node (lf 3211577) (lf 118753430536260) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 6510092321) (lf 102264782405656) (lf 6510092321) (lf 6510092321)) (node (lf 1513262256791076880) (lf 1062954525352886292) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986667575) (lf 81370034864148) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537246859) (lf 878301993364799516) (lf 10537246859) (lf 10537246859)) (node (lf 91277957943850287122137102) (lf 119858445107246) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101272217) (lf 12818350128) (lf 15101272217) (lf 15101272217)) (node (lf 1056887) (lf 7969939285930133831716) (lf 1056887) (lf 1056887))) (node (node (lf 10182836931263069331460) (lf 837769597188259894) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651826838) (lf 8264961095818015064110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925315) (lf 122609103241290) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 111056043720752) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957988797898440714) (lf 5756068777307456864272) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 614467) (lf 9298240000213807661152) (lf 614467) (lf 614467)) (node (lf 1135039063399416036) (lf 1098953083654373384) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227973))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 963853888912785432) (lf 417827) (lf 417827)) (node (lf 8929206034056095482002) (lf 105014366863396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259286072) (lf 9002983966861419020308) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 11745222795) (lf 1335348) (lf 11745222795) (lf 11745222795)) (node (lf 4362477585) (lf 113261912113206) (lf 4362477585) (lf 4362477585)) (node (lf 120410684874907) (lf 1004403883919212594) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 7969795171841569341478) (lf 2056431) (lf 2056431))) (node (node (lf 14429659287) (lf 1008913531397734458) (lf 14429659287) (lf 14429659287)) (node (lf 136901614297241) (lf 8855419035764380090414) (lf 136901614297241) (lf 136901614297241)) (node (lf 16443613413) (lf 1099000919121363032) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 1099008059235991600) (lf 3359007) (lf 3359007))) (node (node (lf 51129237020685) (lf 100065222246416) (lf 51129237020685) (lf 51129237020685)) (node (lf 14430101703) (lf 74773166784520) (lf 14430101703) (lf 14430101703)) (node (lf 8855513644349823500462) (lf 9002749775282748817420) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490127))) (node (node (node (lf 9739988966106397196292) (lf 927831143100301328) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 8855401009271242670104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 65426915254295) (lf 1004396186532397094) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389615707) (lf 801730896981262372) (lf 8389615707) (lf 8389615707))) (node (node (lf 79724190736521) (lf 15033983072) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089971177395601554) (lf 136352327729216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778327) (lf 1004411580903374904) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 8707691958588081111082) (lf 8657969249) (lf 8657969249))) (node (node (lf 48932092846089) (lf 1135012670153392192) (lf 48932092846089) (lf 48932092846089)) (node (lf 16845856939) (lf 981902372551442484) (lf 16845856939) (lf 16845856939)) (node (lf 1974503) (lf 8707529810309797806088) (lf 1974503) (lf 1974503)) (node (lf 3359023) (lf 972878680487919672) (lf 3359023) (lf 3359023))) (node (node (lf 778273) (lf 9297942718657935556624) (lf 778273) (lf 778273)) (node (lf 14698537163) (lf 1004411577950584844) (lf 14698537163) (lf 14698537163)) (node (lf 8255332403) (lf 1098955282677366796) (lf 8255332403) (lf 8255332403)) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 1826959) (lf 9298167898639304491024) (lf 1826959) (lf 1826959)) (node (lf 131405532717255) (lf 860285395295158292) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250566708) (lf 7969732111551181389844) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13624254603) (lf 963859940656201752) (lf 13624254603) (lf 13624254603)) (node (lf 3288686605) (lf 9150368772665060474908) (lf 3288686605) (lf 3288686605)) (node (lf 1549304248956297240) (lf 1004411579963850794) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 14020102025499227619420) (lf 9002839860469435924516) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161240211) (lf 1135002774548742190) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 138554572243056) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 134155384815684) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 972878680487821360) (lf 3326211) (lf 3326211))) (node (node (lf 6789122479188201341064) (lf 1080983768276009050) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564847) (lf 9298140911126400680014) (lf 1564847) (lf 1564847)) (node (lf 1941613) (lf 1062924286098276360) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 9002983994349209714758) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 15100813469) (lf 119856968712216) (lf 15100813469) (lf 15100813469)) (node (lf 63228026216531) (lf 1098959680724262932) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 801722102096216084) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537246853) (lf 878307490923020316) (lf 10537246853) (lf 10537246853)) (node (lf 131403384938639) (lf 138550143057966) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711950553) (lf 111063492804656) (lf 16711950553) (lf 16711950553)) (node (lf 1007727) (lf 1062939679261425700) (lf 1007727) (lf 1007727))) (node (node (lf 86321931657349) (lf 963877534855512118) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 8264979110216524578862) (lf 31339772813337) (lf 31339772813337)) (node (lf 1597603) (lf 134155384815696) (lf 1597603) (lf 1597603)) (node (lf 3326229) (lf 115454224498736) (lf 3326229) (lf 3326229))) (node (node (lf 14698127515) (lf 7084234350616960499728) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 1004384089891045384) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 666609713886167052) (lf 7584211023) (lf 7584211023)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 734170311808974864) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 1116976278525083672) (lf 1466531) (lf 1466531)) (node (lf 16443449493) (lf 1004413778584485924) (lf 16443449493) (lf 16443449493)) (node (lf 16712130777) (lf 6789149506826970382372) (lf 16712130777) (lf 16712130777))) (node (node (lf 13892968591) (lf 12483584058) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 1126021967331803290) (lf 1004413779524010034) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2023615) (lf 9002983976757023670310) (lf 2023615) (lf 2023615))) (node (node (lf 14429642887) (lf 1135009371618508858) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120780440) (lf 9298167915131978907694) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7986798663) (lf 1099008066416705644) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 972875381953036338) (lf 3490079) (lf 3490079))) (node (node (lf 10478164982626875768844) (lf 117657408552976) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14430036103) (lf 1099000913752653832) (lf 14430036103) (lf 14430036103)) (node (lf 13577380161132323242032) (lf 765688907030675468) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3162451))) (node (node (node (lf 1188963496839159812) (lf 981891930814890000) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1035927981531652258) (lf 9298167903037351002136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 103367511432038939215052822) (lf 1004400584578973734) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 909817289648767012) (lf 16980599019) (lf 16980599019))) (node (node (lf 79724123619464) (lf 16644595832) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638579221) (lf 123159127523406) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827031) (lf 1004418177973239864) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 7969939289228668715050) (lf 17249050865) (lf 17249050865))) (node (node (lf 84628054252200188107210760) (lf 1008919577168183374) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980074653) (lf 9150449851752004452406) (lf 16980074653) (lf 16980074653)) (node (lf 2040037) (lf 6567779555349635563528) (lf 2040037) (lf 2040037)) (node (lf 3522863) (lf 1062950674377605176) (lf 3522863) (lf 3522863))) (node (node (lf 516111) (lf 1008885487811067920) (lf 516111) (lf 516111)) (node (lf 15772246155) (lf 1004421473555382284) (lf 15772246155) (lf 15772246155)) (node (lf 16443662547) (lf 9002839847275296391180) (lf 16443662547) (lf 16443662547)) (lf 3244381)))) (node (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 2214830097) (lf 702645108243398680) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998050958) (lf 122605479165972) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028069) (lf 7969759133148945661972) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624500363) (lf 1080953530968047640) (lf 13624500363) (lf 13624500363)) (node (lf 7315218445) (lf 7896134290838605381660) (lf 7315218445) (lf 7315218445)) (node (lf 14564384921) (lf 1004421475568648234) (lf 14564384921) (lf 14564384921)) (node (lf 16980599029) (lf 1098968476817063972) (lf 16980599029) (lf 16980599029))) (node (node (lf 29139004465171) (lf 117660831105076) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 864786790262145070) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990885) (lf 122608834805830) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 5369266224) (lf 3326217) (lf 3326217))) (node (node (lf 7969822190145161576584) (lf 1080987066810892384) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11806492703664705503264) (lf 9298239990318203011150) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13429788193594314408036) (lf 8707664918298619166728) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408193) (lf 9003074076237361938520) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 12953329809) (lf 138548666662936) (lf 12953329809) (lf 12953329809)) (node (lf 12470512453668770955282) (lf 860280998322323492) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781943) (lf 8707664924895688933396) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301739535) (lf 1008895937198424092) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664227982) (lf 13825065012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 115461539381296) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 801731996492890150) (lf 909407) (lf 909407))) (node (node (lf 702645114753925252) (lf 1135014320695902262) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136281) (lf 8265006131814288850990) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693637) (lf 1062964968028889170) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 134148203872304) (lf 3490073) (lf 3490073))) (node (node (lf 14698111115) (lf 8855121781696298680336) (lf 14698111115) (lf 14698111115)) (node (lf 1459221259480481796) (lf 1004393985495842824) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194343) (lf 6567779557548658819084) (lf 16175194343) (lf 16175194343)) (lf 3293511))) (node (node (node (lf 11208351879) (lf 783715955024183312) (lf 11208351879) (lf 11208351879)) (node (lf 10773348927598900822020) (lf 8855301930079440338968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16376283284) (lf 1004421475165995044) (lf 16376283284) (lf 16376283284)) (node (lf 16712114393) (lf 765702099828031524) (lf 16712114393) (lf 16712114393))) (node (node (lf 26939175837705) (lf 13825761358) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319405306755432466) (lf 123157785346106) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718605853) (lf 1004421476105519154) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 891806189405732906) (lf 2105473) (lf 2105473))) (node (node (lf 13745439023113) (lf 963877535526600768) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 864791188308672564) (lf 1531963) (lf 1531963)) (node (lf 1892551) (lf 6789032397843495747592) (lf 1892551) (lf 1892551)) (node (lf 3260709) (lf 1062947375842721842) (lf 3260709) (lf 3260709))) (node (node (lf 88521223348365) (lf 136349106503696) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630345) (lf 105012756086796) (lf 1630345) (lf 1630345)) (node (lf 13577380161132188794928) (lf 9002776796880513089548) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3342675))) (node (node (node (lf 10268778629) (lf 1080971122617221136) (lf 10268778629) (lf 10268778629)) (node (lf 3959808043) (lf 105563585773596) (lf 3959808043) (lf 3959808043)) (node (lf 9076798002144061571270) (lf 1004411579695415334) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315707) (lf 1062939679261065252) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 107214061076526) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 123159664394326) (lf 64324987412501) (lf 64324987412501)) (node (lf 70925010313297) (lf 1099000916973879352) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249018081) (lf 828760191729549360) (lf 17249018081) (lf 17249018081))) (node (node (lf 119307280507029) (lf 1135020366734786638) (lf 119307280507029) (lf 119307280507029)) (node (lf 138551351525532) (lf 8043708263219759530048) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315742795) (lf 8707601867903835865096) (lf 7315742795) (lf 7315742795)) (node (lf 3326259) (lf 972878680756518968) (lf 3326259) (lf 3326259))) (node (node (lf 1319063) (lf 7896071233846752313360) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 1098955282677751820) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 1062926485121794060) (lf 16846315731) (lf 16846315731)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p31902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136627a84d889ab13d426a44d389ea134a26bc4f509ad142e279850a8a1313cc284450f89e6143a85ec3b3217942de1a790b6a163129c85850958aa201126afc2551abd14de29b9094a1cf154c1314fe989ee3fa2806c25720193fc61ca8ff09f9b094c7e6450d89e61432872c54b0c4d438e05a9068a1c303ec86fc05f04f143760b990db90021cf6417873c857b09d413d85650579436609c8198a1af085c36e50d58572034c06580828ea31d440fd50d3825a434683a83c0a19f152c2bd85270c4d1de63bc88371042184a3f1c8070fc51e264178788a19b12cc0ce50cb8102032c864c23901f5431e30983c1218b1ecc41250c382060efa860c05f217609e285fc5a10b4e14e215bc6dd056e086285ec0670ad60f6285dc0d3019e00a285cc529003a09e285bc3950c6e053419650b589d61bcc28150b3872e032c7ea50b1829e426a857c1a503a542b6111880903a61d363d4874ca13308bc84c450789d6141a855c5bf0b7a14e2854c395029a0ca2853c801105b20bc41650a58ac215ea851c05b214300fc041509f81fa1eaa84ec6c50d9a1aaa1dfc3ab007204ac83a83bea13713dc31e83d50909426627586f30a06407c1cf5097876a165429c50958a52007413d450d897208f42865093802a00740415091a1164232847c0190105423602d827aa11715a42b286dc85bb093c16e50898462065a809c6f72025421e11c819e9e6b3cb479a840f1e7d3f16129856104ed1dbe7e2876ea10b02f41574d5f8b2a027c1484b698dc2182c34b42bf872e0afa132c2510aa609925b1c5cb0b8e14e2288c7030a210e9e38383a694b329646c680e11bc5296607180e51abd295e7128d8d02d63c5a526ca59149a295c5af834716c5295e19d833f16d1293652c8a5714920cf45265083829e120a840c3930bea17e41b843bd806a0ef283fc1fd040e066283ec5f708b51ece3fd87b2a0f707f4103819e8e6b1fec39a50798a9e1aa431350778756073c7f7900b20eb1ed439bc79b0e6d3ece2b58fb2a0e71c1c2875071900641be40d88190bb941b62dc838f059a02f4156506b907a20fc40a5069819603e2833c5b90b36176a832c6e70739418e27586ef08561412830c3ab077b14fc1de505f8a9a152474e505d81fa1cb282dd0330dea1b7282cc3b309f213dc1ec502f848240ba829c70720a5415e32c86670db941560b5812a81fb20dc3bc40f781fa080407b426384a2011c131505389e6090c2884f95819a03d20d0c1a10a8a15047ca41a19d3a14f474f419d833a07fc0d050518232113a189c38d062501be01883bd00de413e38e87aca09b15347df501d87124072825c031077941261d9806101ae0f62823c54d008b01147df5045805206c410c50438f3a4106423876ea07f080c10a80f4a07b1ffc3a2c83f0e8940ee0a7819ea0731bbc27585b7082a40de2ee90359f8a1f2a819c6770cea14e2818c23f205f032c07d502d8b1a173a13cc25304f13ece1298fb2a0570e44380834d074d40a61c883a6a04f152c310857aa04b152c330857aa0470ecc11f80fb00c203341ec441f89f2035c20f50218cfa111c26a501f8f4a20164038804a03b08bc1d0501b808604240145019829a08ec1a5819ea02f19cc0d68362a02b0e4c34190138b7a1b72808c4f507261a1436e500f808e1182806c60302320bba805c2ff020604b21e6c55900aa0f32804c0710ebb1d7438ec8390e39401e2e185e4a00b1bdc35550038e1a1eaa1dcc3ab07714006348861487830eac1e04fff8462066a7fecff303ca042407780b89ff702e40ec81df04313fe602c8057001a3fcc7fbc36d04313fd63d7880f9052203a7f9c1e301e202e2389c713104618527f8c64102b20cb23e1c7c3106e1eaa0c2c18502f608627f7c54300720f027f6c5e30bc21b727f5c6010d0a0bc27f4c64102b2120a7f3c22303f6140c3a788470ff93f96096875f0e6720443994fe383f61fb441f87509fc3194c32d86dc9fbf051431581771fbb193c7edc73f100e20ca7ecc5c10bc93f5e10081ff057e1b4c1974fd58b860afa7e9c67909a93f462a682609f9f025405c466589e6144232bc6570cca1b727e6c561063a018c13d4fc99f92061c09f4fc9821208640be813e800f001c0028fc88213042c0848218883f173420f4fcb872e0af27d3c2571f4d3f262f582dc8ed713e420f47198e321daa3dfc7fb0f7d3f1e36085dd108a3f1642388128f6f20dc3e1470d8e1a1eda3b6c8370ed93f0e38787c49f83053c10c47db898211945c347b98e261f6a387c70f0f711d9e41c876685730e5c15c4765906e1d927dfc25104c93ef6401872790361c9a0abc15302ae00a27ddc15502a200a27dcc14b029200a27dbc0bd059203aa7dac5490bc93ece033827a9f6313d41f7841e83ef07dc0f9867106ca1a647d7c791108e20ea1cfc389073d2dde08682ee94c3029c0734a5d94ba0d0c19a8ad694bb2bbc19c8acc94b32974530834506722962530ca5d16ee0cdc5304a5d86860cd41a08a5c9dcf37746e982a71dcd377615182a1052a37727d6cdbd1cfe0a7c72f4fab9d6639ec1528dc89f533ae474082a51b9d3e9e08685f905dd3e96118814d033d2446129801d0a5209f243fc87f12d621b4166890690ff3e9448882c910fd3e9616582d510c13e8e36586c900be018c10c43bb87560eea7d0c22f0739) (ReplayFast.packedGroup 6 0x46f673c91bb8a8e46e601d91b78772097c3b187b4a36b0b4c05e827f01d241b48d9d0410e4546c61078196a35f0e7488c8176a35b031420a51ab8df245328d4c68509b144ce111842b05a6029c8319133100607cc39380e8a34f08e407951a588560b5489551a3829a0cb2892c5b7224946866e38dd9052a379a164c2c9017a467e1cf913f01d10ba633f82e8a33b032407d42e983720ba41b851998b720b2c8cc519ba01a13528ccd147232f207c2ed51958382135a8c9c4ab20a546463a2875090871a643a6c74d1085463e06680faa31b0a9c6ec518b835a19cc1b251899bb60a9c77c51878c3a1aaa8c2c60708b1460e0d684caa30308041078198a2ff0534197517d810243228bdc3d10a7145e602d8278a2ef0a7475d517587be03ea8b9d0fd0a0945c6381911aa2df158413c516da27e0e7a8b5c55104c145a60db84d6a2cf082407a51658956142a8b1c1a709be19bc265516187de135a8afc6a908c144ce1119132a2bb08c409c81e6a2b702d41199142a2b30fbc20f51178ce221442dc827f102641043c89117050507de338869903ee20ec8208282a2af08dc2875155903a17728a9c3ef22a3070434284d6a29f0f3c20e514d895614228a5c3cf08421ac636984848bbf090c28745d98bbe1ac42ec5149844614128a3c221228b1bc41cf5143819a03e28a0c597081144fe39487a4a27b032c7e5513b8de60e7a89cc0411f7d44de1f28408a26b16b431286aaa267418c898d03d03a944be2d58fd8a25b032c887512b8de6449c1cf5129833a05341aa5127a03e1412892c0bf0825448e0d281d4a24343141dc511f8cf2135a40fc7a7103d447638587aa8e771d1439d511b8482143a88cc73f0f49445e0f98364a22b1414889c805103944463e58722a21f170c7e5510d8b9a3f2a885c5bb055d44262b0908c8e931c9c3a451078f721ec2882c66f0991440e8358698a203083c0cf50ff8a0643f634c90fb90461ffa075cfbd01d50e9e1c883a6a1f302d40f350f7808e413287ac235205143ce02b8059043143c638a8754a1df157c876c5490af543ae11d9028a1c707ec405472b81d2176c395881ea18f170421050c1802e020a848c543218d4216118907789664362839c0af0051419e1e78484a0cb02fc075505580824132825c1e501ed40e673985431d01404e372900b89c2140a800c8190bb53ff62e182ba9ff7046430182f0856f0e5c15b4ff980863fea7f3c4eb1fcd3fce00b8ff89fbf010c7fe42bd84a60af27ebc253212101be1d5806e9f6f123c7ef4fa184a64302530c02d20a921463719066909f14f4800484d884a40e2425c21f14c1212611a90e2908f19dc809483f871e421241ec4f320e520e61c49064906f0eac825482f807241da414c7050bc9206e1018fd6900f00f47f943a18072402a156c38907410a0e1c782ac849b093414147fb84563eda282c4eb0a090f1e1d683c6862b0e3418a426d849609b2135c24b04d509be125826e855f0e3c15743eb875e0faa1b0c38b06c1097e124825e85c3093c17042df849e0b7a16dc24f05b51fc61c48fa0873b0e241ce439b87120e6a3d4c039077510f61d8843c87930eb41e443cb875a0f2a21dc3b10875132e27684ca882713c4209474f8f521d3a3d3c7a90f4d1e663d487988eef1ea43bb472b8f521caa0fdc80703f51d2e403874a8f9f201c3e7479b900e1fc2394c8070e511cfe403873e80171e6c00547638f361d8a390c79b0e411c7e3cd871e8eff1e6c3bf47158ff61c523f4c7fb0fd11f563fd87d48fbb1fec3ee4819903620623e6c81b0f991dce40d87728f0720bc3c147e1905e1f82411c83f10791fb641f87ec8f2720fc3c94781907e1e023abc8470ead1c5e42387168fd7211c3f547cb908e1f2a3c8c8470f211e1642387849023204441147f990221fe23f3c8110fcd06be41481ae8fef20a43fb47d390521f4a3e3c8290f8d1f9641c87e48fa320e43e8478f90721e3a28cc8370a311c2e41b870a8faf20dc3eb46c1909a1b02422c8510d81203642486c09017213c360475990961b023abc8450d81146640585188eab203428c41fb8eae07ea3a9c75503f51d3e3ac81fa8e831d4c0fd47178e9e07ea0d7c741035d002e38b800a8e2b1c5400547118e22002a385c70b00150d8e1c5836286cb0e2c1b244c989da132223ac4ef08e911e6277847888ef13bc23b441589e210521f4c3af07d10fb61d783ec887f0ec421f450389d6140a280c4eb0a0142d611790b49fa713d47e9451189e614421d3c243074d4236129908ca10713dc841509784aa425a831c22d20c54076379901ca1d308fc83450518c0641427f7c3ab1fdd3fae12b8feaa02f0e2c80b4fd184a23f421e6c3ad0799408627a90209fab0e5c7ea42bb872e0aea160c397058109861288260884713e4211428b84aa0a2a147c255051d0a3612a828c89a313d426843ff876a0ffa5bbc25716ed107627c841c883713e420d442189f21082195c39506550cbe1ca832e86630e54198437187260dc213dc25304f509de129827684fb094c13e429184aa0a42175c25705d50bbe12b82ee889f0edc227427584a609d2243c4f7090d121627b8484890713dc2414329872a0ca2196c39506590bce12b82f285db095c17642f184ae0bc2149c25505250f661d983d888ff13dc23f448189ee12027d8c5c11f61)) (q (ReplayFast.packedGroup 6 0x198464385eb25e230ec2a2802f0c8a4b9c12f875f25eb20443094c8398f219a49774c79a5de4b9c36586d7072231e49798c83097a19aa641cc7925ea4b9c1c892f30d96080c97b8c830cca2b12641d2ef25ce04e43108a7d1596138464152f7897a4bba97ad2e7072231e497992ef0422080c25e819aa5e728ac19d8abca5e34bbc87b92f1072a0e441a98211040619a42a6913903314bc697390f7181208441018c790a9a3efc0208bbd032e05a451552efa5ce0e541c88ac906aa31e4976c33d15794b9e9738c7507260e541c892ed18760bd417d82fd18f23024643835306aa04e4310837ea5db4b9c63a839507224bb464382ff05f2302463c82630aee0d52976d2e718ea084410183950722439c2a98c091f7e0bdc0208c7906a60d543318198a5d7010413252e787260e5497352e98cc2321a973c2ed05d6495428f85f9002230247df8c87060e30ea972c395072e016c13a52bb891e4aea971c38b0ce21d5a970c6f104560b548cf460184aa094c15d45fd8c0217f234cc6710d314b7e30e862516c54b761208510a5b708043b551eb818a47aa96cc14f0331493e26d866f0dca088c92791daa5af026c0488406a4bb08b405f925d0a0d1d760178545060601cc3ae825ea5ab013c0188073209e0eea7eec62b028a1bac1148fdd02e54b4e0e0868509a94b4637a86210cd549463729250a59f031c0648028a59b1bfc961513fa27e0ab2965c49d24394b260d2867106c54b1e31f8330a58b1b9426d8504a58708dc33252c1848219927d1c6c71f460afa8fbc22d084e47da95fc37323814af613f91d8a57705143158474a5731e4c40652b7947e166c51d469ba1f61a6a95ac70120514ace2288486a037025412a901aa56318b419f8648a263088c0d384dd2262140a8bdc22322f50c5619f81430c5a0c52957d2af1bc60a8c6e052af854e0a9473852ad9bea0a8474a4fab9f564ab415382a31bd14ab67a382a11c094aae2cd869aa553056424350db8452436a513c4db144d4a9e3379172822f18ac3254113822e044c10c4eb7854a3ada952c44108fd4a8e3829006a543089c373834107394a7e1c981b504314a760db929b87ea135a94cc6c30cfe1a0c7da8538a0ef08c48399076a41747140d88028973b1bbc2cd866f09b61a6250cc28f0b8a482a504ca09175a28642138b9c9413282421584291731282650a842514114a5e2e680d708414a562a183c1218b431430752938536310a948c29b1ae9490e0a39242a31709fc8c5528f86ca4a3c1cf513b84fe19cc0d6913b06ca4a3e3c9879ea51b0254945c58b051d410e8218282a5130a3c04c809501f14a1e117913aa50b06b43c88364a30719cc8c1522d845641b437890410f3a0ab287ec67321f945ee0d2867309ba0d9491681d4a2c319e41f79161226a13442018209088e16948bd841ca50714742a8800f07fe1022940c0bf043e109c93fd1db1f7b3ef4074527d9c5e07946f5527b828e18bc0fd878b062549e60698271057d49de099813b00511d4e3a980e8a4eb00f405c52738882120a938c54f0c4d49be224845aa48f1734923526d8572083c198526b8b260a42934c121043a074a933c66f0d31499691681d2a4c70bf46cc526185720a147dd525f85c642ea92ec4130f9b1f3440141b1836204d40f3525b8d120df292cc2d9202d495e16c8362a4ab0434175525382b21212928c503249f43ec34b524d889e117a0fbc27f03ed45ce3729172a49742ec15f5249876e0ed4269524781ae0afa87ec27f20da43f41b252458bf2117a90cc2cd243141ce103814b029245748e29072a48718bc1895241883e357c886523f8972414a0dfc1bf09ad48f600c813ea46b0fbc91a473b8e76074291dc6e3043e166c053872aa1c7051c31790e2a47306ec10c52378e96074a91ac6c30d8e48ce26b923184121daa917c74d03a948b63a58796a1fb1e4c3b84843834a19c442181d48e831cf43a050018b360b4c21586e520c643f440186b7200148ae401881910a30b1c42852299032175a913c0431f9d489605381d4a447010c05c5221829e419a90fc20909ad466e8cd8370a43b11047f4510d81ae4432390c7210f69486e35b8698a43316e42ee5217a2ea108290ac03f21e600a2909c18b007e48468798082a41f43ec281520d841203ea905c5950ed5458633c9160a4130fbc255850b0a1207f436184d688d31e6c0d3866f03f611a4264520787a61072902c14d033544ae117912aa407154c1305195851e0a2c2ca9194a40306541ae51ff9f723eec1ac51fd8fda1ffa8fdc39f03aa47e63a587a4a3ef02fc07451f58bca02542de828ea3e709c41718028a3e306c40d98028a3df06e410c47538e4e1d4a8f6c6390db947ae2dd84128bfb17f436e51e98b760a0a8f3c0a3228147963d291e3900a141a8f0c44109aa1b3424151df817a16e439551dd8dce0e7a8edc4e10dca14128ecc1a50ce20d928ebc58b051937661508dd89f8313dc7e051578e06455a8eac39f0d32474e411879ea3a304dc0988028a25f1bdc89751cf84fe0d928e6cfb107de035406884d3089200a28e5c6f922ad20f611b883ca39308dc8b250db8a0e436c0bb51c78d861b1c26b84d51abe112485d8fcaa38b02dc09e81e6a1fb1bbc87e9062a36b029c8da51c38df2446a8e0c2b9057e171c14851bf80d603ea2efc6f90bbd) (ReplayFast.packedGroup 6 0x8341b881e5244d4eae082810319b50efe08182fb077d4ea61a5819aa74f17dc22753a59f9609e263cc10518f14e8e2fc86269fcb00dc7f2825ea7430c0412f539f8a9e41e4354852d0b5d4e7628c857d27154e6e3759130a733007c00880b8a63b00b498e443989ee13e421c536f89ee13e49b74d1381fa093c28c82df0afa344a9cbc29b192d4e561b8837ca7270064177538d89ee13e49c64c3b9876097a397c62107091c7638e872ea72300dc095538f901e167a9c6ccd5217a31da5dfc4f709f22f2c85e8bbe96e302541474a4f949e2dc45294a4f89161244527538b89ea13e49c4c09707fd4e1e38683cca70b07941c2538385de0dc29c0c4c119e1446688c839ca6ff05bc96a537d8d22183a9bdc5ab07094de6086813ea6ef103c1e553758316020a9b9c58b05214dc62c18518887330f485e8c54878b10e41e2870aa6df31f485e8d00a36f13dc27a91b6a6db0a84661536b8b1616ba9b4c4c1087d4d4608682f0982f0eec883843e8fe717e460b47ef8f724d421e5c0550ab20f2a3ccc491171917be11486eb0a06429c32740538bd61cdc2a183ab05fe0e8408186150c2608740d385ef05be0b7426f84c902861fbc3f987890f321d3c18a805323b14d9e0a28229091a1b9486e8502800715fc3ec87b90f8e1ec41f6800320c14d9617f83be8e271c4c3d853638a860efa9b0c73302554d7e2598458a6bb14b4227535b8d12189a9acc4f509f24d5e04f859507fd4d5608693538bf20bc2399c73326a31ec41dd43b1806604141d8934707794d3e00b80b881830304061870aa69b474c34a534ba12a079a53bc553008929ce27b84f520a1288e5118a7194ee29c42708a7294ef137426f8a76a693150c18283bea3d303148f45347a0ea049a9a0c4950fcb1f943d65043818a16ec82152f789660662837d06f05594b0e377842b20e2418a95cc67325724962954c6f1073541be83787a2a48b08bc379866f09b620e48ead1d30d2d46de087844e96e3123c5b85051876e41422a8c5512271459e2a88262a0bb1be496140078a86208441280fd0f66001c1e04d778dce19bc8ea45ef8bde19c416f4a2784760d448144a25a14e192a511ca23144e28926b5c1030bd60bfc095905d05bd28460fe9166941f283c5084d1386be0a42135c05504d533a62b08bfc99c70a6c6c44cd199a20bf417f8d6699a335ac1838d76991b0d9c6af4c838fba1df2617c67909a130760c981830431305e1b382f0981b02242bf83ea97fb0c5c13d4bf18e6e04aa5edc64125512f6688383c086af30745ed924506ae2f6460b91ba97b3151c01d839307222f6498391bb190630325f3c54717c700ec12f4bd9977a2f8c5ec8be702060bec187825f0eb61d8407e873505ba04ac2f8816d17e211445fa435797b630742a3803b248a30bc5f18bd902060bec6468bfd25ee0d5a646c5eb05f6040c9a04c2f97b630742a3803b248a30bc9a38c17236d30d61ce8c3f0c95305e61a8c17060e33a2617d307237630366068c2f05f6338a606cc8d053a3032646c2fb053a32321abc393072a0e44096812b038a05741ab4c1d97b649146688beb183a4c1c6498d13053a34321abc37f0c420d5a689c10305f64d1c68985eb26814d1e1c9839119054d0601b85452682097a9a2d1dd0e2e1e729a1c22123f54d061c983910ec21d7c39a8811025a302430a4c3585fa0bec61a443f820e17c421f5339a626202a634d3071925318e2a38c4980760f0261fc7a71069300e37682ac97b749146248c4f17b60e4c1c88c3f2606300a61fcbdb02064d044128c3f18d217ac17f9338987f0e4c1c8930706fa30fc3548c630532310a9a0c03907260e4439a87b3268231a41be86a920c2318a9a0c39307220e840e2837aa673150c01c83930722185434493390701014e125808b00a6002a99fc0fd05b94cf6260843ea677040c01c812b20ba0b72977c2dd25de1df299cc1c521a549169848393072a495492282eca66f1ecc7f75335809e4c9a999c393072a4bfa998c393072a4952997c04f00e544ee161913a96830b141678b40a65b3f0c1f54bbd977a0e541cb8fc48ebb05bc3ae532b83ca488a994c30304bd4c9e01883c1209e01c2992c71f00e509f61c98395072e0a3413e828aa647051408b8fdb02e54bce9798ab8a6430144039531f8a5a189a98ec05102d201ca395c2d30e554c6e2ca809f05251f8e3f1880aa3c7160c1f5478ba3c61e2a98cc7b90f794c5e2a28a1585fa097a507c48f0922283a508ca111382123450a5315872a0e441a9531389e203140fd5311936a0cf44db427d8a4a005c13e530f82de01ca986c08f0b060fb2985c78b0e7e05ca984c393072a046430182f2a60f0e4c1cb92e6a60b0e4c1cb91d6a60707941bd53018406082c0f352ff8bf20bb2974c3930406082c1c892e8a5fb0e441bd52fb90224be62f58614a5e3198c1ab52ef8f660f02974c1e706f54b9e04a828a98f300dc97c4c758c8e2b22638c5f1020e10f261dc8110ebd2ef65de8395072e0e445668aa5058631c2604c689038a0dfa5ded2ef25e230ec63c8bbd0a8a4ba25dec395072231e41a98bbd0316302463a92f1187600dc0ae92e725f304ac97bc7330ebe097a643c5eb0c25320e354837c98eb0e4c1ca80ff02060bac63a4bbd872a0e4c1018c83072231e41a982110332495463a92ef177a))) (q (q (ReplayFast.packedGroup 6 0x117286ac3a30a4214741ac941f061a4bbc86a93f7277a02345b350d58532146ca018e0b1cda2ff4a3282ff1cc13a360d79467007a152c82a85210a3e147429d944b1cba4354a3182b928c205741a5818b2176502c07f8e8d0532382c73093651cd93a367468e1926ca3ae2a33c1af024602042bb835ca8cb0a649fb94611c1639847368fef0206427c9d954178a3a146c87491afa82e03e2752c227235d3a1e17f8e0a9c273a9470982ff1d0d3a7674e82a51b861ea46d94e9d9d3a1ea470c5461a8c23a72751c093286939769de83731f9d37166e282a51d4536e672e82a51b71435601e946321a9512ea25940585a60b1c4e5412382465012a31c6cf0db21b1c7eb805b0696020aa2eceab054a371a0d7d45d035d518614c8e64a8bb15dc28e851b28ba173c06680fb047e515ea2b945f85a20b1c554545d819640c407d823906b9516e3448614a8b307041b8545795da0b0c559545580ce09e2a29d04f00ed50ce03194329d531b3c36c86c70da63f3415b41af8a9a514c2a58ea9035e1474a02857720a6512c2e68af9280a2c3c2139456a8a73aa44ee542d81ca515415994529d5306bc75453e59d660a647344ea9858e0b4c168851d0aee277c4e989cb20a617344ed89d5084a3aa46bd94411d32124496a8e58a0bf14ec82f8d7f266a3972735d4350431373673582971b9906be28e81af285a152c334945713ba360607293e5162a2b1c6c0837528b1515e756945706ea2c5456394598c162c5a9f2d3e501ca4ef4a2954579d56289415293bd1b8d509e0679426a8ab4f940728b7128a735fca28c2991ae536ee15282991b75513e6688d80a8833aac51282a505662dc46e3542d835e5012512ceab0532399a388c22708270e7461f864e835f0ccc16982c70cd2048c4e589df0b9a27544e684b3288226c2091c2d305a2274a080c60b144a141a046c209285a0ae2036c60b0dc202fc27882250c9620cc415873f0f9e07ec971875702e605dc2098101011a19bc090812300da06bc388544d838206dc1c1544b93ba0b14559544793f20b14592526186620d6292fc36905e12d9e5b3820f24c12d9e36d86d90da6086492f833096832d9c1618b24940308a4a2349ed9682280416189eca88f124431681430dd6511aa02d40513b951262208458a88f141c40094458e7a1e2441693d502e60bfc325544389224e6aa20d4410956276aa20c4890dd208a42128507100220b424d89d71fba045c305812113c20de44e1543f8dc2182c32550d58db61b6401e80831fe64352a1ecfcd043150ee02d8059066150e69f28dc701be35ea9a7c00d269d4bbe1d1851d0a76146c06590e9283e4bbc5fe9403286f0d9c9de52ef9c323ae474682ff25dd395617f8e54a86b077405c540d808650323dfc7690f7e0f32a19c31d04f550c69dd8384a3cb08bc8f2518f8482147428d902f231d50be0729326a5df3a7475c8e191d1a00e42f5810325dd50b61b6809d238150ae1b68290a85303348645427812a0ae2a12c20103c63f3c15c50dda1ba141aa11c37505e150860b981f103a1507e36d86d903ca5076084813ea8170bb417783732815506e28d86cf27ee2ff41b85419841e03caa0bc0cd0b9d505685a901f0fe1479637991e50fe1504e11f9028a8230144993540f8a3a146c818918fa31e173aa06c1e5027e502e00f80b8a81302d41c254078c5a193aa02c2cf15d9429e8538506a807032c15c45d5900620642ea533786be0b7c99b877ca8030b441638b42a7ff2c541688aeea7fb03f416f53fb8bd6040c16f53f78a3a146c9fb53f982064eca9c9c31727262ff29fbc2b304f24fd600b828ea7e70acc1465323891e4c8a93dc4ef24f54a663679298a3e7095c8f951df859a477a8cfc22b233d3f7e00f8fdea6fb14f49be52a789b64a9a92ec42724b94aae37192aaa0e707fc83951998de24662164c22b05913f5e9728fd6a7e30b1442d4f5b8ab63d6a44cc22311313ef61168fbca76b13749da53a1806e4e829f7c03507814c4e1c79312a45b0b549164fa381a63e8a8d2c22d23494fb63829028a3bb08848ee51db8446476a1dec3ab07791fc637987f0a7d712b496653e9819a431a9f3c1fd041203e29f2c0e301ca35629f1c2c311b54f8612b825527bf0df41c281b506e14f76009801521554f6e2a183c09fe7025402b805b1fe6470414553d987e6034420e52538c82494a9ebc55b0aba1b729eac62d06251f3604a80911f95105628287cd08294f4e22093d1836e13529e7c2370a15436611890d8a79b1b4c367860521553f9610381ff03cd3d862c683fe9eb716142a4853880c3018410c4d619ac203840728de89ac335840718d929c9708cc06482189c93040c7f24e3b9c760bec1838f609c77392c17e8e3a9c7338e417e82fb1c9138e671c83071eb54f2e2fe82f0a79313e40668218a78f089c0b9489989ba140a44bc897113214e29e2c2210456089c4d74d33891634ca4c6c98d091a268a184c2d906114f0e2e285389f7b0b3405e842b1f7a418a8fdc2230de647ea9e0c2d1228d4efe05f84290b6e10529dec09505214eee36386cf0d5548e627a9238944f1c0451352c38b6e4b0a9dac1a727694ee611181d2a76f08b421392c4a76b088c0ea4d338dd6045a652cd3326b232929d9c5eb05b94ec618382ff18954cf6082933ca75f119463853ad8da2) (ReplayFast.packedGroup 6 0x2baa891cab505862bba870c29505463be26eed17921c1362614a8d889b7737746dd511986ce0a32554c62d25c5272e55489cb0586274a554c2cf058a2aa286ac159066105e62ba8178a15b276c1628ab0a0d327341628aa2a0bf2adc16289e09fe70204a144fdf858e28a234dc4e10d36476a7edd42723813dae1c692b89d5b42b42824e6d9cda0a5c6e74e89845208944ed4e3b8dd62c5270ace3b1d5a385417f8e889ebf0b1c5514efd891a2c0a668ccd1289d3bce7798dc1052a3752779c2a1052e398a6e1c2971b853b563df826a8e7f1cfc41994069da307f426a4e9d89c250526b8c425045235c274cc14321b53a3e11191229d1b1bcc89387f08e77048439d44778c5611da3c5c2290f15394637785069c731bbc2804e139c72384a39dc21d0e7605ca3c5c31509221e2a0bcc54902f1023604682189b4302cc7dd464f8c5a0cfc3274d718dde175428341798a4605e23a0c74102e505d61138121223205d25d6c115043105de24886eb02ee3f6c3254b6782b20cba504c1c5070909ae2ac826a8fdb07fc24241eb844220e20d7c7ed0f3d05e620581eb232607ac0bc81af052a0a8c5b380db0a3a146c50485cf16e2103477a84311de61f443d68c6296cf0b1c0bc81eb047e06bc14a82a30a3a28245b88ab1281e02041f0857714523be42488ab4941302d436386cf1ca23a645044b41834e48bc93341eb82f207ac0d7817928ae2eb46b88295150e2d045768b0f0de6032c29086db0db202b40598da1011a47045b382190282055c7dc8b01147636e424691bf1d49368605980ad0146148436d86cf0db21b1c07d8fd700b63eec0148219247206e4584917b15c12d0611c8a3b01e207fc0fe945701960a5415180db0a761b4c0568da1280647041b383311b723a3474e8b411d1d3a76027932706a63dc2746cdb906a63b426d0caed0a764fdc6c4802f1de6318c99387b500961d8c12f834106f6506c7774d718b9a0a5415182d11ae22bac53f86ef1b42088c06580a30a421b6c36c80ad01663a34133808d23822d9c10c8acd02823ee40ab8a3115ce123431791310a0e2ba440087e108ea10d49694e8d9dea4fdc76a4da18a3a1b4c0ff82391dea4fdc9de83671daa0cc47af8acd061e0d4c7bb4d7185a23a32668c25919a235c417d8da09d33032c05980ad0d8e08fca0985210db61b6403c8577005247fc8f74e51847e503a6f8d44d09ad2eb605a817883d71b1c88d4179835e2eb46f8417582f207ac0ba4e3f83e2074a6f8c54b17560a8c6ee82a11c7e0d9c70482fd1be138fe28f851d0546377415082911c12007c17e82f11be12eae5d58ac6975b048c0d786c7175a40a411d851d0a96503474c940d1c7e2eaa5d6c1af0a96512c09183a31ca214745d68e999c7e2b1a728c6db0db250340f28e98975b048c1d1944b0db61b645d68e51281a3a66911817d019e024c10c4e519756147471fc2a3052a38fc18382fb1dfa50dc7b54e3f9ca2388417e93bd06ce38fa72cc4e123b640f40eb4bad9756048c28e837303ca4ef415182951c420c1c77e482b905619225d5c2d313992dee16989c296db42f482482b894f32eb453c848d175527e65b689f9084e2dd252dc9b505a6296a504d1350705275683491ae90370a6473141af93aa06bc3638a091036504c82a8b7b0a960f842bb8fa91f56191c72b481b8d8e515c2e6854d1b764fdc40d4dcd9b720b445188acd066e2af240dcb7b0246515c065945d01f2396411c881b1b712d065768ad514762c3c376814309223a92504c9d5035e148428e86db0db21b1c01e8a090246515c07780f10a9615345a08dcd280602349de809504322d9c7dc8577149937362a694570b9a048c28e86c7288239640408dcd1d1f15dc9ff4e5982460b44572842515d60f849604b41807a148428e86db0db23a5474b8e8f0532398c9de80951fe60d7c1b3802920363a0c07f8e0f0bd63fbc17f93fd0f55282601e9029282608ec860880693ab06bc50489d4936b2d0472c89b3067226d272cc33f068a27c25a0c9fd15920cdc4e049d596821b1ca0983a7289617342a689d5287227724eac2d313b62754212945c9caf277c1698b149b0328ec5c1cb15068a2b1a5bdd2af1d292d0607b8122941306bc5048e9c94b7296c5648b61067e295252dcb41068a0ce452d4b4196f60cdc53c4a098a961b1c81494132896411c2e6823b04020e9c28e8b41057250949de804306ce2e0c2bb8a091cb2360472b89bf068a27e272cc2d30ba6417a5c1ce911af63ab474c8e591c2a3a241828169061e17ac99d4b418d8e504ca2585cd074e1474a20942d14bf27744ea89ed884a276a4f4c9ed05a20b4c16389e8948b291452f8b40948b0b441638a4494bf297c161834316b1297e52f834517052916a008a45068a2c7a74ec1af0246463c2a6857727fe048ca2b80cb0b9a036c28e80fb0472395c5268dcd10360b44a208e8d95ca10945754e578a763a547478d790532398c9fb93351cad373651d834715d93716031827a9b7328ec576833b15a906be0d7946707463a34a0b90551b764fdc6dc83a30db61b64a2582a907be15dc6e282b5011a156402a8219242606041ac830d04de1da43d98e9c9b7736ec6e64e8da8ce0e8c0d7854b20aa148428e851b0db61b6401e83e107be15dc74680ef010201e486a85cf083a025c0148fdf0226)) (q (ReplayFast.packedGroup 6 0x500439f817702f21b1c23a941306662acc4e288fd11fe52524e2c4910dd61b3c0908e3f09ba523c43088cb21551d663ac8e0a90c30edc1da84d112151d6614c8e1888eb512c1bc817904c20dd4a3c85ab290636ec30e93dd01720084a3f417782ee1b1ca09835928021cfc0bb84750eb205e411f86d310c2240ca43891784a6095c19880b52909240e1da8901816a1012430c5bf0b7a22ac454838310bf14e49448ddd28e91d6611f817916a62a54a358b5b045212441b9947916722c94338860b24a2136c05a8b4f1b7606dc8e28fbe88eb1b1c0bb94130e7e500423a83590b7e08740e286c7047e504c19981790da60e0c3ac890d121e2d5c59190ab0dc2048430582e526462d243c5c1591bba0cc23acc1c5070605e437584910eb2246448b8b272156048471f84dd29722d423acc49128f62a8a23ac33316a62d6c248948d164905de39f940102ee0ccc1a2833f0d8e40a411a81ff02f2511c58d86d328d20cb447f9493070505de39f940102f21b3c2d88aab08ea1d642e08177121a243c5ab8a93168a2cbc85586e106e613c4316944f166e2c8c7b58b4c82ef17040bb878b13dd05de24886eb04521b3c0bb886110be278c4e289e5215651141b9944f0f2a279c92c89ea82ef124437584eb0b8216c45228373120218b40bb8b21163a528c97187fc82ef050c31682290c162804072817692031704367890112062cac58d90ab084e513c8cd84db165929165468a9128fa2a2a3accb53152a2d6c59884eb04521bac2488373071a18b459c8671288e51143ac4475955605e45228ab1092211d44f7947b13c511d62e084750f172d1c2138b3488eb124437585c1043a16c4a3d84e1163623f447f8b210a0642ac21380bf100211d43c58ed508292aae58f944b156208a4248817914f60dcc8348ab70d9e182c555886110be279c8558671289e494426d89ea9557170436788cd11962aac8558427289e466c26d8aae963f05e410e8a45163e24344878b57164642ac370860b02424c8c3578b48963f087424886eb20d2519455b4a4596a62d6c248947b288d1cfea00940528be470ca008f5f0ba22914a008f5f058e0b4439f8a8f280a08cc16882c7120e2414a43473fa8023d7c16382d1167e2d0c59d8b290e7e2c7a59dc2d1058e50047af8b43167e2c7c16882c70dd212442e881211c7e137459e94811fba2cea7afd401058e2ad4a2f9401280a470c7af54bda07a07427afc6c728020b1ca02945f06f21ba4a0983330ba22ac47af835914f612440908e3f09ba2abca408fdd1559517ea0082c7156a500436394052236517aa3cc58f0519517ea00945f058e51e42488ab0a8f30b1c55894050d8e08fca0982c7119a232c55b9479290e29eaa3cc22906661ba4a3c54bb8d5e0d62a5cc44725a54ab695792aca96f109457d54b585460a5471054b38466521aa22c1430c5a5112a58d4b110fa0b3c4b454b185a20b4c43554af91e60b4446e54ad90ba0b4c479526d84aa094c12b926c96f72dec54354ab8b8e172c36983b7282e2d8c1298330a9532c5c16989e08d6b12cc35a54a7847212cc0408ddd2192083c064908706aa506c811c3d907c51ad62df85c10b7a08ec363902906961b4c04092892192083c0cc85e107c6408c841845529061ad2a52c2210739528e11684270a0d52861a19414a93f149c29685cea93b074c3a6c74d16d1526e1a08ac8a93302d42d5840aa92f01147df804101ed5256a4790aaa9270b948555491865a0cac0aa8278a91f1874a41c6cf0d8e520aa46c6e50242138471f548b841e03eaa44c15908860cc4a2a8bdaa90f02d407b80f927ce06c40f3803f259d521610780f8a90716ac35554758d9e1b4c172947506611ce639c80a30e2e02ec07c54818d9e11045ed84d10ac60fbc816542d886a50b2a3fc023215551f62138a00a8f71b841119464a8f351947af52c1896e4b02a3bc4b108c151d61038370a30f1b3c3639186a8e702d407c5471888e0fbc268473f892208a40a186e90e7d51be3a1879124b151b6021813ea8d716142d7546984a6095c19554678b1e2dc271fc21d0a0620043ff873d0e8a38fc0b9546589c2182c325c64b0a054b262ad857aa4cb4b240d29264a8c70f3c9ff53c38b924f0aa30c6f11ed5513e22393d0a08b3ee48224475905a11d43038116a8831b1c8a654398886120aa16c6070c0919462538650a8530edc1d9847ea84b186c29c541f876e116aa0dc1590662505c7f483db17b5505e12b83b70c0614e239fc1210e7e05ca23ac62f028e1b3c36987e10f1211d2a07c14d069e421aa05c2ff1d15501e1ec806506614ff612a825328051abe24d93fc82af055c242447588ea490c21a82d70c09194622190828c9b1944357864ca803170c2e581790af54ffe24d844308fd4ff62218fe8a3df08f499d4a25a3de28929fbc0d90431466e30586eb23354f9655a82c513bd4d9604080f6a67712e428852ef829e127c939519b8c96140235ac6cf0806102c04b80b51ec20e0ca26919a8c9720043ff882d1046192c35a8b68a2f709fc8bd52b981320a3a91ccab705862bc2907d0e116e23eaa8f7c2a323dd438687093e4966b2d5c5ae8b2714022cd28ffc66f034e1a5c3a681d2a3df3bd414a8eaa8ea31e4c3a85127a24e2ac21b0c67106c146fe1a38838a35f483c34c518f94520b0c51851278586) (ReplayFast.packedGroup 6 0x4b3a4f2c62527751ad629f93268b7f14cc17741738d8e05e40b986b50b7e279c2e185cb0b8e048c11d9029069606540c0818b211a023415c8a45007a52b44f2853908b6112c85d4a458b8641540bc8dbb22be51aa4f3c5bf0d6a05cc36d86d90d8e512c4e585c1047640a40c089e7007a291454680d91cd52a3636d86d91517024c0488218948b00f436d86d9002e50d487945bfa80216fa4f2c8f105a6216a046c6db0db20acc15a808c93a32c0416989d68b7f1ad4a2586cf0db61b64369817902e6272c4f38fed04764cec2de82610b7e4f9485684b313a2122c4f2814f25b250a432890850a72008491149e782f205cc35a89cb04760984a2585bd0db61b3c36c86d313ce053c5098fed1b75284e36d86d928f24ae47fb49e78d6a512c0b989cb04764cec0bc86c7205209842de93e50db61b3c36c86d313ca3fb46dd947925720db410c818313ce483a500c00d001e03624f5c11506d20baa4f3c48b215927964eb82c5155927666c48d7e8d6b05e435a92c893a3483c2c790e09387163c14746b582e605e435a491585b2490a35ac5bd0b7e170c7f986d30d6a529a3c5c09d043106c67cf83031d6505cea00817303621cfe7ef8a3a83631e2c8b8817314721e2c0b99401231e08fc2de92890b7e377451e86c728260ccc2e081790d9e1b4c1308359283606c439f85ab2906523c6dd8897015a122c907840307c211447b080fb121b082426a41b1847e1b4c1b980b5121a03e40d8820f05e20cc239fc179070651d444b848b143a28aca3d8a3e82ef07f49064173a80205dca2b873f02e62c52482c49128f505de3c58177120a08cc47b88f5290d244e1db8458921b08cc2998535290d24160bb878b280205e4363912311ee23d4a0990ab06660d64a478a891592048447a88f7215616fc36386d31632446c1c18b1105ca13849b39489160523f622c810f027d11d6a0b845c82ef11d40b98177058605e49f188dd292923660ac9417066122a61a28abc88eb1e2c0bb82c308ea05cc53f823305864f8c46e948690c3482c39cc3b5080911d63c586c7223611d4504430b84aa095c4b09459128105de3c5830b28021cfc5ac86c7223605dca2b430ba802218439c88610f160c2ca00817916ba244c48a823f1152521c54b48a9922a244c85586c72826464c5aa84e106662b24090936729762d2a430c17306175004891830b0f165004430949914f52186185878b23865004893821d0b561b3c36386eb092221841a3839d0f4220b435586070c9921860bc8905120e5252185d4010616448a3c1c1ff29090c2e3c586c7223650043c1830b24711e0ea00912686170c2c3c5940102f21b3c2488783068e505426d8861119642ac367941509b6218429a94b314f51e0e482890729662a3a185c78b28021b1c454911b043a2cfc5ab8347237e1e843ce87830f2205e4486890f2156087459181210c16245c1858b4d052a52e48ec8b369153500491c84910dd608740e2817909c2140c3ff880910461e9c4f591bf167a241448390ab29720e023c5c8a90f16217e16289b08f2f138495e885f0f2e0a943a58e8e915350043c58a2890bf4af434ccfaf0d311e2ea0089cb02e64f9239cc17912262454a4a4173a8821ce423a817302f223ac47794948e770504198473988ea05cc0bc873911a2233ca4a4739a80211d439c817302ee0dd4a3c86c728260ccc1bc817904c21cec45288a729291cee24886eb0d9e048471f84dd0e7609fca47878b076e0ed426888e68f174f748558025027e382c2d582a31c411cee46b88d929291ce60b9847502ee0b140bc85bf0b7a216c42e88fc82e711d40bb873f2802512c5878ac706ea1b1ca098379071e0d6424886eb045213ac3639413066608fc5438ae10242069471f84dd16125204580814502e61ce439d447590be50040bb847511521b1ca09878b06b1245e33784df034e52723c5c6c728260ccc11f85bf02f21b4c47588ef2156521c58986e1158a182c1c18a8505ca087409093230f162bfa454c2c513b5217e23a873f161d11d623a81770e7e500436388a90b7a16fc4e1941306b2500439f817708ea22a42de85bf1386217c1c1823f122e23e447d9486922f08fc48b88d1119e521a48bc6c728260ccc11f849104521b3c369864b09b6245ca4383b727a2239a42fd4010e7e22a42de85bf13861b1ca09817910be0d62325c60b0dd6192a42fc373047e16fc2de88a5114e217a4e1c1790d9e27942488229058a417c834860b1386216c42e89d10a7219c4a27925109b627624f2c2c506e6270a454d44b150e0dcca3c817928d6098405a8dba88eb07140bb873f280205e4363847528260e0c45489e513ce0d624f7c4dd034e3f9a4f5c4e10dd64e6c152926693cf16fc19984910dd608a436786d311a22b2c46784e12156140c172880129121f844168ac11a6650b495d49e5838a1b1c1c194130666124437582290242519471f84dd11f623e458694b9215522a656386c728260ccc24886eb0452519458b4475858a1cfca0084751152278e1a2906891530b140bc906909221bac114812128ca38fc441888509ba42ac509944d204111d624886eb0452286ca23834528c905dea0084750e7e2d4c0bb8179121e16fc2de890d11f911d60bb8379280211d439f8a9502f222ac2df85bd115223f24e2c33f163523f6a47853888eb)))) (q (q (q (ReplayFast.packedGroup 6 0x31ac6aa851307b60f846928bd5212a0f1c5ff87bb01c21f4aa44c4f109de1eac38683db07c252229a0cccb186e4d04a478d4ca68313bc27587a902da4d02a47cccb186e13c427783db07c234945ea805107921f0438f931c9997332c68a548d821e00a2a45c7030a1152265ea8d2500a20f22a41c4f109d6520aa42c4f109de012c02e83c91a49520e6319435085d332e66590f718d613c42758c6328821eb43e882d3085d510627884eb28811f4e3e9842ea90317c416e547f8afe0fb2a3ec4e1234951e63778504a8e310ac2148b6a9d1b08bc74654658c32187c9e15463872a18dc36e545f859e4a7296dd2db0a15517611e850a9cdb15cc2b685389c6f39b415082951bbd3846708830705fa38da935c63d09093a161b7926a9c23384417f8e84a88b170c7ea9445057551562fe82eca87b50f47ea545385763f2c069827aa89f005c067827b1fa917fe2ff85fb0db9511e31c86dd0bfe121aa22c0cf052151066319435085950fe2b0827aa87310cca1ac7d30f5d50b62fa85f30db9489610f9224a84319f4a38541b8cf60dc2a0cc135027a42ea885c4b525a133ee062910a99f333ec67c82188c6718cc3188538a82b1adc34a5405869e45faa00c63527ff0f3c833820f084111de0a2848f08ed4fce3809412a7bb15c49ee4dbf8dde36fa9eec57720653e0e37a86aa9d0f0f3c94b4dbf845a10ac2834db39b660bfc6df4e619d0e398203bcf511f060bf474940758c6a1212000c077000201d20bac34102e94e9e37f84b70a114e6e2c483fea70f159c36e41b3826e04c41cb90bb043206cc8e853678c0200a485d805b057d4cee57789df05aa2c5299ac25305814c4611590f0a5830ed42044e4385f6390a95dc461274e116a94ec22b073d45b62d7840889730ed429785210b5e100a076d16d01d908de11b84b90a154a3e28d85250b5d4a2621492e0a4bf087c0538b40a3ab1b9c8ea92a0a4b3161c2d752518ade15d481952438d9e1b0c2f2514586620cac141c14d06b907b6161827f0de216e48a2828303da07cc94751458ee241043c9879d06ca07a48a25239a3d247ac3e78774a44308f4907c4bb232f1bfc3324c798de2465c1cd412f8a8e31e2094c12f000a04a2906c5490a4a161c82b857a9f5b0ecc7d64b858dde1b945c2513b845e44ea88bc2c7222d3b9e6dd8ee69c7f165c71f49c7844a271a905c639287147e631c93fea35b16ec8d651e38b1e4fca8ecc03127b5473637f92c0a38f19e48b446518c7219425b3c64116cd46fe2b59454a35f1a0494e4ff5a492471a234c4ed08d10f161d683c49fbb122c7ee4fdfa49247326d0cda11ca13eb62b185389cc70a9c731498d8b3e3fd41dc48a19f5a26344504fad9f5a226c24789869f5b124424588969dcf3eb46b98ee7053637b277acfdf1dea37fc14d8eaa91b323647f4519b830208628c6cb1115fe123c51c5189879e494a5ccc48f1731457e6af84048acb016c2b25143840e13523fbc4e30fee1eba77cd3870f55381677c8e049deb3f7c77a4add834e069456e481f903e2ea288ac6ef222a176a77ecefd147a122c51a4efd89223bf25aecb5d1751446e51d848d1601175637785d50a093f7e7ef829d23193f7e6e3829f1ccd37d674a8df505363bba6b9cfad053a3b9a6b2cd731ac93be67ef8e69053e37226b9c29f054e35ca702cef91c0a0a6c7595113948a421a5aaca450331207e40f8b54a1e345145aec81f16b942b604791e2a14f0154878489f913e262c246899ea0732224471848d11d540b614e8ed88acb159413c501fa07215142a38f26a0170a7470e50099dc60a747a347c38bd218521f5c7c307d53fde6cb8d75053a36127f9cf3d053a3b826b2cd5b053a3562671cd6519c635fa7f3c04f1ed53f7e14e918893870acc4e14faf9c2e05a47494f6b805e402412f4f5f882e40b276fcfb9033d3b5641b803128a52c3612b8b0c9d8700e48484e8f8a864c9a735c051009e3b0a71fc53f034138e6a2e82a31bfe0a84a2e4e219cf20a9c6f34e199dba0a747394e0b9cea0a7476f4da18dde41c26c4c1a709ba4ee2699c54726692ea637882ac96bb1bc42ed4b5b9c72444c2ec4b59845e2d5e3798507203e4a1a5aac6f10bad2d4637885d7169f207c8a24b4b815a36825a4c3b307c52d1e08c845c968b19bc0d384df09910406375810096871bac24590a71a652cfe103820f01423ee21b1d3d503e20d8a209c48b08252cf661f943e967737cc06f8da280db0d14247862b028a01b259cc05504d92cde3708491201524161a289048d331a648ec41d78242075a59ac60b0dc208ac1a18839187e045a598c4a10a11271e113821d138d2c365868028965f078c1224a03894e48823f6c7ed0cc927f6316833d082527ee4fe9311068e0cfc4fd49fd9406270419d89fc882b1b9420a4b2d843a0484a104b2b8da6518c9e14a0f82ba283a594c10f08b12c9e7fd935508b52c9609f846096430b649324b1f8db61b64369833104322c3492f4b1d89c246ba586c6db0db204445d64aaf8482450a555c52b0a62173a53cc6ed073929be53c8aab14de29d2555c491091e2ea2537c48b14dd2a5e2b183d8952b17e41774a93819a1072209c6ed08252a4629f93348e231bb43884a8f803e0bc2522c1ff2831055ea14815693cf07fca4544758bf211d20ebd4a523f2075a2dfc10d0b7e) (ReplayFast.packedGroup 6 0xb442cd941518f10fe651d8a8702422b1a1b1c33905b218b433886e10c1620ac3c2879106c507e6311942483df124c24b814508f1010602084ab090d02962fb908280830fe427881f909da121c8298b7f0082181c35c81ef0d66142ca2e85090482299437f87030df2281c5ca8b93172e0b541a380a505590fe6020854b090e18e428581ff047a426c2438c0520a607e402086070d7213c40f786b309de2df45c78a630a12144c381834707f22e2a052c0a5269918e624380410c7217d42fb8ed10a1518e624381f909e213bc31c8649088225ca324c4870c720edc28581fd179e4a6c29c46398a1607f426a86c30a11133e01e87d2890f07e427884eb15ed10660a783fb8462066219ed22f0d2d07e619e923503f10fe6052934d14f10cf60fc84ed09de13ac19e8ba1093607d219ec4ab07f201042a584ef09da260c4c281f9067a1b1c8b2863917fe4b6a052c0410c0e1af40f786b30ba602921fcc1f9094207d219ec1f90d8e1b1402086070bf217dc20c84870dfe1c1c267848907f21b1435e84ed03de1acc2778b81174a30d427784ed17020ccc19e83fa899f07e424387070df21bfc20c84cf28ba192219ec33d23462de2324c4ef09da2e945c08ba70082181c35e86b314da0fec32488350f4e4a845b744cf83f201042fb86c70d8a0fe2243c419008217dc0fc86c70d8a13b427784eb17420fe61e783f8883301042fb81f90d8e1b0c1f78418885b474c1cf4419883610643b543f9890e10820fcc3f9079e0fe48fc81f907f2133c27684eb0d7e10b44c9899500824f0c210820f07e214e431e92b324d51afe2a58040885b07e427584ed099e264c4ca83f9008210b435f8bfb083617dc9e146bf879e0fe2216c42d0081133e1fc83ef079e2f52216c54f08050fe60fc84eb09de261c4c484ed17420104216942107de100c2a793c324620fe2216c4ed09d613bc5d083ef09da13ac2778ba107a22f521fccbcf0a720fe426b41f99662142490481f887f713b42778b81068e29b21cec3ef0805075e1a081d6814b0ab461f864880bb0ed45ff4041814a0174284804100ba10b405286c524e607fc28541f58d8e1b149ff404180ba10b427884ef008207d437f9209171907d6052850900b90106052805d20a6010435f84f103ea07bc35984ef07f62df4602945d0a124f3c2858b8f14c61c0c54f8241068e2e2c502839d05aa1e945a8874b0d22074c08e846087f70174904842c80bb0174052845880bb2a8421680a500ba13a427784eb076e2e8c1f18441130e112422393c3083610841fd84cf0402085490a846097470edc550842d00ba13bc27583cf07a2261c5e78447278614e41fc9232970f0f3c50186d308352a8627884eb09de2e2421680a5289128361fa84d08833082420c84d8885b029422c80a509da13bc2168aa1141a30145d34a0d814a10b482984ef09da2a845c080410d7e07bc8a6870317462e1c348850b16a2090416a8a0c970f13bc55084ed085a02948a687031746414c5c0850b0482283416a8cc0954302942168b87079e13c42768aa1172e301637c8508954313c402080a5085a2e1c1e784ed22ca08f45328241140e4724550905316fe1afc0fa81ef229a1bfc3818461172a2e4c08e834705aa29e45a887a50d2248da5c3d16503fe1214362914c8c7313c427684ef03fe080484d8b8707a21724210442d89d613b44c984f1172213bc5d083b7014a01742168b2b0842083c93590670da618e420d8bff87e214e25fdc41b083a1b4c243c20f090d2f5620d841d0d9e487a5e9c1c12351029624d84ab014a017427884ed09de13ac4c48ba11712261c5e986cf2786111c1ed84d9041210725e9c4ef09d612ac2788b89014a0f6c20d4bcf8cfa1a0429c4bb98b821daa052cbb907de13bc24d84f101492ee624d81f89097033421048318aba18e429c45d78dee1792289c4f109de13ac5c68b8908771bfc284442d89e213b427784eb17420f3c5c8405d80ba1524687854d18a20a8c65843e9879e0f8a0fcc4ed09de13ac2558ba0814b13ac2558b8880bb010402e85490a9a02940fc43c9860e46ea16dc5eb05fa0b6a0fcc53b106e2f4c5dc803b20c102963d887f9014a2f4c2898bce814b1ec43fc853b014a144c41880e5198102965ea948301ca331a02ec041014a14ec27884ef03f2012c02e83b90f561ec438687f90792144c68e41f9814a2ffc29d81f9007e020c0ae818d07721ec43fc87e709de13ac24a85131a8907e6052854d09e213ac0fc8c051fde1eb43e8842d0ba631120fcc0a52882174c8dd830718250296035853b0d7e13c427681ef03f21acc5ea803b0876520c63194410f561ed43db87370e1a152469f8c3717f630c416985d7103a1ca4073884b014a0a6c1d083e9194633946468d3097f7148c29084f109da00fc0878029010a0fa46988097013e2fec14d8ca2986f13c4277804b00ba0f246904bff81b614ec418443b8782441c27684ef0bd210ea5eac5490a9a3192418c4f109d610bca1a83b88a2713b427585128fa7025c01445138d22138a1e3c091012e1daa020cd15199630dc27884ef09d64d041e38d4d0f521eac3d887ad0e1a1f9c3e88495092610b4217815d02d62f54a4280db0d7e1af43598649010620c401e804110322ffc63580e3054e175a1e3cccb186e00e427884ef09d6522463190610782)) (q (ReplayFast.packedGroup 6 0x44f436c80cb23821beca09823f072e009c29481c3286608626a3cd471dfa22dc80b896709ba088c7a1842312ba419e2cb85ab12d617562db84250ba9405e8e188dc9e870ed42014efd972e2372462c0b91dcd22be18f827a910f221c1bc88c4910f14cc0138379110e22bca1190b69aa3050c1c6919124d1337611d834b029a337419644a387660edc25184808e931d249da48e787660edc0a1814512762f6c4c448dd91ba35441bc8efd1a720e5c299801d004614bc29488e70b861c141b982910d0e51147e5827b063e435a473cd390a4214bc2d783b5076e23cc47d88e7295a166c7998f4309823d2a7acc5330a420edc31384589dfb08d49f685330a4214bc1da83b71dfa189c22f81e522d93bf611a92b49a9b009c00a83b71a993bd67838f4d05fa39f274fc14f09013a762528e478c6a50a2708c3b3076e18b4315893117b6257a6aac1e508bd354e69c89629aa3008c00a83b5017210126a6c13f08b5129e1d983b7029e129c2404d4b8b2e100a6a3cc2f12c535163108912985f0ed41db8c2e884717342114d3f928619bc5e9896288470ecc1da80d70845226613f88989a7b170420d4d39836e492269ac86d058a241a44cd1f7236647a225cd157097120069a98ffb022a3f4a0e9c34d0c6e0cb40ff902a822f069411186eb0916226440087fd0ffe20b43c88745202e074c17b82ff022d34c61a792049a17342c4ed4d2f84624a7a695c23b0e0a0d2c8144d25847e40aa690d43508610fb60d283ec9a3f0d2c8544d1d844613747564d1589c2088c8b942938b260dbc1494a059c222812687c8f111960b2c46d4acd86820cdc5664d0d8b0a161c36e48d991b2515a685c2cf15d533961678a3097ff2a2c9fb48d9824605cc5ff43d587aa190446c4ce19c9e385c17e8e3c99bb1b148144ccb96c614e42c58fca998f0b3c5774cc385ce1812660d1f10466086407c80ab1f7532c631b92d0995f16142c5913c8d331b94270869899472bac1688b0e9943124474e4c9d8a3a4c7a649ce85074a1b72635caf9084e2c3a08cc1191fd131a6222845a98cb0d0c5634c61860246ea1fec0d107f9187e30c861f0a7131763e6927498a3090407c4c37888a30da599c3371665313e11881b30335311677e918c987f0794a364c3b8c6e0cc261bc635090530d60bc946a9853162c6144c31892228ea616d439077130a69b9828d01320afa1fec3fd0ed5304e3e69366981b00e48694a69884e29a254bc5c1152d2ffe06582be8953053c31a84a909052fee11184dd0a092fe6120916497eb162c9de43ed8ce60fb2257c4af28b92fae0a68dc497ab43440944bd18c8243525dacf0b05f638ca502ca051d3d2eb637c8664974f05bc9904ba5809e4c3a3c2c78521792d062b986328fc709ec7e2805f1f951556107820100fe04ec0cc40ed8456029c07644c789be2d0223bc0b91f7e3bd21f6c22309ba51e48fe84c8878b28ac04089cc877b41f431342698c720f1405192e904d2351c8b383bc878b09a46a383bd212a2fd21dec3bd17ea0e1c1ab43bd84d2351c9828c9d053631721c3c39307224c0a134c3bd04d2352c1c38a7718b90e1e1c3829d19390ef61c38ba719390e1e1cb839326364c1c8a042698a7e0eac1c98395072e2e9464e931b1a5615fc9838bf5006a0ef404487ab0f6a1ec43db873710220fb46068bad185209a417f8cdd05da14b488c42698fae15fc5de824b176a0e1c1348cdd261234e42f48105087a1f0c26383c50a32184c095862b08ee1a3c2aa87e284d303f412585eb02061464385826927652eb615390f718b92e9614e8c5d174a01145d3c29f17e92e9628e854d18ba0e4c1cb829d051a32725d1c4f723d92e5e065823328e52e5622092d29727166c88a41bb837611242694b8f8a9e3efa5c6c03f29192e2e1c681430e9d2e0637381a709be4d0a5bfc0bf25112df61ae832e899714148fe84ca96f30b1405e80e896df0bfc7404b31a51e43b2532c70528250a2e145828d003e2992550c0cb28063f2c10c85cb1b892a7e18683588f170a2c04c878a94f30b342dc86ef1b7e10ac8384a6d843e46d2532c5250a5a0bc4a484721820e5202054c7210151281e202939b0815281612c8e111eb20bec72349838a4a14742bd43eb881e0faa4b9c5290a4215ea415c52b0a4615ea3e9c25526691e167f48fb28d7f494c8df8b668d7b170c36e46b9872a05445d686b38c6e0cb231cc6391a1a32bc152829918d22faa324c01f001e04fa31cccaf260a324c14a8c4f0a270e4c101820b0722459c9a5837a8a17089c11589bc892700d41dd42db85b63f4463044878496429a16dc4870a26124c16d8bd11a16151c36c821709ee13e49468cc3057e42f468f8051264e039469a42db85b60f7c68f42db9a160b6c2a5936d17f20f8469a850b1aa21004697840f18c61eac3d687b70fa242b4650858b277a1aa41b385af0ba215e4218907901b617dc9d6845a85b70b6c249cca1052a330a1f5c3eb18c50b6e16d8487a6da2fe216dc0951a160b6c670836726e6144a16dc2db1aa6121c2498513060e4cdc9b942db9aa61b6410b8205185a144c2c58cc305422fe404a81e5251a4ef491182bf06be0d9c6708d0b01f64424631830d0f5603f416d46238a8a30ec3e145139aa2142e1518cc2890f04140818486892717ac2f4848799c229cc69e44798dce) (ReplayFast.packedGroup 6 0x123c4d248738de61b9c4d447e590e6109c4ba4497892e1f941dd493187120e3c00e890e92231bc416585dc904f16dc2dc87d992f2108c487478fa39a1e32234c38908d21e948ee478d8766424c1f1477f8c6e19aa3bcc66f0dce1a5a3adc5330a4214bc2948897130a264433791d48d7b15e437189a08d270e241c7801d11fd14de1d983b71d3d0f161708e7a875343848048e7a81db2304076887a85c30b846ed82a11dc50b8614a829b1bd1097610686dc84b700ec2a383c48007000c12788dd1692008c1d4852907660ed41db825b0a6e097474d8ea71d5e3a8475a81070a861de4309830d1042423472d85590a32344c2c18e6884bb0edc12d85370006093c5a480230a5e0ea429483b3076a09747c48f8b1f1a3e4c08385450c26208407e872105be0c341af908d05223b4c778855926e109762a3803b076e14dc001824f1692008c29783a90a520ecc1da82e11f123e2c7c68f93020e184c410882701fa1c8416f830d06be42341488ed304ba3bc2170c3b70a6e0f043d587b501fa0b8229bc5f10bd63e72170c003049e2d24011852f075214a41d983b5076e42447cc8f9d1f2e041c39082df061a0d7c84682911dae3bec12ec055011e002a12dc25b00060b8446e8e9323763dba12dc0030cc22b22001c00304ba096c170941f0a6e0ed41db8f6f1ef63dcc1e28f7e8a6f000c5a48027002a0edc0c5813f03ca1a4c29b8e0105423d02349c015004e2d240c5813f03ca0ed46fd82a11e6114de00a80271692062c09f800303ca14dc6fc82a11e4114de001825b04ba00540138b49031604fc0f283c10f561f5c9b48e0305423d121e2cbd926d1000e46e82e100063a4a1a4c6610c4d000e46e83b71d5e0ed47538c5f1d3614cc29080230a5e09a4758869326d21f6400184590f8e3acc98690790d5239a432a865d0b5e4a2c74286bc85c32374011852f076a0edc1a482f51d363a9c75781070be23ac434993690fbe1f64001877f0f8e3acc9868e6925160a4400e835f066a0b821a4c3490f1e23741db8e7b1e82151c5f1875b01fa1c84186830f0a6e3b1a1a4c8dd004614bc1db83c5122200741a4828f0f1a03f43908eaf052a3bda488c39911ee15e4a5743c5861a0c3c48883c50039244646e80230a5e24441478e5b052a3af21e2c33b059e0f145a4478f8f1e0c3418785371da51e3e1db8f8d0e421dec3c78349073223dc2bc94af1e411de62a185eb0ef21c82483c6370655240e3b284a69203448430948dd8a4200547df48b7934a32c449d4895944e051a43fcfeb09a121b61a782ee901b0ed41db8f651ec613047ae4693876a0edc75384c11d5d140636686c30cd5129e2ac8b38894724fc5ed899081db0b3c07642a5854a028c237c5971ae5051e25389670946051c4b883b5097225742378693116e088c2804693985e008c05a8a0688df051c4b88023094612e46178963094e259c26e846f140d14068338402899302042598b4889730ecc1da8a92894f128c0a391c312e1128e01180150e7202e42518967028e472c4b844a3828e25c461789630e72028c00e84a310fe25ac483886d017a08b42648fbd01d2137439188b7208241b413f83771285128e0a3897108cf16ac7a1414788ce12e42518967028e22dc26d8d5288cf119c2cb84a312ce0ed4264886d094e101a264c42b084e25ac3a7895c8973119c2cb84a312ce1b9400e89072582028c253886d017a08b428288030e4e34d407444a7828e11be05a88b688cf128c4b386e5028e22dc46e801d120e0e3c253846f1a72258c26d84b91c2225b474e895f101a1a4c42088050f36141428081e908ce1322406c8dd0946259c2378147116e34e44b184db076e181c22f8139112a08a48b944b98dca13ac1db880b0eae201441d85010d2612248c2446f897225ac2518967028e22dc1da874f12ba109c237474f87660ed469e44b98946259c0a388b71a72258c26d84b9028e240c45b44b9803a241c2dc85d110da21fc116842b2229128e0a388b70d1212e2237c90110d9051e46e801d120e0e3c0a3896d1c221b84253846f12ce128c3a7880d0f264af23a7c4ed09e2258c904895c8947128c10d846f22ca259a251c8dd076e0ed44a18bd312c6069c0a3896d0dc2384400e8907071e129c276884508de259c6a3874f0946257c0a284af1129128e0a083b3076e2f6c25189310286225246ec3b5076e19c469f446f894e051c4b686e11c220074483838f076a0edc275822309c211bc28187fd100a202c9718d3e894f007448383b3076a16c42dd841b12b911be245849112be129c44a41479a8e0074483838f11ba259c27586e50446138474e895f19ba258c0d3866f028e11a440e8efd12ba16ec405846708de3f8c2644efd803a0ecc1da8a93083621b42bc85b112d621fc21585dc828f3a744af801d120e0e3c4f78145028e22544988637217250126a3c01d120e0ecc1da80bd018a21b4549895c99bb0ed41db8bd3181123760e281c38dfe12b42868d4c803b237477e81c3070a351c89e80cb057e0e0c013801d0a52005413d8cdd027e405a66ec36719b9405e29480cb1a8e0afc00e827b1a4a14842998627076e117a6a3c23f1a8e02342e1823f0d8e504c3698027003a25cc513902b0cd250a40ad4d478b86032c1cb801d05720af4692897283873bf446e8d47185e0dd4011852f0522))) (q (q (ReplayFast.packedGroup 6 0x3ac2338645047a14cc0138521004614bc00a8fbf02e203b400e8147051e12b47498eed00060a747a883b7284616ba076c0ed10121e9c21180eb0de20b441cd417181da20243d3817108461744075846706a252bc954814681db119c0b884b50a4214bc21185d101da16bc61783b303860ed4233817124422654322823d0a66009c001880d05de0c341a788b681db05c423392210766070c1da81c502e2108c011852f095a2d24184806b051e007437884c901d90ed6211823d044639420e1c1710846174423385210a5e070c2d783b50b3612d41dbc17101d6119c322823d0a66009c0018f8110da3d9a1dac1c302e20ecc0758467047a232411b89a923ca22520e1c171076603ac233823d03860ed4455801d23ca488446043b58386119c0b883b301d608f41da91c709760de40a391e506ee119c0b88533004e0bc485b83b709521a5c2118827121e26244ca894f127600743179460838705c41d9842301d6119c11e80230a5e0ed415485b9058e0a3c0e181470de2479463c839b0b2e1e743c884b7238e0ddc25d89952316253a25dc4bb20b912de23388c109760c220e1c0230a5e0aa4147817102ba03ac23386450a66009c1a8888706f20dd4a1188b304fe0b647754171895a12dc1d9842301d608f45a4806b1116070c37881711d49070e4458b4900d6119c72384b7076600740a390b911de108c0758467047a1bbc74c90db0282051449b834d038512de23384b70f1d0ece23384ad0a521e3c47784ad076614a43c683b51526108c21288e08a53108c264852908562172294c467244223ba286c42b23bd108e34988f282e303ac11e91e511cd03ae233852901d61bfc25b8b490a1a424a075c52908ce15e4233823d02e212f45a4806b10ba23bc47994ad045a1bbc53c80eb119a108c4704529899205c644584670a6e47340b8833308ce14cc013852905e2223431b8747003a52423a3c537044e0d0449387470d2624a23a3c3b3076a1d1c2128a9312391d1e11e82d116ad1a4e2bc846681d702fc21380eb294514de0ae9093169212b625884668947359467142438712069c9a2417182e20d0446841c38c6e0cba0b8c14706e6229c1db83b517a60ecc00e8147066621ec1b9888d17b61a5c00a802302ba009c09f821d0486048434980b90386069c0b884a3123222141c780bd014e1c5c3a181d08387242c43b82c5014e36da0b8c121043a119c11e81a709be49a43a387430e8a1cf43ff886502e2070c473417188ce08f40b8853700d612b45a448658dca140a349d3f308cd090e1db83b517a60ecc5ed8467028e21ec380801d125a248c47f891f028a40a4349823d048608fc49388650dca02f44f7488d91aa0cdc468487b86ea051a25cc38f097121ce16791f6908310ac16985da90771b9485a90fb24cd119e23389728e7308a486e446788ce1ce208bc4dd022d14de460893110f6069c29b87168fcb1beca0947879de61e1a3eccedb1ce20a7478d475b828a4f1a39cc5330a42189c1db80150eb6009c39c813f08bd1e1e76d8e710536378a3c0c5af1dcd1ce629985210c4e1ce41db8d548eb714cc2908627076e4d7a3a7c4e121311af68dd8f908d2f13bc27689848a6f02fc05e87d889470ecc1db81450286128a25cc5bb26710c2611e88dd075108f60138015076e122411e853708b6047409f8489047a391c7ac8489047a14dc72383b3076e2f6c22c83770c0e0c241bc8a4c861312241d983b7047a1204a1481410c52391c5ed84b9127a2b244aa82d906120c4a25cc4b909120ecc1db823d090214dc0a08bdb092222444468697112512e624483b3076e08f424081ff28521b1433281410a6e391c5ed8027002a22744d2893b067e116422d8607023a12e44d4813f124e0ddc4a7869785b24f54184c7870f020c2225cc3b7091208f472384590a6614849ad423d89721af411e88ee89731d3c24588f70eb6229c34b83b709121164303845b023a20ec26e81a727721d143ff87e5044612e42bc89ac897351e48318425110a12e44c0483b89ba088c37291fe8fcb12246a246978d7a1f9434b86f311291f9624489128d2f188430386bd09120edc22d811d0fca1a5c27088fa8fcb088c35e8489076a26743f28e5923ce1a6a3f2c3b307c615e40408999085621da34bc11d0c0e0ed41db8bd3249213449aa81a30cda42dc9dc87430e961e444208697125a256492b893e8e9f1d6c35e8489076a0edc45d845908b6181c08e891f047a2624111874f0c42264427086e523fe26145e9894926aa499485b82d9126d1d3e3ad88bb0d7a08f44c48223076e122422d811d08b214cc290898f0c4e1bac6178985034e137475683b307c625cc040874f0fc908f61db848908b214cc290823d241e2eb4313475b8d7a12241db813908b51af6244875b0d7a262441d905d259a3d6241dc4891a991af62448d4d09121af44a1905d1eb11af669c8489076e4b344ca845908b621cc3038621003a051c4d4890f0cde0dcc0f2894f04fe06b41b2879110761af44ca89a90cde0ed48a0869490e734e424483b5076e11649f586070c4222744ca8927135221cc950866f0f3e208c6a586948eb71d6c246888a8eb70edc24484590c0e14cc290852f0a52225c248898f1a9a188469c8991123e261426d86e50cde1d6c00e814712120dcc34b8949107609fc9424943913a) (ReplayFast.packedGroup 6 0x1f3c8f591ad07ca06a444184db10ea06dc01384d310d2110425d92e2835312dc1bb91c710d244ec43a400b896e1f143e4800b134e25dc1bb894d04fe48e48f483e50ee2471c3c9918b1325002e25b825104aa1bcc16480a3001621044bf400b896e1bcc16492870f4a1ca43fd802b0f3a41043e7912b16b216ec8f591ad23d233ec044800b09861c3a005c051075e01ac94387a70f3a1bcc11684eb096e02f41c78247108a11ac1e687c10f76002c3e3930d03521c5c39d878d0282058c842888e8f9312dc4ad896f06ee250413f923923d20f943b891c70f26462c4b047c591d612dc372889916b24a1c89582c90f4a1e7426d87290f9e41043fd802b11be1c3e8f591ad23d233ec98687c90f8a1c7c3879321091a0f3244cc22d096e256c44c8941004e258496292a70ffa200c820872723d20a7c8fb489986be496a43ecb6d096e21f444c88c3058a12dc4bd85bb09e2267c1c78b6f13561b9444f896906e62544338827f23d21dd43b988050f9e1b04a5193b7235a18a42358489132e0f0c952898a913f267c4bd8b6f13561b9425b8b59250e44ac16487a509b6028c3e7899723d606dc1f284d322ba110444f4b6f896e0de41bb896912a24a1c13f9042913312dc43e80bd16da267c4bd8b6f170a26ac44c89690de62ce244cc4b706ea25440538898970b029c9404b6f90fa0b1425b4b6d8eb623c2233cdbd08ce3782290c25104aa12b62568ee0899314842644b63a22e21a25abd117129901a6109821700d119f633e844d27a12c360db8b0c969715242d7406180ca01825a4c5770ae214e25a0c4df24bd2cfe3779148967b19e431086f5115a15c422c91350b4a111c29c4b39814e0b3c8cf4b37923e079a595c97303cd2c7604f8595051d2c3611990f8949f03540144a139602109457949efa46a248a0f5c37104320ac486f41af834e44140d781ea8997069c11184ca93db10a44f649ad893219940ff9272935302b407a47bf8f7e129a4d2c56104a623824d0c5930a71158e2b19386933b112c2fc811a933306dc7ef83ef016e101241cc343167a20e2001c003189d26560018cca9323000c660461f8006187a4c7c003249526260018b40930b000c5c641f9800607e2267c003099d26060018bce9063000c418497980064d9a4bac003283125ce00191f08c67000c31941b3800606ca4b8c00328c925b6001925092d7000c76f496780062c324b1c0031695257e0018b3e92bb000c595495980064f0a4aac003290d253e00193cc9293000c7ad494380064b7a49fc003259d24f600190769277000c8e84937800649da498c003203524b60018b629253000c94c4927800641ca491c00322c1248600191f2923f000c90a491d80063e8248cc003217d244e00190aa9223000c82d490f800640ca485c0031f7524260018fb88053000c0144539800614e247fc8ff052a376247fce67052e371a46ec8dd1f5123ee00183970f9a411493a48f7949e2b223edc4f50872317c62b8c5918b6103c3ed48f39b6a0c1c6ef48ef9b66373a473c00300fa304c07c48e180063f842c981f891bb0a841518e0891ab00d405483c091a32dbc73748a18a6a148c298852b1141233612b825104a60c1c72a48cb90e221e4117841291930eac9f78035223923161288255078923061ad8a4d0f0d22ee26a8a0684bb082c12e48b784ae094c61d48918446224223ac51f08e922ce2dc8910915b19e4355488d894a5002046c08d11190ed60dc83b4893b127461b455589661552285c22f0a1522ae3798b84914f4fc425b489da7c612da2e2c0951d090ff62e283fc912f010465d4895808233ca449c003055212dc85d405389da014a448c6e5163911d6293847483af089c0eb488d8b1e284a388c3470e2116fe12b85be8f2f1b943cb469b8dca1a6a445c5b71ae1221e1c6927a910b087459b487ba21a2db243bc25104aa21b67f98e7890bb094412a88418b563b9a41fc53f0b3d06b60d690fc904f03343b5473b89d612dc1c7825704a61bcc94387a50f3a07ec39d8756901b1bac7db476f8b721bbc836876f10811f4e25b82c3058a21aa3c8c7d309c21e423e9c8bd09b622fa3c8c4df13251e3e336866f0ce24f4c4a5478d8f3a41043d2838f017a08ac41f831103f51cee314873a8eb71c0c8a6474784ae094c1a689068d2f095c1298d1e8d27095c1298bd10a6a148c298852b2152241c4504537840240a2294c2510042095400988c4897711ac43844b7919612dc34993fd0a5212ec213853710f91a4e465869327fa216a349c8cb04ae094c12a86011ffa0ae436986cf041249b41b888f111ae234c46782d905a63c0a25dc4bb04a609547fe897a896f12dc475453784a609547fe4533a8360dea297c6e728bd14a625b88cb097614a4264c4c910f114a625b88cb09761486215842912ed143e8d2912b0993109443744bb81ae17343e944b791961804129825505720804363850e895b379c254c29b1cf1119e17d81d088471b8c2cd8694804f070401343b78922192a1dac2e306e10ece4ef89d70916276a1cdc5471fcd001e2f580070c250c2600193dc847b08bc21285b70029070e24e807482e312343ad414780724d1c1e040ed800619fc3418e6c81d722b449284dd1241009e12b82550d0a0dc2011c221043e21aa00ec16902da364a00ac6f120dd000e46884230ba2)) (q (ReplayFast.packedGroup 6 0xac0d185230a6216bc43b41a38d5200ac43b41258172102a020c4df035d00ae29a852300564e9c8d586268057008c013c8f110b610ac4754023801617042bc85350a4641e42eb86268017002c42d8027004601043ad802a823f35d49318d8a81d33afc72982fd1d9901064bd8969084e464c4cf402790b6008c0058535004a148c009802712f6109c4cf91c9229a4e9c25584af0df2189c592402790b6002c0139157005723ac21388de804f008400980b907320e141bd80210a62009c1ff81a88047002c264802b10de008c8d58882804712dc2dc85d10dc6464ca58919304ae09548e4914d22ca216436181fd00460dc4434402b896e16e402082cd085246ac4bf86e30056464c4ad402ba53a1e748d5897f00564e9c4be402b84ae094c12a914d22ca1b1436181fd03fe0cc41b8893315522512005c4b7001600ac0d182cd023e0494074411f859a1bbc2dc903681d3002c08f81a3039200ac89293bf01d212dc16692c30986131411684b7017a0b3453c83c30dde13ac25b85b9071e095c12984890bba3f1c40e88130c5211ac989904102820abc1888331090a24d2074c1a30016047c01584b7059a1bbc2dc80e922a9072625b897f12b60de41ba88b914da2512074c22d096e02f4166872901d207244bf895b06f2029c45c41c9845a02f4166872901d21bbc40285051b7e13ac1c79125277e02240f6846d03f6072427387f50f6e51fc986876e83db02f416685b92432204c820906d055e4c347e183cc8347047c005802b0dde12dc4378883034621ac1bc837510b221a411182c7034a09fc8f48775100a1f3c9898e5117f646b40a0846d091221d41e18871088212020d1c02b096e002c1658125a50e1e8c40c88b2823f002c01586ef09d612dc2dc838f023e21bc09282cb0a1e2d64943822f21e2136c34684890f4a1e7443a87570f9e18a48d683c308d64a944384125896e21ac09288592456476a08fc02b045a002c37784b70b36143405186890ba20944291853104aa1e02015c4b7001616e408f82cd034607b40158965048e269a015c1ed034612dc08f800b059a00ac2dc91c9116a231c123c59b262107b60d1802b001607b425b89a7117e0dcc5ab41ed8346002c41e85d104a2148c010853104aa004c05c8780834700ac0d183790bbe22fa0d1c4b7023e02f400582cd0b72094412a8247034607b44ad4247896e02f416685b904a209544b281eda6220a9497041a3896e047c05e800b059a00ac2dc91cb116a1bc498892e1253a165c05187a50f9e44dc892411f8056002c2e884b710b221bc43c811f11060de41bb94b10f9221a413f81ed247219b433983e522d221d208fc5d1024a52c408f4125896e0dcc5b1411f896e16e4435859b21e208dc11388568057002c015811f10de21e409288688047069425b80c509e2095c129802310d60e7c3d2879d262641049718141055e18a4188833110cd04960d284b70b720b1c88b827f110648e48f486f907ca1dc482087930f3a204c1b291470d5a19b4339886b0bb621d42cb84d120a61144355411f823e00ac0e28382823f002c015821f096e02f416680a701d21c8c820906d096e09fc8d5894c80db38cc71182fd1c1900ae005802b00da087c25b80bd059a009c0538b7925c21c943a2811f134e25bc4cd81a712560744090923f1145047e01081c5002602e412b825104aa0dd4a0d81a308ce246a036c1c50ba212dc128802104aa004c4418375017252c4435846f233100ae0058027096e16e401582cd017a48ea015c6e3096e21d433784df0b36440c428400b896e01b4015800b10fa2db4291802104aa004c0928247023e22d445882c52256009c3c888c70b5611da08fc22d096e047c16280a716f21c9c40187a323b64a1c4b789410cf60c2a123c4b7017a253445f896516721b7c37386ed134e268c33d85ab0c421aaa092c06d0056002c5b684b7024a253445f80a7004e0dd410f8b791326269c39281a70f2207a63a29224824b00840058013017212dc036802b10fa094412a822d024a22c4162802706ea22f4463846f254d049611684b7023e029c5bc87230e4e1f2c40191db024a25144ab91eb07ca06a62d58408824b009c1ba899a823f08b425b80a70e922de2036c02b00162db425b838f10b221bc429887910d2088c27880c50b76009c43a81a709ba01b41ba888310c6476c37292a70cde105492787fd099634742ce85990eae182446683e7024a047c2ab848680db1f4c895886a8057002c43e835f0706008400980b910b9002e25b8255114e002c1b98379005607a44ab402b80160dcc453887d16da12dc1c78257048e094c0d4802b12ee21544a689250b7609fc8f487710f260d8416c893917a21a5c3a38987113601b44d1402b86e6095c12982c9128a0ebc4a38bd1125e1e3c015862d09750ebe1b983790592251437283af005619b4337894b096e16ec6f883e524ba122c25dc57912a50ebe315862f12a61d1c497402b896e16ec372822d09d60e3c3ab884510161ff439187770f9e4edca5191f720ca00ac38742c9896e09540f4c27f1dc106a625b838f04ae094c437887910d2218c27885bb0dca19c413f91e90eea1dc43b988050f9e1e4c36091ad06c2473c16c81e910ce141c5e884ba8017229c43e8b6d096e002c437887910d613c42dd86f316b24a1c89587a50f3a) (q (ReplayFast.packedGroup 6 0xf8422c846714e6149c2f3857b0c8a512c6668c47196619b426444cb97762f245e2868d17ad11b631584cb07860f8c0c785570d2e407c6398cbd178632cc236866d00aa4c9c0d180e117c11a5e31782170db20afca25466d999a311c17e8ca88c5f19b410b86d900d20afc2d185ab001618ac08e855706661b4436a84f509f215bc2bc862f075e063c22983e106b218141729119281a0e0c50381c5010a1a5c80f8cbd178632cc5f080e111a91a5e34b84f309ee2c4c9f28b051fba28fa34bce370c164f92336c2170db20afc2ab906908d918be2bc862b09960f0c10986d508b20f8c539818b24c118ae23086d50426117c53983310cd212cc1ac446da03e311c8dc8cb288d713d427b846b20a211b461344cb8aae132c6938c551a02151401d8c490f6a1d8c31591b9262e0c1c66a8c21031e068c2028bef26b24e5a315cd270a8a340462487b50ec600ec22c8a73262e3352265c55709ea13e42af83df20b20f6c025801708c211645038a730c4618ac6298bc91a0a334c2a282fd09963daa315c55f20b2012c1ef85570a8615fc2af8c5907be2eec82c804b285e311a2bfc54307721ed43b1862b178a15fc9c6462b80764c5a311c461191231b468b8bd70a8e15fe99392d501b6097e0ae940c80d315fc034825f1a4d01a62bf806904be3402034c57f00d21a44691825f8c5e100a034c66d0a8a31243d8881104be1774311845f08b20f6c034462394e6306420191b70c56102a2eec54505fa4be22bfc66d04be0f0c1d686970d8215142bf8069183e302c22f8c490ab210d453985dd0bd63062034c66904261b540c783e100d2102c2018043012e4e2c2988029021a49822efc02f0c4515fe1d6845908ce10d453985e70afe15646428c7d18ee00ec17e80268aff151412485dd1892344466982fd0c2a208428c857f0b02340c9ac8c948bbb151412487ab0f621464408861505fa17742bf85810bbe4d6464746c18cda355c20183e5053a329234bc66d0d5a151c3608c8900aa1a5c1f08bd71a6e50bc66646c18cda097c356854700760f043d583ad04921a446428c330ab21a5c2298d410bd2102c9ce84028d5b345c3488d108d2f155c33683ad0492119c2f386971c7e1a446448d170ab231243d585190afe160465246978cda116421a8d571a221774346c54505fa46e2336c5570533100c633935905323102317c3db0816119c315c52d27150a6614c8c4684bf155c08e825f18da30f4633853d049618ac2ed862f18aa0eb42ac87550f663fbc629462f87b611822edc5e90bd6176c62d462b8afe160462b93591881097e12f85410a8a355a12fc037023a155c12f45df89ee13d466b90511a51177627b84f519ce41446a0425f88be29cc23591b904be345c6888cd30ebe1a4497d45db94e6312a2ebcc59052a32622ceca070816003c5c74599896611822abc4f509f209848269047250514a60b5816d178d148681a85d88a1f326c14e8d408a1b02fc2db859b0e5514169ac840109a7303c14e8c328997039465944c980764242262c22f091618ac41c44c399b6119466a44bb831e19a41ae43498a9e084c36a832d0662158448c8348818b0e2c0628751239d121e22a84571a5a130469d447798be342466f8d3b04b634b2237c1450e7111b66a1830718b511ae2358c39180e0bf460c446ba76233ac17d8c6c88cf11848db8458882b2c4c3058b108827188484e43e7819a485a1d7c5a30b5214e21b0c5a50b5a18ca188c00f002e0274041819123350c2e01e9210859b0e4438285fe855f0ccc5328a4c84a309442bc82af14d6122c53142af891a1e62128cb8914ce15e45cc424783c63f3a0e4c0d101aa24da0d1c10d187d009e2a186910e264182012c54b0cc24e8a011ca9d09be2dca010c0a724fd002e46782cd0046095c012801b04a2008412a80130016020c45382af035e216c44488f501c207241a282471d0239c405c860b06ba0de447c400b914e009c8f788eb059a008c18888f50616068c11d90290016009c2e085e504ae09441b085ab11f2182c7408f49031e2ed21b0c4890016009c2e0830b0bca095c12a848b11c6280c0a78b8722961b3410483710b5610048ae83828623009c8f782cd04ae094c5e890a90d2e053419983310c520c4443588cb11010c461298257029a0cc431490a906661a5c5e8802723de0b3446d88eb11ea238c115841286170b34013802304ae094c36287050fa645140d1428385060cc2166c579004d0b261838e34804f216c013882a855f095c12882a59e063cfc17e8e78848f095c12881ed9b7a378417e8dee83533c9c17e8f0083470d5452e81a8804f068ca58825703da42dc1239221004d091e25b80bd11b623c411582470b7248b45ae829f25c103a612b825104a603a2123c33511a507b60d194b10046191412b802504a2148c2988255002607247408e5f1cde0bfc2f58e0d027e07946de829f1cfe407c73983b90f62204430786890b5d07260e48ee9176a04fc0f2829b1bdd072617e83071db2388c09f81e5053637820d7c25704a2047a0d1c0210026068c1bc88a701724e9c01385208347289c3a38023096e23c44698889059a0cdc0d483a3034612c48cb80268353095c128802b9e3a39c417e8efe8047229c011802a834712dc291853111e2216c47c85b90b5e445c2cd852911ae4c441b988da8057) (ReplayFast.packedGroup 6 0x81467c84f309ee13d41f18cf500b600fc27e802917420fdc9c042ab84b601a410984f70daa13d427c8cef217a0cbc1558ccf05bb41447d38458855701a46768cef0c560f7c5e38cf50abe416402582dd19e200c41dd87ab0fae096c9b48cf708aa33fc2a182aa85bb01a42008cfd0a7e0aaea178cac84b701a427b84f509f24aec00c825b19de098e2af83d884b701a4676820d042e084c1028cf918361ea43da871f0f561c3422d8a730daa0cb427b84f52576007c01c86d90d9213cc27c825b221233d45038c7b09fa4ddc15f8cad19e24d642008c9119fa179415585d316a5096e034820d042e084c1028cf90a524c845e341ab88ca1bc498c8c7082cb01a410b8213040a083467c8c5f1f4e057e6848cdf025b151c17a91b88253152c0d5406982be096409684f709f201a485e82530db2085c0b285610a96198485283e300b645e45fe812906ba4a8c4ca8fcb0bee4d642648476825301a40b2856109ee13e485e812d0a96198485283e3211a0c3402d8bfd0ba2057c1298213041a13d40ae818b01024aec1de80ff003e267434485ab140e14e420192750afa4d640e2812904b6151c0a384d284b7334c17d8c1e82531414094825f04b61cc46888515271d096e094825f0e5a4cfc66941c7807e04fa0b2c06909ee13e485e812d07c604b422c806908c2119c293810f0db2085c102818b02ca428a0d5c51f08cd0596473917882bf057c2ab8c5282bf05940af8069025a1184233851f04c631b42a183b90f62204429685e7214a1914307937d0d1216bc633415f80d204b40b2846108ce057c08784f709f242f42bc852707c6062c01f90a322f20d74424813e82cb057c03482530ac2155c22a85f70a96198460385390c4e42943d4857d0b461a242e887af18ce203c41f415f825a13dc27c8069217a099c22c845b0ac2155c2a58661214a1f6c1f193590316428c8969178825b01a413386d90d9213d427c84b109660f8423584510a9642942ab825b025a10e45dd8c5318b60eb40168051077604143d587d706b20c5c625824f26d21c2c2388c56825b096c01b8249096201a4235854b214a1744228860707c212cc24484f709f242f419984f309d20d6418683172756071c6808bb3179234146838cd3075a01442f882fb05ba2b243be864d0e6a1f743ea8715106604ac096843f0356057c0b284dd03f62dac05f8432838f11ac228825b00d212c42598359062e4eac01b854b214a10dc1f084f709f242f412983bb0f561ed407e87d70e6e071c09681c527560c3436c86c9041a179435483490706179c84082dd26b2336c99e8cd6838f151c17d81c7178a3364028942f1951096e2358557096201a42a590a508a210dc1f084b309ee13e485e86d90d9213d460f8bb71842309c1d58031077601443d58c0704920d6418b8c1904b6041c611870b08e302149cd85e488db13dc27a84f9002e00649ae83fe88d710dc22f8a73086a0f8425880690db2085c27a84f90ac211ac2028a0726b2005c9d2446b8ac2099c236840321da42542e8846b08e211cc8dd8d1688e7132c2a284f709f242f48dd8d011966341402880e51ed511c663684391776314c62c8c57188e301c7f7840f01ca3482236c6d90d9213d427c809707fe10042f28982886f12cc25880690db21b2427a84f908ae114c21b85e50806102c4c19388886f094c36886d50ac243b41d78605039b0c5c1ac41c798420bec66a412589b62a0a060c03917a901a603485570cc2049422b845107b60f8423681c726b2073421b80c11816307c60a8bb700aa151ca1744378bae32f20e6cc97052a32d20e3c125096601a433082130daa100c83c85f924c10306092820500d2198422b86d1041a4d640608025193a0dc49c581e7070503069ac8069024a155c330845708a20f6c23683330d121aa4205938b038e030428741c7992a0a7468840c18afa00dc12484e90a8e318c3d587b10ff20304642829d18dd03063b2870d020a0eb402a8559079a0f2c28c847308e203042f885ed086e139c27181c7039a13fc25c888704dd11b636c821709e613d427c8c3d180e314c62d8c5518b2092c01c83ab020a01542ac83bb0f561ebc386870b101e0f341e59377010a315c9cd83ff26b2319c2be8c9d0582310429f85190d120a0421b859f084a2d3212fc0390e6604b2092c6d50426097c22d8a73066201a4330854b077a1aa427b84f52576007c0088213040a0d641aa819901020de4092425f80d2155c22a862f04be100423684770d520092236c0690cc211b431786df0d820f8a12fc62f008611b403484550aae097c61e8c6718a6316c62f853f07721eac38686f118aa157c82c801703ca02e212fc62f0e2e1c3c12f471780d2198410986d503160d640d183308e1f0f0c1f146f188ca0f3212fc62f08da01a4330825f0dbf157c82c80172655097e6808d1b18fe097c5e586c18316132212fcc630f6a1c7c01d804f04be01ca34bc4651df118be236862e8d1b162c336c6a90b5d18be31584f509f2281c1f1800f002e4dd2315c4f509f2157c82c8017140d132627984f7188911b610b820501f201a423684032716149436c86c90bca4092236c0690cc241e4330821704261b542fc833122fa0d62034c217040a18ac03480f901f602b41f0807908b2119c29a898480d318bc03485490aae1b6410b82bf08da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2044a2d8a22841b0934106872d0f5604ac7f7816917ad09365e28ceb02d24d8a106c0fd041a06ae2f581ab27f108365eb816926c106ae2a18fef26c61ec419f92f48113084c03486d50252117c539832d000e0eb427a84f919da307c68b8cd3060a093c08185eb035608345e4805102d235ac095835f0e5a1cd43858825010a213c688939b1a0602240478bed17ea3252106c10300d233b41828007221231f42ac8055061e4ecc3bd876704d906ae60f815f006e415462941298252057c0b2c3e10009057e0af803900622eda0afcc1f005a2f22094c15f02ca04a4629416582be307c00284511a0e04140348ced000e0c041f08bc902d20f320afc12902be46ec002845118b6301c0828069189a00141f083bb17761ed40b48bf082bf04a4002865f0a9601a40af8c4d180e0bdc62593a30d520a620afc0050cbe152c034816506020bec66793a30d5233f414e815f19210596002865f0a9601a460d82f518324e8c3548c33053a303c0afd359080504a627a84f914ee1672003c00507b601a46778d01025231540af845708a2308468c8039020a001c0b287b50e6e049c0e78a7717dd059600283db0f523082003c3db02d2001a0afc00507b604a462a8d0100d233bc693854321ee117c6108a731fde0c1466a87ab0f62040c2f580fd10224d8c9fc833f0c2504a600283db1a0201a4677854700760f043da8763274246e4610830308ae349a003c3e117950016034821309ee1b5427c81ab000a083400390bd07be057c197804b0252093422a90e705560b741a4803b18c61eac07e8165179a2f1416b8bbe82cb4c3c0b243499a122f240b7802f00e50b7638d871f01fa1ed4631936f19a6341c16bc30f05ea1c82126c00702be18ac1ef8005035611642368403049a4254155cc5f18a610e49bf8bba849b001c0af820d00d21b5410984f709f242f41978129009618ac1ef800503560964311857f1a121d745e4412989ee13d416e4007841a00140d58069042613dc36a84f51a363404003804b0252414422c90e71f4e3154197803b18c6016c3da8bcb0e3e4c3a094c0051a02346c10681ab19aa09348dd8c5521ce349c32385430bd62402003c20d000a06ac003812919aa093617c82f51a4e439c62a4129800a3404155820d025201a410984f7040a1b5427a825720a211648738fa726aa17e462a832f06be318c2b087ab0a721db41b3857d192e09340cf81a305362fba126c561007e09e401482a9010a0932003c0051a02083427b84f5000e3354828845921ce46ec62a4007800a340468d820d035601a410986d505ae0cb48dd8c5521ce50fc6938c7f0c8e150c18780068557083400281ab00320434087815f08b2340466a90e7025a3152106c005035613dc27a92bb08b603fc00c8a7302be34046108cd505ee0aac68d415f89ee13e41314005835601a410984f7040a1b5427a800514e60cb4106819b257600640af8349183e334c0b682f714920c3ca1f8c7c879b4e4438e931c8693057c27b84f5041a4aec07f8461000a29cc0d58349183205b401c87a905560c043da8c4b0e6e29dc09381cf17c90d260af84f709ea083495d8019042601a436a800514e60cb40d5834905ee0bd4603943f20aa302c9bf8bb68693057c27b84f5041a4aec00c80ff00d20814109819b0daa0014539832d035646ec1558c07287e302c1878a4902de41545db42ab82da096e01c936082bf13dc27a820d257603fc230800514e606ac6848cdf18560bdc12f81cf17ee29dc0af8c5e841b001453981ab08aa46dc2f3820d1a12337c6a782f90a860ee43d888110c2a1a446a491672376317a106c005236e179c22a8a730356096c3879055041a191c2a183b90f62204430982f90606312a106cceb18da08348dd425b800a1b5403486c908aa19ac53981ab19a6345c17c8c74841b0be417a8c6c800b116c22c90e7000a317c6848c630f561edc1069359193e096c9c5829b17ed096e9ac8c9f0b120a746a4420d88b2116c23b8d2d090e4d549868367193d001622d84590356001403490e7041a084c36a825b065a4d5408683c307c6158412986d9042e016c01f802904f20a147e5425b88b611640d5800521ce08347d3910904b6316c6298c4b17764ebc01887ee84b7096c683812d19b5096e12d8cd317924ebc0b78051005e4c943ef425b8076318c3d587b50fae1c7c9d78ba71789083603482130daa0cbc6408c3d18fa3e9c6318c770f561f5c9d7400588b2116c1e1806904261b54133832f1f4e00141e6820d0de2130c683830f094e1da43d983b918c6124c29f8c5b17e642546a0420d88b6116403486d50426099c1978fa71a12337c187820d0772240c3d5420d9a12116422d854721ce317a002c45908b61c343d580051a120ee463184930a7e317c5fb90951a91001638687ab0f7a1ee403486d50426099c1978fa7078608342618cd319b60ee41dd8515000a10f2106c7c10e320c3c25341ab80d2085c1098205041a33e41558349199e0fdc63d825b035633da12dc06907ee31ec155825b19da11548db8cff0a5a150c1dc87ab0e1a33d49bb8cf126b24e2c6488be9052e32b21fbc0690692084c36a832d05560f0c88483e286930aac1e1825b00d2083410b8213040a33e409484f70daa13d412b9051021a116467b8fa70bf2119419785610a7201a410682170426) (ReplayFast.packedGroup 6 0xe1232ec6250a71195632a865d05bd21b66f982a11d2121ae61482ba90d3259c089860490cf007c0ad48639bee0a8474b42e185c2372414b8e6890bb0a5415088f290b70aa425b83970b160acc417485985be0dc4261864290af25d40f34855872e3f2c2ab885386da02749b9485186da0862427c6a10d4e0b7a10ac203042a03ea423c09901b1211658e8406908305fc0c482188f2f2b845598a87161e1e5c58b483f9c8236940b58f80907b024c05c48398ad222ba417c7c70b5d20960b781691c9920866c381691c3d204e1338bbd09860c94407c5d70a71202e13d89730ffb242c10c47fb803225e23fbc3b3059e2bac577848b15cd1fd624d924c8fa702543e992228fdf05ac3d4904f00011f7ea5c90968fbb02542ca8d5f25a60ffa3edc397056615843e390a4885f13f4217943507751e161ed85e309e61e123eac03d00b649d404182310bd11f4e04a846d03be018c24347cf84623f023e5c10d0e611f2655e82d1158d1f1e31984368f8b1a8c27447c18322060427a47bd8322060410c47bb847e03e23dcd49f12911ede24891268f5f25cc10c479d821a00a23ccc54d292d0cf60d3866f06791d7e3af88d08f2702d4397479186020c14740478f93021cb23c6c3011cf11e2e00580b90f0324247ff477d9592271452045bb8b7649723bdce390eef388479e47759b963adc73e47738d4213223b8c63b075d1dbe101821501f11db64c084d08ed30c041828eb48ecf1b1436985e48ebf0c1c5da475d9c163caa3abce7d1dca0a747a54751a0aa4a2c3c34749a55a4abc78d46d78dae1b2c33542d783f20b5a0afc5bd02bd1d1e81083fe8e7728944364735a342028c47f8e7905363b82398c4c305dd1cb62c883fe81db0e4c07682de8e573fec8a890508e470e4438284c88e3b338418382fb1ed11c6e0de8719837200a238bc20123611c561ca814d04310d3e1a7870f8c6e442a36fc83102ad1b762208a0c8db30d9c7fd46d580c6017c10c46d1884a26f2364c05900f2015c23643bf8a8e0efa360c2ff27f10e861d0907527b51ae601f85de8d5b17043b5841f2571195e2b091090bc624a429c863b05bd193606b90c6863b0e4418f831d0b3e18be04e82188c570e440e984d309862682311c6230c5605bc0b58e0e8c5735e40b68d668c473ebc6be461595ea136c57e41eb94ba2ae49768ac8800b00140f542cd800a0b32030c00500c1184e002921086170014185460f800a26922b1c0050ac50c4600283108bff001459b45fd800a23822f6c00528a917a600288fa8bbf0014a0e45db800a2ffa2ebc0051a19174e0028d2e8b3f00146494003800a000a2cec005132115fe00286568aaf001460e4529800a1e2a287c0051541141600286b889ff0014a2344f9800a4f2a0d9c005036513de002943c89eb001454544f3800a17fa274c0052859138e002920c89a70014a314185800a0612265c0051c95132600293d6898700142fe44b9800a4a7a243c0051261044e002811288ef001448f4473800a484a238c00521e50ade00282b688db00147fc446b800a211a233c005211510f60028fd68873001482b4437800a24421fbc0051fc10f360028fec875b001480a4349800a3f22084c00502110b7e00286dc8433001410c42dd8466255216dc6a907090b5e319866a85573a2c1878e5a853300140ec941c84db00142c788e084bf149c2fd91790661093627e87f70771085e32390908427016c8b7420d88562bda102c0e100dd06ae2f882de832f069c68e418d87c6157c2bd41658a3e15ea011c5430045057e2d185e48257153c346412980b633a2034c02f265d014e4de89bb09162702028c00d2479001600282da80470bfc861400782060bdc0954005800a0f84002805308ae04a468b806919da001c1818022800f04a45e4800500a6115c68b84531a0e001c2ef8023a1ee314a003c00702522f24028800500a6115c68b84f309ea1ab4011916703ca314c5f685451ed6038468240238046138426d8a9a825300141f0815f000a014c22b8165031a057c094800500a6114c003854321ee316c2ed8bbb00a200c441b932721221eac3da80fd0e3e4c84106815d0e42065a0c6c15f00a606340d590f7177506ae09482f90a86057c029800700a200c441b93270f6a1c7c990815d21ee065e62581a317ba037c623418d82be0014029845702cb43dc636415f825200140298457000e151c01d8c490f6a1c7c8dc830305ea33ac0b28bd7264205740af4165831a057e0d18c0105423332094c00500d204a41f08bc68253014c034812921ee3132094c00500a6115c0348cff0a8620dc3da871f006204a4034800500a6115c67f82fd199e001c028932100e205740d18be901c233d2094c00500a6115c0348cff08a633dc2f48165178e00c40138cfd22ce46ec6264053800a0f8402940899fde1eac07e81030355014e044821300d21b54094845f14e60cb400382170d9208140cb815f00a6306c61c8bb7183217ac17c90910c8a309481480fb182a03944fd420d867e4c82029ca73086a01a427984f509f208345d88cff199e150c7f785eb105e0bfc081825f21861eac3da87b1004e2fa407e881119fa100467a861500a633c420784e117210836539820d060a0bdc675420d94e613cc27b84f5041a03fc081844f178a33ac2f381690a863fbc5ea87b1038a)) (q (ReplayFast.packedGroup 6 0x25421c85050a9232bc1e693730cae21d4818835a87cf1a0c33f8b4883730b1c1f386590d1a515c1d2823f072206e442884010d42175c16f84c90b9e03348ba841c90a31a340dc82c707ce198449583091f0506e605a81b907051f962a4893483730b1c346945707ce196405687e5016634943348661047e24ac2b88577103600a40dc888f0346403422e47e58722519c2cf43e78d1a260c5b89457047e05cc1f382c706b20e941c8892b016602d4056896310361f941c188510ee71dcc8764851930621441ff840290a322b433c883f8992409240dc07923391f968b7802911f60ed2346c579016a141416387c90d191f6e457873f12951f261ac823f072217842f1928d0b560e0c4b4856f1bba25541f089e702ee23ec1e6873f86360dc2346c35d058d141628288290af205ca282c2c7063b15e41ae42c78a0a0e4411f8a6528264fcc3638983058e0c740658899057e1f34148856117d6214218ec505058e020453293f313061f94a0986c30d8a2dc4864817701921c5c8b7804303ca45fc1c185bf06e10b1e2828a6527e6260ca0986c7047e0e4416380cb11320afc3e682910ac20db410c8dc5063a40c2163c0b50a0a4fcc53287e51662260c5b8904728261b1449583a7058e00f41ef83e10752217462242c78a0a4fcc53287e51662411c4c18b711036504c36183a702ee23cc39f897902de068c1b882c68a0b256c86585048b97010c0ce4505816a14142a4895b113a172c89e912d02e624b41bd8c3505d21aa4a3694768b97256c2828caf0a9222742e585af0fb62364258868c8b974dec282c97b12b622743e4803d01e201e41f08505227a1b4c363817902e624b4437866a8a0b032c44e85c5012a00a42e5856104f6141446b89832779172e065889d057e236436381790b96171c16b47c982ee25ec4ad9047016602b43e4913d2806206c367837b06e224846e647c9815a256c1cb85c512fe270c3e4883f07c63ecc46583848f9302b44bf89c30ac202cc4f3895b12f622742bd89830a3e0a441b387c91316264493c8029021e264c1ed92970fba100a4c9c5610af6152c22c49919f66190c24d83e293170cb4028827a8f9302b44bd898305220d9c4bf85610af6152c2e289e7208e1f241c28cd113160cb43629134931715842bd854b0f92281429d80db04f6261e025932692ff25ec4ad80cb113a0afc46c86c702f2172c2e384b105ad25ee4bd895a92fb158436a880a92f725d480342c3955a0b0c5734979a08e1d6440d895302da0f84870495ba8ae15e4a2b80b526f605cc4ad945692ef17944bac6f7070925be2a185471c7e3ae24b4c54b09d2189a4b2c173105125860b9895b8bca1bdca04495789d213cc22e468d8b164dac34686330d4e19aa4aac46108b2043ca36412f82d204ba41fc5c5012a270c2bf42a38c460a8c412883e90c3031c430495391e6206c0b4875892a31b4c363866a929b26141ab8112823304647f8494b87260b7c453c3ad114d251e4288528928b4a2c4299305018e08624a0d32b0f1524e69958356926b175c2d7491b8672290a477c5931235217605681568d0b1a14a2c42979c6e217447782971cc1206e40d8eef052a3a5240dc2a3103524ce75185da926300f4751830a925f153c64e85ae9123494c6224797908a3b9a163c79711220b1c2cd8ab68b5b16b42d28874925712dc16388f091231e5c1638890924b13a49384719847e0e440778963015a02d438c82188a6314c429185ae923f273c19b89b090cf005c43348b584320c8619082de854322d414a82a11bad246e1b7828c92230fcc3b543b784520eda482c49b08c1240e58686868e331c641c14891954e2adc53d8891156124060068ea30da923fe11981e691f71b341b5833091e72764151945091c72c74201443d8dee2384350843c91c3170c15484b7072e168437b85a70d42237e43a82de91b7143c37d86a111370e5c15d8fcb00be22fa287d28f186a514a1dec397047e05dc287428581022eac5138e5700fe05cc3fd823b055212dc1ba8367050a0db4a5489090c1612cc49b88dd03360e941de851b11350c760b987fb055212dc1cb80cb047e01f415f831d28261b0c37d88d70b3a0e0a46bc273055212dc1cb8367050a0db448580048ff7005c3fd48d19d2e3a0c17f8e0e91730b4c45c88d1295123561cb82df0c82220a18ec3a3063923465bd8905175523361b6888691971bd426948c7855212dc1cb82df057e21d42b4827a8e0f2eac1698121043a395c370860b120a0d14463932311721c1c16f864113a10b4e4d882d31475231e5d58a5b06b2218c74b8f55281a390a167cabd059e2732461c5c3055212dc1cb86fd0c660b7a45fc46704f522f657882cf13c122e64ed82d3161d22d66e18e648897112c1d748b181c603946ac82951ab522be2c388a78cfe14e23fdc00d0ff518f65d1863d0a7118b63168339020120ee26d883a8e3b338438e940b1d69228e92090bc8c0b1814089844302b5227e279845e91370aa425b8397050a0dbc01482df023611142258642913344f43639412911f0ba41b886830a71221e6af840891070e5c2b19048904b20946b7816d1b61220637a88ac90fb0db40ee838090f313cc08d487790c20e0a43ac63f0c7614e2438c2a9096e0e5c142836d12120862029ca0f00a51d66a5a87588b23164416f486f8c32) (ReplayFast.packedGroup 6 0x14ec0bc81570326060c05889cb0b860e5c2b7862b120233a4169462b8162272c2e181570bca1bdc0bc85750a76060c0058ffd08330d54143837c85a7490c2f286f7070a0df40ee800482af14ec05889cb072e3f440bc800b0e0636ec7d591ef0fee055c158862b05a625d420c81db0f9d0b4e05890071395055e0a785750b863f5410080cf01a6055c0cc893b06aa0a1c1bd415787be01fc16981568e0714ec05889cb0b860e5c0bc87cd265615bc2ba87031f9a1c1c480819919d200f492185e51d461bdc002837c8e0f170c11889768e07170c3e6932b00163f547fe92470402083c0cc867d24e914ee0bc84b30a7515b604e942a8a773f440588179139614ec95686051f5615b432388dd23de1fdc315819d08aa3fa40f5462b87be494c88446058162331c4ef456d816205e47e889cb0a763eac0058fd50402083c06780d3033e066c1ef89851d3e47bc3fb453b8b86002c3e6932b0a0a14ec7ea85610faa2fac84489768a770f8438b45058f1600f40ce42d38d8a179215ed43f131d05e60bc840a848f22441ac41798162411c282853b072e091c334940d02f20ea43ac870307460d3449888f302d60b4c151d10f1ffa034ca1f41798162196433083970016171421c81790b86171c49682b502464ef472e83a3069a0d9c00686050119091e282824709620a8a123c0b10a0a14ec38187012052091c1698201072e005c04a942712f20af40d181d2854702c4282853b0e061c04814824705a60e5c823932b0d1a0a8a123c2010e02002c2b9856d0b86443c7ea862b048e0034a1f47038a0a02c42bc81228a77141405885792895141682380b102e614141f0870307221df43e6932b0f6e0e8c38382bb11e6158448083db17fa20342bd9025175614ec70a8e13140a0394a08480d8e064a8c3be47078e061edc1d281730efa0e4482380b10b8a13249518983204a4ef41b3837306ea1c1a3dbc0b102e61df43e6932b0e0614141f090470f6e3f2c4a9820127da0b4a3dbc7030efa0e9c05892a31cae260c9de837306ea22e23bec0b102e6512c41487028ee702c442f8a288e070d74058817313961f3499583970cae048c28283e1208e002c4a985e50e061bdc597887d1f461dcc158943f0432242c05b83848ee702c409181730a0a272c1ed864d0aea15bc1f090470f9a4cac32b8953001625dc33ec7cd016e100c4c7859507fe19f484b450582e6411c05885050ee60e441d189310efa1f3499587b705a6203447983a902d61d62406c98301620e941c88173208e17149de84c906ce0dcc1ba90250e0f2dec38394a88f6f05cc3b98505074a17923bec5050ee60e940b980b10bca512a3b9c35d0a0b05cc82380b10a0a0e5c3e6932b0d1a0a8c32b92a305a51a3640389308caf339405889b08a0b02c4a2588291395136684b8408850f0a1c1b3848590ea0cc221ec09708050b960908ac885a313a444f42c5846a4fb2161c0b1136a0b143be82c3068a2cca161c91b148d0abe4c084d901f311f416f40b181620abc495843d0a921204161905507be1414a2b8397019632bc31985af23861a9c35486a1099226541f080810f0603e4335848504660d4c168837b05ca0b8442d83308a0b15241c8823f27e61c0432c85d70b5e1a8426489d5087112062a48b31214a1a9c46c8391037110f615780b1087a0b0c82a83df0902032c8e683e101021e0c3dd8fab00ea0b42240c0b1058641546dd843d055e515c4778391047e4fcc38084c90872163c4ea443d855e02c44c1843d0472020407980cb0d1910f6157898302e602c4161905507be0f846dd8fab087a032c15f8c510ac22244846443d855e02c4a2b92b90f750b0e05880f6855f02c4157839701964ff485985c30586152465790e901ee03e432b843d04660e02161c2af0b86032c05890e90bca03e437b823307090abe2bc80b126ca02c428280f707be1524a4b878307c201f496e82af05c20b0c3dd877311d624fc6228445888a12023b9c505016203dc1f092dd0a92525c15782e105861eec063807d07be168c62286df1112124447a42c3a31e1edc89142af816203dc03587830ede152412a88ef128a162c1e6821b047e21d4418918f2246449c157880d058514162bc80b126ca1412346c239016203cc95c8fd11b7514160b980b101ee1e0c41485e520aa084c362835d065e0abc95641b98ee62cc2058c0b1037245f44958081018e279c11c881b126e02c404083bd84724bda0dcc0b1219602d41de85ab077a02c4200917d0ade47bc94685490372289c1c180b30b461a0c4758597014602cc2d191510a0a1a0e29c82e9127d141647a88a511f223943758223098d0ef605881b9058f289c4b241b9816206e48659456837302d49bd857912c102c61de85490a0a06e465785af0d4e0e5c35084c921da0b1c05886a90cd225521dec2c7037202c4065868d10ba0dd43418fdb1a4a214415991090779217616381b901621a341ae866127762142168c2d1194521461cb913d0b8a10e2058d3fd01960e5c11980ab03ba02c44be8219257e242c1a9468382e61f34341468d83724ff40658397058e02cc0568385047e1a0c33086590d1a1b3c0bc892d103621a4014468d872e167c89e468381960e5c0b98359057e44f418f859e85a319fc168911a8cff28c42468ae68a0b06e49fe8397058e44b485985c30b8a))) (q (q (ReplayFast.packedGroup 6 0x2c49f28fd1023601dc1c8817302ae17842f1906902f213a431d8e37079a182c350905e82f302c483493e5023605cc0ab800b123241e40c98e3682b7046c03b817302ae178c05890290402443c3b9857927ca3f444f18ef2823701dc1c881570bc21524058800b10a6162c0ad817907460b1c27b809926e63a141b387230a720b3414282bd0316046c16842bd8162002c0ab807702b60e440bc8853074613dc04c8e850e460a142f085490b1614e4166937306ce0b1c7e88173057a063c08d844a857b02c4005815700ee056c1c8817910a60e8c27b80991d0a1c8c2f085490b16167c418904907c50a160ab85e100ee02c400585490b160e440bc815b10a60e8c27b80991d0a4dcc46182c705620a1c1ac417982b6055c2c58077072217842f185490162002c9f681ff04023f542b08539098605e40c1c875065905e603b815b27da02c4005815704023f542b085490b1614e42f082bd0c9a0b344298173289e3a1445d415b82ae162c4298077072217842a480b100164a2c8eb92b911de2c7400b801f06ea0f34391876b131221d441883d902f20e8c10c815b030606041f1417980ee0e440ab85e10bc6249400785491f7e05cc058902904760b0c431906903264f9203bc1570bc2178c2a480b1001605e414285790ade0b3c03b910f1ffa082410780d3287e2384409832d0d9a4e52167c5e1058e0d741aa818724f223840d9838480ef055c2f18179072e1784058800b0a9215bc2c5853909d2130c4298579050a459c16991ef062a513c7428ba30fee0dbc16781eb00ed0dbe0bc856f289e0a141cb81570162002c42080d312764dea18ac87523450b4e142817902ae178405882d30ff64282169c1570b16214c2b781730bc2178c2a480b100160dbc244850505a621d44a5915e85a7099c32b85790c0a055c1429167023a05e41cb8173149a50fc4368a590daa0b4c10d814326160c52282c2850912195c0ab85e302f20e5c2f080b1001615242b785390af218148b3811d02e621ac457894b174618a443a8711149a21b452c89ff1fba12ac685436f8162002c0ab8179057a0f8a169c0b1139d0af62a4856f0b1614e41cb85e10bc60af403382b10f0a231c1b79240857b0e5c4358fd5115e2e8c441428582f2055c2f085e30a9202c400582d30ade0af48878ffd0412034ca1f88e1050a106610782010e2e0f840cd42bd8ade0b4c0bc839702e6055c2f085e30a9202c400588530b1614e426184f3083245ac163811b05a20af442a844b8092224a15ec17905a6055c42984190bc60e5c2f080b1001615242b7858b0a7213cc26182c702360b448b5817305790b461cb807f0322224c27b42bd8ade0e5c2f085e30a920f8c0248893131e0af4033883905a110660ab85e302f20e5c2f080b1001615242b7858b0a7213cc27484c30af20b4c8f78fd1096602c4167819d0e3a0f7c74f87f685a705e40b981570bc2178c2a480b1001615bc32b82d3221e3ff4104820f01a650fc4098fd108320f8402488930896046a20cc179221e08042bc860502e602c417085110922342a169c5790c0a195c2b78179072e055c2f085e30a9202c4005858b0a7213a47e8835d02e6055c05882cf068a218c30585ab11790b464a59240850b1f6c1be4173816205cc1cb856f02ae17843e6932b0bc6152400582d10bae0a12168c0b1001605cc0ab85490bc617841cb87cd265615bc1688ffd221e034c3b8943e85a3162c142c2d10a7105ce0b984b3016250340bc81570bc2178c14282bb87220b34274845e852b3f441ab41798162272a0b9c1570bc202c400581790722100414a87cd083e05cc1f1868d0b460aea0b9c56f072217842f18549057a08049f681731ffa3ecc3c2831f101d0af62b785e10a9226543c28fd4852b02c40ab817908020e442f085e30ade0a5411d902905a60af4995817d09e90b4e1ef803d00f6060420d8932857b08ec0cc92d9041e052c3b59022852b02c4a068294855f00f4860868c852b05e41c881570bc2178c4ab82858ade055c058800b075d05e60ab85e10bc602c400589cb072e1f3499581790a0a0b1c2b78285007a01ec7518029075e130c43c42858ade17843e6932b0a0a0b1c1cb8549001606641f18201132a443c7ea852d0f0a1004356417982ae02c42f089cb0f9a0e5ca4585e30a92002c597868d02f215e42b783e306b605cc2d5910d221e3ff443d8401041223543c282af0fb6161c34341798162055c2f089cb0f9a0e5c346865729162cbc9958d0b208e178c2a4800b0c460a542bc856f07c61814248817310423bb20b9c39710a6162c2e280610a72231c5d1904882af05e4259815702f202c40918a2713063f441698dbb0ada05cc11d944b072e002c14282bd058e086404c80d3126d0af61698fd11f56055c05881790246289c72b823b255a40a432386fb219e2372142c15702f202c40918a2713063f441698dbb0ada05cc11d944b072e002c15e834b058e066410c828501320a4215ec23b205206740cd8fa300fe05240a682bc85a7055c0bc80b10246289c4c18173289612cc15dc7cd265608ec282834b058e066401e91091cba0aea163c20f1f9a0afa0abc179058e055a0c9c60b20bd055e2bc80b11396170c1cb8fd102f214ec0ab8183032636ec2ba85e50dee0b4c15888cd0aad0b4e0588fd11b76272c00584188327) (ReplayFast.packedGroup 6 0x1542058721807a020c00b80a312720aba38dce751cee394c73c85058a0a397a38cce271ce60bec78046cb951a13d436585e48e2f1c14875431181320c42388cf271ce60c1c71347078cd248022cfd43b0b3d1c0e456845509a11ab621f8c830e410ca619694691215060e0c1825306511a565758b11068e28e2241c4f309051a363e3861f0dad1a1e30f866a822b045410c41bd803e06f49c1468395a62c4c5628b1106c62b7a328c651210518f631e82de85430e5437b82a10bc919fe08e875e8caf0e542f185a3075e21d426183308ca31b3431e462b8daa09e2311c5750a7118163a385388be30dac27c45338a660e12207c973081d172e4f285ca8bdf099c13b8467977a119a2e5d187122514965e891bf17b50eb6292852d0c860eb2249c6e70d2a474c95040558f320152050c2070142242a054c0350152124a2cfc395121600a410c81150661132e37290fe81eb02d4119903f148a284407a84cb10c1164e05a8a1111fd160e17793de8acb28e4575833b15a5155e33f8aea8a772c1451f848d1625111600b83d8873713fc9358538835f054c22240ed8b861592075cdef1d020a6c77440558af20152074c63301d901be73c8f1f1c56318478940558aae02d402a85930aae14ec2c1808121920324818916f251a17842f1839112d20574200854900ee036c1c180b30b46407c8b891510ade1a0c12b81af01d603a4027806f035306a473940eb81d60e6a0d7cd95035e03aa2c9c557016a01542c185570a76164c81885e30f92504a2c9c0b500aa178c2f0803d047e504c40d83590f92180438c439b9e46365473e839b1d91160e2ab80b50b05161e76d8f131d823c442828f0e8aaf01542f085e301ee1e0c3b7853b0aae43a4a09823f042625142c983730b3e1b342c385cb06624d941ac45cb89f2130c08689028b3f01542f185e101ee1dbc26482df01020f841ac92dd02ae190431d88a1075d164e9b2859300aa03dc2ab90e90426178ca09853b0f060e0c47d83588b2701543c1855721d208fc4a285e3282614ec3b793e701ee178416f808107061cfc1ac45578a761e0c07b8557225a084c2c185930d9a4d945be88c08b2701542f185e101ee1dbc16f808107c2230496e81570c82228416e45838a760e122bec0771bca39cc14d8edc8aaf1e0c1c2805504662e5c4a2453b8b560152032c065029e0f62225c10902261172219c07722ee394a218c34715c9103e38d8380878b172c4b54249860646ea02ac3c5208e01dc1248e7f00aa0f6c12480771e4a3d1c79e85d101b6318c3d687d1086601c627e8f4a80ab01dc1248f2b27d201dc12483c5208e39fc79e85750ade174406d8f2518c61eb43e88431081e3ccc02a8071225a425c3ee844726ad01c603b8249078a411c73f854701b6084c8b789871b2d015603b82491e7a036c2e883c5208e39fc63187ad0fa210c42078f330f6a1c7c2a3803b21663b2c58e805500e214ea124c44b049244b48b7804b04260f1482380db05861ad415e451180ee3fca240d3570fbe357a225c249078a02d404a89c30bca1bdc4148384849309241e290470902144406d80770896394a124c511078a411c1618511049214fc29dc3c5208e01dc2e880db057a0f841d4875709fa30b2240c511078a411c1618511078a411c06d848100ee0f14288829d0492174463190471b0a036c3d687d1086601dc1f08ee309fa1d5a294c4910bdd14461e290b328ce20a45b893070ece11aca044249878a411c39d83c5208e42cc9738b710afa092403b80db1b22144402786b51e3d144603b8ec48493025412a80a300ee00f407880ef07be01e473c8f1f1d8a3ca4014824918c615041d5855906ce25343d585191e0617c479b45058b061412287c53f0d222632282c08f081e4cb49bb4481853a01dc75d844b95220b0e03b82c2851b164c14643eb872a14e443a84c329210f162bc80f720aa3b9c12a876f0f060f14040807900fa0fac36287050dee2df410980cb0b3a0e121f5d0070bca084c36985bd22320cc21e2c0f720aa3b9c88490b310890db603b8bdf198a0a9c621432186420e54477836d11690c861ca828d0a52164c190436f945628c41a18a3c85c32b2c51f834516310b4e6fa82d3053e398a169cdc1053a3752167d475163d0b0e14b8f24857b01dc7fb42a38aba190a0add30502b50a862d085a7121e237a14bc0771c310a162c183ea844b39c48dd8f0c832701dc3ec415b80ee322c9498bde82af01dc1e2411b80723832058c32d03061b143698fb480ef02c400581570a9201dca2581230902289c3228fd10236056c1a6866111b6143c49686890bce064ca068e370542150c86283b8832701dc0ab848102b605e633481738cc211820adc11b016201dc0ab84810246512c380902904023f2c3698c350d5212c4335411b816201dc0ab81230a924dac1ba8bf522bd034e11289c8819f13d4995407782ae02c42f185e102e601dc1c8811b01a64154067823b144e34ac81491090ade062c7fe906902f2130c274829681a7046c03b80cf1a560a8c06791ef0ade046c0b9815700ee3f4439a88b10bc608ec8148a2707221784058906902f2130c2748297031e0b8432883b2819f046c03b817302ae17842f185490162002c0ad83a30ade064c8878ffd0412033c0698839287e252c47088768327056c2b7857906b2)) (q (ReplayFast.packedGroup 6 0x3cf203ec3e100f9091e1bc85ae80fb0934123840500fa11cc00583df05ce1c042b89029040210842c681f912a10b9e126807d20aa0f7c94b84050bd202c40b2847307be1414174800b072225242108209040211dc83c846080fb09341c88247080a02c422693e727e6504c11f87bb0d8611c4063882b130601f41ff893f24de261445d424d80ee0cec173824d019a1e0c8a5807d155e091c20284e5209a10bc1f8857103f240e47d544e58676091c1b784e486770b9c1268247080a02c42c4833b07be1e1442589490d8e17242a482d702c90cee20285890aa20b9c126840d01b6091c058833b085e153c336442f92a21e6219dc36f1e2e3c343b8842f1e31093603b840b05ce1ac48e68783048e10142c4824d07be15242b88075067607e481c864c867702c43c1824708b2505c359833a849b3c5c1268f0c8d63091c202836f1e2e3c3412684e59e364154957424d8aa239c42a38c630f621fe43c39357097e3c6427e824d09ca1a2450442e78816113412384050b12002c82a840d01620b9c1ef9297042617fc1b7857103f2415420680b105ce0f7c94b82130bfe0dbc2b88549080a162400586d712a220ba2ffcf0d1ce23c3c76085098f16318a226c44d081513367388e2505f63bfa226c0b10d621edc28486ff0f710b9e1ef929713d1091e20282e7089a17fc380823f0f76031c1c8878327ce4f2425886610cb215c42c8824707fe10e426684588b2316342c8444d8bfe12c417385ff0cc2113423045ff86b20b9c1c88405016220ac1f089830bfe4f9c3c1807d21d208fc3dd879704264f2406383ff24de043496390ed081517fe28282e905ce02c41f0882b07221cb40e3823503b617fa396c1650722118420590e50b3b409437d869d099111ce06687ba889b14141c881c7046a11ca173c35306ba11343c188b700fa01e42bb83df0c6e0b9a226c3df06a61c1c1ae8661080a02c4005844d252e0fc45a482e90016203c230444da74e0832173c44d10964a5c9ec8959042600a41738330889b10141ae83530f0622dc03e80790cc2199c1ca844d003e031c2ce81c728ed11362b885770c6e00a4396878f07ea2d242268cc2901f00fc485825f08b11cb63968f6109a500ce0198039006a36da3c8c7911c1a0c0c71943dd87821eac3b283dd1e52203440784b106b1203e73c830d101e129c762480fa1460c5c71582fb1e05203673c87f7a3763c7a3efc3071ce91f6e4fc947113e610944fb47d5958a2afc2128ac68f1b1e34715436f86de1f543ecc34729351f564548aee8fa73c7c73c8f3f04923c4a3e8c48d1581159651a8a2f122a28b219dcdb9067610942b247c9821a2d1a368c9bf0da226e23e3ce2b060e3cfa3dcc16508c2301493847b78a0a47240e346b18162083233fc3950c6e175a036c67f00d90e6e358839a8f5b0e5446f477180761dc23afca3b0ebe2bb23ccc3df10951e5e49f87ba8f17400c1e541658a4e059219dca33159e0cec572478589da343a3bec15b109d1dce28f85ae841b297c6358a5f13da0832019cde50066389a3b8c0351b791d7e1a38b148a0b004484744738a0a076c239427d84fa1f4a3aec02f14291d5e03b87568eb301dc3ae46c9802e1b22044c2ff011111be246846e8487088412141b3846206ca3a8c07723f51c8e27b8fde8dbb01dc5ac46038bc21ee21d0c0390741097e301825e8d97031c4d4464d80ee2312300c601131d11d629684748bb7088c80945a78d021b721d7c4f7075d1276214912482a7054c24e44f780aa002a276d3fd0015138e1b3851f0a3a2a3c14844698b4e168402a800b0a71119e133846687ab13bc871429589be11a2142c21d1aa1090e276824284a30e5c27b424780aa275210bc3d524a503b62c284e2816303b42a880550e4202c402a83df0ade15e41f080ed0bc2178c2a882e900160ebc0af835d20a6085c147824702ad085e1c883e10c9902c602a80ed0aa21c8402a83df0ade0f8407685e10a92178c2a882e900160a141c89053205207f40ff8201218e0ebc0af85e7059a13fc27484c3016244247ea828f0bb6055c12880770ea21cd42be8f35052a00ec18182168bb71e3c45d428580aa0f7c2b7857907c203b42f085490bc61544174800b075e057c2ed86cb051e272c1f58a4d05091b2e1cb864d8ff6020c01f89568bb715442f185490bc20154005856f075e19342bc82e927361e3c365828f0bb51b2e1cb87fb118e13cc486464d80aa0f7c2b785790016431c32692b90bb70fac4604505838e042c23942959cea394c2828e76850b39c46f18f0d1e1e3c4c76d8f11010e0a12139cff104e6505a076c05500160a5437b8fd90bca401c36d872300fe01ec3ac80ed0322060436585db12e649d2076c2950dee401c2f2875928ce1d9c391857901da41548bf90eb0cf91d6614a86f7200e41543cb45e9963a3b9a174c00f21810a562f482130816028c1ef83e10e4601ec03f90550aea15bc2bc805500161d640c5819103020a543658933005217047ec841b0e0a2c741f8853905d20df23acc0550ece25048bf8717012a19f60f581928bd3102c1ef83e10e4601ec03f85750ade015400585c30c9a1f3462e89090006170c02a800b18ba08c42f492a324861d64158867c81b34b5c06c47599ffa442418b93de8e8f39cc79282a71bc91cfe03b8e0d1c620a9c6db4723a0aa) (ReplayFast.packedGroup 6 0xf0c16c8af1047a2bf447c82290aee257404942d98cb615e42bb82d924b24dac2d7867f0212054c2c143c38aae11e429d433b8b3622243038a350c3607e406184a9067619c41b98a2e8627010431083910082196c32985710af215dc7e88935078623c418943c38722010432985770af2196c49a81ef0ae23f4416c88f90627171c0fc42d98b363e1427e8f7683df0104303857914722c3c0f78aeb05b2188458942d9844e01dc2cd84930d6e207a0f7c0410c420e442bc8b0f1472010432d86530ae215dc49a8b130b3636940b58e411f0a23ac22a81f91efa16443b68f7509822c1a020c5790aee14044a880410e0219ac26986310c6a40e431981ef145628e451d80c305b2104c51f40c3885610944d880c314650b6625c8817103a1e24402856523b616320f7c0410e0219ac31a81ef0fa22b120f7c57700821c043358635207218cc2098fd10dae254428080410e02134c33681630aee19ac31a90390c6618c431485790a7607bc2468b0115a20b64215842513ae030c57942d98972205c40e8789100a0c4c8ed82d915020dcc56d41ef80821c0433586350a7615dc81c86330c5214044a884d30af23f445878ad303de12e440b878906263de417e8e9083df15e40f793f3041907be38083f10a6e1daa061c3f10c99010636b89510ae215e42bb8041111228e451d8a310de608bc2118a3f018610da020c95100ee15e40208ac5158e2af4246823d1582223455f404192a215c42bb80410dea19ac31a90390187104c34640418a0201dc2b885791fa219149f081ef0452123402080c315da2c5c580901d00ea1e94402874b0786103496294491611103610680f507f22a1ca248d8916110f0e20683cf0bfd030e4a885010126155c578859b111a2b9421285d5254e138457493d314fd024e2bc88ab00ee08f4211853b111a2bf2020c0770af2024c5768b17160240748c48fe925961e9421a8b09100a01049628a8701ea0832049c579115601dc2d985572312024c57283c3084a21347b68da31ef202fc0618e8e8b6701dc11e84230a76462457e442380ee40743d188190f3e208c2cd84b9103e13f490d41ef80ee23a44768aeb161e2c4c1138ba90b361e843cf881f0fc2208c35d86b70b6e16d42d985b908462bdc558860d0c124a5c3aa83c30fd2116421a81ee8cdb35e46d382fd060e366c3e58d6c8c9b256441346138daa45ba2e3c26d032511e603b901d0f3e208c23c84fd255509ce2bb869316ce1afc7f881191fd209cc9a985c707ce0fda209c5a5082501d67d98dc500e91766517858d86e62872290c077213114161b38e04897301dc2cd85d8895301dc2cd842320d61762232d00f2099112e05393b488672e0c2cd81b121ee20921adc0771e2d0c2e17c8e6e855f0abc19b92b6855f2b542cd8ad8838701dc51f8a3b147228cc518859b045e16dc5a8411182220bc208ac9590835044e588842b13bd0426296877281e311943df40b18b1a02c450b8429173502c6212842b1415024e252925280f315242b8882e80b31b442158a6880af3874706829d1c6100d603c857107be0f8401a805703fe080c07881c300160ba428292750a424aeca3b91af03f1015e03c803500ae196c33086212052024c02c87930015024e1c9837c80b301e42b8805703f2196c31086530aee02c449a85910805015e03c803507c2015c02c811508c1016e2198eca80b30e441ca83530dad015e03c805b07c200d401e800b05d2020c93a82af00b2015c25c947708b23fec36484a90dad016e1f08035007a094c972805b0426044c041844b0052239c0498ea912a101e601a807901e2411c39040798162042403c41b9930615240dc86a70b5d044e10480ef061504261c88397072a515c1ad4079806a184c0778079016220ac1f0803d015a00a4084811308b5184e01a80b11056260c01e82e90a0a020c93a80770c260e441ca835b86b61542309c3df07c200f4364847108c206dc2a586df2575045607780f1022917a66088cc90742329a0eec1e303ba0862157c03507220aba2cfcac915720cfc515458d94362ebc2138b9e822b079435c4111822204522a8c395149a32aa290c03d03b2077c30944e582463f544e544a986a619642cf44738d9a4f4a226cabd23ca2b12217ca2d066a28c21eec54f0bae1a742d7433b891a1a6c50e42e7a2a23fea126ce290fbe3cb2123c7911ce238941838f1c842f3fec22c41c7866e2b5a095c2f51c1904a67128f1d05fe3bfa03ec3671dcd00d603b812900fa10146f3803521d22c74770812b053e3cf2095c551095100d601a905505cd00d603e8551080a162401a8505025202c42a48247038e01ba01ac07d006a3cf46f39055054e39e201ac07d1e3e379c01a85511cf2151c1ee807d1e3e154473c8547080a16242cb8de7006a04a41f280b11e72414c1e087ab0f621c34408854907be3ca40958645069a198419d91091d8a3c0c378900d1e6d04ae79c8359214a085c762805314de0f2c290849c825301dc82a812900fa39e46f3824d00fa3c7c73c8de705363b84058824902563cfa094d05500fa3c7c73c85471e260d741a986370c8a379c01a8cb9080a1c1c33386610b220f043d587b10e1a204419d8f0302523b142bb8f3907be3ca492986f11e6e41447fd94170ab6404219dcf1f0a8e3cfc17e8c8685cf01f43bb424d854e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c7208ccb130dc201544ed8e8915a61a0c1c6814325622e544198835160e07ec3d381a70a5e2a141b98aea822f17841d785e3195613a478e40c393be2c4421383e915f5024e03b8f1280eb409c35284c8808f010403a81b11b02011c562809301860dbc901837914fa28ac564833f022e35f47d7837508aa4d547588eaf1d1613743564117a3761bec46786a90d3e36ac7c78f9102d21374153829d1c8a2b0c6fc8ef108aa1c0c49187dc81870dbc1bc8a7d158a045c37d826908ca030c758411786de0de453e8ac523761bec1348f8f0187137456181b91159024e5158d8106de0b842cd8093240624bc0e140939592024c53e859b08ca030c5988eb2818708a41b98abb0ce246ec26584db158646bc5a58f908127166c11486eb00ee138444284cb10061adc9144047808206c40f781c706de01d40498a3d01860de450e80472406046451a812106020bdc7458375022e28ba08ccff1023217e4a114121943a28f41b78a350242385c1ba82f5145e38f408bc117100228da090ca1d06de115430e8625032e04846be8eaf1d623a6c74584dd0062305a090c2f50241065e0869422824336747ab92d5214a3b3a023c36f008e04743b4830505ee41347b484750022508a061c2e10b36182c0909203125e3acc18082f501863932090cf9f02120484727916b0ed104868b38eb505ea3da49a881a306ce381c14d8efa812701040d881ef038e0dbc03a8345047a1bec1bc8a890242024ca09862511ea1bbc08989df032e29e45858ab50cf2250c4c187ac81270d141b7837915120484023c04706de0dd423284591d6a3fec17a8f68808f0dbc17c8093209a098400880470a3e508c71e409385f20c0c1b78e171d160dd4049423d85c22cc48678432836301d41ad409382ca4d4203ac04103a631140b2807506de071c8c486bf16ce4294818820d03de06c42a580931fa20b84598859b1f360c0c75541ef96220d1451c41c7838e28f419c8a2c838f0d140e341d395922b142488a2a80eb3f440208c4500ee01d40e990270aba15842af8b6708fe115480684cc83a701047e88c4503a61164230810f187e1d220e9d0ed213608440dc41b198622c52049cff10232508a03ac1651fa22cc4867809300ea2c5458c859b1f0e3a5417e83071ea6390408682f106ce068c1694075892228ec51f860b00e9024e5878415162601d62cd8f8680833f442bb85790ae201dc020826900ea024c56288cf14562b1c11481b10ca6074c21b85b112e21f546d041d39fa215dc2bc81b10cb6194c563826900ee2b2c49a81d283632b1c515850112a206c49798abd1196134c565859b1076222c5619235157d06c628088cf0e0219ac31981b10b4a3e0a0d8c8cf0e0219ac3198631158e28ac565859b11162afc0d881c38d7a3aca0d8cac7119e1624326841f139a29e4551409380ea010413485710af215dc7e8809303f218dca3481b10cb6070c30c84370c3e25240f741c384d201dc49a823d147228ec5188a3f0a422d64270842b0386287211ec07706822bb40e98af0836301d404981f9008215e42bb8fd10a02254446581b083f32b3421741b180ee4f841c281b1147228ec5188b590856070e07a89b083630d045668aed15d62bc42cd81b111164dac2d7858915ca4f7c8c4872b08b1024e03a80410126188402080750126194c380826900ee15e42bb8935038628ec51f81d38b363d1a0e1c2690ca615dc2bc8701126a15c47e881c328d2074c2fe83a883a7194ca3482690aee15e438089351fa2074c2fc8b4903df163c1d441c3855e3acc41282f51f4e3d9a061cf6726aa068c28240938e0209a42bc85771fa214044a8866b09a618c4049837906ea17b438e8051287e030c15582f506063da2061c8d303dd024e03b82af036216bc2988589012628e451d8a3f01862d6c26d8df1146d024e19b8ad315aa222c567864d083e247c53c8aa480eb0d6c020c5791fa2010403a8093158a28ac979848d02de2b048c487d51af646ec6d4409380ee15c42bc85770126196c0e18889147228ec51892870f46206416b86210c3628fc06184b883872b341a0839504e6155a049c0770af214044a88093147228ec5188335250e28b43cf88cb09a6208c51f81c3173a48d451b40938af22b340b783410aae2bb4575918915ca10946d48daf049235ea03ac0410ae215e42bb83910e02024c56288cf14562b1c246816f158218d416b81530cd64b4429685d704e62b2c03a8ab905de166c6cf830f1b05024e3808577012618843358635207207be209863281271c041c880410ae215e42bb8fd10126181c329893503de28e451d8a3f067607e421283e9146507e62cd84a90d3619c42ec41ef8ae215e40b781f9091a08f413981ef160108f615788251afe3e9c17a8d9e83df05bc81c81ef0a7507e60b785710af223ac5878b1303df166c4128d7f05ea07e46cf826d0346128a049c7010a02254433584d30c6218d481c853b0c66024c51c8a3b018612e440e8815100a208c8ed8b9d143a46bc51b4093866e2b4c2468ad0808315e42bb8fd10082181c329865b01262b1456386211596166c23c8abd072224d474a91bb1ee1024e0208621062607bc02086070af2024c51d8a3108f228fa049c31303de010430385710af2123404988f115da2c5c58081f9248a169c584409383de0c4c020860700ee) (ReplayFast.packedGroup 6 0xc40c1830d0656068c1dd87ab0f6a1d9438f84a7263a386a043c36f0e0a4a8c8fa4041857e16a42d1824100aa002c2f085e30ade01041ed81011ffa0fac092823d0582049403b83af0bc2178c1c884c3059a3c346c68ec11bc63b6c73581171dfe3c5412580870a86041c4644125880201dc2c34101857e17842f1856f075e01041ed85a90b46090402a800b18524c14494894b09e613a43d6862929720b4c11e82c10b56015481483730436080486389df1362276c4f089cd0a52049408042d3812a4cac22f42c193a6142c4e989df13fa273a15fc2bf047a01dc7868d8d1d822a4478d42bf857e015482382c10dee01dc0c98225012a4cac1be836709990b062f2900728ce064a15fc0690e0a40a41008fd500ee3c346c68ec10062092c78d853f07560154005857507b617947898f0f122641842ac85e70f561c3428c93770b023c4458e8eda8143083c05042af8402215a092c615024a109c4f042ab8cf60dea150c21f13790a6e1168223135d09ce5648abf15462b144e686eb0b75049627081248483122403441f98c3a19720e3c90700e906e684d85391062120a0c1c1c70b3d05b62e1860080eb07e4979401d94ae05b400e406980d210ec03a406980d201d4120818323de06e2120c06900ee01d41d38551291606e2034c06928ba01d2034c06900ea0e9c1b78fd10e9101a603a83a700d2411c1b7819280d301dc823809500ea0e9c1f1824126560dbc7868e7118c61ed43d8871f0fce01a2120c055048203ec8178983257101a67868d8d1e2e01d427d8e2514ae0efc03484951dfe3b0423183670185067e233862a814b053c31e839b0da602947d6407580820b4c864804100ea09cc14d82a1144e060c169819d00160aac15782bf046204dc0cf895f07e625aa15fc00b05b625443b5858900f10a8614d827300ea01040c182d320f60a8451391a7057e08c43e7819f029609f215fc00b05b6254403c85a507090aae2a4858b26d618cc37a866b07ba132430f42a180820b4c864804100160aac139804100ea0a6c5138123041a067487b8f1f1e2639e412482db1e7d0a6e020819d21ee0a6c773804105a64324020807505420abe0ce800b0556002c91185710aee0ff41e386c705ad0a8602082d321920a82155c231015e0f12150c273041a010414d819d21ee1cea14dc041033a04e403a85770082067416982ab05e201d4513825505360a8458e8595248e17342b0868d07090a86020819d05560b4c1788406853715c4240840884e715e403a4183840608440cf407580820b4c8be8041033a060c03a90ed0aba04e42a492c9166243dc3be90ed2162152496482d30535060e03a82bf008201542f0800b03063e941c2856f0541060e02a82bf03060104169910f139601d40ce827302720c4c16980550bc20a6e200876b269e09f613183e284e7010403a85e10bc615240a7903b2136080c02a800b075e168c16c407583060afc020819d21ee01d4843814d0cf901d613e8183057e01040ce90f705a641ec1398fa51dce05341ca846d003e025c14d839502ca0e1488f844f06f6116433d807485372d9c35f90a505363f2a13ec1830082067487b8ee700820b4c1398fa5033a09f43b3917e84e70afc0c18041033a43dc33e41838082060c1558273260a06e2155c25505a606748d3908700860254484427383060afc020819d05a60bc41558fa51306095487b82af215204ec09982c104e209cc014418384aa01042b7857505c20e540a683370b16178c2f085390986060a19bc2e100820674169805505e20afc87b80411f4a1d9c15791a285c301dc0208055033a0b4c17882e1057e0c4e0f58f171b1a378c78980e107650aae15f8041033a43dc15542f184aa010c04a9307121211b2170c0550082067481d82030462489c20585750ade09542c585e30bc214e416cc4f30ca10afe020819d047640640cf902902961b0c38286fb02ca20ac15f8269827209a449b42bf808208ec81487050d8e0b4c80c819f029650fc15f839103720674243884485a7080488042c1a7ea45ba13ec055269e09f4887916e855f01f41bd42ab83d61d2214dc6cf0d8e44d49c24273813e1022136c2df0992173a134c1bd0705007678b801d1c59096e21080d522dd08f652c8b3b1e2507be264853883a7173406b82c0838746ec6ba41b18ac21f8a0cbcf271c4e35ac780416d82de05b46b441218206096a08cc54b0af503e68df83e28187228c8df40938c2e1454308404780ee0e7a020c0410126011c515835b00aa26c47e880771cf63ce46b08301024101060238041018615d42b7836f0e0a01540058c4503a6071c35f86411fd23fc42e1894b1ff5030e0498047008201dc02a8c45136228e41f48a33084e3c4a049c077008e015404980c302320d144e680f9003a3584090d40d1c590466023809301860104588805513be2b2403b80f9084e2bec2e0836f0e0a09a42b7857500aa002c08c896909d216ac29c83f1080504667e88f49060639ea07cc0771e71030e1ad8093808e15bc2ba805500160104049836f0e0a31140e981c716ce1afc0ac8fe91fe21abca5588132545024e0238fd10126010402a8c450aea002c0e980c309220f8c08c86f712da16ac20590050146503430e835708b6244c07c4119882a01544ed88950aea01dc1f183cf15ee02fc08c8ff12746)) (q (ReplayFast.packedGroup 6 0x3e0a06cc4df09c22c1a061c21d0541027604e86f70092002c4b686aa813b056c08f8049001602743e493310186054409c81870276062c1bf836906920724449846701b1054618e80c3823e0274998815b0f921c141d1857902a2055c0be818b06960bbc4f580c3241617041d983e282af0e8c382933108f24de41ac81cd06360c6416f85bd0b82170c5009119059e0e0a0a8c373042d02760ad811f0092002c2bc809d0092056c2bc811f00160e4438283a30bca3f642b78575129e244c22181510276062c1f183d900c23a8c205409d863a11640c583e3026604ec0c3817d06aa15bc3b3815705061b1c8df8271123a0cfc49b809d04a1056e08f84b300925034205411f823e118207cc21301f1055e2ba856f0ece0d542f290070b7a244ca0b825f01f20a0a0a8c359006a0f8c85e804a823f047c02484b109660d743828fd924861d9c98a82df0816100c04b8f60823f002c0248575096212cc1ae870524861d9c98a82df1226111c22f40cf980a414c9e7838481870bac39840a99e923c1417e8e7a811f070c6c740859c923c02024c049011e19843348084811f01242b8800b0a9219a433086590cce023c18480a922d6030c2d2853909961164a0b844307c6047c067840505b6105c222411f83ca489c021837b107a506a067c15b0871030e0bc80488153012400586690cc21964333808f06120e441a882df07c6002c265947706f2503432482da811f15e42a48b4b021224d49b585890cfe0e441cb8393177a18e44e5824b075633245e08c8b196e013c8ec8031011e1eac3da870b0ec603fc1798ca7020612e46089167188502862eb82d8809302a405080490d461a7417084ef072a0d52050c0a1006a06540c584608143012405086db0d8e1b3c17040a180920bc425980a900160d741ac86a70d420e4405040a980922cc2050c5ad05bd012e3698bd10662055454b40498092002c3548c9d045501262d58049009602162308065831600d2025c049032a00d2024c00b010a15242b785e30bc202a41f180a1009205342464049801602142b785e30bc202a41f180a122d60d541c8823b009205f406783e30bc2178c2b7854923de05740058139027604cc1c1892900960f5c31e8ba30b1609a2025c00b02da17842f1873107c645ac1d6824108ca098c0258077203e12b40ab857d00ca030c102811f0681030e21180e1252101966ae92d51ba1012611d83910bc2002c8c0907f033201840a480651772100402483f2814350cc0dc80a0815312cc04240a18ad63ecc8df80c306960e1482485d2810b0d741c883590bc2178c2b7854900160e8c0d885a3075e123443a82cd0986081c0a8894b070602141f18413238a1192042c00b0bc215242f1856f06b2168c43a894b0706455c0e2835d074606c424682c7041e0c840aa8391075e130c8b5848907b6431c15d813d08c65034050808507ca09cc03b857d0e6a047c0f680e1015106c61ae83a307220d642f085e30ade1524a1981b1063e14e44a583830576076c09a813d123a08620dcc54904ce50cc0d88bbd0a7206e41ed84fe8363099c5de858b0bae0c7c0d844ef8722167459844eba78a28821a0c34115910c5627584ef09e22e2215cc2b90c0505fe18a817e88ff198486744139fd2501a115c54f0cc243942f185e10bea25a43d6839106a9039e115913f01cd0d064fb848b13e9038e1a080e308250c5623f831489d30ac4423429980ee1d1a074c57301d1082e105829887ab1b8c1ea44cb89622cf2010c07700410ede1a283b6898312ac23044798d8611e225cc5450eb912a627b89988947035490340478dce011a1b6c15b06d90ad62c782b4892b095c3ce449380160154478448d89ee195a243c39310b1120e129880a890313b47fa40c589e20312002c393000903a637e80e885771c1415d428784aa0a1a19ec4df067911fe12b8812853307f414c43d5885214321c6c38d07a90a56110829483ef01dc0fb44798d9e17c2236cb0b09ba2c42233c06107c5119620683f281272044049440d87a61032231c13d026a00a2071c0e501c6358a217c42f1d990a6e114829a856b0ad495c443b912610de4968fca87a30f442e4841a886737a40b58d5c885f386c1838e52884736146e980e11dc1104e6ca80e11bd51036068842087fb38348dd8e2685d70e4c17543f38052034448843eb840219921e2c08100690f0e1d287088767018413143a79652118215cc89305710e7e24d921c87372c6458884e115110d0679d8dfd01be36b219fc8931f950cee49f91a6866f3e9c806845a86271b44533842914e903460688a4e85070a0c1aa42f1a1de0f8a170c4c921d90b6e2028417140d0b662b18538808315e402042d787220e5c4e58caa85a7005c9b942c1a2fe07aa010c22d00410afe259806880833f44020417f90ea45fa020c2c100821c5c15f81eb02ba0154034818902fe01dc7388f131e1a36341698a590a8e3b52169ccab019d0b068668040857f45fc31d855d075e1d9a14fc0990c5d090695c8946847b02dc0578908843705fc0ffc4f52445049608684f8822f1a1458e8bd280831d6c020410192261792020c5790081021e03b81008083021c020836f0ade178c2a485e100aa002c81481ff0cae060a080ce311c3a0a7c6db40878aea01a41ed840b00ee010402280870ece01043ac82c3057a) (ReplayFast.packedGroup 6 0x97e3ca882d0c9d08a65c588350c9d020e1e2808282db05b49ed41bd878a08a2048c0cd012105f61c3817c80bb13dc02e401b803606f212ec3c507d108e61499194843f1be445641c989320722061c2230185085602f84e884170f1436541ff84f6149c129851b086e09d203cc57900f107de3be8ee6837b0034206414b89da10ea052c3ef104d02763108f8280c307dc2ba87171fa206f4382823b0722015400585e51fb2490c2de8913096602742fb80610316116a030c4b3001602941f1800d002e052c030828f21b220f477341f7837a4a8a052c4b3014a09f20dec1b10e2d06d610e821f044226da0cbc6e303ed06261188b2a82e715fc21c806882b701dc719414985ea08aa09fc1e501ab010c9cc8387031204fa048c00b070e0804107809101aa118c0ff413d815e00a2091c0770eea37ac1538f4a81d31b6c36386d30bc21f92037c0cb0279015e11884bd04ba12f411c8057046212f4698910907be01fc96680e9033625440a48421209a12f44a88081144e18044f482470fb601ba074c081001601fc03d8973097a08c46988033038a0d440c08219072e18e44f485e908ea0bb202bc4bd02e61062019c2310102002c1c981b5097a04e4698825f006606642e9819b08e241541a8857907ce01fc024843900ae224c01480d10622527c0de4057838a020409180ff02b6057415a8056806712f411c84bd0272052412f82311a6206d40c0850106e60ddc019837108ea160a019c07f097a04e412f818106ce08541bb837312a23f44107835f04620714040800b02ba2424438828901d22d2c4f4820b203e00cc0cb80c10e7d097e09c8231097a0976330819b0102002c49340578586051c02b42398102002c11c42158102002c11e41958102002c23b896a816b106c15a841c80271a9c1e2801307c612c405a86a100aa0b8205ac3c50429004e06c80b3078a004c07a808107b609a2009c26d078a015429584b70552004c202903f016a12c487640b5878a01541f184591ebe213c131819480271a84009826d0102100405a8269096e0aa429a852b04aa01541ed849b0962097c5498aab05be097424392fc84db0e542d28549078a020402a80f713ce02d4136887504e24b24427427189622552136c8b7105509a647e846084c71964034425f893612c415141f78b72166c0fb421b90ce0a7a0bfc701069a1dfa0afc055009205fc2b780550bc617842a4800b02bd05fe2d5817f00aa002c0d88069006a442403d871709ca272c20c817b070905fe02a804902fe15bc2bc821b0bc61784034905507be00d48848717075e13cc0f58e711e1e3c3478b8ec11e2a1a5c631417f8ade01542f185e10a92002c0d8815f80d200d40af817e84a30804107819a847304e449383fa843715e41ca839100aa0d541c8839503d60b5a049cfef060a024c3d8412f860204ba017c545005e4ca20c4c1890102086a115c0771e1508a63e082e882fb50340f2818702fa07fa062c081016a0312105c9e900d907d69de856d03cd01762e083cf083647e42ba856f00b907561e883af080506ce0f980dd03a905ee01f808302f606ca0f8c383058a0df20f7c51f0a364e4a0d7c6f70a961a742d085e10f8a07ba085ce851f0503ce079810a82a7015404e4143910e3b9a08bc1af0aaa0342087c03500d1042e25083cf03ea0fac21040f3879e1b1c36984a10fd9036604080c5806a03da055c081006a03dc0408035015603cc08e823f07220ccc05181e5187e068c02885df0216043c06580cd018a0364258827c81b313ec0408055026a311408b80d904163f741154117947a28ac50e947b226228fc7e98a3681b308a423787390a0e2a040f894bc818b054c29283588157464c079811d047e0e440408a3901562c441a68ad3028608e409f85df26f22a14085810f02a602ec06580cd043a2ac457b831501b22c4c1ba8fd315be2c1c56e86730189036610e834d15a62b1406c8b21050a2b7c0d38117160d08e60408035209502ae4758081006a03cc199864506b202ac02a8b0f0dd2191456280811472047411f8391027e177c9bc8a850216043c05d80cb019a149410e8ab1062a311457f838f028a4c8c3a08415034e3f4c583422ba96e2c52105ca1315fd04f6040803501f504d609a86ef1c7504d658786e9162103ce021803f01ed02ae09a813d047e0e44040893f01e6082c05587fc842f164413640ed81da2d2a0e3c1c706dd081e4a892c8840b0b2c5a788b2839b1bd41b085a50d0d0366344835114720714330815d16262a1406c88eb09621c041c88461074e1164a3684470cb22d241fa85d70811072622089ad0cca1b3476841c385be0c6c2f641b985fe4fea0d8c0550091068604a8a18832b11f42b385fb0c8506362368a8882b725bc0d040c785561aaa040c08102b602d4063415b818e28448ae40c78102031c0c6823900aa056c09d8133105624fc07d418d896a503a0adc14d25ed031e04080c7057d032624f814f0335031e0ad805522fa082406380c901de06540c7813b0b7e24dc12a85230a660d440c6419582b645f4077820f077905e626e875082b702040ad84b32225056e040817902b604cc09d835100aa20ac19d417982b604cc09d8a110676095412b853282db150c389415b847212cc5aa41578d9a1b0c1ee4151a5a6357c148868109a1047e1c2837b0cf6))) (q (q (ReplayFast.packedGroup 6 0xe2e180690ff6043c0f586f70e0a1b1402a800b03ea15845f58003070907d62bc82c083d7057c80341e384120aba0e7c0771c49019e2b5806704b5071e2bc8333058a0dba0d8c15f0362032a0dec4b3033d06be82a8068833f08ec0a693a8820343942a586f7035e0402097cf131b2238ac78f812f1e6d050e02a800b07e5022e03b8f4f053a3ba2026c04d011504c604a92748023004419b8131002201a431086250bf2095c18d80eb12264b22098c62500221aa41e28131164e44e403e40118d3e1a94008814300aa067c26980eb0c7e04620cfc6a502861a7c35486250bf2095c4ac892d0da6015410b8402802300440bdc6a9081500462fc82ef00224bfc132837506ce1aa4098808102f6197c526417b81024bc40c941438d5204c42054137839e38aa098c1310d4a17e412b8625020104c631086250bf2015c9cc82ef0d4a1a7c12b898303f2156c3d64125855212dc496405780ae1a7c0928057026e036c09890270da6066209bc6a500ad04c602b812501b6080c3b39026824b1aa402b411b8d3a1a8c0d7827080470a24011411185121d4a085c28903f503ae352869f040500de01b811b1ce500de01d80371c4d034624a8328813338ac78f8075879239e202bc10b00ae43dc1bc811100ea0ddc0f281e103b61a9c350826f024a026406881cb00d211ec13480eb26e630a4193821a81d71e1c7e5819f038d02661bb807500ae042c353812503ca044487b8379041e02643c38285026203aa04cc09926e503ae107837700ea015c08586a7024a09bc35081db03c20444062800b06f20a1409b8893033e42a41b081ea81a3061401a40758216044403b805721ee0314005837923961a241bb81e503c2076c06881cb00ea05340a1878701d615f41b787710c8a25242f3929482871614369807721ee0a2c8f19445248e08343e940758b0a1b3c363807721ee002c92a826700ea1e1c015937323ae005ca22924702f61f6c0348489089901d636386d300ea07ac134866a81a3015c0ed81e103ca1b3c36386d30222042c87b80c500160de410782b502861e1c1978075026204dc06882b882870adc0cf4111818a0124085c05706ee079487b814280af0de41bb8fd1053e015c84e810b0dee1bd44c18165037a078c9de8110837b3b9c3a482a103e9042e02b93bb053e3f441bb83790d560a4c7f28ee70e920a8c0de810b0462007c127828485270a7c02b86ab0cee19d484e8fd106ee0314005837903c64ef4184811183260a4c1b7841902210a8e7f28ee70e9206f4150c23106dd015e14f86a70d42152406d82a10af6015c01a84b100d10a8635386a101b611a42f0824108bd0a7e062804906f216641ae86f5018a002c18486aa8527064c1b791a303d50a460368317048d048e09193bd0ead0a3e12f827a83bb17bc2b4827b05a6226a09ec0c5001604f2075c07701d507260ee8380836b072436286c303690a2603b8896850b01d4359836e850701fc03d893b0f010a062a5865f0af5040e23f86a5020509f634885dc84e744a41fd40cb87b6032c07dc3e10081013e02780fa84cf097c133422b80ee2e4a0e1c3670385056e468827302b60bec115427385fa0b220dec2731d09038607081bc84eb03843de419581c2065210dc0e1043509ce070829e81db038407641af81c206ba10bc0e1042d070e07081c281430384050427181c20b82092c0e10249067e070819e82230384088415781c2055a0eec0e103b901e6070807884df0384427426d81c225a2134c0e11081099e07088be84c7038432a425f81c21b5212dc0e10905093e07084f88497038427a424181c213ca0c2c0e1030908a607084c284330384238421181c20fda102c0e10799080e07082de8397038410c41b9878a428a0bcc1a702f106d693984412285066607080550016401423581f882e70384159860e8067289c0b98033069e0e120b9c34f06f905b6070817282cf1b34453410381c220fc34f847e81fb038411887ae81df138474640db81c2132205ad297163a02d2065c5c1252e096a055c0e10481016e0538a86809f411c06588e301c203bc15e80cb04020824309805b009e092c03b808100aa036c16183ab006202cc06280fd015634cc1d48e7f1cbe19a41ed906110561d643d5893f0ab21d9407f870b05022a7c13740ab81c2032c10082090c2601dc04080db0fde040c0d180ab0a65016e03b805a820738346998e1a81fb01dc03483db1cd61ad499385471cfd03960da89c709d5038603b810318222ef413383950332028c3b7816702da329c0dc80fd1956415417b830f1782010407280e113e106e60cc80a306d905b631c839307224c249998cbf199204142a18fef0f6220440b68c0d18121f0a0b6c307060a310c07e8caa82cf0664051876f182218e41c8816d198a072c0b39309197e0ec498089c682cf0664051836d194e30440cc81cb177a08441ca80fd19560bdc0b3830f1532292482a908882db05b40cccbdf208e0d5a0b6c0a30a260db2081d0f7070e0db207ec21104060e541c890f720aa0d4c1aa8669033103961ca839707222c6c5af820516c1037e0b49348811737b40708f3c809b037c0728dfe807301540408a3a804717ac016816d1fde3b0c347868b0f561ed439b83a10046087407e81b9034a1b04081824f00720eac530825f06ca08a4026808b0e15) (ReplayFast.packedGroup 6 0x3740a28b0a802b005427d805d026a2c540238a89044601ec0c69151172a454c1f28afb084a01fc4ef8081188a141c033880880ff01dc053849d222247da03dc05d162a011c544807b2266277a03dc01509f6017409a8b15008e2a24111808100ce202459f818f0a05019e3d393c106ea2bba00ac04715122b8c03b805d162a088c47a807b15de4a1c03387a513be1e6c1e2807f13de2bec21285b70dba0054244833300d101fe0238a8909f62c2c0c681792306028c1f2840480f72b8c02e8b15008e2a2427d88f50df602640898425047e2bec03783c512462ad47ca8b0b014645ea033c05d162a10ac16a803a80bb01544ef80471512029c03b912f15f647dc39387a30e4a1d14111928715de0dd457181a503a201840b0404780fe035c58a805513be039c2138afb00ce2bbc11784fb008e1e9403d805d095220146228b0b09b62192073c0d7162a01544ef80fd00ce2bbc117807700ae2c6402387a522562d6439484db09122c2c03484a902e5035e03b84fb018a044c01d406789f6019c0c489df0226109c58a80b795f602be382813680cf019c0738b1480cf01fc11a859b03622ad442489df045a019c05b80af22b902de116859b11ea028c11e83d515f6035c0e580af836e4a9c585406783622ad442489df045a08d40a080a3016e02bc1ea8afb01ae4a5c20f806707e239740e94141947a06c455a884913be1bbc11a84fb11ea400426d83731616078c0db81cb03ce47140a0811d090243d419983590e72056462241b1a22e0dcc5714015802a2bba0c4c055162a10948ad8afa82e701ac8328afa81fb01544ef80e700f60d72073c05513be1c1403b8173007502ee3ad8b1080ff015c58c407b80ee23d44938231027212cc49e819b00d601fc03d8061066603f40c48aef0176028c37980e682e7109c09b8afa81bb01544ef8b812256426421380dd15f60a5402e8b02828b2c4402a89df225642642138afb0b820fbc7d8841b04120f3c62285550e4503ce0b98b191512051425780f2828b2fe40b940f3962a4cec01d8aef23ba1e943a58a3d04422fe44ef842915f603cc9048b031616051426f81b3048505ce58a8b1915de2a24588839b28fa277c0408173156a0b2c84c912b031f1224622842504ba2bea0b9cb1515122bbc58c8b1128fa277c040839b00ee42648958c45084a3a1c57d4161947a0b94544410b900a176c8ed879b0e9608746c481a722c60584208810a81ef088c270859b04561adc68a404f809e03da0b7c9591095052e1be814980ae0dea09bc1b11fb104be0ad8040805700ac0a4830b1d010436184809c802f15bc311400d802e003440383c51d460862082c47325dd03c6373842d0ef103b6338874d215d0286148842e813301dc01d4033810200cc9cc8a9480eb06ec43f403b80ea00ec0ae8034807700ec78f80a101323c4c3c691bc8133028473c80991e7e00ec78f8e2b077e009478140a1a0aa01d604c8f3f240601d479c803b1c5636440b58f1f01323cfc73c92d5077e3b1478180a11e261e348dd40a18bf2094c2a586610202429204cc03b1fa2026201dd0f71e7604bc01d8e791e3e041479b8c630f561f5c330854b00ea3ce40128f03275e10fc79484bf0abe02849b48ee11e5e095484b9357013e17cc1e9841701d609b41d284630709028607880ed014103c635480a1853a3cf201dc12f0a9639e478f803b00ea3ce478980f11b2246ec0b78c6305ea4b543da8f031d8a1c7c12b810d0bf23e9c9aa80110fe60c940b9836b2746144432d80a081e33c4c097854b020a3cdc73c80751e7200fc40682f51e0604342fc8fa70fe6052c186821307be3b140788f28825f041403a8458820b041473c84551e7e3cec79e8f1f18c61ec4408827d053a3c0c36c8ee0820b041422a80ed00260122082cf1f1cf23c4c12484551e7d01d60828e2b08a601d2082cfd11cf2047408287c710190416228807587c2364479b80751e7e115c7158f1f1e7600b4082812f0aa6063c78981690e6638ac0938045026d063e03a8f3f03c204be1f080751e7e115c73c81f5025d01d60fd81f90c0e063c03a8e2a831f0f846c88e79005e3c4c0c7860704060a940d181b883df07bc85242039cf22f9c78f41fb8c0e01d487b8e2a83f31d843d983e11b22476478f41e18aa601140f0417382e636420fac6631cf238ac3fb82fb1e0617e40089079193a1deca1b851083c34bac0dcc0f70092102a012c011004901d679f8f1f1fa201d20b9d3211e5103b6024805501d9056e001916e80b3016418940639fa23f3403180770449018e7e88fcd00c601dc738406384b21584031827b06463f340b981b902b505ce2b0825900c609ec1918fcd02e601dc26641b98ac22fac0dc90f700c609ec1918fcd03c105ce031916f1f9a083c2b084570a96000c2bd81730c3604947e541e180ee01a422b802a83b7076c0f081ca826f04dc6f341eb829e127c8f04149860605220d7d0510d7e40320c5c0771b19001601a80550af2057c2e187fb00c201dc001807f0ade15d480386f724860644163800b03161f3405c802912e60d541be83b505c60014143418b806a01fc80386f71fa2062c01b806102ba170c3fd805500160a6439f840f0f520b443da80ff0e6e28240934003835e015403b810f02be170c0018e711e360a7476d874900d2002c09887cd0505)) (q (ReplayFast.packedGroup 6 0x3262b0815b0af5030e2ae855b04de4a3a05ec00502a5017602e832a816f04a418282f91c4502ce1ed80b48097091c0d1802a804b02cc94740058206009402580610cc20d540a680810016025c2a5856f016e327424280bd018609cc00291788187012c03080b7070902f60308139070902de02586610102002c30e81008097012c08140ada0163832025c6610a96019c02484f706b20d7401a83a50096172c2f2404b812e09b42e183e301f2012a04bc0ad0016197c2a580b70a4e14b42fa85f30c3a059425982050806102c06680970c0a51341ff40b78cbe152c31380ad0016197c2a5810105024b242ae80ea815b197c2a58055078a0f6c05b84510c3a20ac4c180d9023605bc20180ad07fe05dc7e940b780aa197c86740b39056046a048c56117d6071c031405d80c60cb202dd15122d20dea01cc0c30536034a010c0b300ba2c3c04880150042124451d848b160202dc06e8b17017a0714372803913ba08b41a58ad5158e0d8c3058ae1172a2c2402d833c816702dc02e8b0f012200540108491147608ec2458b0101ba2c5c05e84e10072277411680c9023a2b1c076891715c22e545844021816e037458b805d161e02f42708091002a00e44ee85db0ffe208c5638b690cde2c240598020816f02f4048801501ba2c5c02e8b0f15da02dc51d875f194102de05e80dd162e2bb402e8b0f09c2024400a8039092603a4244848b1602053c077912b016e0832077c091002a0174587848b16022bb405e80dd162e00e44f480f118ca03ba078ce87041903a605e80dd162e2bb402e8b0f09c2024400a94a1158d02f65438091002a2b1c05e80e9068a0ce451d8ad5027206f2074c0bd01ba2c5c5638091002a182c02e8b0f0072277411680e9147612441db84db161202cc3168b4315aa0e7c58040b380ba2c3c01c80b281d302f406e8b17158e2a1c04880150072277402e8b0f045a04e40748b0909b6192c244819f06e62b541b18ae081d302f4048801501ba2c5c563860b150e00e44ee805d161e08b40db81eb16022d0c059c20d01660e7205ec0dd162e2b1c04880150c162a1c02e8b0f15da02f41a184c5147649145808105161102f6048801515da0d1c02e8b0f0922057406e8b1700722774563835d166a0d6c24d8b008123024404c402189c20082048c0e900ee017458780dd162e1b9401c89dd045a124c10684b1073a2c2433780f1150e016c5c081a7276a0cf457687430c0e1fac0bf8b4522c62b5421a83e508ba101c251841f0122010c9cc83f31566453c2d880bd071a2c02078c0dd162e01745878039041a03a41ce8b0909b601dc4ee822d0816100c0519047158e0fc40798aed01e239f4183927c81e70dcc09140e980ee037458b803913ba0174587822d0b2e03a40798b0909b635dc5768701046a012481440f38b2e03a406e91af0aee16ba074c07700ba2c3c06e8b170dca00e44ee822d150e016c2708b412502210c5848af922a62b8206ec49301ba038e258810d0ae201240e640dd81c628ec02b805d161e2b1c06e823b0df60dd457090290072277402d8a87158e1bec1a5804915aa03a4584946f276903a608188ac81bb2bb40718a3b00ba2c3c06e87f10f4a1ca43a5803900ae2a1c02e8b0f13ba124c02d844b10e62c244f78af881c72e0c01c815d00ae277402d805d161e005424883f901c603a41ad40e380ba2c3c249803902ba015c543801528862c241fc8491026a2774116835d06ea1bec5708923034a2be40e8903d294501768d5805d01e62c0202ecb1701c6017424c8b09279e137c54340f3895e28ec8c993a7002a2bb458b803913ba123c59a8ac681c703cc8c98aed274e0054376803913ba038c05184af1476075c56340f3a3922a1a071c4af006a038a01cc03901ce2bb2074c4b1093600545c18fdd1601039e11f8081006a004c027403980ee2fe40748a87161e039c01c874f162d00e658780e701d22a1c1cc8081250e42643d087a509ba1cf43a58b0901e61d7c01c40f38926132a01cc0e9150e137458480e70de60e6401c8081158e0fe41ae8175165a073c1ad806b0146114c5088fd281d3124c16e40e78072122424880150072057403b810f01ce2c0419991cd161e40743d284a504ba2be48e68b0f0026020401a83890072124c07a810d150e2c5c330944902162c22073c33301ce1e8439e8081006a00e48e68b0f02e204742c983f881cf00e411382ad203a1b9c58791c3162d03761998343066a00543878ad481af14742968589022903362bc80cb1fb21c141ae40bb830e0912024c0490027004c2a483c500aa03a492c816d166102de1e78117229502ce0248597001627bc8ac83ef284248d48a981d5162e2acc57090f504fe1a64543400587c20012045c08b1d0102962878517004d01fe2e0814280f71b0c0b3406f8c422202033c0112745006e2a690a48033006400d405d893206d2023c72f023d004e3548012802b00545889193002a2c448e48047002a2c448d580f2808f02ec00ac047002a01dc0338aef00ba03ca010c02123b607cc0f487fe80cf005458c8047151201dc0338b1500aa277c0539281016d019e00a8b19008e2a2437284fb0736088c07b859b0226109411f8afb041601bc1e280cd1f2a068455a80a30166065c2638ae3161602941f786850946259a02ec04709f600541cd8b191512) (q (ReplayFast.packedGroup 6 0x74014805701aa01dc007845f00f2411c01b810300020f6c24d803b005e02d41ce808b052e1d5c22780278bce009a00ec04500f2015c03b8de9020651b4230807714ee0ea4085800500390116051802980f2102a009ca53005210ac015400f8026003c53b817a801f01dc0078045023a004400284cc808b0bdc18080111cdd003e02b800f0c92013404c802d804a102a007c04f00ee073c0168045005a188405d802d0aa63efc0078a77010e3a1435280db0c3a1362016c04f039e01dc123802d016e012403c80c5010d013e0028012809b115c0094049866601dc823804b01b20116008812b1c45000e001807a8043000c010404180060f0a01fc00300b100c600180b0805f000c3ea402b8006295200cc00316e9004e8d5800b0026117c00c84588027002c9dd801300ae00c4229802f208e041c04c80770f9a06bc01540318026241482880771fa201b2017c00b0815004e0188013004a114c03b802e802722b437d814b008201dc0178013007e1a12020c8ad0df6052c0e0821f0062015c03b802f0082114c100804f030a01a2020c8ad0df6052c0e0867900b642749dd8031088e1124017801308a61a145bb90f70082012c0fb40418e2a04ec04d8194807f052c08390f700f900c633c92d309aa052c0fe86fb2052012445640138cf2004c26b805b10a61bec4564013805e43dc80f80570202017c25f8689191a165404f8d5f035207b40158ef50ada05441ba93ef0092110422980c70f6201bc10f80a90ff2004c2738fa30102029c029402f806200cc03c8461115a1bec062802e806701b46468050806301e40188fd10e2100c645686fb02964b4c0168685201a0c34000853d08c20ee43d587651fa2028425383db049900be25884b3005a0d7405b402d80063f44123804900023a040368f2708c20f843348d9907b600ec796802d1d9a2a442848429004100b600181ee803701d400cc1090815002605a935680033c940048f1b00323d3c2a5802d1cfe00040968f09003603640f2803300cd006600c8d97000200bc0328f1a805f00b41248e7e805b006482a8d96803701f49aa40199e4a00c4035800107761ed43b190f71cfe002478d802f1e9e115c03440098002041c205400180023f4473f80051e9e3c941e48e308003011400c8f471c6200fc6cb8f1b02d200b479280410f6a1c7c03980010012037c7a78a770099006601f8d971c623c6c016801b1d962e9438f87b50031006e0018e311e363c946308e7f00361914718803f1b2e05a401d8f25005a01c424b403f806a000c0108f251c620f7c01d87a9095e1eac07a803f0e1a084c07540459cfe3c947188c611e3501067928e311fde025c7a740198f523c9200bc00501dd000e00180170815000e0018035003203b400180c300c20e1200cc00301c200d403f80b8800702f42bc82bf0082000c0e380fd019645ba001d047008201dc786818b000600640188045012e03e2022c0171e36174405240198032018c07680170122020c02e9047032604141b381c8800715d400b8f1b1e1a062c01880410ba23f140018045012e02960258f1d014a3c62065c08306dd03261318c9c818b138c13040bb802e4e7a057c13901ed00e60ae80388123005c3b34083802e4a8a03fc0050272166203dcb75008e2c8c0d68b7280f301d4012c0cf0017005c00580dd002e055c06280e904220092005c077002e01242a4807500d2081c1ef803b00f601e400580fa80f7005c03d4075802e12c403d405f963a034a028c2e700e900fe94b80fa8033014400c803f017a0f7c20c90c680a3006401f80bd01960672021c3c7017100662bc8019015e0d7200cc575008615e42e08019006a03240204043802e033201fc0170086014409b87050af2170400c803f06ba04ba028c13b0b820064099807e807f00fc041404380be12ec1f080410086102c3b380908087102c25983e1008215bc02180bb0d8a1b1c028827904f61f3406840bb89660f84020900700a245ba02fc56f09660f8495180bb008209dc8b7805f02aa076c02840bb812e054a048c0430ac2077c0ec8091051e092c12f80d08017002c06b4013802602ea01cc0130071038e00580e281ab004c06a410b802604c2072c01301c90426009813e820f004c0be41058026085202cc01300b1040e00993988203004c91340fd80264d3a058c013016101e6005807880a7004c02940fb8026083207bc00b0f0103d600989ec81e7002c26740f180162572073c0131d450366009940c818b002c4a440b9802649d204cc01324450206005893680ab004c05c404f80260912023c01313ed00a600989b2802b00a4005c00b00270314073801300920204023835c8027004c06c8015078a013c119823f00d2025c1ed9431109500561e2804f047e020403b8069012e411c0258bf9044a12c402a80210132020400a8695084a10c451940ef812e043a076c01700aa002c4b6856f0ece0662069d15104720a340df40c3806a08c409c805500160f84493819a80f71524061857a802f057c25980490bc6168c02a800b002e1784114815f012e01dc2d480fb0ade3f44015901f048215e41f085ab01a601ec0f840d380ee178c2f085a30b5201540058049040a1eb40ee818306be3bfc6c68f0d1e2a20dc84f80d281d73cac1e58eca81d3084408c40dd8c3a0422069c1070355) (ReplayFast.packedGroup 5 0x1e4002840b01b2001c00083e108c1000603b800700023f44002840b0096100c00583fd00ee3f4400380050816000402582251fa201dc0b48d8f057a32340104001800a00d4003840b020e01dc0008fd108c2100c1ed80030eae3d347918d951c5e0024646803300463c1a001c0070816041c7e8807708c20f6c482845f0806130401b8001001a040c001905100121fd4036808b004e0b0a001c077007600040028003001d0036003840b020e01dc2308005000613041ed890508be100c01d8001038a0034007c39d003200c2006c0771fa20004828800900da00a404582c30742004a005c90508be1184260807700763f4480f8001000a000c01f839d0166414401482c30eae01b453880c0800f005c002c4b3003601dc016800b0002009401e800d000a007400a809500523f440c983a902ba00dc161853f07821ed439b8007003e1a24015808b0022003a015c6470125007e03b802d001600047e88025007a0034002801d002a0254161853f003600dc01483c10f6a1d8c0c980f304a2007c0158077000214fc0068fd103fe4e841ef871a8057067c1c2401f805a009401e800d000a04f400ec01f015e040a002c0771fa200b4012803d001a06040c8824b002a015402b80050b8a08dc0e2800b000200747398541074e006c03b8e271fa239cc04682630082070c38c8084803b00940c88181000a023401685c5007a0034125801501fe015411b8057038a039c13a80770016000400d815d1fa214fc01b83c10f561ed43b28737024e0e9c13180c900822dc400e8c690552220c70d826b1c5100160168025007a00340c081910496005407f8055038a01dc0058001003605747e88029000a022c29e8147058500a67e8807701590096012801b000a0672012c01b08c1002e257800a8037006c09c80d50132009421e401b803600b2010cd691b1602246cc401d856202aa00cc59b0041004e8dd8e6e801f40b47374003a35600740228079001e015c03b800301ca2af4009867b013a2b2447b8b950052189401587d90922300c00c8047153a2dcc3d281a716fe1d2c0e88b6b02d603c4205807714ee010c047402b943e294c0bc8a5080270524001c01d0912011403c800f00ae01dc1ba80e3159223dc01486250c3a01240818a7728da116c21a8441002600e42488047153a2d941c581a50006049474387cd005e2dac05c80bf0222058c04740138056287c0098a5314960fb45284049964e01dc2048de51bc2357c77390e7227236dc219812080530074244807908c20364205401da356003c00e8077002600ea00ec02909560072014c01d012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31902 : (runProg 6 (evenMask 217) (s31902,get4 s31902 0) p31902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h84 h86 h88 h90 h94 h100 h102 h104 h106 h110 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),Z4856,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1960 102),Z6100,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2956 113),Z7022,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u100 Z185 100),Z4042,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u22 Z1026 22),(R (R Z5067 u20 20) u84 84),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2237,Z6272,Z2237,Z2237⟩,⟨(R u127 Z3164 127),(R Z7214 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4318,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1302,(R (R Z5300 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2475,(R Z6536 u98 98),Z2475,Z2475⟩,⟨(R u127 Z3297 127),(R (R Z7491 u88 88) u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z599,Z4648,Z599,Z599⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5738,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2707 49),Z6763,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3564,Z7680,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3842,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z761 15),Z4910,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2028 u104 104),Z6136,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3003 106),Z7080,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z244,Z4114,Z244,Z244⟩,⟨(R u22 Z1088 22),Z5167,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u100 Z2273 100),(R Z6336 u110 110),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u94 Z3212 94),Z7260,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z471,(R Z4402 u90 90),Z471,Z471⟩,⟨Z1377,(R Z5423 u90 90),Z1377,Z1377⟩,⟨(R u113 Z2528 113),Z6595,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R (R Z7526 u88 88) u98 98),Z3380,Z3380⟩⟩,⟨⟨Z617,Z4712,Z617,Z617⟩,⟨Z1631,Z5853,Z1631,Z1631⟩,⟨Z2781,Z6817,Z2781,Z2781⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z793 79),(R Z4952 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 Z2110 106),Z6176,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3063 127),Z7116,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4176,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1181,(R (R (R Z5229 u20 20) u84 84) u90 90),Z1181,Z1181⟩,⟨Z2300,(R (R Z6387 u88 88) u110 110),Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R Z7308 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨Z1406,Z5461,Z1406,Z1406⟩,⟨(R u49 Z2548 49),Z6668,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3445,(R Z7552 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z660 79),Z4749,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5974 u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2840 127),Z6905,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z5010,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u110 110),(R Z6220 u110 110),(R (R u106 (R Z2188 u98 98) 106) u110 110),(R (R u106 (R Z2188 u98 98) 106) u110 110)⟩,⟨(R u116 Z3112 116),Z7189,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z366,(R (R Z4224 u20 20) u84 84),Z366,Z366⟩,⟨Z1261,(R (R Z5255 u20 20) u84 84),Z1261,Z1261⟩,⟨Z2364,(R Z6436 u110 110),Z2364,Z2364⟩,⟨(R u63 Z3265 63),(R (R Z7404 u88 88) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z569,Z4534,Z569,Z569⟩,⟨(R Z1469 u30 30),(R Z5518 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6726,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3495,(R Z7617 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4783 u20 20) u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z6048 u88 88),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2886 116),(R Z6946 u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z4881,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z6106,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨Z2972,Z7036,Z2972,Z2972⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4054 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1069,(R (R Z5071 u20 20) u84 84),Z1069,Z1069⟩,⟨Z2242,Z6292,Z2242,Z2242⟩,⟨Z3177,(R Z7220 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1311 u30 30),(R (R Z5304 u20 20) u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6552 u98 98),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3316,(R Z7499 u88 88),Z3316,Z3316⟩⟩,⟨⟨Z604,Z4680,Z604,Z604⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5824,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2732 113),Z6791,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,(R Z7736 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),(R (R Z4922 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2040,Z6150,Z2040,Z2040⟩,⟨Z3018,(R Z7086 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z269 u38 38),Z4130,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1129,(R (R Z5211 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2278,(R Z6352 u88 88),Z2278,Z2278⟩,⟨(R u94 Z3221 94),(R Z7273 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4412 u90 90),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1388,Z5432,Z1388,Z1388⟩,⟨(R u113 Z2532 113),Z6608,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R (R Z7532 u88 88) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z631 15),Z4720,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1659,Z5857,Z1659,Z1659⟩,⟨(R u102 Z2791 102),(R (R Z6841 u98 98) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3620⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3882,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4966 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2116 106),Z6182,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3093 u52 52),Z7144,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z331 79),Z4188,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1190,(R (R (R Z5233 u20 20) u84 84) u90 90),Z1190,Z1190⟩,⟨Z2318,(R Z6398 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3251 127),(R (R Z7316 u88 88) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4492,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1416 u20 20),Z5495,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6684,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3455,(R Z7560 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z680,Z4764,Z680,Z680⟩,⟨(R Z1787 u36 36),(R Z5992 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2849 127),Z6912,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3670⟩⟩,⟨⟨⟨Z139,Z4002,Z139,Z139⟩,⟨Z937,Z5033,Z937,Z937⟩,⟨Z2193,Z6230,Z2193,Z2193⟩,⟨(R u116 Z3117 116),Z7197,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z377,(R (R Z4237 u20 20) u84 84),Z377,Z377⟩,⟨Z1280,(R (R Z5263 u20 20) u84 84),Z1280,Z1280⟩,⟨Z2401,Z6446,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z7410 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z579,Z4542,Z579,Z579⟩,⟨(R u94 Z1479 94),(R Z5540 u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2635 113),(R Z6734 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,Z7626,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z726 15),Z4802,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),Z6056,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6954 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z4892,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1981,(R Z6114 u88 88),Z1981,Z1981⟩,⟨(R Z2988 u42 42),(R Z7043 u98 98),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z221 65),Z4072,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),Z5094,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2261,Z6304,Z2261,Z2261⟩,⟨Z3194,(R Z7231 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),Z4360,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,(R (R Z5308 u20 20) u84 84),Z1361,Z1361⟩,⟨(R Z2505 u104 104),(R Z6564 u98 98),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3321,(R Z7504 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z608,Z4692,Z608,Z608⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5828,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2743 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,(R Z7761 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),(R (R Z4926 u20 20) u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6163,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3045 127),(R Z7093 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z284,Z4142,Z284,Z284⟩,⟨Z1167,(R (R Z5218 u20 20) u84 84),Z1167,Z1167⟩,⟨(R u106 (R u100 Z2282 100) 106),(R (R Z6363 u88 88) u98 98),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨(R u63 Z3234 63),(R Z7283 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z486,Z4428,Z486,Z486⟩,⟨Z1393,Z5440,Z1393,Z1393⟩,⟨(R u113 Z2536 113),Z6623,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3415,(R Z7541 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4734 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5906,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,Z6876,Z2806,Z2806⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4974 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u106 Z2165 106),(R Z6195 u98 98),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3097 u52 52),Z7172,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4200 u20 20) u84 84) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u22 Z1197 22),(R (R Z5241 u20 20) u84 84),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2342 u110 110),(R Z6410 u98 98),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3255 127),Z7341,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4502,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1439,Z5502,Z1439,Z1439⟩,⟨(R u113 Z2574 113),(R Z6696 u110 110),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3462,Z7573,Z3462,Z3462⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4772 u20 20) u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u100 Z1797 100),(R Z6016 u110 110),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2859,(R Z6918 u88 88),Z2859,Z2859⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4026,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z960,Z5047,Z960,Z960⟩,⟨Z2203,(R Z6238 u88 88),Z2203,Z2203⟩,⟨(R u63 Z3128 63),(R Z7203 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z390,(R (R Z4242 u20 20) u84 84),Z390,Z390⟩,⟨(R Z1286 u90 90),(R (R Z5267 u20 20) u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6464,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7448 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z587,Z4552,Z587,Z587⟩,⟨Z1499,(R Z5573 u90 90),Z1499,Z1499⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6747,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3538,(R Z7650 u98 98),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z731 15),(R Z4813 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1900 102),Z6078,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2932 49),Z6969,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z4901,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2016,Z6120,Z2016,Z2016⟩,⟨Z2992,Z7051,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),Z4100,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1080 22),(R Z5102 u90 90),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u106 Z2269 106),(R Z6324 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3201 u30 30),(R (R Z7250 u98 98) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z4368,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R (R Z5312 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R (R Z7508 u88 88) u110 110),Z3328,Z3328⟩⟩,⟨⟨Z613,Z4700,Z613,Z613⟩,⟨Z1606,Z5833,Z1606,Z1606⟩,⟨(R u22 Z2762 22),(R Z6805 u88 88),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3596,Z7811,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z789 79),(R (R Z4933 u20 20) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2096,Z6168,Z2096,Z2096⟩,⟨(R u127 Z3056 127),Z7098,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4158,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1176 u88 88),(R (R (R Z5222 u20 20) u84 84) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2286 100),(R (R Z6374 u88 88) u104 104),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u63 Z3239 63),Z7292,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4454,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1398,Z5451,Z1398,Z1398⟩,⟨(R u113 Z2540 113),Z6654,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,(R (R Z7547 u88 88) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z656 79),Z4743,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5963,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2815 63),Z6901,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3978,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z864,Z4980,Z864,Z864⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u110 110),(R Z6208 u104 104),(R (R u106 (R Z2183 u98 98) 106) u110 110),(R (R u106 (R Z2183 u98 98) 106) u110 110)⟩,⟨(R u116 Z3106 116),(R Z7181 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z349,(R (R Z4208 u20 20) u84 84),Z349,Z349⟩,⟨Z1236,(R (R Z5246 u20 20) u84 84),Z1236,Z1236⟩,⟨Z2347,(R Z6424 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3260 127),(R Z7398 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4512,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5506,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u49 Z2610 49),Z6714,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z7596 u98 98),Z3467,Z3467⟩⟩,⟨⟨Z702,(R (R Z4779 u20 20) u84 84),Z702,Z702⟩,⟨Z1817,Z6030,Z1817,Z1817⟩,⟨(R Z2882 u52 52),(R Z6939 u104 104),(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z3701⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4034,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z966 u84 84),Z5054,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2215,Z6246,Z2215,Z2215⟩,⟨(R u127 Z3153 127),(R (R Z7208 u88 88) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4250 u20 20) u84 84),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1292,(R (R Z5289 u20 20) u84 84),Z1292,Z1292⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6474,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),Z7481,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z591,Z4636,Z591,Z591⟩,⟨(R u94 Z1542 94),Z5638,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6752,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3553,(R Z7672 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z739 15),(R Z4823 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1911,(R Z6088 u110 110),Z1911,Z1911⟩,⟨(R u113 Z2947 113),(R Z6996 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),Z4857,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110),Z6102,(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110)⟩,⟨(R u113 Z2958 113),(R Z7027 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4046,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1049,(R (R Z5068 u20 20) u84 84),Z1049,Z1049⟩,⟨Z2238,(R Z6278 u110 110),Z2238,Z2238⟩,⟨(R u127 Z3165 127),Z7215,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4320,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1303,(R (R Z5301 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2477,(R Z6540 u98 98),Z2477,Z2477⟩,⟨(R u127 Z3298 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z601,Z4674,Z601,Z601⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5750,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2719 49),Z6777,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,Z7681,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),Z4916,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,Z6140,Z2029,Z2029⟩,⟨(R u106 Z3005 106),(R Z7082 u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z247,Z4118,Z247,Z247⟩,⟨(R u22 Z1089 22),(R (R (R Z5208 u20 20) u84 84) u90 90),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2275,Z6343,Z2275,Z2275⟩,⟨Z3214,Z7263,Z3214,Z3214⟩⟩,⟨⟨Z473,(R Z4404 u90 90),Z473,Z473⟩,⟨Z1381,(R Z5427 u90 90),Z1381,Z1381⟩,⟨(R u113 Z2529 113),Z6596,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R (R (R Z7527 u88 88) u98 98) u110 110),Z3392,Z3392⟩⟩,⟨⟨Z618,Z4714,Z618,Z618⟩,⟨(R u94 Z1644 94),Z5854,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u102 Z2782 102),(R Z6822 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z794 79),Z4953,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z2112 106),(R Z6178 u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3068,Z7117,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z318 15),Z4178,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u22 Z1184 22),(R (R (R Z5230 u20 20) u84 84) u90 90),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2303,(R (R Z6388 u88 88) u110 110),Z2303,Z2303⟩,⟨(R u127 Z3248 127),(R Z7311 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4472,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1407,Z5462,Z1407,Z1407⟩,⟨(R u49 Z2549 49),Z6672,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,(R Z7555 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z669,(R (R Z4751 u20 20) u84 84),Z669,Z669⟩,⟨Z1765,(R Z5976 u88 88),Z1765,Z1765⟩,⟨(R u127 Z2841 127),(R Z6907 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3994 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5030,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2189,Z6226,Z2189,Z2189⟩,⟨Z3113,Z7190,Z3113,Z3113⟩⟩,⟨⟨Z369,(R (R Z4230 u20 20) u84 84),Z369,Z369⟩,⟨Z1273,(R (R Z5256 u20 20) u84 84),Z1273,Z1273⟩,⟨(R (R Z2369 u38 38) u42 42),Z6442,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3266 63),(R Z7406 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z574,Z4536,Z574,Z574⟩,⟨(R Z1470 u30 30),(R Z5519 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2632 113),(R Z6727 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,Z7618,Z3496,Z3496⟩⟩,⟨⟨(R u94 Z711 94),(R Z4799 u90 90),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),Z6050,(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨(R u116 Z2896 116),(R Z6947 u88 88),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z4882,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110),Z6108,(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110)⟩,⟨Z2978,Z7038,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4056 u20 20) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1070 u86 86),(R Z5088 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2248,(R Z6294 u88 88),Z2248,Z2248⟩,⟨Z3182,Z7222,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z437 65),Z4352,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1314 u30 30),(R (R Z5305 u20 20) u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z6556 u98 98) u110 110),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3317,(R Z7500 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z605,Z4682,Z605,Z605⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5825,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2733 113),(R Z6793 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,(R Z7743 u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4923 u20 20) u84 84) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2050,Z6152,Z2050,Z2050⟩,⟨(R u63 Z3024 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z275,Z4132,Z275,Z275⟩,⟨Z1130,(R (R Z5214 u20 20) u84 84),Z1130,Z1130⟩,⟨(R u106 (R u100 Z2279 100) 106),(R Z6354 u88 88),(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨(R Z3224 u110 110),(R Z7276 u104 104),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4418 u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1389,Z5435,Z1389,Z1389⟩,⟨(R u113 Z2533 113),Z6610,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,(R Z7537 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z633 15),Z4726,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5860,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2793 102),(R Z6843 u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3632⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4967 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2119 106),Z6184,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3094,(R Z7157 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4194 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1191,(R (R (R Z5234 u20 20) u84 84) u90 90),Z1191,Z1191⟩,⟨Z2319,(R Z6399 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R Z7318 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4494,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1426,Z5497,Z1426,Z1426⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6686,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3456,(R (R Z7562 u88 88) u110 110),Z3456,Z3456⟩⟩,⟨⟨Z682,(R (R Z4769 u20 20) u84 84),Z682,Z682⟩,⟨(R Z1788 u36 36),Z5996,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2850 127),(R Z6913 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3680⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,⟨(R Z940 u20 20),Z5034,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2197,Z6231,Z2197,Z2197⟩,⟨Z3120,Z7200,Z3120,Z3120⟩⟩,⟨⟨Z378,(R (R Z4238 u20 20) u84 84),Z378,Z378⟩,⟨(R Z1282 u90 90),(R (R Z5264 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6448,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),Z7411,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z580,Z4544,Z580,Z580⟩,⟨(R u94 Z1480 94),(R Z5562 u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2636 113),Z6735,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,Z7632,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z727 15),Z4808,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),(R Z6062 u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),(R (R Z6955 u88 88) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z753 79),Z4897,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2001,(R Z6115 u88 88),Z2001,Z2001⟩,⟨(R Z2989 u42 42),Z7044,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z225 65),Z4076,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1075,Z5098,Z1075,Z1075⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6310 u98 98),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3198,Z7233,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z447 65),Z4362,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R (R Z5309 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u49 Z2509 49),(R Z6566 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R (R Z7505 u88 88) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z610,Z4694,Z610,Z610⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5829,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),(R Z6801 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,(R Z7762 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R (R Z4929 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6164,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3049 127),(R Z7094 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4144,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1168,(R (R Z5219 u20 20) u84 84),Z1168,Z1168⟩,⟨(R u106 (R u100 Z2283 100) 106),(R (R Z6364 u88 88) u98 98),(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,⟨(R u63 Z3235 63),Z7285,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4438,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1394,Z5441,Z1394,Z1394⟩,⟨(R u113 Z2537 113),Z6628,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R Z7544 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z646 79),(R Z4737 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5914 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2808 63),Z6884,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3895,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4975 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2166 106),(R Z6196 u98 98),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u116 Z3099 116),(R Z7174 u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4202 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u22 Z1198 22),(R (R Z5243 u20 20) u84 84),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2343 u110 110),(R Z6412 u98 98),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3257 127),(R Z7357 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4506,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5503,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2576 113),(R Z6700 u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3463,Z7576,Z3463,Z3463⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4773 u20 20) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1798 100),Z6023,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2875,(R Z6932 u88 88),Z2875,Z2875⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4028,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z961,Z5050,Z961,Z961⟩,⟨Z2204,(R Z6240 u88 88),Z2204,Z2204⟩,⟨(R u63 Z3140 63),(R (R Z7205 u88 88) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4244 u20 20) u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1287,(R (R Z5286 u20 20) u84 84),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6467 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7451 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z588,Z4626,Z588,Z588⟩,⟨(R u94 Z1529 94),(R Z5577 u90 90),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u116 Z2684 116),Z6749,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3540,Z7662,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z732 15),(R Z4818 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1901 102),Z6080,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2940 113),(R Z6975 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z758,Z4902,Z758,Z758⟩,⟨(R Z2024 u104 104),Z6124,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z2994 106),(R Z7054 u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4106,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1082 22),(R Z5110 u90 90),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u106 (R u100 Z2270 100) 106),Z6328,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨(R Z3203 u30 30),(R Z7252 u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z455,(R Z4378 u90 90),Z455,Z455⟩,⟨Z1371,(R Z5418 u90 90),Z1371,Z1371⟩,⟨(R u113 Z2525 113),Z6584,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,(R Z7510 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z614,Z4706,Z614,Z614⟩,⟨(R Z1628 u30 30),Z5834,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u22 Z2768 22),Z6806,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3613,(R Z7832 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z790 79),(R (R Z4934 u20 20) u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2104 u42 42),Z6170,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3057 127),(R Z7100 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,Z4168,Z300,Z300⟩,⟨(R Z1177 u88 88),(R (R (R Z5223 u20 20) u84 84) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2287,(R (R Z6375 u88 88) u104 104),Z2287,Z2287⟩,⟨(R u63 Z3241 63),(R Z7293 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4456,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1400,Z5458,Z1400,Z1400⟩,⟨Z2541,Z6656,Z2541,Z2541⟩,⟨Z3433,(R (R (R Z7548 u88 88) u104 104) u110 110),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z657 79),Z4745,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5964,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2826 63),Z6902,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3982 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z881 22),Z4988,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u110 110),Z6212,(R (R u106 (R Z2184 u98 98) 106) u110 110),(R (R u106 (R Z2184 u98 98) 106) u110 110)⟩,⟨(R u116 Z3108 116),Z7183,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z353,(R (R Z4210 u20 20) u84 84),Z353,Z353⟩,⟨Z1257,(R (R Z5252 u20 20) u84 84),Z1257,Z1257⟩,⟨Z2351,Z6428,Z2351,Z2351⟩,⟨(R u127 Z3261 127),(R Z7399 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z562,Z4522,Z562,Z562⟩,⟨(R Z1445 u84 84),Z5507,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6716,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3488,Z7604,Z3488,Z3488⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4780 u20 20) u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6034,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2883,Z6941,Z2883,Z2883⟩,Z3703⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4036,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z967 u84 84),(R (R Z5058 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2225,Z6248,Z2225,Z2225⟩,⟨(R u127 Z3154 127),(R Z7210 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4252 u20 20) u84 84),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1296,(R (R Z5290 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2454,Z6476,Z2454,Z2454⟩,⟨(R u127 Z3294 127),Z7482,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z593,Z4638,Z593,Z593⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5650,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z6757 u104 104),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,⟨Z3555,Z7673,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z741 15),Z4827,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1912,Z6095,Z1912,Z1912⟩,⟨(R u113 Z2952 113),Z7011,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),Z4877,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),Z6103,(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110)⟩,⟨Z2961,Z7029,Z2961,Z2961⟩⟩,⟨⟨Z194,Z4048,Z194,Z194⟩,⟨Z1063,(R (R Z5069 u20 20) u84 84),Z1063,Z1063⟩,⟨Z2240,Z6288,Z2240,Z2240⟩,⟨(R u127 Z3166 127),(R Z7217 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4326,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1304,(R (R Z5302 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2478,(R (R Z6544 u98 98) u104 104),Z2478,Z2478⟩,⟨(R u127 Z3299 127),(R Z7496 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z602,Z4676,Z602,Z602⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z5751,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2727 113),(R Z6779 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,(R Z7683 u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3848,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4917,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2038,(R Z6144 u104 104),Z2038,Z2038⟩,⟨(R u106 Z3008 106),(R Z7083 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u22 Z250 22),(R (R Z4122 u20 20) u84 84),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u22 Z1092 22),(R (R Z5209 u20 20) u84 84),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u100 Z2276 100),Z6348,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u94 Z3216 94),Z7264,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z476,(R Z4406 u90 90),Z476,Z476⟩,⟨Z1382,(R Z5428 u90 90),Z1382,Z1382⟩,⟨(R u113 Z2530 113),Z6599,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,(R (R Z7529 u88 88) u98 98),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z621 15),Z4716,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1645 94),Z5855,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u102 Z2787 102),Z6827,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z810,Z4955,Z810,Z810⟩,⟨(R u106 Z2113 106),(R Z6179 u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3071,(R Z7132 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),Z4184,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1185 22),(R (R (R Z5231 u20 20) u84 84) u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2304,(R Z6394 u88 88),Z2304,Z2304⟩,⟨(R u127 Z3249 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4482,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1410,Z5484,Z1410,Z1410⟩,⟨(R u49 Z2550 49),(R Z6675 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,(R (R Z7557 u88 88) u110 110),Z3452,Z3452⟩⟩,⟨⟨Z671,Z4753,Z671,Z671⟩,⟨Z1783,Z5980,Z1783,Z1783⟩,⟨(R u127 Z2846 127),Z6908,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3996 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z5031,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2191,Z6227,Z2191,Z2191⟩,⟨(R u116 Z3114 116),(R Z7192 u98 98),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z372,(R (R Z4234 u20 20) u84 84),Z372,Z372⟩,⟨Z1274,(R (R Z5260 u20 20) u84 84),Z1274,Z1274⟩,⟨(R (R Z2370 u38 38) u42 42),Z6443,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3267 63),(R (R Z7407 u88 88) u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z576,Z4538,Z576,Z576⟩,⟨(R Z1471 u30 30),(R Z5528 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2633 113),Z6729,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,(R Z7623 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u94 Z714 94),Z4800,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6949 u88 88) u98 98),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z4889,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,Z6110,Z1977,Z1977⟩,⟨Z2983,(R Z7039 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z212 1),(R Z4068 u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1071 u86 86),Z5089,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2249,Z6298,Z2249,Z2249⟩,⟨Z3185,Z7225,Z3185,Z3185⟩⟩,⟨⟨(R u65 Z440 65),Z4354,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5306 u20 20) u84 84),Z1341,Z1341⟩,⟨(R Z2503 u110 110),(R Z6562 u98 98),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3318,(R (R Z7502 u88 88) u98 98),Z3318,Z3318⟩⟩,⟨⟨Z606,Z4686,Z606,Z606⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5826,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6794 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3581,(R Z7754 u98 98),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R (R Z4924 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6156 u110 110),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3025 63),(R Z7090 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4134 u90 90),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1153,(R (R Z5216 u20 20) u84 84),Z1153,Z1153⟩,⟨(R u106 Z2280 106),(R Z6356 u88 88),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3232 63),(R Z7277 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4420 u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1390,Z5438,Z1390,Z1390⟩,⟨(R u113 Z2534 113),Z6612,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R Z7538 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z634 15),Z4728,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5869,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2796 102),(R (R Z6865 u104 104) u110 110),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4968 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2128,Z6188,Z2128,Z2128⟩,⟨(R Z3095 u52 52),Z7165,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4196 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1192,(R (R Z5236 u20 20) u84 84),Z1192,Z1192⟩,⟨Z2338,(R Z6400 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3253 127),(R Z7319 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4498,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1427,Z5499,Z1427,Z1427⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6687,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3458,(R (R Z7563 u88 88) u110 110),Z3458,Z3458⟩⟩,⟨⟨Z684,(R (R (R Z4770 u20 20) u84 84) u90 90),Z684,Z684⟩,⟨(R Z1789 u36 36),Z6008,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2852 127),Z6915,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3684⟩⟩,⟨⟨⟨Z146,Z4008,Z146,Z146⟩,⟨(R Z941 u20 20),Z5042,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2198,Z6232,Z2198,Z2198⟩,⟨Z3124,Z7201,Z3124,Z3124⟩⟩,⟨⟨Z379,(R (R Z4239 u20 20) u84 84),Z379,Z379⟩,⟨(R Z1283 u90 90),(R (R Z5265 u20 20) u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6456 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z7429,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z581,Z4548,Z581,Z581⟩,⟨(R u94 Z1481 94),(R Z5563 u90 90),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u116 Z2678 116),Z6736,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3517,(R (R Z7645 u98 98) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),Z4810,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),(R Z6064 u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2929 49),(R Z6957 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z754 79),Z4899,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2002,(R Z6116 u88 88),Z2002,Z2002⟩,⟨(R Z2990 u42 42),(R Z7046 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),Z4080,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1077 22),Z5099,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6312 u98 98),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R Z3199 u30 30),Z7236,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z449 65),Z4364,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R (R Z5310 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u49 Z2511 49),(R Z6567 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z7506 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z611,Z4696,Z611,Z611⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5830,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),(R (R Z6802 u88 88) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3593,(R Z7768 u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z787 79),(R (R Z4931 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2083,Z6166,Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z7095,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4146,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1171,(R (R Z5220 u20 20) u84 84),Z1171,Z1171⟩,⟨(R u106 Z2284 106),(R Z6368 u88 88),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u63 Z3237 63),Z7286,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4446,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1395,Z5442,Z1395,Z1395⟩,⟨(R u113 Z2538 113),(R (R Z6640 u104 104) u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R Z7545 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z647 79),Z4738,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5935,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2811 63),Z6886,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3959,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4976 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2172 106),Z6200,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3101,Z7175,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4204 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1202,(R (R Z5244 u20 20) u84 84),Z1202,Z1202⟩,⟨(R Z2344 u110 110),Z6416,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3258 127),(R Z7381 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4508,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5504,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2607 49),Z6711,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3464,Z7577,Z3464,Z3464⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4776 u20 20) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1799 100),Z6027,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2880 u52 52),Z6934,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3694⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4030,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z964 u84 84),Z5051,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2212,Z6242,Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R Z7206 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4246 u20 20) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1290,(R (R Z5287 u20 20) u84 84),Z1290,Z1290⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6468 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7472 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z589,Z4628,Z589,Z589⟩,⟨(R u94 Z1530 94),(R Z5581 u90 90),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z6750 u88 88),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3542,Z7665,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z734 15),(R Z4820 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1905 102),Z6082,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2943 113),Z6980,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z759 15),(R (R Z4904 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2025 u104 104),(R Z6130 u98 98),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z2997 106),(R Z7068 u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z237 65),Z4108,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1083 22),(R Z5111 u90 90),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u106 Z2271 106),Z6330,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3208,(R Z7255 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z459,(R Z4392 u90 90),Z459,Z459⟩,⟨Z1375,(R Z5419 u90 90),Z1375,Z1375⟩,⟨(R u113 Z2526 113),(R Z6587 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z7511 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z615,Z4708,Z615,Z615⟩,⟨(R Z1629 u30 30),Z5835,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u22 Z2771 22),Z6813,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3614,Z7836,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z791 79),(R (R Z4935 u20 20) u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2107 u42 42),Z6172,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3061 127),Z7102,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4170,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),(R (R (R Z5224 u20 20) u84 84) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u100 Z2288 100),(R (R Z6376 u88 88) u104 104),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3242 63),Z7302,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4464,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1401,Z5459,Z1401,Z1401⟩,⟨(R u49 Z2546 49),(R Z6660 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,(R (R Z7550 u88 88) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z658 79),Z4747,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5966,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),(R Z6903 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3984 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z882 22),Z4989,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u106 (R Z2186 u98 98) 106),Z6214,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z3110,Z7186,Z3110,Z3110⟩⟩,⟨⟨Z357,(R (R Z4212 u20 20) u84 84),Z357,Z357⟩,⟨Z1259,(R (R Z5253 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2352,Z6430,Z2352,Z2352⟩,⟨(R u127 Z3263 127),(R (R Z7401 u88 88) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z565,Z4524,Z565,Z565⟩,⟨(R (R Z1446 u84 84) u90 90),Z5508,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6717 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3489,Z7607,Z3489,Z3489⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4781 u20 20) u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u100 Z1853 100),Z6036,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2884 u52 52),Z6944,(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3704⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4038,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z969,(R (R (R Z5059 u20 20) u84 84) u90 90),Z969,Z969⟩,⟨Z2229,(R Z6256 u98 98),Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R (R Z7211 u88 88) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4314 u90 90),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1297,(R (R Z5291 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2465,Z6488,Z2465,Z2465⟩,⟨(R u127 Z3295 127),Z7488,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z594,Z4642,Z594,Z594⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5726,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨Z2700,Z6759,Z2700,Z2700⟩,⟨Z3560,Z7676,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z742 79),Z4836,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1913,Z6098,Z1913,Z1913⟩,⟨(R u113 Z2953 113),(R (R Z7018 u104 104) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),Z4878,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z6104,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨Z2965,Z7030,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z200 1),Z4052,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1064,(R (R Z5070 u20 20) u84 84),Z1064,Z1064⟩,⟨Z2241,Z6290,Z2241,Z2241⟩,⟨Z3175,Z7218,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),Z4328,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1308,(R (R Z5303 u20 20) u84 84),Z1308,Z1308⟩,⟨Z2479,(R Z6548 u98 98),Z2479,Z2479⟩,⟨(R u127 Z3300 127),(R (R Z7497 u88 88) u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z603,Z4678,Z603,Z603⟩,⟨Z1553,Z5823,Z1553,Z1553⟩,⟨(R u113 Z2731 113),Z6788,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3574,Z7687,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3849,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4920,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2039,Z6148,Z2039,Z2039⟩,⟨(R Z3013 u90 90),(R (R Z7085 u88 88) u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4124 u20 20) u84 84),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1095 22),(R (R Z5210 u20 20) u84 84),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u100 Z2277 100),(R Z6350 u88 88),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u94 Z3218 94),Z7267,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4408 u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1387,(R Z5430 u90 90),Z1387,Z1387⟩,⟨(R u113 Z2531 113),Z6600,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R (R Z7530 u88 88) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z622 15),Z4718,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1657 u88 88),Z5856,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2790,Z6828,Z2790,Z2790⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z811,Z4964,Z811,Z811⟩,⟨(R u106 Z2115 106),(R Z6180 u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3087,(R Z7136 u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z328 79),Z4186,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1186 22),(R (R (R Z5232 u20 20) u84 84) u90 90),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2312,(R Z6395 u88 88),Z2312,Z2312⟩,⟨(R u127 Z3250 127),(R Z7315 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4490,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1413,Z5487,Z1413,Z1413⟩,⟨(R u49 Z2551 49),Z6682,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3454,(R Z7559 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z678,Z4757,Z678,Z678⟩,⟨(R Z1786 u36 36),Z5984,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2847 127),(R Z6910 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z917,Z5032,Z917,Z917⟩,⟨Z2192,Z6228,Z2192,Z2192⟩,⟨(R u116 Z3115 116),(R Z7195 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z374,(R (R Z4236 u20 20) u84 84),Z374,Z374⟩,⟨Z1277,(R (R Z5262 u20 20) u84 84),Z1277,Z1277⟩,⟨(R (R Z2373 u38 38) u42 42),Z6444,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3268 63),(R Z7409 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z577,Z4540,Z577,Z577⟩,⟨(R u94 Z1478 94),(R Z5539 u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2634 113),Z6731,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,Z7625,Z3500,Z3500⟩⟩,⟨⟨(R Z719 u110 110),Z4801,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1886,Z6054,Z1886,Z1886⟩,⟨Z2912,(R (R Z6952 u88 88) u104 104),Z2912,Z2912⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z4890,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1978,Z6112,Z1978,Z1978⟩,⟨(R Z2986 u42 42),Z7041,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z213 1),Z4070,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z5091,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2252,Z6300,Z2252,Z2252⟩,⟨Z3188,(R Z7228 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z441 65),Z4356,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5307 u20 20) u84 84),Z1343,Z1343⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6563 u98 98),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3320,(R Z7503 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z607,Z4688,Z607,Z607⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5827,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z6796 u88 88) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3582,(R (R Z7759 u98 98) u110 110),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),(R (R Z4925 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6162,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3037 63),(R (R Z7091 u88 88) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4140,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1154,(R (R Z5217 u20 20) u84 84),Z1154,Z1154⟩,⟨(R u106 Z2281 106),(R (R Z6362 u88 88) u98 98),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u63 Z3233 63),Z7278,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4422,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1392,Z5439,Z1392,Z1392⟩,⟨(R u113 Z2535 113),(R Z6616 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3413,(R (R Z7539 u88 88) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z643,Z4733,Z643,Z643⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5870,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2801 u86 86),(R Z6868 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4973 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2135,(R Z6194 u98 98),Z2135,Z2135⟩,⟨(R Z3096 u52 52),Z7166,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4198 u20 20) u84 84) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1196 22),(R (R Z5239 u20 20) u84 84),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2339,Z6404,Z2339,Z2339⟩,⟨(R u127 Z3254 127),Z7327,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4500,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1430,Z5500,Z1430,Z1430⟩,⟨(R u113 Z2572 113),Z6688,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,(R Z7566 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z689,(R (R Z4771 u20 20) u84 84),Z689,Z689⟩,⟨(R u100 Z1796 100),(R Z6015 u110 110),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2855,Z6916,Z2855,Z2855⟩,Z3686⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4018,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z943,Z5044,Z943,Z943⟩,⟨Z2199,Z6236,Z2199,Z2199⟩,⟨(R u63 Z3127 63),(R Z7202 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z380,(R (R Z4240 u20 20) u84 84),Z380,Z380⟩,⟨(R Z1285 u90 90),(R (R Z5266 u20 20) u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6460,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z7432,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z585,Z4550,Z585,Z585⟩,⟨(R u94 Z1482 94),(R Z5572 u90 90),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6746,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3536,(R Z7647 u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z730 15),Z4812,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1899 102),Z6068,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2930 49),(R Z6958 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4900,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2015,Z6118,Z2015,Z2015⟩,⟨(R Z2991 u42 42),Z7048,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),Z4098,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1079 22),Z5100,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6316,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R Z3200 u30 30),Z7237,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),Z4366,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R (R Z5311 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u49 Z2518 49),(R Z6568 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z7507 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z612,Z4698,Z612,Z612⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5831,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2753,(R Z6804 u88 88),Z2753,Z2753⟩,⟨Z3595,Z7790,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z788 79),(R (R Z4932 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2095,Z6167,Z2095,Z2095⟩,⟨(R u127 Z3051 127),(R Z7097 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4148,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1174,(R (R Z5221 u20 20) u84 84),Z1174,Z1174⟩,⟨(R u100 Z2285 100),(R Z6370 u88 88),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u63 Z3238 63),(R Z7288 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z496,Z4448,Z496,Z496⟩,⟨Z1397,Z5450,Z1397,Z1397⟩,⟨(R u113 Z2539 113),(R Z6652 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3420,(R (R Z7546 u88 88) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z648 79),Z4740,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5960,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),(R Z6887 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3974,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4977 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2178 106),Z6204,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u116 Z3105 116),Z7176,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4206 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1235,(R (R Z5245 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2345 u110 110),Z6420,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3259 127),Z7391,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4510,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1443 u90 90),Z5505,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2608 49),Z6712,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,(R Z7592 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4778 u20 20) u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u100 Z1800 100),Z6028,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2881 u52 52),(R Z6936 u98 98),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4032,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z965 u84 84),Z5053,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2214,Z6244,Z2214,Z2214⟩,⟨(R u127 Z3152 127),(R Z7207 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4248 u20 20) u84 84),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1291,(R (R Z5288 u20 20) u84 84),Z1291,Z1291⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6472,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),Z7474,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z590,Z4634,Z590,Z590⟩,⟨(R u94 Z1536 94),Z5606,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6751,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3543,(R Z7671 u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z738 15),(R Z4822 u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1907 102),Z6084,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2946 113),Z6981,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z4907 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2027 u104 104),(R Z6132 u98 98),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3002,Z7077,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z239 65),Z4110,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1086 22),Z5166,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2272 106),Z6332,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u94 Z3210 94),(R Z7256 u98 98),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z465,(R Z4400 u90 90),Z465,Z465⟩,⟨Z1376,(R Z5420 u90 90),Z1376,Z1376⟩,⟨(R u113 Z2527 113),(R Z6588 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R (R (R Z7524 u88 88) u98 98) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z616,Z4710,Z616,Z616⟩,⟨(R Z1630 u30 30),Z5836,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2774 u38 38),Z6816,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3615,Z7848,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z792 79),(R (R Z4936 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2108 u42 42),Z6174,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3062 127),Z7105,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4174,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R (R (R Z5227 u20 20) u84 84) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,(R Z6378 u88 88),Z2295,Z2295⟩,⟨(R u63 Z3244 63),(R Z7307 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4468,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1404,Z5460,Z1404,Z1404⟩,⟨(R u49 Z2547 49),Z6667,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,(R (R Z7551 u88 88) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z659 79),Z4748,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5968,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2837 127),Z6904,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z888 u20 20),Z5009,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),Z6216,(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨(R u116 Z3111 116),(R Z7188 u88 88),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z365,(R (R Z4222 u20 20) u84 84),Z365,Z365⟩,⟨Z1260,(R (R Z5254 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2358,Z6432,Z2358,Z2358⟩,⟨Z3264,(R Z7402 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z567,Z4532,Z567,Z567⟩,⟨Z1447,(R Z5510 u90 90),Z1447,Z1447⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6719,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3493,(R Z7616 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z708,(R (R Z4782 u20 20) u84 84),Z708,Z708⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6046 u88 88),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2885 u52 52),Z6945,(R Z2885 u52 52),(R Z2885 u52 52)⟩,Z3706⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4040,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u22 Z1025 22),(R (R Z5062 u20 20) u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2236,Z6260,Z2236,Z2236⟩,⟨(R u127 Z3163 127),(R Z7213 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,(R Z4316 u90 90),Z406,Z406⟩,⟨Z1298,(R (R Z5299 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2468,Z6492,Z2468,Z2468⟩,⟨(R u127 Z3296 127),(R Z7489 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z595,Z4646,Z595,Z595⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5727,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2706 49),Z6762,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3561,(R Z7678 u110 110),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z743 79),Z4853,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,Z6099,Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R Z7020 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31902 ok31902)
