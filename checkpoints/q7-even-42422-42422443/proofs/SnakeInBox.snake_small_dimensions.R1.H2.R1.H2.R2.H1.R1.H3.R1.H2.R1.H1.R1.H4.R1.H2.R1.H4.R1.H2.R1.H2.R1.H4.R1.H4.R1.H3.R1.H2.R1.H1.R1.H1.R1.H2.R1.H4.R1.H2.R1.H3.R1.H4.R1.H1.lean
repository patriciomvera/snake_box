import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s27323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 9298275991627431346204) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 981897982089117834) (lf 801715503818473480) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389566549) (lf 891810587452260400) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731907719) (lf 1080971125838446656) (lf 9731907719) (lf 9731907719)) (node (lf 855780147877691534) (lf 8043735274921919152174) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820755) (lf 828739301008605196) (lf 6241820755) (lf 6241820755)) (node (lf 114852675792889672121417788) (lf 9002893911361545863218) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87970662154376) (lf 7822347307946563190800) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653869361651925142) (lf 9298239990318203011150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353237) (lf 6567806592340562624548) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 990895279094595644) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489084556) (lf 1080977167783411736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980091067) (lf 891820484734795844) (lf 16980091067) (lf 16980091067)) (node (lf 13282160193960349040680) (lf 882796790993518630) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195205))) (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 7600923341861002149928) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315628113) (lf 7231952413996934955016) (lf 7315628113) (lf 7315628113)) (node (lf 8121147479) (lf 882808885621522480) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 1134986279256260624) (lf 11476885643) (lf 11476885643)) (node (lf 11216124835161333628944) (lf 9150539923744552026166) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1098999269653364932) (lf 9002812825677532119052) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056879) (lf 1098976173398786098) (lf 1056879) (lf 1056879))) (node (node (lf 696345) (lf 9298275985030361579536) (lf 696345) (lf 696345)) (node (lf 8120705081) (lf 9298276037806919712880) (lf 8120705081) (lf 8120705081)) (node (lf 942183) (lf 1098968476816900132) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 9002956971651933814852) (lf 3490077) (lf 3490077))) (node (node (lf 1319055) (lf 6420223628153316507676) (lf 1319055) (lf 1319055)) (node (lf 96716463925156082222497824) (lf 1098989367538212938) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13429788193594314408036) (lf 846767996659007526) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490127))) (node (node (node (lf 13221568645) (lf 963859940119330832) (lf 13221568645) (lf 13221568645)) (node (lf 828755251310133384) (lf 8043744278822639026216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 113813011087502) (lf 909801898767892488) (lf 113813011087502) (lf 113813011087502)) (node (lf 8121131065) (lf 108857020432432) (lf 8121131065) (lf 8121131065))) (node (node (lf 5301739535) (lf 7084306408210998558736) (lf 5301739535) (lf 5301739535)) (node (lf 7852204083) (lf 8043708263219759530048) (lf 7852204083) (lf 7852204083)) (node (lf 8120868889) (lf 8117450174931155845132) (lf 8120868889) (lf 8120868889)) (node (lf 1958079) (lf 909828285167910968) (lf 1958079) (lf 1958079))) (node (node (lf 3825410057) (lf 954855485616750616) (lf 3825410057) (lf 3825410057)) (node (lf 136352328261800) (lf 801717705861644300) (lf 136352328261800) (lf 136352328261800)) (node (lf 1876069) (lf 9002839860469435924516) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 1098989367538090058) (lf 3326247) (lf 3326247))) (node (node (lf 1319069) (lf 8855220867485170778140) (lf 1319069) (lf 1319069)) (node (lf 1614019) (lf 6567671468958578475016) (lf 1614019) (lf 1614019)) (node (lf 62129722695761) (lf 91266445082662) (lf 62129722695761) (lf 62129722695761)) (lf 3440987))) (node (node (node (lf 11208302727) (lf 864783498371137576) (lf 11208302727) (lf 11208302727)) (node (lf 12684976293) (lf 8043618181331607306286) (lf 12684976293) (lf 12684976293)) (node (lf 118211795902611) (lf 7453223273088327909388) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980599003) (lf 7248609328) (lf 16980599003) (lf 16980599003))) (node (node (lf 44533509398541) (lf 7084369458605781860368) (lf 44533509398541) (lf 44533509398541)) (node (lf 958501) (lf 9150666030031676768320) (lf 958501) (lf 958501)) (node (lf 1126020867820175514) (lf 76973062357004) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105585) (lf 882808886426894396) (lf 2105585) (lf 2105585))) (node (node (lf 14698373275) (lf 1116992771199516696) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 91266445205542) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 909817291930681380) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 120953527664732) (lf 3506487) (lf 3506487))) (node (node (lf 15369281669) (lf 8855301932278463594524) (lf 15369281669) (lf 15369281669)) (node (lf 15503843527) (lf 738665112927502344) (lf 15503843527) (lf 15503843527)) (node (lf 8255332403) (lf 7453367404769078444074) (lf 8255332403) (lf 8255332403)) (lf 3342697)))) (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 7895990182247599030312) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241787979) (lf 909801896485978120) (lf 6241787979) (lf 6241787979)) (node (lf 139104664576213) (lf 97863783039024) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11342520453) (lf 702640708586242064) (lf 11342520453) (lf 11342520453)) (node (lf 35737416622121) (lf 8855401021365870575662) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852499029) (lf 909804095509233676) (lf 7852499029) (lf 7852499029)) (node (lf 139105067245757) (lf 909824986633027634) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 417811) (lf 9298086833846011674640) (lf 417811) (lf 417811)) (node (lf 4362543159) (lf 9150548947436481200212) (lf 4362543159) (lf 4362543159)) (node (lf 778331) (lf 9002776810074652622884) (lf 778331) (lf 778331)) (node (lf 3260685) (lf 1098981670956892220) (lf 3260685) (lf 3260685))) (node (node (lf 990895282853224588) (lf 1080980466318344216) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091037) (lf 990899676537126980) (lf 16980091037) (lf 16980091037)) (node (lf 1925227) (lf 91266713255974) (lf 1925227) (lf 1925227)) (lf 3342661))) (node (node (node (lf 872488965) (lf 734172510832263184) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 8855301938875533361192) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241689613) (lf 828737105475076104) (lf 6241689613) (lf 6241689613)) (node (lf 16712130803) (lf 945859281344233520) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 6862891436130552741904) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 9298276005921082507318) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184283844) (lf 7453313345080875483148) (lf 134155184283844) (lf 134155184283844)) (node (lf 974959) (lf 8117414170323392626744) (lf 974959) (lf 974959))) (node (node (lf 3691192343) (lf 864776894657298456) (lf 3691192343) (lf 3691192343)) (node (lf 35737953443865) (lf 747672311309844488) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925349) (lf 7453286336677250744356) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 1098986069003403332) (lf 3473695) (lf 3473695))) (node (node (lf 1564827) (lf 7895963154052764991516) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268019740704) (lf 7248535632) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449731119) (lf 7748515307749944885286) (lf 7449731119) (lf 7449731119)) (lf 3244369))) (node (node (node (lf 1105927) (lf 1134986279256350736) (lf 1105927) (lf 1105927)) (node (lf 10994520702000933650442) (lf 9150566937645734903848) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465169) (lf 74774039101448) (lf 5436465169) (lf 5436465169)) (node (lf 141303956283577) (lf 111057922768944) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956871) (lf 8855193839290336739344) (lf 9731956871) (lf 9731956871)) (node (lf 417829) (lf 7896161332227578953792) (lf 417829) (lf 417829)) (node (lf 189124053729304) (lf 891789697402585100) (lf 189124053729304) (lf 189124053729304)) (node (lf 8658067569) (lf 9002920936257845018680) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 1116985074618007576) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 990868890211549196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258149) (lf 846766896878944292) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 111057923014730) (lf 3309867) (lf 3309867))) (node (node (lf 303139) (lf 8855256896282189807644) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 630578721601978376) (lf 1613893) (lf 1613893)) (node (lf 111225898279995991999184976) (lf 990883184466690086) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 864786796906020910) (lf 11208417415) (lf 11208417415)) (node (lf 103365502861452) (lf 7600923345159537033262) (lf 103365502861452) (lf 103365502861452)) (node (lf 133605361377491) (lf 738667311950757900) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250203) (lf 7231952437086679138354) (lf 16846250203) (lf 16846250203))) (node (node (lf 82208726765350394861289480) (lf 9297978747454954586128) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93696104730989123407855654) (lf 8043735292514105196622) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369947) (lf 990868890815528972) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 9002893916859104002108) (lf 3187075) (lf 3187075))) (node (node (lf 2214830093) (lf 1116994970222805016) (lf 2214830093) (lf 2214830093)) (node (lf 68723839311931) (lf 111057050353712) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 1098968476817162276) (lf 6912794663) (lf 6912794663)) (lf 3440955)) (node (node (lf 88859811120685952419553314) (lf 7896134290838605381660) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 127008023109831) (lf 6789149491433807593480) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846332147) (lf 7453376411968333201450) (lf 16846332147) (lf 16846332147)) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 31339370061863) (lf 7084369471799921393704) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315480645) (lf 74774038839304) (lf 7315480645) (lf 7315480645)) (node (lf 139104664461525) (lf 891813885987192880) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2885787659) (lf 837748699420622864) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446959) (lf 9150666020136072118318) (lf 62126769446959) (lf 62126769446959)) (node (lf 958549) (lf 76972793659404) (lf 958549) (lf 958549)) (node (lf 141304224522429) (lf 97863514849330) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14161207443) (lf 9298113855443775946768) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 9298239993616737894484) (lf 35737953558569) (lf 35737953558569)) (node (lf 2097372) (lf 882795691481890852) (lf 2097372) (lf 2097372)) (node (lf 3522833) (lf 909834883848290372) (lf 3522833) (lf 3522833))) (node (node (lf 778273) (lf 1080981565829988376) (lf 778273) (lf 778273)) (node (lf 516151) (lf 1098986069003329604) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 801731998506172454) (lf 16040943819) (lf 16040943819)) (lf 3260743))) (node (node (node (lf 106501) (lf 783705504496336912) (lf 106501) (lf 106501)) (node (lf 89464347826474012186542088) (lf 8043708250025619996712) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1695823) (lf 846751503716155400) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 1098981670956531760) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940491) (lf 7895909104260166680592) (lf 9731940491) (lf 9731940491)) (node (lf 837769598262853778) (lf 9150449853951027707962) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135254360342726) (lf 828739304498331660) (lf 135254360342726) (lf 135254360342726)) (node (lf 2105595) (lf 7453367412465659838520) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 981870486713761816) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719529) (lf 74773166686216) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925351) (lf 801730900873592868) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 108858631127110) (lf 3195173) (lf 3195173))) (node (node (lf 2214830105) (lf 9297915703657241051164) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231151800) (lf 120953527591004) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175194287) (lf 9002893904764476096550) (lf 16175194287) (lf 16175194287)) (lf 3342675))) (node (node (node (lf 4764803079) (lf 95668450738200) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 9298275998224501112872) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 990866692060708872) (lf 1728595) (lf 1728595)) (node (lf 140754200461496) (lf 7248412720) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 13892706443) (lf 6862972500923845558288) (lf 13892706443) (lf 13892706443)) (node (lf 499769) (lf 9298113881832055013440) (lf 499769) (lf 499769)) (node (lf 104576584825608357357895706) (lf 7748542315054057996300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657969217) (lf 1098979471933440056) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 864786790262095896) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 882795693293994020) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564549) (lf 882795692287361060) (lf 7852564549) (lf 7852564549)) (node (lf 3211569) (lf 115455969345616) (lf 3211569) (lf 3211569))) (node (node (lf 1351843) (lf 7896044218846057807900) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 6567779555349635563528) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 111225898279995991730552880) (lf 1098969576329019430) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3260771))) (node (node (node (lf 22541666230281) (lf 1080959579020197934) (lf 22541666230281) (lf 22541666230281)) (node (lf 12617810060) (lf 8855301942174068244526) (lf 12617810060) (lf 12617810060)) (node (lf 8043744303020015894674) (lf 747674509326467084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072701) (lf 9002839868166017318962) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849072136) (lf 9297996761853464100880) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107957911) (lf 8043744299713359953998) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 1098955282677858316) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 909830485801779260) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280076) (lf 963875879145439256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575901) (lf 134148203995184) (lf 4362575901) (lf 4362575901)) (node (lf 16577781927) (lf 990882085223497764) (lf 16577781927) (lf 16577781927)) (lf 3375425)) (node (node (lf 96218610196615) (lf 8043735265026314502172) (lf 96218610196615) (lf 96218610196615)) (node (lf 13289160840) (lf 7748380183268449107976) (lf 13289160840) (lf 13289160840)) (node (lf 16846315731) (lf 93465736773674) (lf 16846315731) (lf 16846315731)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 7084387486198430908456) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315480589) (lf 801715507442368520) (lf 7315480589) (lf 7315480589)) (node (lf 1117027414004498644) (lf 990893079265738800) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 11476770955) (lf 963849490866044944) (lf 11476770955) (lf 11476770955)) (node (lf 62125695639569) (lf 8855301946572114755638) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330785989) (lf 7231925394598193938444) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153060609606779068) (lf 990889781804892210) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 945853788618670227) (lf 9298122862643030704144) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 66524279136297) (lf 9298140915524447191126) (lf 66524279136297) (lf 66524279136297)) (node (lf 2097312) (lf 945846087204601892) (lf 2097312) (lf 2097312)) (node (lf 3293461) (lf 107759119499332) (lf 3293461) (lf 3293461))) (node (node (lf 778263) (lf 1117012562409111576) (lf 778263) (lf 778263)) (node (lf 1564855) (lf 108858899685446) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 828753598149492774) (lf 15772246187) (lf 15772246187)) (lf 3490125))) (node (node (node (lf 565253) (lf 864780748316999696) (lf 565253) (lf 565253)) (node (lf 101716168319113) (lf 7896161319033439420456) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929432590) (lf 882780299124572168) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577650871) (lf 107759119401008) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246853) (lf 9297861653864642740240) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 9150666026733141884986) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108003719927611542) (lf 846753702739410956) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056439) (lf 9002893914660080746552) (lf 2056439) (lf 2056439))) (node (node (lf 204823) (lf 819747494782369816) (lf 204823) (lf 204823)) (node (lf 105565532897448) (lf 74774038962184) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925283) (lf 7453313358275015016484) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 1098987168515063878) (lf 3162407) (lf 3162407))) (node (node (lf 4362346521) (lf 7600842270470639566876) (lf 4362346521) (lf 4362346521)) (node (lf 565315) (lf 134148204101727) (lf 565315) (lf 565315)) (node (lf 16040911023) (lf 909818389563260966) (lf 16040911023) (lf 16040911023)) (lf 3277145))) (node (node (node (lf 4765048839) (lf 783715955829489692) (lf 4765048839) (lf 4765048839)) (node (lf 15771984011) (lf 9297978763947629002798) (lf 15771984011) (lf 15771984011)) (node (lf 102158438002440724053245970) (lf 738667307924226060) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255266907) (lf 1098993765584617520) (lf 8255266907) (lf 8255266907))) (node (node (lf 1187857) (lf 8043564121643404345360) (lf 1187857) (lf 1187857)) (node (lf 958521) (lf 9298122889031309770816) (lf 958521) (lf 958521)) (node (lf 138003542139035) (lf 9002920912068589207564) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050817) (lf 101162318364728) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 1135002771930857496) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 945846088077295652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547813) (lf 882795694166409252) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 134148204068944) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 7600923335263932383260) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 7453223270889304653832) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17181843694) (lf 801734197529428010) (lf 17181843694) (lf 17181843694)) (lf 3211625))) (node (node (node (lf 9740061028098481635332) (lf 1080963977066709046) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91277957943850287122137102) (lf 8043708253324154880046) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 765688907835981836) (lf 1744981) (lf 1744981)) (node (lf 68726792364093) (lf 9002857882564526833714) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 720655664502898824) (lf 8043645186436697161744) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 100617327796375) (lf 8855419053356566134862) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 747687703466000420) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 103361341423676) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 1135012667535654936) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559227) (lf 101162049855544) (lf 12953559227) (lf 12953559227)) (node (lf 66528037642341) (lf 1098968476817391652) (lf 66528037642341) (lf 66528037642341)) (lf 3506497)) (node (node (lf 127004935774343) (lf 8043744272225569259548) (lf 127004935774343) (lf 127004935774343)) (node (lf 6107553867) (lf 9002758780282980319240) (lf 6107553867) (lf 6107553867)) (node (lf 2007157) (lf 1098971775352274986) (lf 2007157) (lf 2007157)) (lf 3539315))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 6862972514117985091624) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053955576127045770) (lf 828737101985349640) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676557187077582389332) (lf 97861903990832) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11342520455) (lf 981897979403911246) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260774) (lf 8855392014166615818286) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 846753699786522636) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852565098911132447113276) (lf 891810588123512882) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1204243) (lf 7896134284241535614992) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 9298276019115222040654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 7231889378995314442276) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 990895279363031100) (lf 3326217) (lf 3326217))) (node (node (lf 990895282853224602) (lf 1117005965339246616) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12953559197) (lf 909834883244310596) (lf 12953559197) (lf 12953559197)) (node (lf 13282196222757368004648) (lf 91264834207782) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3227973))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 7822284270745919422504) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241787917) (lf 7453313342881852227592) (lf 6241787917) (lf 6241787917)) (node (lf 8121147447) (lf 891816085010481200) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 6198808649475800924176) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 8855401025763917086774) (lf 1466419) (lf 1466419)) (node (lf 120960574963908) (lf 6936804511016068513804) (lf 120960574963908) (lf 120960574963908)) (node (lf 1056863) (lf 7231970454783723536440) (lf 1056863) (lf 1056863))) (node (node (lf 696349) (lf 756690501989793816) (lf 696349) (lf 696349)) (node (lf 3825541145) (lf 12818571312) (lf 3825541145) (lf 3825541145)) (node (lf 942115) (lf 6789203550022498926628) (lf 942115) (lf 942115)) (node (lf 3522845) (lf 990899677409542212) (lf 3522845) (lf 3522845))) (node (node (lf 1564833) (lf 7084306414808068325404) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241712) (lf 115455096930384) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1957999) (lf 9002857875967457067046) (lf 1957999) (lf 1957999)) (lf 3539279))) (node (node (node (lf 11074117765) (lf 1080953530431176720) (lf 11074117765) (lf 11074117765)) (node (lf 101166412513416) (lf 8855401018067335692328) (lf 101166412513416) (lf 101166412513416)) (node (lf 130855776895118) (lf 945830694042075144) (lf 130855776895118) (lf 130855776895118)) (node (lf 8121032761) (lf 108858899480624) (lf 8121032761) (lf 8121032761))) (node (node (lf 5301723143) (lf 7600815242275805528080) (lf 5301723143) (lf 5301723143)) (node (lf 4094058533) (lf 8855365002464456196160) (lf 4094058533) (lf 4094058533)) (node (lf 189124053745748) (lf 882782499758440460) (lf 189124053745748) (lf 189124053745748)) (node (lf 1153058960071049406) (lf 8117477220718175928376) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1269787) (lf 963862685005709336) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 882782499154460684) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 7231970443788607258660) (lf 7315726437) (lf 7315726437)) (node (lf 3424553) (lf 945866979670638666) (lf 3424553) (lf 3424553))) (node (node (lf 12953329809) (lf 9150368772665060474908) (lf 12953329809) (lf 12953329809)) (node (lf 1630403) (lf 6789032397843495747592) (lf 1630403) (lf 1630403)) (node (lf 62129722695729) (lf 91266713518118) (lf 62129722695729) (lf 62129722695729)) (lf 3473755))) (node (node (node (lf 13355786375) (lf 1080956280485314600) (lf 13355786375) (lf 13355786375)) (node (lf 11476967565) (lf 8855274920576303972398) (lf 11476967565) (lf 11476967565)) (node (lf 133605361361107) (lf 738667310071709708) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980598971) (lf 134148204068912) (lf 16980598971) (lf 16980598971))) (node (node (lf 26940249612297) (lf 7822239221555506102288) (lf 26940249612297) (lf 26940249612297)) (node (lf 11363716799950966112292) (lf 9298239982621621616704) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1126020317460381850) (lf 1098955282677628940) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17248952513) (lf 8117450201319434911804) (lf 17248952513) (lf 17248952513))) (node (node (lf 8043618171440365453450) (lf 864793387331960856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 91266713378854) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 9002920925262728740900) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 1098999263142969436) (lf 3522871) (lf 3522871))) (node (node (lf 1026913085091496068) (lf 9150449837458353291292) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503909063) (lf 9002749773083725561864) (lf 15503909063) (lf 15503909063)) (node (lf 7718199347) (lf 882798990822244394) (lf 7718199347) (lf 7718199347)) (lf 3178861)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 8855220874082240544808) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315529803) (lf 74772159791112) (lf 7315529803) (lf 7315529803)) (node (lf 139104933028069) (lf 1098976173398310960) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11342585993) (lf 756683904919994384) (lf 11342585993) (lf 11342585993)) (node (lf 26941189333009) (lf 9298122879135705120814) (lf 26941189333009) (lf 26941189333009)) (node (lf 761941) (lf 76971183046668) (lf 761941) (lf 761941)) (node (lf 139105067049149) (lf 9002920932959310135346) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 679955) (lf 7896161305839299887120) (lf 679955) (lf 679955)) (node (lf 3825655849) (lf 9298122900026426048596) (lf 3825655849) (lf 3825655849)) (node (lf 778327) (lf 801730896981262372) (lf 778327) (lf 778327)) (node (lf 3375377) (lf 1098981670956924988) (lf 3375377) (lf 3375377))) (node (node (lf 270363) (lf 1117009263874179096) (lf 270363) (lf 270363)) (node (lf 1135012671898730652) (lf 107759119401023) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315742795) (lf 1098969576328527910) (lf 7315742795) (lf 7315742795)) (lf 3162439))) (node (node (node (lf 73733) (lf 702640711203520528) (lf 73733) (lf 73733)) (node (lf 57728186064937) (lf 9150449844055423057960) (lf 57728186064937) (lf 57728186064937)) (node (lf 7315431437) (lf 7231970428395444469768) (lf 7315431437) (lf 7315431437)) (node (lf 16712130791) (lf 990895278289027120) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944059559947) (lf 7084252365015470014480) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213631667) (lf 7822284280641524072506) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 828739302619283468) (lf 1761367) (lf 1761367)) (node (lf 974943) (lf 846777891995222072) (lf 974943) (lf 974943))) (node (node (lf 5838921751) (lf 927827290380009496) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 765686709819359240) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990885) (lf 801730898994544676) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 1098986069003436100) (lf 3490079) (lf 3490079))) (node (node (lf 1237135) (lf 8043537106642709839900) (lf 1237135) (lf 1237135)) (node (lf 106115557171361) (lf 134148203995216) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175194347) (lf 8117450189224807006246) (lf 16175194347) (lf 16175194347)) (lf 3162451))) (node (node (node (lf 1006706695) (lf 1134996725959720976) (lf 1006706695) (lf 1006706695)) (node (lf 10994736874783047434250) (lf 9298140890235679752232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843434513) (lf 1098953083654373384) (lf 62127843434513) (lf 62127843434513)) (node (lf 140754200477940) (lf 115454224498736) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 11745239183) (lf 9150341744470226436112) (lf 11745239183) (lf 11745239183)) (node (lf 7852154917) (lf 8043735284817523802176) (lf 7852154917) (lf 7852154917)) (node (lf 1794139) (lf 891789699013197836) (lf 1794139) (lf 1794139)) (node (lf 8658067521) (lf 945857082321141816) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959644179) (lf 1134999473395925016) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 76973062479884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 846766897147379748) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 1098989367538286666) (lf 3326251) (lf 3326251))) (node (node (lf 319523) (lf 9150404801462079504412) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 630578721870413832) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 111225898279995991999184944) (lf 990883184735125542) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 878307492130979886) (lf 13356032135) (lf 13356032135)) (node (lf 12617859236) (lf 7822284274044454305838) (lf 12617859236) (lf 12617859236)) (node (lf 120410953375891) (lf 9002749775282748817420) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250171) (lf 828760193340211250) (lf 16846250171) (lf 16846250171))) (node (node (lf 82209907356971112272592904) (lf 7084387473004291375120) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407855638) (lf 8855392031758801862734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 990868891083964428) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 891816087292264508) (lf 3195139) (lf 3195139))) (node (node (lf 4093878285) (lf 1135009369000722456) (lf 4093878285) (lf 4093878285)) (node (lf 4094124061) (lf 6375997488) (lf 4094124061) (lf 4094124061)) (node (lf 16040911047) (lf 945846088949710884) (lf 16040911047) (lf 16040911047)) (lf 3506491)) (node (node (lf 88859811084653856798556166) (lf 8043708243428550230044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 6936723444023752441864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662547) (lf 909820588586516522) (lf 16443662547) (lf 16443662547)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 7600878305864728363048) (lf 26940786663433) (lf 26940786663433)) (node (lf 5033730061) (lf 1098953083654111240) (lf 5033730061) (lf 5033730061)) (node (lf 9298276040563618513108) (lf 909828284765110320) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5033517067) (lf 864770297587499024) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688721) (lf 9298239972726016966702) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241820741) (lf 76973062094860) (lf 6241820741) (lf 6241820741)) (node (lf 139104664395965) (lf 97863783284786) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013756563) (lf 8043744265628499492880) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 9298276022413756923988) (lf 35737953558553) (lf 35737953558553)) (node (lf 1802400) (lf 891802890870849572) (lf 1802400) (lf 1802400)) (node (lf 3178773) (lf 909834884116725828) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 1117010363385823256) (lf 221207) (lf 221207)) (node (lf 516143) (lf 909835982755938374) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 9002812839971183280166) (lf 16040943787) (lf 16040943787)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 878297594512916496) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 8855364989270316662824) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523139655) (lf 846751503984590856) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880247) (lf 909834881834975280) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246859) (lf 8043483056850111528976) (lf 10537246859) (lf 10537246859)) (node (lf 1089973376620322978) (lf 9298023806540972556346) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211594469526) (lf 9002839847275296391180) (lf 118211594469526) (lf 118211594469526)) (node (lf 2105591) (lf 882806687403638840) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 1080949679992307736) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184567) (lf 945830694914506760) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 9002812838871671652388) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 108858899562566) (lf 3227941) (lf 3227941))) (node (node (lf 2214830097) (lf 6715398554930970476572) (lf 2214830097) (lf 2214830097)) (node (lf 9445602264933595545760) (lf 1098999263142862940) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943823) (lf 7453376409769309945894) (lf 16040943823) (lf 16040943823)) (lf 3178841))) (node (node (node (lf 2617368583) (lf 100066497314840) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 7084369475098456277038) (lf 15772016811) (lf 15772016811)) (node (lf 50033618231379) (lf 74774039298056) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 134148203872304) (lf 2056315) (lf 2056315))) (node (node (lf 11745222791) (lf 7084333429808762830864) (lf 11745222791) (lf 11745222791)) (node (lf 7852236857) (lf 8043744292016778559552) (lf 7852236857) (lf 7852236857)) (node (lf 104576584825607806998102042) (lf 8117477196528920117260) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249050873) (lf 9002956965054864048184) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 954858784151683096) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 891802892548751396) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564517) (lf 7748515306650433257508) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 120953259130960) (lf 3244337) (lf 3244337))) (node (node (lf 1368227) (lf 8855274910680699322396) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 6789140484234552836104) (lf 1630279) (lf 1630279)) (node (lf 111225898279994892218925104) (lf 909820588183650346) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3309923))) (node (node (node (lf 79790579942186610048679940) (lf 1080971124630487086) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 9150449847353957941294) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 747674510937079820) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329366109) (lf 7231970451485188653106) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82209907429036952849055752) (lf 7600923328666862616592) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802102669491) (lf 8855401038958056620110) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556701) (lf 747687701318516772) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326211) (lf 909830486070214716) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230797) (lf 981890277923356696) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389140541) (lf 1098983324385181746) (lf 8389140541) (lf 8389140541)) (node (lf 15503777959) (lf 9003001990056021557284) (lf 15503777959) (lf 15503777959)) (lf 3408193)) (node (node (lf 127005338443943) (lf 8855392004271011168284) (lf 127005338443943) (lf 127005338443943)) (node (lf 1622152) (lf 8117315064743311228936) (lf 1622152) (lf 1622152)) (node (lf 16846315699) (lf 945849387484594218) (lf 16846315699) (lf 16846315699)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 7822257249148155150376) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241787973) (lf 801715507710803976) (lf 6241787973) (lf 6241787973)) (node (lf 1135041812513980628) (lf 101162049536048) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13624254603) (lf 981863889643962384) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 9150449851752004452406) (lf 62126769446929) (lf 62126769446929)) (node (lf 134705007206611) (lf 801717704855011340) (lf 134705007206611) (lf 134705007206611)) (node (lf 1139548161054572732) (lf 9003001997752602951730) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 237587) (lf 9298140877041540218896) (lf 237587) (lf 237587)) (node (lf 66524279136281) (lf 9150666042126304673878) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 990882084149395492) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 107759387934788) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 1117024657037197336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 1098987168514957382) (lf 1564847) (lf 1564847)) (node (lf 1126030764498567338) (lf 7231970444888118886438) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3359055))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 4630814725) (lf 4630814725)) (node (lf 828755251310133384) (lf 8855392010868080934952) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405532717255) (lf 882780300735184904) (lf 131405532717255) (lf 131405532717255)) (node (lf 2039929) (lf 107759387836464) (lf 2039929) (lf 2039929))) (node (node (lf 702640716170477700) (lf 6420223621556246741008) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094107699) (lf 9298239979323086733370) (lf 4094107699) (lf 4094107699)) (node (lf 8120885333) (lf 846753703007846412) (lf 8120885333) (lf 8120885333)) (node (lf 2056431) (lf 7453376419664914595896) (lf 2056431) (lf 2056431))) (node (node (lf 3825410057) (lf 837761893560287256) (lf 3825410057) (lf 3825410057)) (node (lf 136352328261814) (lf 74774039224328) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990851) (lf 828752496758816804) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 945866977925791818) (lf 3211559) (lf 3211559))) (node (node (lf 4362346513) (lf 7822203199355556839452) (lf 4362346513) (lf 4362346513)) (node (lf 581699) (lf 6051162634893771505672) (lf 581699) (lf 581699)) (node (lf 16040714415) (lf 909818391442309158) (lf 16040714415) (lf 16040714415)) (lf 3293529))) (node (node (node (lf 79187223900077411688054791) (lf 864776894858919964) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 102816082649227) (lf 7084387489496965791790) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 6567779557548658819084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255135803) (lf 120953259130928) (lf 8255135803) (lf 8255135803))) (node (node (lf 26939175854089) (lf 8855220860888101011472) (lf 26939175854089) (lf 26939175854089)) (node (lf 499749) (lf 8855419045659984740416) (lf 499749) (lf 499749)) (node (lf 138003407855771) (lf 945832893065330700) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249018097) (lf 1098979471933636664) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 864791188308672536) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 990882084351082532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369543845) (lf 9002893903664964468772) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 134148204101712) (lf 3408183) (lf 3408183))) (node (node (lf 10773348921001831055364) (lf 7822284264148849655836) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12027736550504384708614) (lf 738665111048454152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17181843694) (lf 9002812842170206535722) (lf 17181843694) (lf 17181843694)) (lf 3228009))) (node (node (node (lf 9740061028098951421958) (lf 1080966172667043898) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 96218744414351) (lf 9150512897748741242926) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933445) (lf 765688909446594572) (lf 5704933445) (lf 5704933445)) (node (lf 114852675792889672658419804) (lf 882803388868755506) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 79724123619464) (lf 8855301925681393827856) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968418983) (lf 9150566958536455831630) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 747687705076613156) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 1098981670956695612) (lf 3211529) (lf 3211529))) (node (node (lf 121508719763613) (lf 954876376337989656) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187741) (lf 882808887433527356) (lf 106115557187741) (lf 106115557187741)) (node (lf 66528037642281) (lf 765703203366191142) (lf 66528037642281) (lf 66528037642281)) (lf 3522881)) (node (node (lf 100617059360903) (lf 9150566931048665137180) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 6936741458422261956616) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867093) (lf 828760191729549360) (lf 68727597867093) (lf 68727597867093)) (lf 3178869))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 7084333443002902364200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 846751500763267080) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104933028083) (lf 990889780730806320) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 92918464454789) (lf 1080977171206242382) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664260750) (lf 9150539919346505515054) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933445) (lf 882782497342357516) (lf 5704933445) (lf 5704933445)) (node (lf 114852675792886373586534460) (lf 891810590002561074) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 188435) (lf 8043708236831480463376) (lf 188435) (lf 188435)) (node (lf 9076653868811560468630) (lf 8043744303011894837332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 765702101975515172) (lf 16980353181) (lf 16980353181)) (node (lf 3195149) (lf 9003002003250161090620) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939724) (lf 1135020364117164056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980123837) (lf 107758515519556) (lf 16980123837) (lf 16980123837)) (node (lf 13282196226605860044840) (lf 990883183661023270) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 7896071247040891846696) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315529741) (lf 828737103596027912) (lf 7315529741) (lf 7315529741)) (node (lf 7986896951) (lf 909830483788398640) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624500363) (lf 6420169578360718196752) (lf 13624500363) (lf 13624500363)) (node (lf 3959873587) (lf 9150666024534118629430) (lf 3959873587) (lf 3959873587)) (node (lf 134155184283858) (lf 7231952416195958210572) (lf 134155184283858) (lf 134155184283858)) (node (lf 1007727) (lf 7453331383668640809016) (lf 1007727) (lf 1007727))) (node (node (lf 10182981046451145162756) (lf 783712100156669976) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 8120639529) (lf 630578720997998600) (lf 8120639529) (lf 8120639529)) (node (lf 106994141370981130044981282) (lf 6936777502612443775012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 9003002007648207601732) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 7600815248872875294748) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 120952655151184) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211023) (lf 7453367402570055188518) (lf 7584211023) (lf 7584211023)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 1080971122617221136) (lf 13221601413) (lf 13221601413)) (node (lf 101166412497032) (lf 9150548923247225389096) (lf 101166412497032) (lf 101166412497032)) (node (lf 130855776862350) (lf 990866690986868744) (lf 130855776862350) (lf 130855776862350)) (node (lf 113643749955258445950943288) (lf 111056043720752) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301985295) (lf 7822176171160722800656) (lf 5301985295) (lf 5301985295)) (node (lf 499763) (lf 9150512907644345892928) (lf 499763) (lf 499763)) (node (lf 189121772027928) (lf 882782500026875916) (lf 189121772027928) (lf 189121772027928)) (node (lf 2105473) (lf 909828286778523704) (lf 2105473) (lf 2105473))) (node (node (lf 1946378259) (lf 981877083783626776) (lf 1946378259) (lf 1946378259)) (node (lf 94902964506261946789871642) (lf 909804096918732812) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852597349) (lf 846766895268331556) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 990902975675990090) (lf 3162411) (lf 3162411))) (node (node (lf 1319057) (lf 9297942725255005323292) (lf 1319057) (lf 1319057)) (node (lf 1663171) (lf 6936606350433440595976) (lf 1663171) (lf 1663171)) (node (lf 62129722499121) (lf 1098969576328790054) (lf 62129722499121) (lf 62129722499121)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 819750800632234030) (lf 11208351879) (lf 11208351879)) (node (lf 12684976269) (lf 9150422825756193669166) (lf 12684976269) (lf 12684976269)) (node (lf 120410819158163) (lf 8117306059743079727116) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315739) (lf 134148204101680) (lf 16846315739) (lf 16846315739))) (node (node (lf 44533509398537) (lf 8855256889685120040976) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 9298276011418640646208) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 945832894541742092) (lf 1810525) (lf 1810525)) (node (lf 2105537) (lf 882808888037507132) (lf 2105537) (lf 2105537))) (node (node (lf 1286173) (lf 954865381221548056) (lf 1286173) (lf 1286173)) (node (lf 4362575931) (lf 91266713640998) (lf 4362575931) (lf 4362575931)) (node (lf 7047274535) (lf 90166933454884) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 134148204101736) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 9298023790048298139676) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 6272640657369000624136) (lf 14430036103) (lf 14430036103)) (node (lf 111830139851395719213236274) (lf 882798992432857130) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3244397)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 9150368779262130241576) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436432397) (lf 990866690986606600) (lf 5436432397) (lf 5436432397)) (node (lf 139104933028053) (lf 846777889042399280) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 756683911430455428) (lf 783705503086870544) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695688745) (lf 8855419035764380090414) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852433477) (lf 945832893065068556) (lf 7852433477) (lf 7852433477)) (node (lf 141304224719069) (lf 945853783786258482) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5570453523) (lf 8855391997673941401616) (lf 5570453523) (lf 5570453523)) (node (lf 3825655833) (lf 8855419056655101018196) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 828752495148138532) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 909834882237677636) (lf 3457297) (lf 3457297))) (node (node (lf 270359) (lf 1135023662652096536) (lf 270359) (lf 270359)) (node (lf 532543) (lf 107759119622212) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 7231925408891845099558) (lf 7315742763) (lf 7315742763)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 756694357259911184) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 9298023796645367906344) (lf 57727649128457) (lf 57727649128457)) (node (lf 7315628045) (lf 846751502105542664) (lf 7315628045) (lf 7315628045)) (node (lf 16712130775) (lf 103361072824368) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946296333) (lf 7600761199080276983824) (lf 1946296333) (lf 1946296333)) (node (lf 133602945163411) (lf 8043645209526441345082) (lf 133602945163411) (lf 133602945163411)) (node (lf 5839151175) (lf 8117396131735627300876) (lf 5839151175) (lf 5839151175)) (node (lf 909407) (lf 846777892263657528) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 954848888546885656) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 74773166424072) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 8117369123332002562084) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 909835981749305414) (lf 3522847) (lf 3522847))) (node (node (lf 1564815) (lf 8855193845887406506012) (lf 1564815) (lf 1564815)) (node (lf 141300197728441) (lf 115455969452114) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175194343) (lf 882796793409601574) (lf 16175194343) (lf 16175194343)) (lf 3195219))) (node (node (node (lf 1543577607) (lf 1134986279256612880) (lf 1543577607) (lf 1543577607)) (node (lf 10994736881380117200906) (lf 9150666016837537234984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7583965201) (lf 945830695786921992) (lf 7583965201) (lf 7583965201)) (node (lf 136905708437688) (lf 120952453726256) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 13892722831) (lf 9297915697060171284496) (lf 13892722831) (lf 13892722831)) (node (lf 958515) (lf 8855392024062220468288) (lf 958515) (lf 958515)) (node (lf 51133398278219) (lf 9002902897670079692812) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034801) (lf 101162049732664) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644171) (lf 819750793317302296) (lf 3959644171) (lf 3959644171)) (node (lf 103916399648939) (lf 1098955282677751820) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693637) (lf 9002857874867945439268) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 1098989367538319434) (lf 3359023) (lf 3359023))) (node (node (lf 352291) (lf 7084387479601361141788) (lf 352291) (lf 352291)) (node (lf 15369674949) (lf 6125057697579801018376) (lf 15369674949) (lf 15369674949)) (node (lf 111225344864161882050265136) (lf 91266713714726) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3162467))) (node (node (node (lf 1122313) (lf 963865988708352046) (lf 1122313) (lf 1122313)) (node (lf 11409850508) (lf 7896071250339426730030) (lf 11409850508) (lf 11409850508)) (node (lf 133605092909203) (lf 747674507178983436) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846119099) (lf 8117396152626348228658) (lf 16846119099) (lf 16846119099))) (node (node (lf 82209907429028706310520840) (lf 7822257235954015617040) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 93696104730989123407757334) (lf 9150539936938691559502) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 76973062553612) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 909830484191166524) (lf 3219847) (lf 3219847))) (node (node (lf 6241361933) (lf 927847081589604376) (lf 6241361933) (lf 6241361933)) (node (lf 8389107771) (lf 120952655151152) (lf 8389107771) (lf 8389107771)) (node (lf 16040911015) (lf 9002956954059747770404) (lf 16040911015) (lf 16040911015)) (lf 3522875)) (node (node (lf 88859811120682653817520134) (lf 9150512887853136592924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13356277897) (lf 7231871349203642138632) (lf 13356277897) (lf 13356277897)) (node (lf 16443662515) (lf 909820590465564714) (lf 16443662515) (lf 16443662515)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 8855256902879259574312) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315628107) (lf 6936777487219280986120) (lf 7315628107) (lf 7315628107)) (node (lf 1135043461982863588) (lf 101160438923312) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9597722763) (lf 927820693310210064) (lf 9597722763) (lf 9597722763)) (node (lf 35737416572945) (lf 9298276001523035996206) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852499029) (lf 1098955282677366796) (lf 7852499029) (lf 7852499029)) (node (lf 1153060609606975708) (lf 1098976173398556722) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161240211) (lf 8855401004873196158992) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 8855419057754612645974) (lf 66524816023607) (lf 66524816023607)) (node (lf 17181671584) (lf 909817289648767012) (lf 17181671584) (lf 17181671584)) (node (lf 3195157) (lf 9002920942854914785348) (lf 3195157) (lf 3195157))) (node (node (lf 221199) (lf 1135024762163740696) (lf 221199) (lf 221199)) (node (lf 1581247) (lf 108858027147334) (lf 1581247) (lf 1581247)) (node (lf 16846250187) (lf 828753596270444582) (lf 16846250187) (lf 16846250187)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 819744752043212816) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 9150512894450206359592) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465414) (lf 9002857859474782650376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577781975) (lf 107757508788272) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940485) (lf 8855139796094808195088) (lf 9731940485) (lf 9731940485)) (node (lf 1089971177395601554) (lf 9150539925943575281722) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135254360342678) (lf 7231970430594467725324) (lf 135254360342678) (lf 135254360342678)) (node (lf 2105583) (lf 882806689014251576) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 1116978477548142616) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297257) (lf 990866691188293640) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892515) (lf 6936804524210208047140) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 1098987168514834502) (lf 3309861) (lf 3309861))) (node (node (lf 4362346525) (lf 6862972507520915324956) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151776) (lf 7248609375) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943791) (lf 891803991053746214) (lf 16040943791) (lf 16040943791)) (lf 3211609))) (node (node (node (lf 4764852231) (lf 136350381572120) (lf 4764852231) (lf 4764852231)) (node (lf 12550758539) (lf 8855256906177794457646) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222141603906) (lf 1098953083654569992) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615707) (lf 115455700910128) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 7822203192758487072784) (lf 13892706439) (lf 13892706439)) (node (lf 466981) (lf 8855401031261475225664) (lf 466981) (lf 466981)) (node (lf 121510733439179) (lf 909804097522712588) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050865) (lf 990893080339775544) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 1080959575597105176) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 909817291058266148) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 8117450188125295378468) (lf 6778560549) (lf 6778560549)) (node (lf 3375413) (lf 120953527566416) (lf 3375413) (lf 3375413))) (node (node (lf 1400995) (lf 9150422815860589019164) (lf 1400995) (lf 1400995)) (node (lf 12027736550504854511682) (lf 6936714436824497684488) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 17181843694) (lf 93463857463338) (lf 17181843694) (lf 17181843694)) (lf 3342691))) (node (node (node (lf 9739988966106397196292) (lf 1116988376039227438) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941189349415) (lf 9298023799943902789678) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206032956583854226) (lf 747674511205515276) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329366077) (lf 846774593460338738) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 79724190736521) (lf 7822284257551779889168) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 9150548944137946316878) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 6789149506826970382372) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 9002920938456868274236) (lf 3350935) (lf 3350935))) (node (node (lf 121508719730843) (lf 1080969471201902616) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 846777891391242296) (lf 68723839311901) (lf 68723839311901)) (node (lf 1108016365720617126) (lf 90167202086948) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440961)) (node (node (lf 100616656707719) (lf 9150539909450900865052) (lf 100616656707719) (lf 100616656707719)) (node (lf 1605768) (lf 747672311913824264) (lf 1605768) (lf 1605768)) (node (lf 16309182643) (lf 990885383758381098) (lf 16309182643) (lf 16309182643)) (lf 3506545)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 8855274917277769089064) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315529797) (lf 9002812823478508863496) (lf 7315529797) (lf 7315529797)) (node (lf 1135043461982748884) (lf 101162317971504) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 11476787339) (lf 1080943082922508304) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333678120) (lf 9298023804341949300790) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134704470319301) (lf 801717706465624076) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153060609204125884) (lf 97863783481394) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 237593) (lf 9150666003643397701648) (lf 237593) (lf 237593)) (node (lf 4362543145) (lf 9298239994716249522262) (lf 4362543145) (lf 4362543145)) (node (lf 942181) (lf 90166933192740) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 1098986069003206724) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 1135039055815114776) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 111057050402890) (lf 1581121) (lf 1581121)) (node (lf 68727060930667) (lf 846767994779959334) (lf 68727060930667) (lf 68727060930667)) (lf 3408207))) (node (node (node (lf 9463472261) (lf 954852740864573456) (lf 9463472261) (lf 9463472261)) (node (lf 101166412513444) (lf 9150539916047970631720) (lf 101166412513444) (lf 101166412513444)) (node (lf 113813078204559) (lf 882780301003620360) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131113) (lf 1098986069003108400) (lf 8121131113) (lf 8121131113))) (node (node (lf 1171471) (lf 6715371526736136437776) (lf 1171471) (lf 1171471)) (node (lf 3825623077) (lf 9298276008120105762874) (lf 3825623077) (lf 3825623077)) (node (lf 5839167513) (lf 7453367388276404027404) (lf 5839167513) (lf 5839167513)) (node (lf 2023663) (lf 891813886658396216) (lf 2023663) (lf 2023663))) (node (node (lf 204809) (lf 864783491727163416) (lf 204809) (lf 204809)) (node (lf 136351858475176) (lf 1098953083654496264) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990819) (lf 828752498369429540) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 111057654382666) (lf 3227943) (lf 3227943))) (node (node (lf 10805813393) (lf 7895990175650529263644) (lf 10805813393) (lf 10805813393)) (node (lf 614467) (lf 6124949611188743929864) (lf 614467) (lf 614467)) (node (lf 8855513644349823500462) (lf 945847186716491814) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342681))) (node (node (node (lf 9597689991) (lf 783718705078321192) (lf 9597689991) (lf 9597689991)) (node (lf 129205167055019) (lf 7600896323561772761134) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953392339) (lf 6789140486433576091660) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980599027) (lf 120953527566384) (lf 16980599027) (lf 16980599027))) (node (node (lf 26939175837705) (lf 9150368766067990708240) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852236837) (lf 9150566950839874437184) (lf 7852236837) (lf 7852236837)) (node (lf 990912328639266970) (lf 990868890010124300) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105593) (lf 1098979471933669432) (lf 2105593) (lf 2105593))) (node (node (lf 12550627467) (lf 954863182198259736) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 90166933577764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134155788124324) (lf 909817290051633188) (lf 134155788124324) (lf 134155788124324)) (node (lf 3424567) (lf 9003002015344788996178) (lf 3424567) (lf 3424567))) (node (node (lf 11342749829) (lf 7896071240443822080028) (lf 11342749829) (lf 11342749829)) (node (lf 98531217821735768159698950) (lf 8117306057544056471560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2097393) (lf 846770195413827626) (lf 2097393) (lf 2097393)) (lf 3260777))) (node (node (node (lf 9740061028098951421956) (lf 1080969474624847936) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 131403384971431) (lf 9298086850338686091310) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433491) (lf 765688909715030028) (lf 7852433491) (lf 7852433491)) (node (lf 114852675792889672658419772) (lf 882803390479368242) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87970662170764) (lf 9150449830861283524624) (lf 87970662170764) (lf 87970662170764)) (node (lf 7010591510958326464662) (lf 9298140911126400680014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733455517) (lf 747687705345048612) (lf 121510733455517) (lf 121510733455517)) (node (lf 3227913) (lf 945859283089244220) (lf 3227913) (lf 3227913))) (node (node (lf 121508719730829) (lf 963883575726948376) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 103360469008444) (lf 139101174472891) (lf 139101174472891)) (node (lf 13282196226605860044900) (lf 828753594659766310) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3547567)) (node (node (lf 6715398561535624495238) (lf 9150666010240467468316) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129206509461643) (lf 765686708812726280) (lf 129206509461643) (lf 129206509461643)) (node (lf 8389599349) (lf 846774590507466800) (lf 8389599349) (lf 8389599349)) (lf 3277173))))) (node (node (node (node (node (lf 90119) (lf 3539321) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 7822203205952626606120) (lf 1384489) (lf 1384489)) (node (lf 5436432453) (lf 882780298319101960) (lf 5436432453) (lf 5436432453)) (node (lf 136905641320661) (lf 97863514603568) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9731907717) (lf 1080981569252753494) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664227982) (lf 9298113871936450363438) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433491) (lf 891789696731316236) (lf 7852433491) (lf 7852433491)) (node (lf 139105067245789) (lf 9002902918560800620594) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221203) (lf 9150512881256066826256) (lf 221203) (lf 221203)) (node (lf 1515577) (lf 8855401042256591503444) (lf 1515577) (lf 1515577)) (node (lf 1135028616763703452) (lf 765702103854563364) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3244301) (lf 103361341620284) (lf 3244301) (lf 3244301))) (node (node (lf 990895282651873420) (lf 963886874261880856) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472861) (lf 945863680263340100) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282196226605860028456) (lf 91266444820518) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3293509))) (node (node (node (lf 1089541) (lf 89619861536784) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 8043645199630836695080) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315628101) (lf 828737105206640648) (lf 7315628101) (lf 7315628101)) (node (lf 7986667575) (lf 103359462211632) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 6715317483540607893520) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717969971) (lf 9298239977124063477814) (lf 7717969971) (lf 7717969971)) (node (lf 134154714497220) (lf 7305739392490930634764) (lf 134154714497220) (lf 134154714497220)) (node (lf 1007711) (lf 846777890384609336) (lf 1007711) (lf 1007711))) (node (node (lf 1237015) (lf 837755296490422296) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 738665112055087112) (lf 8120639513) (lf 8120639513)) (node (lf 1892581) (lf 7231925407792333471780) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 107759388131396) (lf 3408159) (lf 3408159))) (node (node (lf 1269903) (lf 7822176177757792567324) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288176160) (lf 6980100176) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584210991) (lf 882796791798988838) (lf 7584210991) (lf 7584210991)) (lf 3211601))) (node (node (node (lf 13221798021) (lf 1116982327450206224) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 9298122875837170237480) (lf 1400875) (lf 1400875)) (node (lf 7583965263) (lf 74773770665992) (lf 7583965263) (lf 7583965263)) (node (lf 136905775554745) (lf 990902974870536240) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956875) (lf 7895963147455695224848) (lf 9731956875) (lf 9731956875)) (node (lf 7852236851) (lf 9298086860234290741312) (lf 7852236851) (lf 7852236851)) (node (lf 1549304248285167640) (lf 9002893890470824935436) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8658067577) (lf 909828287046959160) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 1080956277062172696) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 76972189941772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047258181) (lf 8117414159328276348964) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 990902975944425546) (lf 3195179) (lf 3195179))) (node (node (lf 1581217) (lf 7822239228152575868956) (lf 1581217) (lf 1581217)) (node (lf 1728707) (lf 630578719991365640) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 945847188461338662) (lf 62129454063665) (lf 62129454063665)) (lf 3539291))) (node (node (node (lf 13355835527) (lf 837765199141748782) (lf 13355835527) (lf 13355835527)) (node (lf 12684927117) (lf 9297996778346138517550) (lf 12684927117) (lf 12684927117)) (node (lf 133604958691475) (lf 738667311682322444) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315707) (lf 6936804531906789441586) (lf 16846315707) (lf 16846315707))) (node (node (lf 44533509529617) (lf 9150404794865009737744) (lf 44533509529617) (lf 44533509529617)) (node (lf 31339772796967) (lf 7896161339924160348238) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 945832894810177548) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162371) (lf 882808888305942588) (lf 3162371) (lf 3162371))) (node (node (lf 1946378253) (lf 1080966172666970136) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026781) (lf 105015708942384) (lf 35738222026781) (lf 35738222026781)) (node (lf 7986798631) (lf 90167201890340) (lf 7986798631) (lf 7986798631)) (lf 3391803)) (node (node (lf 88858040197222780681601030) (lf 7822347314543632957468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503777927) (lf 747672308155727880) (lf 15503777927) (lf 15503777927)) (node (lf 16577896691) (lf 882798992701292586) (lf 16577896691) (lf 16577896691)) (lf 3260781)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 9297942731852075089960) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241738821) (lf 74773770403848) (lf 6241738821) (lf 6241738821)) (node (lf 136905641205973) (lf 882806686598234160) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1138699) (lf 819734300642705424) (lf 1138699) (lf 1138699)) (node (lf 35737416622097) (lf 9298140893534214635566) (lf 35737416622097) (lf 35737416622097)) (node (lf 696389) (lf 990868890009862156) (lf 696389) (lf 696389)) (node (lf 141304224719037) (lf 990889780731052082) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12013723795) (lf 9150539902853831098384) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 9150666041026793046100) (lf 8120639543) (lf 8120639543)) (node (lf 17248788641) (lf 846766893926055972) (lf 17248788641) (lf 17248788641)) (node (lf 3490065) (lf 8117477227315245695044) (lf 3490065) (lf 3490065))) (node (node (lf 270351) (lf 981902372551442456) (lf 270351) (lf 270351)) (node (lf 516155) (lf 107759388057668) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 7305712385186817523750) (lf 7181262891) (lf 7181262891)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 783715955024183312) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 7822347321140702724136) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124504285802479628) (lf 8117414143935113560072) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16712130743) (lf 103361341259824) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887580933094851559428) (lf 7822122127965194256400) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 8855301948771138011194) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116164807) (lf 828739304229896204) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138689183988937637950) (lf 9002857885863061717048) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 963856087935844376) (lf 14429642899) (lf 14429642899)) (node (lf 66524279021593) (lf 828737104602660872) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876131) (lf 801730900605157412) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 909835983628353606) (lf 3178789) (lf 3178789))) (node (node (lf 855771900466610318) (lf 9150341751067296202780) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 869299194305118368) (lf 1098993765584724050) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175194319) (lf 882796793678037030) (lf 16175194319) (lf 16175194319)) (lf 3277139))) (node (node (node (lf 2617319431) (lf 92369915805720) (lf 2617319431) (lf 2617319431)) (node (lf 12550791339) (lf 9298239969427482083368) (lf 12550791339) (lf 12550791339)) (node (lf 1513271052884099088) (lf 990866691792273416) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140754200477880) (lf 6979977264) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11745222795) (lf 6715398548333900709904) (lf 11745222795) (lf 11745222795)) (node (lf 4094107685) (lf 9150539929242110165056) (lf 4094107685) (lf 4094107685)) (node (lf 104576584825608357357961242) (lf 909804095912099852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034753) (lf 101162318168120) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107389979) (lf 837765192095219736) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 90164181729316) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693605) (lf 7453367401470543560740) (lf 7315693605) (lf 7315693605)) (node (lf 3178801) (lf 115455700910160) (lf 3178801) (lf 3178801))) (node (node (lf 417827) (lf 7822257242551085383708) (lf 417827) (lf 417827)) (node (lf 14295801989) (lf 738665108900970504) (lf 14295801989) (lf 14295801989)) (node (lf 111225898279995991998988336) (lf 1098969576328986662) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3195235))) (node (node (node (lf 13745036271623) (lf 981880387217866798) (lf 13745036271623) (lf 13745036271623)) (node (lf 12617859212) (lf 8043645202929371578414) (lf 12617859212) (lf 12617859212)) (node (lf 8929206034056162730178) (lf 7231871351402665394188) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298289549712696230074) (lf 828760195219259442) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82209907429036952849072140) (lf 8855274904083629555728) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107957927) (lf 9298113889528636407886) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369941) (lf 1098955282677825548) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 8117477222917199183932) (lf 3285391) (lf 3285391))) (node (node (lf 6241624093) (lf 954868679756480536) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860061) (lf 7248535600) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 990882084955062308) (lf 16577781959) (lf 16577781959)) (lf 3350935)) (node (node (lf 100617059377319) (lf 7896161312436369653788) (lf 100617059377319) (lf 100617059377319)) (node (lf 1622212) (lf 7453232278088559411208) (lf 1622212) (lf 1622212)) (node (lf 16577880243) (lf 93465468338218) (lf 16577880243) (lf 16577880243)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 9150404808059149271080) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241738765) (lf 801715505831755784) (lf 6241738765) (lf 6241738765)) (node (lf 1135043461982863572) (lf 945857082320945200) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10403029131) (lf 954842291477086224) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446953) (lf 7822284278442500816950) (lf 62126769446953) (lf 62126769446953)) (node (lf 7852433477) (lf 6789203536828359393292) (lf 7852433477) (lf 7852433477)) (node (lf 1153060609606975676) (lf 9002956961756329164850) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161436819) (lf 9150548910053085855760) (lf 14161436819) (lf 14161436819)) (node (lf 31339772715033) (lf 9150566962934502342742) (lf 31339772715033) (lf 31339772715033)) (node (lf 17181671584) (lf 90165322580004) (lf 17181671584) (lf 17181671584)) (node (lf 3277077) (lf 990899676335702084) (lf 3277077) (lf 3277077))) (node (node (lf 778267) (lf 1080983764853276696) (lf 778267) (lf 778267)) (node (lf 1564859) (lf 990900776048754758) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 828753597881057318) (lf 16846250155) (lf 16846250155)) (lf 3457357))) (node (node (node (lf 303109) (lf 837759150552727568) (lf 303109) (lf 303109)) (node (lf 101716168335497) (lf 9298086847040151207976) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 7453367386077380771848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781943) (lf 990899676335603760) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537279629) (lf 9150287701274697891856) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376418857106) (lf 9298113878533520130106) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135254360244374) (lf 846753701128798220) (lf 135254360244374) (lf 135254360244374)) (node (lf 2105535) (lf 882806689282687032) (lf 2105535) (lf 2105535))) (node (node (lf 963870385950048390) (lf 783718697226534936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184553) (lf 74773770788872) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990891) (lf 7231952429390097743908) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 108858899759174) (lf 3326245) (lf 3326245))) (node (node (lf 2214797329) (lf 7084333436405832597532) (lf 2214797329) (lf 2214797329)) (node (lf 1153027620231119008) (lf 134148204068959) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911055) (lf 891803992932794406) (lf 16040911055) (lf 16040911055)) (lf 3227993))) (node (node (node (lf 2617434119) (lf 136352529055768) (lf 2617434119) (lf 2617434119)) (node (lf 15772115115) (lf 9150404811357684154414) (lf 15772115115) (lf 15772115115)) (node (lf 102157552558725185994768402) (lf 1098953083654602760) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615675) (lf 115455969345584) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892968591) (lf 7895990169053459496976) (lf 13892968591) (lf 13892968591)) (node (lf 7852204069) (lf 9150548936441364922432) (lf 7852204069) (lf 7852204069)) (node (lf 138003542139083) (lf 909804097791148044) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105597) (lf 9003002001051137835064) (lf 2105597) (lf 2105597))) (node (node (lf 14698127515) (lf 1116988373152940056) (lf 14698127515) (lf 14698127515)) (node (lf 138001260044443) (lf 90166329475108) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547845) (lf 882795693897973796) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 7248609360) (lf 3424565) (lf 3424565))) (node (node (lf 1466531) (lf 9297996768450533867548) (lf 1466531) (lf 1466531)) (node (lf 12027664488512300269574) (lf 7231862342004387381256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974510) (lf 93465736511530) (lf 1974510) (lf 1974510)) (lf 3178857))) (node (node (node (lf 9740061023700435124228) (lf 1135002774548742190) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941189316623) (lf 7822347324439237607470) (lf 26941189316623) (lf 26941189316623)) (node (lf 8929206034056095482002) (lf 7231889365801174908940) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329235005) (lf 846774593728774194) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88520417976457) (lf 7896071233846752313360) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669479) (lf 9298122896727891165262) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 7231871364596804927524) (lf 14832853205) (lf 14832853205)) (node (lf 3457287) (lf 103361072988220) (lf 3457287) (lf 3457287))) (node (node (lf 103914654638221) (lf 1116998268757737496) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389107741) (lf 101161445752888) (lf 8389107741) (lf 8389107741)) (node (lf 66527500754985) (lf 1098968476817358884) (lf 66527500754985) (lf 66527500754985)) (lf 3473729)) (node (node (lf 127005875314855) (lf 9298113862040845713436) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 747672312182259720) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 93465736970282) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539313)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 9150422822457658785832) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436383245) (lf 6936804508817045258248) (lf 5436383245) (lf 5436383245)) (node (lf 2023543) (lf 1098979471933243440) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 1116971880478343184) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 8855364996966898057270) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134705007206597) (lf 801717706734059532) (lf 134705007206597) (lf 134705007206597)) (node (lf 1056891) (lf 1098976173398753330) (lf 1056891) (lf 1056891))) (node (node (lf 5704491033) (lf 9298239956233342550032) (lf 5704491033) (lf 5704491033)) (node (lf 4362543129) (lf 9298276023513268551766) (lf 4362543129) (lf 4362543129)) (node (lf 876647) (lf 90167201628196) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 8117513256112264724548) (lf 3473693) (lf 3473693))) (node (node (lf 1319063) (lf 1135043453861691416) (lf 1319063) (lf 1319063)) (node (lf 35738222010417) (lf 111057922941002) (lf 35738222010417) (lf 35738222010417)) (node (lf 8389533805) (lf 846767996390572070) (lf 8389533805) (lf 8389533805)) (lf 3457359))) (node (node (node (lf 11074084997) (lf 954870333050617872) (lf 11074084997) (lf 11074084997)) (node (lf 92919873962120) (lf 9298113868637915480104) (lf 92919873962120) (lf 92919873962120)) (node (lf 130855776895174) (lf 909801896888844296) (lf 130855776895174) (lf 130855776895174)) (node (lf 66528306077753) (lf 909835981346619440) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 6862945479326081286160) (lf 3154255887) (lf 3154255887)) (node (lf 466995) (lf 7822347334334842257472) (lf 466995) (lf 466995)) (node (lf 8120885273) (lf 882782498147827724) (lf 8120885273) (lf 8120885273)) (node (lf 2023615) (lf 891813888537444408) (lf 2023615) (lf 2023615))) (node (node (lf 466969) (lf 927833887449874456) (lf 466969) (lf 466969)) (node (lf 1116998273120780456) (lf 738667311078342668) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8929278100447367282850) (lf 828752498637864996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 111057922818122) (lf 3309863) (lf 3309863))) (node (node (lf 12953329821) (lf 8043564128240474112028) (lf 12953329821) (lf 12953329821)) (node (lf 680003) (lf 630578717843881992) (lf 680003) (lf 680003)) (node (lf 62129856946281) (lf 990883183661285414) (lf 62129856946281) (lf 62129856946281)) (lf 3391835))) (node (node (node (lf 10134560903) (lf 819747502097350696) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 7896044228741662457902) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092925651) (lf 7231862344203410636812) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980599019) (lf 1098999263142838320) (lf 16980599019) (lf 16980599019))) (node (node (lf 44531361882121) (lf 9297942718657935556624) (lf 44531361882121) (lf 44531361882121)) (node (lf 958525) (lf 9298140903429819285568) (lf 958525) (lf 958525)) (node (lf 1126020867820241050) (lf 76972793921548) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249018049) (lf 7453367414664683094076) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111115) (lf 1080963973643681816) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 90167202013220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 909817291662245924) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 115455969525842) (lf 3473719) (lf 3473719))) (node (node (lf 15369314469) (lf 8043645193033766928412) (lf 15369314469) (lf 15369314469)) (node (lf 14430101703) (lf 738665112659066888) (lf 14430101703) (lf 14430101703)) (node (lf 7852679251) (lf 846770195682263082) (lf 7852679251) (lf 7852679251)) (lf 3309929))) (node (node (node (lf 92918464454791) (lf 1080969471201927232) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384938639) (lf 7896161322331974303790) (lf 131403384938639) (lf 131403384938639)) (node (lf 696403) (lf 801717702841729036) (lf 696403) (lf 696403)) (node (lf 114852675792889672658288700) (lf 882803390747803698) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87970662170760) (lf 9298023783451228373008) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651925158) (lf 9150666037728258162766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 765702099828031524) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260681) (lf 9002956967253887303740) (lf 3260681) (lf 3260681))) (node (node (lf 846764701413228684) (lf 981897974504865816) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107357) (lf 103361073111100) (lf 12685107357) (lf 12685107357)) (node (lf 108807751488355205487820840) (lf 846767993437683750) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178821)) (node (node (lf 8486322024707362447522) (lf 9298239962830412316700) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173398212802) (lf 765686710691774472) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121131093) (lf 882803388063301680) (lf 8121131093) (lf 8121131093)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p27323 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ebe1e28fae9f4b07047d24fa7871e3e9a7cfc3c51f793dbe1dd8f9e89ff13fc7b747418ab61d02141c39b050541061e083d088030f1420043ff878a0ffa17fc39905fd0c0e1cc8302860b0e64182446f878e11ba1b0c39706c10d6e1cb835a86b30e5c1ac420383a6080a0ffc1d303fd08160e982048563075c15842b583ae0ad223bc3c708ed11c61e3847083fb074c0fe42fd87320bf2180c39906011876067861c8573075c15c42b383ae0aca15bc1d7056d097e0ea825e87d70f0c1f54403878a100a202c3c5080911d61e3847487630e541d843af872a0eba819c3c32065078e0e881e2870f06fc1c34fa183ae3e827c7c3991f1d40fe01e808c850b07f4101856d050940f614080d301960232393c727033540ee01c83caa07314cc30a4743900a1d0a3aec8050eb940de0329031040140d6030806b07e140ce035857307d540c606980cf00490f2e1dc83caa05f140428a4f1f9c5605ac64742c382ba0b0a18bc3c7062d121e2438f1ea05b057c06381ae8e471df439145ad829e196c22984ce8b5716b42d5853e900720144014319863240b449e8315127140b6196831b14210c6619783190656256a7aec41108563362239cf25090a3d7218bc5f508e50c4618b83108167054c059817ea05718d41f184b6a05318d425b4e599c7a121472c4473822e11ca813c0ad113d40961e285990a7d0d761cb835c8e971dbc3a54317862e0ca41898a16862f28ac18b8a9aa047011c1e8431192c225241888976a043006c046501f8d6a1a6280ec0610405406e2b8856d0d8540661498a72956b27d455a8367159d405e2b180510b06405603c90138fbe1c063e4870084f302fc13c435f872e0d7a808c3970cc60d7a807c6c70bfa19fa806c1bd016e03f2143c39b050d402e1ca81bf075d40262a38582a00f07340488248a00b0a0c801c5b90b6a14fa263c4ad098d3ffe3708518876f1b941db4cd399a63ffc660841119d53ffe6698fff081e3312800c54707953ffe20a8cd399ae334c2138cbc9ffb3ff460180df19013ff607080e517853fee09e8c029ff31ae4358864e9fef2fdc608821518a53fd6364867e9b03360410d8e38882f105c2098f229fe70734049824c8f0f1f243c341e38ab6011c0f14ff18ab2185238cc7c90e313fbe3c4871b8ede1c6a7f6c5290a5619ba691c5731a453fae066844287670e5437281c707653fa636c86989fcf1b940e383b49fcb1b2432a859f09d21a042e7880f10221fba7f1c0cb01f90e1e1c38fe18db20ed27efc6cb07493f760e183b49fb732141338e209fb33f0c36986c29faf07147df4fd38dca3f4a080c093049503ee08081a101f53f56146829711a53f4e0e385189fa33f442a9854f1e553f466ac854b1ab53f3e08b847685d70e441754fcd8df61e02033c3c300ce035c1f54fcb839a073c6ec4fc985de348a7e3c09b08013f167ba802502a206ba3a6c81b0e991c76408871c8f171e2c3cd4fc38cbe197429f4fc183863efe06580fe8403074c1004fbd8136100a691c1d31a453eee72884111c893ec67dd8f1b1f623c327ddcfbb082610446704fbb9e7e10ac6674fb98b2a100c1ff80210cca14fa61fcc391892104461f4fb7872a0eda7dac19501dd3ece0a484d09f6310642088cbe9f03035c7c04faf813610127d6c3c3050e110c03583ea88c7199423184de9f573eac78d842919c13eae213842d197d3d566e1842b18e13c5e66e8f5508563c5a7d4c1c301fd3e9e32d814f06913e9628185149f470e5c33686c29f4317d408b82b48313070c07c4187830e06740c44f9f8ad201641ed4f9d83b63e6e03b87310df7202c37d4f998b621762328c1c50dca1462326c6510d6619327cbc22703b53e56374877e9f2708840ed4f918f061f963ff87e49f1f18e409a83009f1b18e409a84b48e2f1fac38b4f8b8b5e17627c4c1a1033e0a1c35e83029f0f198426f4f85833e12d4361845f0b2e14fa2eec3c51f09175e2eb86b50bb93e162cc80a508053e0e28f85809efb160c39ccf7d0e713e062dd84428d3b0e6c142469b8d361ac434e47418ab23ca237ac6f50e811fb639f87938f921e4a3c5c81b0fd91ba6374878a9eff07440f14003800600042b281ea9efb20243eb47978fe61e5a3a2c8090e891ebe20a8e368b1716342c58de08ddf1bbc3d74005800a00043ecc56307b11bb637687d88f1b1bb43c6473b90161cea140c39b05013dee39d880b0e8d3de640487389eef15942c1470d8fe61c327bac12f026600927b9c131025a00921dac39507693dbe330815709bd348e035820291031d9440d880c874f0e341d3487380fe0214012461d8d6e1ad412882848c2f1874295861690d721ac4398327061e256a439c86b15360c344bb486b86420c2418f8960908b171c2e28ed8859f109c62242c7858e3b1c2158eb0858f10642098eb685830bbc19d41db8392076a15ec1d30a660aac10242bb85760b1c1608d4d057a39e2161c6b70d6209541af42bb85860b4c15d82cf1a6520ee35b86b102aa0d72160c2c105ae3492419c833110220ec149886a906720cc439828f10890b1e7b782c385860b1c16e8d22858735041618e709ee30a4414d88d09edf34d473382cb1d5d3db67b685c50b8238b27b6ce2f0b8e3c1a419c291053620ca7b5c291053623727b4c23304e13d9e02283d0977700ac01880371775) (q (ReplayFast.packedGroup 6 0x1a021dbd10d0dca0edc78b86e50a2a1b242e989d51396167c32b82a50d0220343b28fa713f613dc4fa45d38d9206cc2cf80ad20ca444a1dbd10d0dca3c5c1ca83b70662287c2e989d5222704744b445d385321b2432b9113126a11342cf81b700e21a0440a880d10261c3c3b287f101e2173c05f85a30ba6270a889c6c90366047481391118b3e419250fc6c9135e287c0d9859f015a4192886d10d13f9443e1bc8fe6a21b04744cd510b8be6137a884c12d05f9441e1528fa6a20b0a941a4510182564402881c135096d4406285838f0c4e0a9417587630ff143fe8188286a1fb035c14349f593ea048449a50fb8d6a1ac43598299052628ac53981ef05060a1c12781a70356137c231830508ca0ada37bc6f70f4543e60ad81aea1ef1b9428b50f58d621ad427081a7088543ce1988fb70d661ad48734817902e05c2878c7210ed541960a3865720ca05c2877c6011c6143b640b867ea1d7094434e50e98dda1f32872c1ef05060a0435e90e4a1cf07bc14390e583560c0a84bc379212d3eb606b8faca1c71bc43a450e18dda1e0286fc1c11ffd4376411808ca1b7069c07f50d98e3a05c286bc15709f6061286ac0c701f9434e0458fd69f773eec71a50d18a5214dc30c487384aa21ca867cf73067943361ef83eea19714a47d750c9874e431e0b890c58e421de2861c0c101dd430684283caa17f068428c5097a12e093c1da819d0342424a85ec1a1076942ee0fd8873855200920a8c87302a205fa134c281046a09a281bc6d7206d42e61239091828e42420a9c15102a60092848c36f21213f860e18fe08e4b1c3439250b78f7e1e72859c1510305425684a81a1216542d636b86630d3142ce0aa817ea16318c436150af87f216a421b45ef8bde1b0a856c6e3076942ae2c190a98dda1cc2853c6b5050d42560aa9094a14b19ac1af50a18b3e4282851c66109f21a62850c0bf0b4e208284fc3750d960e9a84ec6d51f31426e336835ea13302fc14780eea12f093c35886b506be069c8365095849e424e83686bb06bd424632b834aa11f1b2c846c3a721171a04844c7fd0ee5174e05e81950ba541ae368906aa10f065483a50858e6e1e22841c65b07f21342840c6d71fa941fe04280b501f541f67b983028fd31c0c3f4507b8cda138a83cc0b50162009283bcf7305f940162d29004a0eb0e9c82280eea0e3199c8385073819203fa838c159055e0d82837c0cb20db093c34e506ba09241a63fb85cea0cf167c36484f5029219541fc868120a21342832c681102f1c8c40b5063811603ea38fc1710e3e03ba806c0cb201941861f0853ea0bf01841004fb59f6a05c282ec6e11fa9416e0e08518a0b3055c27050578b4a10da82ac14909da414e32a84d0a0a31dbc40a504f82c219b4270504d87be1114825c6bd096d174e1a582470d3917362e986a10b9941260da90478da20e9a822c70f0ef1410e065869ca06f14147dc5025807e3dfa802c0c1086d400620e8c848fef1dec3fb4fdf838a14527eac1c50a313ee60e085148ba316942e84fb38b621a727d6c5bb0d3939662488e589f5703c438885d08e3f1c3438f4f938dde1e12267c655099d3e2610d8d1c9f0b38742128c809e2f139428a48259c3a383c2158c809047017402f81ae8fa7066c3e9482181de173c388c7110fed207e00c808c903b0e541db481b87be12da40cc6550fb1204608b85f5056d203e3fe8684901707547c2480987363eb2142c1d3050920161cd90048fff074c81b45ad9f563c5a20bc5090b590f4620c8416878b00bc8004319878a0f4213cc39304f10c4618c83108fe70a647ea438d871a3f7a080c58f02011f662848fb28f97068c7c447c987761f623e2c3c51f711df62a48f9287530e341d4424d839a0932125c1cd04950f561dd83d487b70eec1ed42ed87220bb20f6c1cb03d907a60e581e883d7072c0f541e78396079a174c39105d10d1e1c783468493073412443a5871a0e921d1c38d07450e861c683a088b30efc22c43d787760f5a1ecc3bb07b10f761dd83dc88ab0efc22a4457877e115a268c50909a110de28684368def1df437b477b8efa1dea3b6c77d0ed91d8e3be87628e231df4388419b8f96066a390c7cb0e411e663e587988f431f2c3d0476f8f961f12387c7cb0e1d003e3b7800e8e6f1dbc39b47038ede1c0a378c7c90de11eee3e487ba80b71fcc02d47f18fe61fc23cfc7f30f3d1d5e40287568ffb204440747bf90221efa3b3c8110ecd1f3e40d87ce8de7206c379479b90361e6a3b2c81b0ec91d6640d87588fd71fac3fe47b98fd61ee23d4c7ff0f511d4e3ff87528e0f1ffc38347b590161ed23d3c80b0f4d1d4640587508e5b202439646e790121b9a3d5c8090f551abe41086ae8ff3209435747d5903a1aba3e9c8230d5d1f4640f86ae8f9f206435745e58ff21792292c7d10a491f363e785248e5b1f34292472b8faa1492394c7d30a49066e395819a8e4b1ca40cd46f78e5a066a379c7250335016e37b805a801f1bcc00746f18de2003a375c6eb001d1b9e373800e868b0e3c1a24349871e0d221a5c38f0695134e28484d2899f142426744358a1a10d221cc50d0871116e1df845a876f071c1db501f8d76407a80ec1d320393d9e1e08f66a0470f048114ff383aa40927e4c5731f913f8e2c78ff29f9f070c7f14fc7878a3f1a7dec5f51f9d) (ReplayFast.packedGroup 6 0x46142385231895a4562917c5ed238948b62f68614a45715641198f7ea45300041e545258a4a1162913c7930e6948962ab8f66a44700ec2a4848f07961df63c487370ef9488611a9154a43f08cc0f1521d8df61c5280ec23720391be67bc86f8a437073413a8100a4330bbc15951a58a9208848d252178fae15f28ecc63d095a2c2623e8b088ff71fec8ec52158dd23dba8c3c1cd0a86461a173c56504ea0b9c0f45213840e078a2cec59d0af948462ff8b10a41f09d439e5189a312076a906c0330ef942ae85581daa047156c811520b88660f62904c565009e086c0f54f978a923e5a903c54903b51bde37b8436a40b08e481243d980b215a41ec520395da12fc57351858a564612900c10b024947fe1a1838aa3fb17b415b51fba11219f28fcc0dd11113fbe7f78124a3ef13148fac7b50f01449e32d9127220d47ce36883a2a3e3422433f517d80520374864d17d00f93ef61e38fbca10f13d422680ad03661b241ba829b210e43228f7c66d02c20d7a846c6cb0caa42328f6c1d303a208f28f5d0e10b0147a62a391e78c8608642c151e585de0af415a51e380b207aa8f0c7670691477e16682e117a11c2638b8708a27744ec32551dd8c7a130a8edc53304054766301859f0af9475e2cc8404a3ab150c8d591d3a152076a8e8c22d1a41456e8ad85a0a39f3e3415a51cd85de080a409c5651025472e2b18582a3931cec37551c780fa02b409251c585de0ad2887c639221d470e1f5806307e9470612a815d06b11cf60f5829f0ea61cf28dfc5550076076a8dec20903b5447e01d911ea3771bcc3b845e3836a4322086c10d0bc546e6349838a8bc7178c22d51b78ef6201a37ac6f50f1146d67bc81eaa367005400f80baa363007c15851af84ea0a72410c59f104146b629b82b2a357158c2e08580a353158c8d251a780ee404c2c051a58b8e16028d1c5630b014686149829b12a1467e06c80baa18300ec86081da9f9b00bc1e58fcd00ed46763818078a3370a6c1498a6aa333135423751978a6e18528cac39707320e6c8c9c2b3056214cc00d8204a323026412f518f82fa09aa8c6c599014a097a8c5c5c30b0143a68748582a31342a42c051878b1a1cb28c2c0152081460e3778790a303151431e9016a2bb45742c1517f80f245f637d917b8e62076a8bcc13d00f145de373813d0df201e28bac399073645ce2b9806b040945c635b81a30a3145be00c80baa2db158c1ea516b89aa3eba8b4c557093e3d9a15cc1170bea0ae28b3c7e50b414596570831b1531458e2f682b2a2c3110c1f5515f891e0f2a8aec63b0675456e28f857ea2b3178c0868458a2af01048205155807e454e2ac8f7ea2a30e641cd914f80c207f2313c373071904ae1b4812b0c4e0a9418482eb071a45363ac8770a0eb1b440dd829b20e9421684281daa29707540e98282897311b425c45ef8be617ba8a4c6570d01451e76882e11a7543ae012903121d505c605681b302e1451630486112005450e34e828704a607cc29f51418d6612da89fc1a509c514963778524a27b1acc89dc6bd0ba944e61bb8ab2a26f058433684de8193031c0648024a26b140c899c6dd1f7144c682283a8a25f051c32b8348a1ef071c87b512d8c6e0c12895c38307690bb6313812b05d944a60e1911d866e4472832c4f520c9449e3b387d4a24b267c8328968a2473984629821f1ae944861118d1ca23f15541e5511d8dbe3eda832c36f20c9446e88d822b043a35d288dcd1f044a398288cd119223634f410f8e1aa23708b41138d0ca233300c613822117a544461b79110a22f3dd425b5115863604a431182eca227444c76c86411ec9444e31e86431db90d2e0a3836f0cae0d2a2e8c57b0ba1443e09a84b8a217334c1e88f0f08563d1a088c115022206ba87ec65509ce3fd2877c1b921dd43ee0e085030a2543be1b986cb063e0e9284dc39702aa06ba84ac4fb0a2d3ed60aa835e9cdb16ec06b844495370fb41224a1f8ece1dca1a5c7650695272e2f686188e4306cc38787211f691d863b082ea81a7034c0fd82868e4b1c9407747f188ba12d23ccd10b02b60ac21dbc3b7143e27ec3cc87f109ca144a409c04f03d91fc622687f115620dfc3388e2b0a06185c8778ace8fe3167c36486570d02205440688130ede1d943f885cf0b4e29cc4e58add09f639723ccc3b7143e27ec1498a730f3213a456e815715360dfc127909a95370edc50f89fb0f3213942778acf09d22b7487d8a9b02ae0a4c53982991456167c558910b054a39b419d886b1ccd39b619d8e6c9e2f16ec87e4e6d9562055c2728f171536442c152886b1cdd1e661db8a1f13f60a4c539859f089a1b24736815506fe093c84a835f1f5a02a4329866d158a1a0456e83f9102a1e642174e6d876e287c4fd829314e6167c3648ab10cae1a0440a880d0ede1d944e58add09f63c0c1db8a1f13f6167c5588657052629cc3648681102a1dbc406876513962b7427d8e6d067619c487d8617159e44363008f62a1f743ec28a4e6d876e287c4fd859f1562195c1498a730d921a0440a876f101a1d944e58add09f6055c14c8a2b1e2e2a6c152910b10d639b2885cfa122160aca78bc18104ca43924e5c14f0696420c12389ca943f0edc57089fb87063f9a1dbc3b713eb278c08e897693973eb456243b7876e22dc08e889e876f443c1db45d38caa))) (q (q (ReplayFast.packedGroup 6 0x22329bbc8fb263a22d29bac975113a0a3c4aa53739ed623f2981c6bd260648da9b8c8110945008600b8021017545be008916ea6df46cc15b536d9da20b7c753536b86d62ac239ec0590e791b063609369821e4b729b3c1c5019a03f21a5c34b0ee14bde8fe92f6a6cb1b3c1d253638d6a3f527b1c59f1ec54d862b583eaa6bf3be42e18ef6a6bb0b34698535ba6b6171c2e18c48a6b7311c2e28c52a6b317b415a5351a6724d4299dd33b155e0dac4f046eb82161baa7cec02d1f394ba64af831512e945969749164a6af4cec9a45355822e12d29a9c37715c94d46571837713c14d3e0de80b701f149ee0cf927a8b7b149c2de534da68e4d2e16f82c51ce14d2657189e106de2aba9a3ceaf059a399a9a2c1231315445e879911693af0d941b8837313ad4c560cf9314a68707540e8826ca683153c864533f84de0d7412f45bd8a5216f2500c37106e6280299ec1b506e2431a4eac37106ca275299dc37106ca274a99cd33505224cde1b8837313894cd61b8837313fd4cae36086bb0d6a4caa999c36107154cc62c88402a65f17b47f8532d812e02540d7532ba036081286dc19d21b54ca625184a90bd61852250c3c707821282993c4c115054c4e0cf9312a64b22048a45323819a022c07f53218d6a3e924e3c11d0242271a95cc80d257245228e1d1c307dd4c7e3d08778a63b06d41b883a4a63711a42fb53198a6614dc2de5317833e12d298ac1ab01fd4c4e0d580fca6230f7c258530f83a6075c17f530d90223e327cdc02d1f363e5a981c3df260548de2db9236a4f3071c88e5145a28a49e28a6d14d24a54c2e0f7833525a5431e86383a4a1e70f1c1e184b0a097067c82547cb866243cc0f787ca9a5f34bc8ef530983aa074c93953078bd61862982c6930c2d4c0e22f84b0a4bb49741149118a6030044102500f901a403a972c4b725ca12c297fc121134d4bf6110820917e94bee36390ef06e617f440752f9a5f235941048dc0a5f3088410a8cf8a5ef204425352f5845a084c10f8cfaa5e7130447a51278a12449a978c13506094bbe7ac82211ad14bb608e812113e5449e1c891269a5f08b410f8d2ea487490c697cd2f1aed4a769228d69059a34aa8efd1df25394a5647288ef02524a5231fccdf0c7e338a697c2cd05c234ba975c19d09bd4ba6196831315494b9e19d823ca5cb04bc23a52e39aae087c61d52dfa5be08b41108bdaa5c304a492946eb8df61baa96fcd65043e311a1e9c12707a5432601690c8a5bb044c0d7480f901e1dca163c2c7196232942088ca89daf19e433a8ed6a5b708fc0f7833a87bb15a41ee52d982c2056423a52d782163d7a968d2d103b54b560168f9700a23e6a969c135060546d68da872ea2cf459c39952d1a4fa1cba8f1c56923c54b3e0cf8518a59b3d2467684131e4d4a6e089929aa2f71d448bd52cb8df24822964c1b5258f0dd41c652c58f7e1dca961c2c918354b061648e9ca57f052440b85d2a57b04f461951df83b2477c1648c1ca57700dc0ed52b989ca43da60cc2c918310f4e1e984b6a56f40cc0338280a56b08ac1088cfa91cf239c193830f111d239e473830d113d4ace1938a4ca5634ac4193830f12bd4ac6552830d133521164228ecf0b863b32957c32f12e901a60348202942b251c514831314294ab627b90f6a557204418252a99ab231a42098d609487251c52684bf14854a9e9358d59083e31a2952c16106c14a8e0358200a5432f3410a8bdea51301a4944529f884e317a940c0cf25011ce62b292090e72160294ed1df17c5445636781b9222949e635d86b524f148462fe9210876f0edc590529b869e0ada94ccf590b863d6a94bc5c31e354a561529252a5271ad435e864e8fa7188c09487d2a523018402f8304a51f185c2ae528d9ef607aa945c73f0f263dba944c2f504054a1694485c525094a266ba85c71acd4a1e20c8436a50b170c6b25115a22a45341d2528380562f5a940c099050149fe2b28580a4fb1d14080527b835603e293cc5010d2949de0e18fb6a4eb1ad435e864a9fef08b47fb4dcf9b9e084c62a527381960a02938d26f06420c7c4cd526f95c20c9c4ba526d94522934196894698c331846a7841918bd3186215841118c149ae20e842518bd49a66a8842b18c5499e0ce81a701f149967958f4d082633c2404c067101143ae8a590eaa287400c8a150bb83ae42ea931c591080914ee318853a85cf08541735257806647528bec21f22f947a62469256a077151c81d51ab8aca47a2857c5432355031606290aea107053c8415099837642627cbc02d1f2d204e10d8812a25f16bc22244b98c6212e286bc36f225d42560e09094a13f06d484f502f8382435a1e2c6d7205d0ee61dc83c48203073408052619bde09d46e0525f833a069c07e4db58ac615946da525da23208741158bdea4b7024492cc58d0495495e2a883caa4ab1354202453b8a7a14ec7ba802507ca12da881c639220544ae0df912aa4a7188c175525186fe493e12791eea49b0704289524b834a067c0c05249a2324486114822f2241491e2b281eaa48b0b241708e94a4870b24920c2e11d3d48fe06681aea47b06d40dd81b911113bbe91e842708223bba91ecee3082a3b7a91dd23b024604744b7523b925204844ed5239870a3f8291bc5b30a7d48d635d84428873030422585a5087148ce369864a88e3) (ReplayFast.packedGroup 6 0x190c7314f89891e3e2297ac59107fd335e66b840d083e3c4a66bccc5080e335a950c061272d33ee0d284de984f12542498e3c97cf0a2414b8a8281f3032c07c45cb8b964d425e6cbcd17cd2fd624c902297a72f4c9a84be9a2461fde60882271a3d172e3fb85ca97bf411c5e9c7f726992f3697a92fd254108be5038a23052228ea111c5491ec9085e10b822317be2f3410c8bd28447088c112820b17e9088e5f48c26842f4eb41178217044633ea9d6d3ad19ea086c69e53ad844e08346cb53a9987e101c20e8c40a74715342a38d74a74315242a785551e4d4e762038dbaa72f15b4100538d9ace10446ae538b892e39929c3c4111a292fa61078be89f13124471e4be79f12303c5f38bce9f134e1c7c48cf2a70f089c1068d86a70b303c1128bce97cf089c1078be6a70728741b389aca6f3075c9d053778bea4e5a9bac54d1fa14dce205841d1c654d8e658840d1d8d4d4636883a8a69b1b442e745cb8da2172a99cc6d10b961fdc823532584a202c41365321822e129a979c24f02aa0dfc1af512789d2449a956c1b9036a24d255ec36515791cf62b4873c901f0dcc407931c84ef4e2413b88fea52b334c99c837727253b6e76d92528edb0e3c311830f054a1fe43b1876d23c3494c885c1930691334e9da829b27190f46669910b07a210b42148f12a24f1b2c1b4908320a24522407c4f5101d444665580dd1849443e25f8ad8a01f0ddc47f41998bae06625bac811221d1f5602c81ec8ecf463413641998ece4d8c35a81992256468480c87d509823e949c547d58d6a44ac80c9321270d1f461b993a28ecf4d8c35a93c3033306649d7875b866220721dbc4511f1909de88888ab06de23aa0ccd3630b4609dc1b18b7506f20e143ea83b70eb64de41c88623061e1d9c4998967133a0a9432b86c703311d9e1498925129e2564152865721ae43dc3b284e5201d1d6e3ad8767023a27223b3c293023a26ca3adc5a307220c6c3119127023a27fc4e986c7054a195c970875b0eba1d9c3e881970691449e31185a30d9a0a4c08e89b5098226ec9569127137d3b6e8f0875a876f4dd41ce8edb0526071c1db4edb823a270a3eac5a311ce3b6c94a889d111e222444888a10d9a0e4431182a50cae066686b87690ece1d743ea819924a54a5694a811d114d4a569a685a31db6188c36684c121ee047445788a909ee449c459519b8b3e452276dd3a926e92dd69d99363234240642608b751db614047f84edb8d6a14425bad381269a4f042cf829125f613d445246f3a64a424213bcedb26c63f9c80c91a114aa0cec13b86f316ea13049df939d15992dd676d93631fce40648d08a55067609dc379831b26a2328c0708ea68de73f9c35d86b505364e4c260919b0de64ef49c64833833e1452379c31b06ee02b46514277a6c63f9c52a812920320c6c1c886bb270a4ee4419937711f622d446d87750ee20dc43ae911516ea4b8494a82770de60a8c0a1835c90674d8c7f39019098220cc9df938290674d8c7f3901914aa12fc9b9831b098220cc76d938125e617f49a1827103be4c0c2cf93190c2a3b729c1d3ad11e9295652a9382a78f0dac1b689e4a78b13ec82c537f9d463ab42088ea495630dcc1b68ab0a6f700f405d4edb8bae3b6a888c36906ea22a276dc6b520b63f4c9b1911123423b6c9bf86b50d7a46cc25f85190a224dec0cf850109f2206c25a931908e93b6e9d993632702468435a91111db61af42fe84bf0a324dcc0cf881b263216f430a934d264f171c2e28f649db74d8c35a8edb2256468480c93c509823e948cd932715994f1676d93630d6a4f0e89591a1203213047d28ff09db73b6c9d593afa6c64ebc9bfd36323424d349b191a126fe4f0608e88aaa77f1aec35a93bd8a021a629ddd19b27174e2c56653b9837206c44554edb9fa64ecc76d53b5a71a0a3c54953b3a6c64ebe8d0939d023a4e4a9c5c28f15054e1e14d8293270d3b6e7e98edaa69b047445a4ff1a75e23d276dd363222246849ca84bf26e64e042fe93b51fe23e348818f8f07be17d42de86151dba4ecc76d4ff1a6c646cc010911123424e5425f9373098220cc979938b04ce077c9819319056a3fc49a653b5a6c644448d084bf26e64e042fe833b22060f7c98c85bd0c2a4ed29dbc09706bd4ed67ad8f59276704742e188b4a7633b3431e8ed0a5e74bcc9d7c90d275b0a4446a5111a03244449d5c3851fcd444680c839d26ea02a49d481b71fce071c1b18379076e0a4c87b84e522214ea608e88b6a74f0c3c54e53a588223cf29c0d38111fd4e8e1b68aaea717091411e8061265529569c5829b14a94e863608024a73f0c9c8d0532785360a3c993539d85360a3c08e89c0a7370a444525399897e4df29cbc11708e94e569ca88fd064e224a9cac31f0642227a9c5d38b15314e4e4f09391852626da9c7d0c526c94e36571829314e90f7602c83dca70723849c188e4a7170a4c529538986e60dc445c4517833a145a9c3c4c114d54e1636786cd11f520e64218291107129561478a54a7070a44467538191be0a4448f51119386299454a86c922214dfe148811d11494df69bd9373a6e6235a9bdd37b05260a3c56a537b94da0a6c544537391ee0a4448a5019a6e64064570828f152140667b59018a6e74dcc48e537992be0a4c4a653759336255c149889ea3434dd48d088930522)) (q (ReplayFast.packedGroup 6 0x12221f0c5330fba146435983e108de0f8c97243e18fba146435a851309320f841f183ee87c314cc298850d0a12142c578847707c2007c202843e8fbb1434284850b033e06848158af107c216dc22244898a1a14242448ae88f53058483d46d58a1a142c36a46699216113458344898a1a142424446658cca19a429f47a5819a111236acae715ea17ec57b45d9923217ec48b452d8daa1762244cafb0bf62bf218cc409091210742e08545089e14b420587a508421ea45dc8b811726126418c804107e51ea62a28bb9172d1e962048489083a1ea43d2452d8812122420e852d0fba1e962858b870c7a11f43d284c28fbb14b43d447db808a026c05d47a988121244204863d091217042a291dd0f661ee43d587dd08aa161c10382e103c62d62296c4890b82102431e841d0a8a113c212852d16863e4c3dc87dd05c2161c5a882070f4f010c7bf452d89121094210840b081214b45a48b45093213548119377167e0b2c5a0452d89121084204863d0b821514227804520820fb424c852d0fb62db23d2c7a908a914b623c8b3523ba12643d98bb3166512263d28bb10a5a1024285863d0912130c3d986e922da2e643d383ed16751e9e204850b0f4a2ec4244863d098614b43de8703027a0b845af9213174201ea3d2c52d0812142c31e849109861ecc3d58b7120460b845af452d971e10242a280391721002e00580ae89071b5c288444f8bae1e9c204863d09062dbc2e0919f0a4e113c02283f30a5a49d49da93c10dba06840e0864b017645bc316809b22c114b6286850b15fe4fa458d444f8812150429484830ab61e9c8cf8b6f089e18f42e0852f0a5a10842058b6916da3e7c7d7809b008a142c27d80bb019a020407b93b520f22c8c9d68b1a889f0b842e080450a1a18f43ed8b270f4a113c210840b01b22d6c5aa809b1f5e13ec05d47a58f4a1ba48b683ed16a51f6e28680e5045a113c3ed858696df156c2a08b5f16de171c110863d1f26161c90bc7b90fb9477628591dca3eb171c5b7519f8ab60b845af8425167d2ee62b1916d0c7a1ba490b4b7188f2126422a8bac967b13ec92647a78906156c5ae82e10811120e2418b8d0812120c5dc8b8f084a2d0c294840b170645ac5c3809b167a2dc43d687a70a1a17042ae844f0086467a7c9c50b0c7a12442614bb989062e245dbc421171d120e241841b175d2ece3d58454975f10745d84b918a16123431e8baf0795120e20f84090a822e4401c848297231394294841d080e2e425d7d1f509852e860728b6e9737018c1f7448389060f2c7c9845497232ec45a58b9f22d62eb222ac5090a16177c22a4b7b81ee48fa5b8c17d05be2dea59ec5df0a12142c59e4b4d8136009259ec47d08a91e3e04c802488131024a068b9088131e3c59e8409175e1ede285813d08fe1314a0987a98f561eca204c4090a522ee4212842108162d345d9916b174110263c78b3d176e142c5b8940f169a0114820847909322ecc09e8409098a2e843db809b0f5250723c7cbb70082506c82083ed28322e6c5d7916d09321e3c5d987a9084610245a68ba101362dc4a0ec50d089e036492680baa8372edc2948bb9084a10842058b4d17662e848b58baf28330fb45cd847f22da460ca095417812a026c221516d8a1a142c8b654158f721312a09c5090a16042c22b4b718b8e2dc2a08c05107ad503e2128bb88fb71ea43ed540d883a2ee2a05c6d90761502600d81f5056146f62aa91bca80f00a403b54058cea152c2d05403a04a149c82f540183864c8a9ffc3990c5e1b0a8ebc0a523ad349e17082cd1a4d4ff62f782b2a1e3051c84890f102e14fee27a84e913f14fe6067869c853b483411087330ea60a728bdd17b05394fde2f485e70d854fd62ac861aa7e73ebc335859906bd3e663708f98a7e318ac314853e8b9f169422585ce81e306ec07852ab8c724aaa9f7c1c50dca3eda9f6c5010a21206e1ef881b226306ac22240f1a26203c29f5c29b26a14fa61ef83f2a7cf183491953e587be39b262dc2cd18b534061668d00a76712748204ff18c5a12da03ec309220101ee03e800100f522ee36e8510844b22ec50588c9051e28a210cd3bb1fe1082e9d9820b044a086467953e38ade1b0a502c23903c522ee502829b052222ea502ca05052623029f0d14b004a40c40308286a7bf28ac465829b1499365e104821d1b2d4f761b6837315554f6e0dd83a6a7b344c40774c27984e38dc24b8e5ea7af112c83a53b39c364ecc68653d587063f7276dc3730d9647c4877418d831a062c76d510b8eea1dc43ae876522160baa604cc0d082a30229e9d30d1f1d4aae09a91031f1a4a8c95553d1a32209aa9e7c1c103054f360ec8270a7971ac435c864aa7933db471353c38d761ac42ea53c18dba1462834c6d120d20e8a9dfc6db0bb5172622388c3276a28d2268c3f90b4a1b242cf84e90caa17243fa876f0f4213449dec195086d4a8613e92a0a77300ac8af53a38aaa4e8a985c1b727714b86317930a86370c6c97051e9805e47a29dac6dd1fa94b4e31c92d2a54715cc95144b9825e12e2405c1a310151bde28686f6a1431134850420b9b0e082c68e53b3841e35f29d7c425081632a29d6c12f21f13ec67d88cd799ae1074212840b19794e5e9cb93ad083a109465253ad995610ac75953979d9e3adc20f8cb09d63102c75852fd8c82) (ReplayFast.packedGroup 6 0x1b94334881b0a6a1ab2355c1c3075d19a640d850b078e1b8428487dd162a1b94569866908d30c642fc86ab03221a8c2e085c508d1206e1e387dd0a12142c36e8b168fbb14d41e346d5838a144a287c4df033a144a1e3c5110daa0f1c27b83e10a1d0f1e36a83c70a163e2c583844d1faa242a36ac519033e068482646ad8a12142c569832d131d19a68fa8bb48bb3185c18c45cb82c219b41ae43c7878e14242858fd30a22416c7ea85cb131e04744fc45cb89ca0f1c18c85f90d4e065c351850b09f2172c2ec892f12e222641ba90ed02e117661e383190bf21a9c285811f1db627722e5c50b123211347c58b1c878f42fc1e345b387de455c1f944a1883e2d2a234c3a9236e1912227c52f0a7a184a1f4c3e9175e2e221f4c41b176d0f1e18c83c707d2113c2f583df08ed113e35e847907be4b921e3c3c707d30f7c22243c786320f1c2ab840908760fba1e3c31907d217ac35e90f30b6616dc1e3853e88130c642ab83fb930e2e7c2038b8e87d31af423b84b508761f721e3c479002e41048664319881212442e583190a32068c0d0819f078e144427b8fd50942113c2ec883f107a0fa41fd86bd246e11a425a43fb8cca1b0c221863107f614fa2ecc5cb063214640d083c70a2213dc27c84e520b612847e9844d0d5a1b542ec866916211b563348acc8d5b27cc334c3df225d17660cb86a306ea02b42f18f8b27ca4eea2e5c3c70632144427b8fd50a1a1764480844d0bae2baa18cc4a1078e102428686b30dc219a436a83190a2607142488aeb0b9311344804319878e128435986d50cd21b5c37086dd1fa60c64356850d032213ec2e48abf15de2bb457589e70b3e206c2268375145e240499c90d3052229da2e4c6690dae1b8436e84090a1a221c2e4859f0bfe2c0a2e4c50d08121b7436b8669078e1b8444384fb1fa60c642e48ac71606206c2e58a3690371ab40c8832b1225172628684090dba1b5c33483c70dc2221c226881b09f63f4c18c86ad032217ec4418ac513da434c1ba85c9052e4ce2443cb010bf62bfa2e5c6690dae1b747e9831908121ab42868191089a206c8698883158e2c0c53e88870522172a4c3c40b083a2e0a443c32d1309220e356850d032217ec2cf8ac514f627b414883752671206e48485fb120d1b5627b87f1033e144a334c4a10a6b1ad4359881a87d314cc29a83e9110512861e384090a1a142c25086690d6a1b7437086d715ea2c7c58d844d0b3e245c0e28feb0a26135427b8b09175919a61e384090a1a142c2888fd509f213dc33486d51206113489d8af28cd30f1c28884f71faa142c2ec890b089a3e2c58345d989221022250c40909220f1c286850b09422b9c27b85110a261b840e28af3089a240a250c5d9078e113c33484f707c21284288924d0a2643d4370819d034207141fd8463088a142c4c3844d110e41824c3c50b12322454458859f09ea2ec2334c3c70632142c33486e10dae2c1c585859f176919a62858fd31592065c0c886a30a223f5482d84e509f2242c4f78b0b015a261c1ba832d218d176631d83c70812142c35a85111faa13e427b86d50b5e19a431d85fb0bb2113458e4a418d6a10fa518c15b0049244e14b85ca910748dc21f844507f606ac814853e8fbb06940d5923509c51c7689f84b4895f04f45924477896612c40d586bd08890f1e284850b08ee0f1c58c871d162e1b74257471d8a16142423b83c7163210242fd8b050a1f142c2848b19095e1b8458a8fd315a6113448990fb038a4fec287851289134f043169316878f11dc7e983c708121a9c286850903221a8c38e84b50962067c28993c10a32139437084890a061f7456089eb12fe2bec57e8af9065a0dd42cf880ba1160e923eec71d078e4c42244c3df09111c761e386b30a32067c259851109ca416c7ea862d08ee3f4c1ef850d0a12065c0c886a3158227ac482897f15f62bf4196837502e243141d24477878e10241f090370dae14640cf871d08ee12d431683df0a1a14243ee471d8a12142c40543c78a12142c1e3871d16320f8481b880b960a27e408f898e8e3b3f4c2858509078e2b4c18c84090d5a064425786dd0dc22c5c58a85fb160a43ec4fc83750e3a139433985132672071414d89128e3b142c1e38509081212bc36e8b170bf62c143708b151fa62b4c2878513038a244c14d8b6c8a1f142c28490fb13f20dd43708b150a1a2bc435381910a1e11342cf8913211e0a5c9918a40895f3f4c285850915a614447ea905b09ca244c4fc8375095e1c743b9909f0536175c58a44af832e05c21e3c4090a1a142457b83df078e2ba4257860115f912be284850d08122bdc1ef83c715d240dc4f5811f12fd0f1e2048af707be143428483c715fa0f8636b93ec878f1434204844f07c22bdc1ef850921f627ac7e98ac106ea28c40e289050342117c44184af078e065c351844d015a13d457c85e30dc216ac147880b1f6629e2518c50d07be142487d89eb1fa62b0435381910a263ffc1e284e515f22bf42cf908706ea423c4828291052e29e48698a3095ef11dc57b851309320fba57bd0fb1fa6143428481970322067c0d081c5096e3fc435986bd0a224fb422284e515fa2b0457d897f13d624141ba832d271e05c223bc50d0a1211dc0cf81a1096e3fc435e84450fbb2ba457d84c112fd11de9e085190d661ad436b84b72262)))) (q (q (q (ReplayFast.packedGroup 6 0x262a21cc6c910410f4e0d985bb1306030403f8977038e09a428685b113361ad42d186bd05323edc1bc838512920c1c4b4899f0f960e3c32b81470d922584152910121ae264c3b587a103360f4c21c407f84d20d8c2d8899b0b76260c2d186d100fe227c14d844b0376030444193db132a1de43d0928680ff01fc4cf826910ae21548a2898b0712048c49a407f84d20d8c2d8899b0b76260c2d1859f088e01fc4a48297063a41a203fc505126a4ab403f45058b62266c2dd89830b3e1aec35a92f312d242544c3407f8b62266c2dd89830b3e19c406586d104d20d8c2da86bb09ea419c4cc807f015209947cf912505021ea40b0836103de3e8203fc26906c616c44cd85bb1306419c4cc81c501961aec42b885501f201fc042815f0a0a25a4127836105024de411a93248a0b0594338839d23fe09a62d8899b0b76260c2d18fe712ee1b44282899f12fe24d49568375131e265444f80cb038a13d4223906720d6266414b924f129225a489291490152203407c8765217209a24cac29b08962f7a4c7c5b1133614142cf899e92ff16ec4c185b113363f9c4bb8505133e1aec2d192f312d2167c1b4844712fe0a6c44f80b7205e261e893899892ff3f945ef8999037613ec0ab8185113d141635d86b512fe141434c497f926a407c280934485d31dd43ae82e892fb167c4cd47dd837e1f72497c39d10d6189a489c1350c723e3c18281ef068124164cf84f51269240624f818f8aae4102079d165133503b6076818f01e5221e24584911ae5178e365814909da178a441c0c127ad21fe319885b86820c0a3d7c4110f5d20063318fe88f4b0e14a05476d859a34823b4c5371f3d1d7e364919a8eab151c7e6474b8dbe44aa396c5270a66186a02dc36d00b51cae3c580c48e3b0ccc317864e8e271c4c6788cc7083a338a38ac42308423312389c713083e10ac7ad47139e56109478e46e3883e3d52351c6a3083e10ac7ab46a39e4e109478c468d883a12822dfc1d91a4e0b247404561816e2cf492685030382146435980870b7e1a342b08fb08d1b41041f6852b25c9184e20f842b1acd179619592ae8bab266c1948ae08b7f2cf42df81c1016e15822dfc5bf07da02dc7d845bf8116021c0e085190d6a49342818fd320ba2cf49e087a5201a02dc2df83ff1f62408c82085570a4e14ac82f846f0baa179434686a30c261a9e7ab840d1e911a8e7a1840d1ea11a367a6840d1eb5184e31e847d159e2a145878aed131628f414b85a7088e06e41948bd28bcb33b46788ce718ea31a431e847d041e28f22eac5d50bca102c6688cd519b211f431e85c1161d17966718cc919b6476466f45d5884a10646dc8f411e763cb46ae8f3d041e12b431e8a448b7f14a42d945a98b5212ec26089948b532c2c25f898c8ac34d9c86a84008a1f3e3469144e3a2064a8c96944db82a605fa26cc5ab0ba912be8e481ea89430f242d6841f083633aa234c16d02de320a22dc30d14a910262ef845a868f125c2428e96832f011405d415b82b604620cad28d0495064e2a482271f2e42a48e5418da36a076a0a6c4db09b2128a0a5c947023a26b202dc30f054a188c32b86c70bfa442c204818d0eaa2004406838d05c6191433f867d006e0724245854309ca11a43b490d71f4e0d241a381950326065c0a5814d0b1a494c3b6875f0ec616fc2b08489044e083c25781250e261c543da84c509421cb437385e5095a016a257c4bf094212bc3c8878d0dde138c3e644a1a1ee1282257c4af0f621cac271c4570bc912be3a5800f0496016c2d483d48943216c86f887e891300dc8c444698bfa195c36382a5061e1024406867f09ca188c40086450eaa0b8c885818d071a0b9431d875d05d20c6c107846903ca076487b92e688d343dc49e44178dc617520c6c30f054a0632204c7590eca47821fdc157038213ec0c143e989ce105a18cc19f1f6d064630786070a7d06160de80b70309047e18c811f07d206441e3c83f0aae144c288819d0dba220c2f5849d0c2506461f48b3d078e143428584f7110e0c6408f855707d213dc8208013078e064428c868d0d661ac429b85eb08061c720c8c11f0632155c1f484f7208201048b484e5167a20fc7e983c70bf21a9c286819703221a8c0e284af125622544b6840913090fa608f83190aae0fa424f85090a1a0f1c820804122d212bc4bf411f823e0f1c1fd8fc7094110261ba80ad0bb10fa628683c70a123f4c56083190bf21a9c0c886a30a26493428881c512fe27ac36e86e10dae241457d8af915fa0a6c196837507d20ea208fc11f0a520f1c244840887d311a48fd411f967a0f1c18c850d0a160fa42f485eb09c627a408f84f70a1d047e08f8ae689c70c642f385eb0bd214dc1e384b5034a138c244cf9f09410fa641f848909ee0fa241fc6d709f21442244c50b0a1a0c641e384890c261b7428884d507f5047e08f897c89131a340e0819d107e220c27b86130912221e573897d023e27a2441c4df0d62144241fc4f91f0d1a3628c851327821a3427b86128cd30fd401e8cd6894319a42508b8e82bf057c518481b807a2d3240bc6df0c9d1f761c190ac8dcb14dc30d4669884a19a2257c6e5084a12ba372c13d16751ab637483d48cd310745a145d9902e19fa1e3c669078e1ac418c85d909ee144c0ce84df093a0fa22ecc3c70dae1b742ec4669878e) (ReplayFast.packedGroup 6 0x40c10390250ab23d647ab87410a820fb44b7803907961dfc3a2840905be3bda204c26704c2337c17a8dee82071d0410390250ab214a42a083ed12de074403183c3083a3d9401c83cb0efe1eac20f8407083633b47a48f610136206c92a840502063d7c26584088e83081c81283ed0e8225fc10a898705be3b924c7c40b1e21261e13386a3198525fe1f68207204a1d046d38daf05be366c133897d884a31ba4b7c207204a123c24887418ab21d0410a8db092d30f0c1418fad0502148c35e936107c640c24b0cbe714d60a34566492f925e0a2c14488f4925f29ac14a88d4920b135425347f38fe633dc10a8d568fe708841048dac8a4714dc291446d8fe611b4145828911f511b646d829514e10f8e1e183e3025e12d4236853e90af3b3420f8cae90ab208467a82151a7920861108d968ff734f431e8d408f9b16c40cc47cb84e2026413547b19fa625ba3d4d2a31a463eb47c790328f2b4ed404647518dba18b4327471b8da61a5c35c92328e3318b425a44d1888e13422dfc63925e116761648e0a8aff16fc6ad452589aa4dda291c253100914862b291e68a1f143c819400f88fe003a055c0ab0856109473d44d789361daa18ac7470ea20a7a0f4c2150b8615942a182f504ea1d1c39d86ed0ea207a42bf8315235d12be13a8a0a88a3165426b84048863475c7d68400877750543c8400d895a158c1dd863d08fa177c291800d00120f6c3c886e90f1a1fac3eb87cd0b3a180a055c42501563a421eac275095d02ae2168419084a1ea41ea8431015611440548e8f1d123a0c24f80a5013e0fb474a8dd9182e215416c81e31cd608cc70185d701f636441408524815702ac74644318f5211e42128431093214847488e8d0216148e2ef85630a9612b431e84590f5a1eac37687fa8a431ea4218849f084a3a52218c425085a3a3a055c4991d1d003e09e810b077e00c402884ad0862148c29083db0f2a1c6c381800f024a02ac03a4431827a042c0188051095a116442b87b087ab10c403683d50a7214dc29487a90782109420c842d01523a3c744849f0b323a546ec82e11a563a4416c81e31cd608cc70188050bae03ec6c8852581ba170c13a88da88630f542c487a908f2109420c842d1d1e127c24c8c171d123a3474a83ed0b320efc085854b0bbe3a447418fcb095a158c29243d5884a10642168821084a10b4747810b0f5211e42128419093e1c6460b8e891d2a0fb420284031d223a0c26584310ac612b41ea84088e331ea424f810b08f200c421284190e321f2c7448e95080a04f426584090f62078c38d8703040e471a3e5c4251a551c663d4849f08f204f438c924087ab0f543d647a9883210b481187cb002a007c82085290aae1ea448282e11d16495474d49059a5a495469447a9a0461ea442ac4251a563a34748813d08fe1c623e5c8550f9522062ab861a90af1c6c3818125015a01d242ac855084a1064216847f10ae3a3c3af8e8890af10947464855884a106421685370a56410400987cb08fe20867478e8924aa3a323e5c4251d221ea409e9023084a34ac38cc54300623e5c113873521921c6438080ad00f2002409247a9884a1ea460b43d58f1a0f523d4d023084a10b40208e8f12024a723b5c5eb0ebf135423a46e585920b6c73c46819e0a125c771465da08a03b230fc3770bfa1a122edcb751f1d168e29486e48a0b089c96a44398872233414d8a2c88730a5c14c88fe87a722d44e081c7051e4e4a1a2c49f26090bd613a925a85d3060c8b4817e84d3127c811415193ae4f1c4e6408584ea482203fc385076901f6042899b00fa09a403f889f05360a644bb8949070e425c3e58385126a25a44b082b306d60a9473b85c31ce901fe1348085133601f403f885710aa032c14381511fc225dc14b894903de41bc8a1896112d2077c138833b10d60acc05b89d5054a399a0a8c07d247201fc065828700fa02144cd8151129207bc4b083630d3a091c4bb86d120de0e244b4886b126a0a9498e8147143e0d12134c07d0dae01f432e8085133601fc1cd8269113e0a6c4bb838527ee1a5a134c39b00fe01f432e80cb0d3a4fdc34b826503f7071407e4151852e0e144bb4085a13a01f603e899f12fa01fc37085da80fb01f444f899f010a266c7e989770d9606ec14a894902a207ec49a890506ea409c95f9125249e26620fdc89f010a437c4cd41519fa61b8486f8363113e25dc0dd899f0d9601fc49a9027120a449495f824f20da266414181a70cda3e8c0f281ef10d60d8430f8961125e0a8c17440858d920a6c14c897712923f9c1bc83830f960d8c4b4893512c20a9486b8765257101f64cf807f10ae215406581c50d3a091c7cc899b00fa3f9c4bb8297129241bc128896906d207ec05b8151269d01f64cf8fd312ee1b2c1b1807f01961a741238287038a0e6c42b8855052e25240f881ef20de0944132896112d24d9c07c8657130602142d281fb1f8a01f44c941fb933e24d4482909111021d7a03fc39b10ae215435a85bb0b62260c4cd826906c601fc4bb81c707a6032c93b8379070a0e0c4b4899f126a195c36489050b3e419c3408999101a1d9484890d7048e0a94939896105ea07ec87c902d035e41e4012808724cd0f4e03f897704d20e0c2dd8983113e03042d8899b089601fc4bb81c70b4624d40d983d3204e10e44cf8123078a)) (q (ReplayFast.packedGroup 6 0x70c1c5826e8b7b0e54011801f002a175c1e1864b219e16f43be90f91fda1b0c21d8fb08efb10f47d845bd8a4e14ac29483eb0b7a12d4361846b0cdd162e11c90250a52149c086801f00c6098c130858b2626497c7ee8fcf038603f406686b30d620fac9aa933e8ed70054046458b821a00542bec063011914e635d82828943008c00f801520ed0b9e4af831f153109660458946821b0434250841d04b212842e382e7021a151c10480630786162c67e85650b021f5c3ef8f790f0e107c634857d1a0e09d4001840708360f2c6b08d7108f6206c04d8d6b0a7249522c5c259094204342a3820900761df41e58407083611e423d848d0b1615948e991a48b1736ec6e58dc70ed63742250c2e704b204342a382090942359c01d90850a4b151c8af44a18a8e08241f685c3094233e42b285810fae1d147bc824b1a0a15f493444a18b86151c01d81db0822109c39a87310f0e1bb41e5858108f211ec24685651b7a37146dc876b1b7d0b9e173810d083a096429284a10c8618f46ca844f1b89128612c82e70b8604342a382090aca12842c0452584b20b9c2e18209021a151c2c384a1891e1f7c3c387d71ef20b9c1e1806303a200fc0128259021a151c104842b079610442508f55199e000c052827518f112861e1806303a200fc012881b013236e46f5827500050b9e1e1806303a200fc0128259021a151c10482e71b8615942c587830b061f5c3ef87450f0e149425047838c8618f4422844f1eb5162e12c82e71b8615940868547041216043ef87870b1612862a38ce1006a104c1e58f3f094211e423d848d1ea21dac7ad458b84b208241738dc30aca04342a385810fae1d141e1806303a200fc01285259036026479f921b1be10b9e1e1806303a20434173841f18ea206c9ce42e784b2171c1e1806303a200fc012810d0bae08241f6841f05ce206c04c85c70a8e15942c087df0f0e1f5c7bc84071bda09d4001915e85cf151c2b285810fbe1e1c3eb8f791f621284052809f18fa0a0413a8a0b000608e41e58cb108f211ec1738ce70a4a327a086c25907da018c1e1810d1b5e3c6c2b2858b1bce07542be8cc50d46356401f885700491a8e8d290a92419162e12c83ed021a36bc2b28f1b041209d42c58d59274246943eb87e11ef21cdc00181da8b170fb40868daf04ea096478d85c70bae082403183c303a200fc012858b198a03843518a0b0116236a2c5c3c300c6074401f802507da36bc2b285d710364a047898a0b04723adc321858524fa1f5a2bec1d500c60f0c01e878e821b04341f6857d03aa162c6a88783102f102c6a7457d841209642e1810d0afa150c2b285810fae1d147bc824b07da162c681424b84ea1634923800704951e0e1f68d5100c60f0c40d926a8b17096410485c30a8604342be85650b021f5c3a283ed00c60f0c0e8803f004a023c40b881b0132162c442840b10861e0a442cf0d2436378a40bc5c30a8615942c087d70e8a205c65f82f510ae378a40bc08f102e215e0528fb0902f170c2a185650b021f5c3a28817084a31dc421c2750495205e2c6842518ed15f61f680630786369c67b81d10816369440d897c889f08e48aa410d84b2170c2a1820907da018c1e1857d006e076c39787330e621eac3f286ed0b0e160431d851f0aca16846d3840b084219c431e8da51b5636c440d809b09ae14e40eb844f080a36a46c68479099604323c1c03d00c60f0c40d8025013237822bec5430f0648340ed8c6f197e009c2b291a50fae3de4001840b04ea32f42be8c768f07170c2a187310dda16042b2897d1b4d09661f684af07da09649d0820900c60f0c01e8783004a215c86081d50bae3c6479388170b8a4c247d688430892221242bc1d510ae0a0c14086b5217d215e247881783aa175c78c8dad1e4e37942e2827510e11e0e04d87830dc63c623c1c7830fe6101c7a44783a74a3d5a371c7f31e4d096603183c30dc6074401f80250d4609641e1806303a200fc3c180c920f207ea3c1c03f011a175c11c8845027e1d067e991a08d4740c41288280895f1a8c3a08cec84b31e0c1e1806303a200fc01285d704120fb42578259102e1d06351874119bd205e04c92810136282c3f9926084b30fb410483c300c6074401f80250f0612bc11c825901361fcc9d28f188fe710744c7425984b2215c75a42598bae1fcc0ef83c303a200944bf881704b24b4c94990eb08b7116c8d042599ff209641fec6dd0c9d09661e186bd0ade4fc41f5825907fa166a4bfcfd324de0a3c18f832112df01f44ab481783be07441e1911d0dbe06740d083b10c9e09842b7862d27e2029c1fe83ea8fe722741868327063e239448e88fb0c5e205a257c5d71eae12bc11c8ed90fe6099c1688f06895f373446480e119da026494084af1bed1e0e1e1806303a20fb43c190790fe71a8c6764783878600fc0e8808b00c600942eb820907da41e47d880a5207a282c93087418d46107466146e387da355c6b2841d1ae908261f6810325f21fcc20e82088afb075405280248413082410a822119f908266ba82091b99040e1f6896f040e40942a085590e82040c10a86e31b8637142e1863d00720f2c3c087830dda1f942be851f280a36741338f548dc7040c10a8741040e40942ac897f1ba20b7c6d082670dc631d24bfc41d0e81040e3a081030813373420e8dc08207) (ReplayFast.packedGroup 6 0x4ac04585d709424df40f2833b025604d408683df0116007c1f6871912fe11ac8d987428943022c0958135021a040c2eb83ed09420cdc8d084bd0dba25fc10c851109ee46cc13691d71f61128604585d70e8212fc7e9901887a706e40db8fd311f507960958135021a175c10e81e501160cc419a899283cb04ac09a810d0412175c03181e4843b16fc08b8f8c83cb04b400a81e5022e3e343ca8a4283cb0c142df862f148504d611b92a28257215c08185d700c60f0c7e9880902560874044808b047a45d40f291a1203245cc7c78f8d026a045c4088327004a21143e5825506fe09b41e9932c83cb040c10e823d03de1284095856f025e007c1ef81e508621774998846b0d3a12d40d086b30a311d9e28985110eb3068435a869c83cb04ac2b7812f003e0874081823d03de45d4045808910ae018c1e181e506c609c405d826b02a609ec0e081ae8adf0f0c031821d0112215c0128103047a07bc3e5825106c609b440d81e50943275442241e58206087411e81e5011604ac1ef88091fa6175c1f6856f25621d6425088e5113a445447d475993022a7c88a8ac28adf2bfc079891d094311247598ecf05f31044760421d820604ac1ef821d0a1e348c7c781172546018c40882f9049e40fc13642f990ae040c03183c3010e09669928024843b04ac4048fd300c6082408692d3002a023409785d706222114526825909820be2095c8091fa6215c03183c302561af49b085bb03324a8c104810d002a007c4c8412b90123f4c42b810300c60f0c0958209021a08f400a801f043a27a43ac839920fa1284096856f0552044c1f58f1716f61d9a4f4c21d0256040c11e82091fa6175c1128f17139b1774141421d8256043400f8015020608f410488091fa6215c2eb8063078608741f5856f132341f43acc5d705db0c44115c8451485087678b8443019a0892095d03302563e044e692a2825704ac1f6810305da08741158d3f1a6e10f620e8d3a8457088475a8ecd083a3b6210ec10307da446c115821d1aae10746b242ed9012040c2eb8a43250a0b54422412ba06610f40f288091fa6175c04589cd03de2754422812b13d222744ba895f132206ec17684bb0eb22624836877121f64cec9b249e9897e13045518ad5160e445487d83e1266904ae03e891d15c22a9458d906d036e12f409549d590123f4c43549cd811620247e985d71325266625f8b0692ff1b7482d4969a782070405d4809933202244b492931ff2018c1e188090dba4ffc875917285cf0b9c186897e901319344b4857322ea4a4c7fc885707864f0436e819d033e068432793f727fe1444316917310121a742cc81912332046412782b2933325a49498ff91a461b749ff498f913a0a544ba497d911624f414d894692d3018c081823d021a00543ca485783a6008c0864719825e1c623d4c5eb08e9027604e809f0b351d0e2008fb08e3b0294136458ba7424e8c6ac85431aad15f6302860b0a7d0e7e1c1900a846308c42e3929684633c642e28f26822b1b7c38e41039fa615f41cf858b0bae0fb408a897504b20a240818955201a24cc0da81e503b201b4910831d06e219344cd911326ca1dd43a182310c7a3ae420e8ed0822b15f41cf808b0b16175c42b90250ab2193408a8209021a293452184c1025e0be651d8fd508c21acc25a411581164a8c06581150f52098c0fd411581164a8c69183ed05f204549cb4857811640942ac864d06464aca2bec39f0116162c422857d0c9a215c4be896906460c7c515497d811600fc0e883c30d56070c93b82670d6603f47e780c7254641f41048a17061a25224b4c977052e25222bec39f011645521cfc58b007e07442eb8063078615f411a810d1fa625f4422898f10d619342ac839f061a295429193f107f90e7e01f858b12fa21147e9857d00c6074411a810d131e21ac32685590bae0f0c8d089690a46098412793f10c72193c1cf86d312c725e41b68962931f211400f85d707864b4c83e856f07d604fc78b91a092fb3f4c2be8235021a007c2c5803f03a2175c03183c312fa263c969907d0ade0fac78b8993a0324e648d0498f8afa175c4be92b11fa608d4086858b007e0fb40318993131e1acc2be8235021a007c2c5803f07da416c05d939693274ac40e881df1332264c8d04999a56207444cc9019123a2b845528b1b12d206dc25e824f02572c3c55c83e102562c824ccc1d1097e4df44c9c96904c64e5a4c7c12f096a11844c381d10786077c29183e2930f40648d084c1043125f67e9857d046a162c4be497f861225d24bec5d727821b740d081c10c9e1af414391a107a704741e94885861a295a2bec03f0af9215e4228643222619042e28f5890874f7c4218299052e23f2421c91d052a2b823c7cd23050d162e031803f0472162c046477d921a1df451d47839e2e17723bec295159916f614c829b1445162e2c585bd047215cc9448115019607ea08ac06301960e6c01f81d1078603dc99681af004a045428782631f5918e67b6935e8b7b162c065844f047249cc14382610d7a1ad43258fdd0681162e11c9025047200fc031808d0472162c9da83408b17070c1ca806304724a8c086801f089e00fc0e883ed0786162c2de86b30dbe0eb4867833d04de0c1407a92dc8b7b48e40e18527076a099c1bc877d0b7a0fac316863906791df63be80fd037a))) (q (q (ReplayFast.packedGroup 6 0xb761b182dc8bc70dd42f14aa3a2e24fda54fc03b23792a66036924894f706ec9f54a79846a500a08fc11f16d5295e08f8b849467047c5984a31823e2e9a514c11f1749287e08f8b76943b047c5ab4a17823e2d1a43ec11f175121de08f8b9c90eb047c5d14871823e2eaa437c11f172921b61e0827300fe40c23e9c3910fa5203e365880e90d30a4c850486787924ea2432c2271f3520e61b293c68eef0c4c88a474d9f5a4ada350c07f0d420a3c149887c8d4320e403f427983761c2c386874d0eee09e4350828f0751218603f8289051a21f242cc6d72145215608f8b7c905f075c0e9882e90a30cdc3b5482f86661f623eac6b521791e5614086b503423eda34fc2bf1a61189e69582bf1a7515fe89a83408a5f14f42978794871306ec42a407f80fe0aee984914b057600821c3c3f90afd0aee35a8fb9268607440ea918e80ff01fc50b402180424d0a03fd0df0576285c1c3807f10d20c7c428438790ee0e1c433865700fe21a41b488710da207441c487730ffa4d0c05b882f0b3e0a6c33e82e11a3d0e2643b807f10d2189c0dd882f016e4d0a1c3c1d703aa0dfc3ea42bb942e071e1c4885c80ff071c15d807f10ed0aee4368865070e0aec43088670a7a075c29786710cae1a7c42c81bf070642b443886c90b3e19f44068765054a441c73c834910de186c0a184fd030521b642881d703a616fc4368a1d066612fc43a4a1d83ae074c18cc2ff05fa1acc18c42bb85760e1e430886706d60db41c3887690bb07440ea826a8577218443381d7003a005c34f8859143a21dc2fe8875143e20bc15d8333066e2194428808d10ba0a94038838318290aee34f88590bf2075c0e883830575287e36f93d4943b1a7c1c3c38710b10ed61ac819d076a0d6a430c1d703aa218450bc8590d3f047442846858382140c0c046838d0a1a7c3414a0b88fe34624f7c5650a92083c2c1477d8aaa151c68e45bd807216f22bac62b0ae916f67f783ca88db06840d380b903010e8e36591f1074511a62348f1e844b11b4112412b86e60dc44fb40e78efa16f407388c480c704ac03149ed889a111c44a49e98782181c30791428e571b6c32545a78b4e1cac9a649d584c609124e6cf7b1fc52656317830293231b7c1bc83b0931f39743d78e4692fb402c35580ba91cb49947ae8f150832331a461ceef1de63b9c2078f02837b0cb40dc93ea81f306f405b80f890c30dec3ea48578f421dbc22383f9277a414a03fc6d900fd21562d28994904312cc35992ce903309c4136837904bd205e1fc88188cff1954365867e901318bc1fe47d98c5e0bfa3eac15506b11e5630a91350c351dae36f83b0878715a43ea420b8696082a1e0c3c107860fba3a1c39f22561b7c19e46e585c21b923a0c6cd0182112c2d282990af63eaa379c1bf22391b8e2ce8d208cd31af414143b58d620ed22bfd057216e1f622bec70f01d9143e0d2819f0305044e8fe881102263e1a257cd231e2d122663092a888d7352c1708f0a85bb11ac16e86e488d70b1416f8d3287a70dbc379434b90424ad442a42599a4e15fa104c86310ba0a4443041c3863e0c34508415b8aaa430209ac44d088e230a095c97d05320a5c449410d8bd6186a081c91f052a2b8a073c29711e9021e97681231265018e4c78946804f018c1e1810310ae04d4013808704b2007c013808b026a04ac08685731f924a24073815b0a1e10c47c040e7821a04ac2b9901d05ee04d401380cb01160e6c42b8103078604440e180f7037a0d040f2904320da09c412980e70715079613e826c821b04d401380cb0116021c09580631e2e0a1c9b0821d0e81039e2be9232804f040c1f680e7004e081c0f2402780c6023401380e70b8e0fb401e84ae81cf009c2eb810d07a6039c44e410d80c60434103802707da0824334808c8413082410388570206018c1e1834b2066143c2ee826d103611ac7e3434b825604d418385d70b76035c7d6906d048e475c7e9883f167a122447d88b511de247c1a592c689130a545578ae313c24d2427a90f0821b009c09a812b0bae043411b88c901ce03842248489146610847e985bb01ae3e047d68a2920da475c1238a1d107e2cf452789ad270643c2244c8c9089228cc7e985bb01ae3e047d68a2920da475c50e883f167a293c4d686cb20c90436013813507da040c2c5810d003e12240a684a1894235642038d608943107440b4489803e05347d891b30dc6122420e840b08423c3c0be82db1dbd122625084891b5d1b8e25086e2829b3c5c99889cc804f04ac1f681030b16009c103823703ca05343a184a11e311d0e2508da709131594244414d99f235446b2848f007215948f583ca804f018c3b58743026a04ac42b83ed0206018c1e1810d0ae63f240468013004e09c4136814d04a60eac3ca84af0c76175c40492851a56354424782cd0efa06446b448098b1608840f281db2152161a3cac27107560d020b1c529232d053680e82f725120e6c138826d04a6093c13d92a1035e1e541998383070a0eb40b186c30cca0534947479584e20d043ca9233071605d42d647958c9215f49ff93f70716055c337474380c640fa0f2c58b250a128411841358206079494283ed046204ac09a82090b16128624790c083cb04ac09a810d002a018c0f284a10e8302347e993b5067d12867e984a08adf22d414789c08943) (ReplayFast.packedGroup 6 0xc7c4c54cf59f22168266dce1d083a383a66cc2612665335e1c0825e855f2174157835e99ab17b49fa4a119456284450c805b145933460278565241d333e19b838a90171b2c40542af84ae0abc1ae4839907244e2663d173047d2e6657384b487c7008c1f1448793520dd4523447388e62e642434cc5843e35ba39ec2750e7918d631a86c28d831b041584cbd8bd604621a8c3510565028e0518400986f102c61b4cb59df232dc2158ee0996710742128cb4993f45c480d4c778a8a2d6a42dc1fd055200920d2c5b910b5057e0af84dc814f06940538ae88bdf0d7c0ac85ef06b5217e42f9118864b0c8c18e832512ed2516491894b127a178c4a24c6b881633525adc21b16b531866e1939d1b5d0f961f2802498b7369c2088db898ab359c63184191ab9305e9d79362982b105468a4be7927a0c844a44bb99c5a301410d8d7e976f0b847184bb59682107c2038c88929b16e41824885929a0c9c442494d929a255a29dc53b07c612e25d9c08120e515462a8855526ea35e2332c3610cce1992556c14915592ec63338360975b1ae45d64baf9612192a4a6c30f12992eb62cd85b8975719b49524ba98c56081245ec8bd061a222a09bc019026d2e9e81a8204974b4bb4043898897470cc41224ba196ea08fa032c39b05061a740328b9c971f2e3c69f4b9f804e0fba5ced01b040504be7d0812e9733125c2394b978232009231ad0b10c6a14fa5cac2c91cfd1be69d38ae480f31be403c48e39222243c471805b11d91996335853e80cf0e6c2b580668c6f199498d4633891e12442458f248b7318dc319853e8b6b09cc03f85b90b6a2e4e0c892748b2b16543614b91920219325c7c2c91cdd2e2631e813d00f92e1e32386490d8504de00f8136970b32bc31e8cb2970704644364b7d96fa190c3208f088c7f18fc6554b81875e0ec40d090a696fb3abc31e8eaa96f708e41fa4b77996e038406e8c2c96eb45cc1f84847834e06840c145bd891e04f49dc85bd0f1200244234b7185c23aba157c2af0a7d2dbe1708efa96db088410f8c3095db2c245764b6ba7ee14fa5b4c63d1a992d7e177917296b7013c2b291a696b30b646a64b57811609125aac6730cf238c2086c557093a04325a9cb530242048c4444b53912e0474457469595d61a520d6c2d505b234820d1c2d51a2d03f60d181ad01f92d460878136969b0b5416c8d6881e7459497480f296972b9c2594a09851e28222f7c5ef05690d5e1ab825e96930a2c14a8a6c968f0b541648e6a968b0464064415d82ba05640124b438a2614440cf91409683321471a840d1c652cfe7dd8b1da6e639242038e3a825b04b408c45d38dca2c72267c5d320a2133a12dc25b02ba424a431c1d910c6087c1108c549663045c2fa91c4963715147bb48798aae4eca431cd211cc6089c60944df880610042ca84de90bf0c1c890925d270917660a386570bb1214e144828b11ed00362a2800c909f1ec44c6836912c9212e39886ed2345211e3818b1487ab042c1de81cb01260f52420c5df230d20f6299861888f711ec0ad4837805a013c106807885eb02440e6804f05e920d68d0812104310bd687182f4905f223c184889284bb09741af482d895a203c8c19158905309c413682570715209e03c881fa43a0492407c4ad1edd1cfe39f876d8e022c523adcaf707811b8e170935c8d43004c40f45af807a4372297c3210bfa0b2e2cf880e825f2c6c09784b2804310b471d40178bae005a00ecf790dda204c172915c802f00740e881d3002e14bc01085af1059008629786a105961d6c423802103ae074c19d85bf108212fc413402190ba00841c2884a804300840eb81d10bfa1b8a350c2cb0a5e1d6c423885d0d420cc441a838506f2212c02d8836859714bc3ad88470042209c19382cb103a1a823adc52f104e048408e883d226a20a22d7c08d179914be2d7852f00fe1a84149828b10f21d6c431452f96620b9429780210d4221ac19d82ca8b5f00842d740f18da203c2297c0210a5e1a842d7c1d703a216763b682e10b3914be417802110ba01fc297828b10a616ba297c52f105e008442e807f10c6217c4278293061a16be16583ab27810b2e0eb81d11c3e34341658dfa8a5f0cdc8f641c78b5e4efa010c1c70a5e00820e3c1c700412cd624f83f49667167c5e94b3190ba0e0c01044a388ca128a592c0ad0e412c8e36485fd064219f484491f2963b35341668d2481ab03540124b1b8962440c31882b4862b0c5492d485789d2169442b4b198d92167c2e94b1789ee14540cf87f087874a2c1e145878b8e039403d87030fc216162c3851b0b092c5601591788ad715ac9f147ed8fda478a1e0c3c121fd148e1e0852283230f040c8481b8782206a332c3c10cc913661e084d882bf0f040af44db8782136a585c3c127c1054e1e0815296130f049f84b07878241f2439c3c110e52c161e0930295fb0f0491b4afb878243aa064c3c101912be61e0914295ef0f048014af5878242ea578c3c120f11ffe1e087fe8b570f042d5480587822012576c3c11fb12bae1e08fc295d30f047b94ae787823dd2012c3c1004914fe1e0853e8d070dd496490890d052b4e27485a50b3e1b2432a8857102a19ea55cc5dd08624bd49fc4aa598b631aa3b6c76d1a15214e185832310a521a60d486c290c31b24434481789d2205a104c8610411)) (q (ReplayFast.packedGroup 6 0xe649b491088417017482e805f018e020405b834104160c448a78285095e093c13285dd108a4cec2f28ea68417031c07b80f522a2417410482ec80bf031c02e80f501ee020482e865107da00f41a0871d0b5e017c1888e1b1c2a38446be8e1d0956082c0e8902315e211e40889369105a385a02fc0b100be2c1a255c5c1215e290c3eb84ab242916be1a0871d018e017407a80f70102074c57893690b5e0c44142826310b516be063805d01ee03d40e9808105db2bc49b480b1007a34ac02fc6b31fa901767e980c7007a023402e80610d42005c32883ed0b5e321488b85d7044a0a04131834100be0d2c17645af818e00f404683410e3a45bc06385af249921fe35e8bac8ca3194419e881d10fd336e293903890ff2e7c43f4b0b873e02ea43fc0fd0ca20cf466d4651973e21fc328834101fa336a43fc87f018e00f404680170d422ba46b08d03161645ba683ce31059a37f2585c05d007a06fc895909b0d661ad49488b0b056e14dc295825f204a09aa681c87f018e00f4046838322dd21fe063803d011a018400b86a115d235841cc834101fa21fc17e8b071c1e0adc35c8d0322de031c01e808d00c216bc7da8e1904c6124c105815b1a19340e1bf916e9a034da40124c898b823872640c6791ae5017e063803d011a018402f86a10606340c6404c85818e00f435e913d1b3911ce23984951a0d2f9e36e86d70c2d24e649c830912790b1e16382d509112e6e6808d088647164c0c841c38646070a5c9c11d128d2d9e2a490aa92c309b44b0827094370e141384a159ac60b3469448bd8442056a40cc5ed13060aca3afd2550a6e1d7a38ec0fd16cd06b60d68d0d05c2387a21dce1f059a37ea189c2db06250c766898d192462342a010c31d190a008471b431d863a109c2148c92863b39742158c8e86270b246fe430b86460c74185895a818f031c5f381e30e3a031c5f381e306262e6c9b384028627031c5f381e30bae0c4c350804104da166404680610876053440c4313862639445f383ed1c9e39046458041018e10b472689011ca60034725849908ea4102309cd510c26318a2b0d2ed131110ee3508b9308050c4e2eb80c708762f9c0f18041062622f49b38560917b1a840468061029a2074112431388760c4c6448f8486272f9c02083ed03c610ec04680610416207450d8be703c610ec1f68041011a0184105805d00be175c07e8a15252626542228313089622f2644c81d276a03f25f3cb9f1a092ede2f6861a973716641364905891e383a42dcd0d059237ea40cc26d0b32206221dcfd310b64ed421d45b3920a12a221dc85b067218bc1cc80c70d424f0436e851103422e6c22893ff08760fbc02085b29727009c736822490b73f4c1a04595a6324fda2c8c5910b2916de2c885b71725208e16f8e628ac3177413642ad855a0c1225bc04112010c9616f8d20860327bc115c54923a507ee6448d1c81fb0c945f340c7845603f492f9313038a07ec7ea8561276a3f4c41180c701961acc36b840d004e12dc2eb834107de078c020827107160c041a5830305d90c060e9914f10b60c025ced3ff17392586127838a88272edc687422b8bae258420980271b620104046805f00c23f4c6ce86bd096e36fc031884306820c9c1a5822a9b6325845cf841292c300fc0f1896088270be4020808d00c23f4c6d88fd30682104c1058be7827e2f9a6dfcfd31b631b742888901279649d46d8864c8b27165c2c98b869b7b260c8fe4db1a7fe0ce26d5c31d06461ec2644c2e11cc516ce36e8511120249d42228403080214a427b85b2881b36ac644840d19253226212840b191136ae6458e4508323942206c40d1c9136a6352908e99031af46ce40f1817e03c2257c4af1cd92e6e99884510d85285602f8061132a082c50a45e59d4a102c75645d5a4da17942ea4a1b9c3a320470a8e1b1c22495c686482d905a37ea4b0cb9b011908be4b0822e8b97475c2e5918c942700dc8ea4313927e284c1898a2086d3286c5118369147d082615d82089b3b1a846b08b0b0449365e12a80249b2b273c4fb836913b536466c18e411c0620b47254d8da5fa386c31e8e1e9aeb2bf42224d6f95ee0a1a069c0d315f50a168a88061229e032c1424d6b8b722c1a6b0c0152041357695185730e99353e68e82c91c0d35362a4822122f52c6614a828b1631340e89e8b06963329cc53684bf12a1161e116858693d30aec4f445a7888e169a26dc85d09b52be62748b18894713f42514279851e09e21e0d14b0781148e2948522900b0aec57c43518576201212dc5f306a1033e067825a976b112c802447589aa12642948405003e14ac23a4b418112020c04580170049169e14885a68ba31b342e8408788f2021a30fc6c70c3d1ce610d873890e7075c43945af82f205cc2d744139a06385217ccbb5168239142098c8a855f0abc20e82f8855f3b1c2038ece82b305641574d3785923632497cd11059237fa462c92f118934c671e82e11a2123164628a22969b2d348a348c5918a0a3c5034cbd8bda32f2696c4271c9934ae180930f15d1349e136898304bd34969a989e29a0f12042498f209a0b34146499001191534166828e3508563942682c425083e38ea66dccdb1c29260e136834d04e10cae19583291305340e709840d190133f6568837713b52c1e9878b0699f30c9c5674cf78642) (ReplayFast.packedGroup 6 0x34442a48e389733007c2308b98825f440c0974eff83de3c5a747ce8f1825137e1708ce286270c4c68744dd89be1372033c067050d3bee5df821b18d93bb691e8928974f123c71a490b9dda2e9a105c20b12153be61458a72998b33146274eef9896338c06e8e529ddb4c048204ee3993e081276fcd1705b6389a76bc1f304793b26044823a9d8b192411b8aa307e609f46ca467b8d8e19ea5cbc153172d3ade61882131b3d3ac642988d69aeb4edc05d446988d224b204fc09f1ae935be4bd89890896225a17ac21305e9092e10a824a903745bc40d4cd1857635ba291c2bb0a4514ee295853a8e3f06cc38f42f58b863342014c02905e92c8e1b98b228eb30ec43ac83ae8beb045c2fa8e9691cf2f1c1138cde89b7070426d4885910a4ac414988e69d4b08dc1fa4ea396be08fa74bc86d1a832bdc34e4b59852623aa2e9c5d305aa0b445ac45d38ba60b6c16f8d408b631acc2d84b7796ee4ec2748c05d10bd399e2fd884296ef19043218f5895cf2e645738e6696033a44580483396ee4d1a17ec2ff05fa1acc4194159856a05641594e9185b20b447184e1fa73e4062580ce0d05be387a522d3690561082e1058a45097a2522105c4bb0415293e2268449160120864108a4f13c935b6248847f1ad93a3e1708bce9d1b0cd411f827d26552bfe14d939095e7489c9054903920612fc483c907089a112457f4907923a111c4834903920611342248af2920724542238902968711fc2488efe904313ac27a8ade896312c424c8b42896320842584a4f89d2277a21cc031006e318a081c4390206293a744c1f115f53a0e89a80d49cff005473ed1c50a664732737c0d1088939ae0448b411cd309446fe4e678d6612d272dc2c91cf9206e00b91b31035022e045805c9c3308dc02e4e178dae3f7a669ccd3270138461a890711bf9199e1da835f0cce0ad26e4cc4f042637226ffcb2108962c0a5b8c4bb11311f5614087d505052dbe5b88b6e9a470aac691486388ce19a23c1c78323191b064318d7723a22f8a13fd19327fa09fc3604d2f9a5e1672233c35108ce37f225cc351097237f643682809bcf360c727821b1815376614c8dd897f308541168bf897bb08b41108bdc998f0cc46634de1913e224402d88a09bb3270414589ac97af08b41108bd69b8b262444b829b0f6136fe5908ae5053624826d8d29513312ebe36e8bae9b3b412c28c4aed83aa07cc13e8aec9b2b08fc19a91729a0345c40ea827b03e209446804d73817200926b1c2ef232534d616283131a1516562ca86189a57123c0ad4d2984663f22692c12b01aa17c4239449389263ba2691d1c10a2d34660f7823e8deb1bd44094201840a0cd41004b8382c6253419d46698502069c0d58b8282ff069c0d0817e855b19a41564d098b6a0a0a681d3cb06c133f696f8d171c9e089c6054b698b6a2806436869c93af346c72d822718190ab61a8828103560ab4436496ba3de470420249639402349241ccb691a9105464b1836506e625aa06ac15113ae20e2068c0d101a912d62d884b491db23d4457836711d933d68f7836e831b15940c6438993e6276c457838913cd145e574830486b70d6c1ac86b10a2d330600d91cc994713c427789b0956f4f745688365156d17c68f7937706b60d642f892d88b9b15ec2e64c89a6ee47bc40840ed815a03b235fd377249e204231ac2df1aed00d601a8c628b631ae435e86bf0c6912ae25582db05be35a2197ca73064e2542195c32b158a0cbc2d84aa199120c841848aa099132a5c1878ace990b10742058ede9287013c2b28942975b19043218cee905b20b47544b9b9c1a307c06e8ca296ef0b6415f8e7896e32ddc07080e517892dbe6418e2701be30124c5c98b06421ec25a5c9db159613b45684ad79dae3b7433b8ed4959338c471786731c55290e7708eed08223be2504cbf704ea2ffa3f6c7ed07b126669c4900f115525c61668e68814f06ac0534969834206024a1d0150b01184630486110a7d16ce2d98fbc92734cb405d47418e82222a49bca091449242e51c8941097e28f242dd3971f8e0aba2d8c32b12d9034e2d880d2905b3a8c2138eac8e8324f414789368e3b28ac1478a0c8617153467a83ca83870c2c0e14715a2ce076a157c2af1d6e3ac475946b79d8a18f4764468d88323b02337c13d1849194609f8ffa881f103c724435386a6165c33746139ffa444470a45e5891e124475c45718b821612271c5b905fd12ce03881b70e81070e0e1893880d33e3469184b1096615c4034413389c607f495181ff026640a22e9cb711a6917269b482b68b5f2bf421f441f883e3b9a095c12b19f916b61648e7287332e6c16482e11bb505d632493f702e90dbe1cc8d9515a20dbc55544af85923272255cb6f1a890d2e2d6868d06950e666ca837506ce2ada1a7c90b112e12fc487434b8e2a3c8c2128cc085db266458742dd888e1722142c28505ba12ec25f87b085bb25dc25e8ace850b2b5c4b884c11591082e260894284132b5457084bf12e905d63378b8682230bc41a781ae81ef0b742e940c7a54e184a046c17b02ea06ba040cc891c35017602e93b500ba031c350803d12d1017e04693b500bb3f4c063805d01024174328805f0412082c578834101ee1adc7ea40f7818e03dc07a828506224174058820907da00f408888451696290c0f1834a850b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14f431b4801866a01721bec37d100106a60ce81a884070f2459f41fd840614cc0e985271a8207f25c1d22d1705348e7468244998f21746914aed998e09121cdc39b15d935366ca82448bdf0e5c2f7453b8a7a14ea2fac1d70be934d615d8e969753081c6ec427fa32a09fa327c3631a6918de29986368c5718ac32744058dba193c4048ba887ff404c58a409f880a027c1ff4d33836206cc0da889299f30cec68c834086ef0ddc51683711361057e0ea9137231a057a67bc0cb1009335e307864c996b09c466b826c8b373fe4949859a994343ec59e90cb208100163eb86e900091536028854c983b171c07088fa95af081c02e4ac988323cf231bc6310c6d25a60d389688cef2b2433b8e5e881f109c207401d8efe00743c049ef93c22bfc455483793de404c41b4813811608ea339cad71d5e3aa43398eac862f086c7be8812860b145c18280b524f504be097831681ff032c07f4c17859231fa440c49f11012e76064834096e70324122496b801a3b2a346cc170d1924fe0ae90108d1b3b3c3468caa90ff047497f441f883e32d23c5c3f9176a1e2c2e8484b9ff24a4c5ce40a7814e21fc181454d843e3e721a3c447127d083e1398d4c8297052c6998037068e364c74f8565029634cc1078e951c1608ae11591a48a0b03947ce43479d42052c6998e0b1d3e08841a38e8714263a521a3c505068e382c74a80e507da3072282ce81083a3a521a3c14b1a66382c74f8221068e30747cb87350e0204f403d4347868e175c74f8e0b011608dc74a8e710c9a171c321891c868f175c0a58d331c163a7c1108505183a022c1a388c88a0b052c6998e0b1d3e08847cb85050e663a1c3a992a31d2a09cc2e3829e89ff1524113884b1f2d0da62a4884b2575052e0a5826719ed052e73c814b05a239c21a3c5c71d29052e750814b1cf2099c650414b989e30747508cf71d3e150c0a58e81243e0da20a5ccf7189e30747508b73068e417406480b71c1608b42e1814a868f3a842a68cf7189e30741a3823306d3364c70585c30e72098c13a8dda868f010c1b187a704c614a4705822d0b86109c2088e9b1d16026c8b5896b1f5e02ec1a384fd09fe05e41b490ad147533de7508ca181563282627c23900b92fe611c80c886ef0ddc1b989a288272fe46e7432588260b6c1924b6b84660d0232ec29b0cba29ea2edd2d32546176a197c32f06420c7c4ab498b931633dc67c4b418f962d021f2d11717320f9205cc0b920810836027820d189d1c562a787148d2b20f42ac8b6a8a6314c429490d10d29354e1038e908ff71fec32186411aed3306295852719824712681c48f08fe354a3cccfa1226e1e62420c3bf10810f7e68183de958312cc56045bfa61a16fa78ac3f90e161e6c5da4eb787f22ed2703c29706520ea26cec4e5117514d6364859f0b9d0f7e1ef8535217e1112599c5a5088e2cca692cbd30ef21c3c3d0928701dd340e1ef86b51b3931de831805d01f503fe02e80fe872b0e54894861701912c5e98782ff0bda14fa2b4c58d049906562b481948d7313dc22e8b170a2a1ae497542f38d860bcc9fe4c4f805a45fa600ce071802089c6854bb3834e37223bbc8e911fe24843bb88a096ab4e2c71d4b479fee2d1a4cbceb7045a08545f543c5838a0f12499ce65192a10ac71e40cd838a033407f47579eb208261708d64819303ec05b9081019224cc064823f04124ed416042098192082442e907f047e436c7f387571a3207d4578812d21b61b547ea86b106ba0fd43aa852927a11d5e9da833a8413436c132875706620e2c10483608eaf03243ab89339f82331c1f947579a060e2a3aac499208115862e1829e87d7490c2e186e285c718b491940c996aa3f9c06441858b86313a064d0db030a2d5407d823301b202dc1318f1505c603540648e271afe30147188e2d1eda31da064c0fb16aa098c86d80c905c70d7c104c6b11fa903265aa863901f6010c0e88233030a02dc78a931521b602a40ec830720ba07149da8fd501fe48fc5d9833b0d8a1acc36a83f301920fac27284f717320a8c104856103720e943ba8757023a0b8c4ff85fd13f9158682e8933132e259c0a7933c84134174104418596aa3f9c5aa80fb0466081c3aa90db030a1a6c06c8263204634942b08f1e8eab2d5407d8233040e42043aa4c77805631da3aac0a901b202dc1318507204647bc06a85611fb61d5424b8e308ac3417431c80870ac13c7e613875496ab099c07d46778cee2d547324e5f9cba19d472f4f158a021a6a714ce291c5e388c716800d1c61065613a805903293c4e2a585431cc52f065e080ab1835340e681833a8ac341742b046978d6a1aec34b4f118c724f22434c5570c92164c5b543eb8b7e44b41f54597a71a35421abc23304c60a02050c0a110d2165c1ab46e38dc63a841648d788aa315447e84f0f83a601ac012483d8a4e20f2384c70902493c361668f088eab30146bf804f0ea9350e16f8c568eab388460287551c592d1e7308c53042637322d6c5ad1a85189e5a386269e0b446c70e8ed9044234fa662c0c9031106a60d481a726d24d625eecbdd1989349e4c191ad1a4d3ba6965807a9ce723242cf88cc9b9306ac08c80d099673ba41668e72987b086c731441b883638ea20fccb3083d30de61b8c3c883f107c65d4bd797ae4b8a5f9cdc9045a08545f9477d8efa) (ReplayFast.packedGroup 6 0xe2c61992bd19761fcc0b591f880a7156c07080530c2903861f090228127042c027809080af468474192bc8013011c02b89012046002412a81d1008e156c12b80e1049e09841cb81e317f2024c02b921f09322b9c08d8125227a1cac663833a824b2ebc4c9411b9c5e0b7c73240e1801209540e880470ab6095c29f920504c2015c04983f307ce00940ae875501c21ac41ae88730dba0cea070c3970ad60d549678118815f17b44404093801201de1308fe680af002413090b500ad01d624e930680af024c004826102d6015c2ad9205243e078c03a8077021a061c10380af01c2037472b8e5d09021fca070c13d111102be63a8ce719d6013c0858481012300ac09e882680ef061c1038077197638bc6d08f07024a3c2a03bc2df19e2399406e8fe7133101d6049800904c2061c02b855b240a30cc6288075189a04346a140758ab648140048261186612046a1855b240a304400482611866093c0f181d100ea0cdc3248db10256181c26c4075a65e0b1460d40579c2e0e5c0f18bf90126156c9029023093a49ec933800904c2011c0e8805710a206249978b4480af487c2ad920503c6024c1cb8bf924f607445c186491fbd0026049839703c6156c902921f03a209bc1bc83810012032493d8b8300a7408c324849f1fbd0026049826f06fe487c023855b1c220d0c902811b012609bc1c0837f06f2487c023855b1c220d0c0f18207240a0c1c0048b3b16722ffc6088bf714122f2c2b290070e8e1cec0f5805300ae01d40708c4880eb229446988df02d2059c8dd92c88013024c137838103c6081c90f8047005601dc63e8d7b1bae03740488df308fe01d409e8df9001205b44808df4812303740f18207021a01d46fc4077812609bc1c0837f06f20d8c90f80470ab638440f18207060e01dc6498d890122395c0868e650017013c58a863d0015024690f8d89009e02440e6802b03c6081c1df810b22ed01de0f182070ab6011c0e58c7501ba02bc03b804d00960ed46e380dd16c62d9401585d71b8611fc09e8cd3183a00240da838d02ce46ea1dac10d1ba218f409e85871b8502be1df882b1b8e05b43aa8dca80ef02440e680770e0a1bec58a4077805602bc0b68dcb17ea371c37580768397013c383411b98a639846e68df719da00ac02780dd039609d404888a51062401c08d90e281270e5c2ad9205243e078c023826704c6384439f866718a63c1c7308dcd1bee00ac02781cb0dfe1f6c3f48f490f160ef4049921b06620ed43a48fa125ae1bc237fd21f1b9a39841318df704ea099c783855b240a314c0f1804717f224047b0816f027a2492333d21f0ab6481439f826304ce078c02386ff0eda0cc405d91b3012e199a37fd21f0ab6481439f826704c647bc0238e11072e0d0c0f1820701b22fe4480902308f212743f988c90dfe1d7a1eac02b009e15941ea46ff92621bfc5048c51189a05bc4df84cd18811bfe015813d00f63ba437f82750e2e207a498cbf71b76372c6e3813d099a05bc49848c99f8e4fcc0ce9322903f37d46ef8df302de48023f9cc111c5e362472e8e570056013c0b7813d162a042c40f476d9c220d0c10387db0fd21fcc6088dd71b1239240278fe30eda1d223f9c7db06861e2c3af47e9a78635d23c5cdb122de24fa3afcc331bbe368477989cd01091cfe2ad826304ce02e47da87098d623e92383c73f0109049606e8075809e18f4a03800ba0261d7a004c00b00ea001c0048709015d002e37f86fd0e2e1c1c005812480d301a46ae47618bae23223afc21b16351d5e14c878a8acf010c7e3809b019a02ea06fceef01be039464a416b8ace05bc0b58cea8acf32ec0b68f028a9704f4602447594ea28b414588fe841318f46c341e7846a01720cdc0e71cce040a014c107084a00a42168f53120201040238c471aca04f42a7917d1c9d00a608384251eb210940148f3107da311a014c029084a10b47a98f4f17ea0822014c42502160b8416f83bf1aca3bdc1308e4f1bde00a46e0921f05b23b32083c1e719ca041c633854b0b3e066c8118479008e2404677810b0bbe159c23a8cca8acf32441f68cdf0bae03ec5e480e5027a22722a5c10718ce011c2b38ccb07da337c5e4842119d22404677813d05be152c65c81e304c2081c6488c7b0b8a03942c6807b0fd216822b3c1e719ca041c633902308f2011c0cd890119de042c2ef8475895a11643d6878d101e31cc16c921f195d079e0838c6717ea066e674842119bd042623a84992082004c00a875e820f337c2108ce90a9e0b846778901002a01045e4813d05aa32bc1068c73059248bc64e41059592036e3f9841108163c64039c7f30816036c8b4807303b21d5a071c7cb017501ce03980db8fe610542058f5280e71fcc2088d411aae1fcc20884191986099c772807305a23ad2039cee500e630ec2278d5e80e70c1c1318de5012607340218b8d17160ef4015813d1aee48ac8a98dad040e013c71c921b04ea1d243a387010de21cec0398105020e04240f581e701b6038c0cd85670ec135de7728d5f85be3ca26a0c7f308162b246b291691eb20b7c1338ef698d71c648e747f39e7a2b2420587f308423d148b48f4b18d6357c16f82671de131ae20587f308423d148b482e11e952b26564842518d52b265648cde8a7714dc29d493f90ba24fa5ccc1b91c0d18de00a8b988a7b)) (q (ReplayFast.packedGroup 6 0x27aa361ca17145205b422a85090a160f7c1e389f88d5b115424f8901002a010451987b710ea1ea441f810c8c83285c3208a290d5a28cc3db8875021221dc20c887c8d5b12dc22a464189ca493228dc51b0d5a1eca1e5c5470795130e37f903a8777142c09e83bb0d850f5e286850b098a1ecc3dc86e90f0a0f5a22ac87108aa1c1a23ec4d50acd115622a8a1710e20b7c133885488ab21f422a842d14511156438887d08aa10ac52b445588aa21d4084841910ed1156285842b14ae11f422a87ad0f6a0b8450e87b7098628cc3208a05143d1c1e1708a1c87bb143428583dc87af48a41eb46ff9f2a45b236cc54300ae462a361c50d0a165042304c21f03b516566148c25084a2f0a282cd3b18ba109469f447180a21412237c2b1230a0aca1d0c47108dd0e560dd93d882eb168c0ba433da31e09b2117c4ef1ec5039e11780e704e60e520e3c33d12a6071c2ca88c50dbe44ac1d04595838e032c2ca85d70431071e4a981c70c120c7c5354609838e16546d58a068b2b49e419e43a1823a26ea0e3c1c71fa629aa0e3c33d019623544a981b70b2a0e843b987fd0ef2071c6ce86091376032c59288d48c130cf436e81c1206e42547ff8a8715022be454141c7867a032c46a844d08922a0c0e38a768b2b0dc41b989bb206e2a1a1fbcf6707e10cf62eb89531fa629ac5418a8501962354196844d090212fc53b83df14fd04ce099805682570fdc82740cb872a032c9da8a848197032c19e839512a60ca40dc839d025641741178a83097e29fc84083df150e2ccc53b4395825601747eb40cb8256281c02e80cb269e21fc4a0434d863e0c244ae418598a2061460640c981160322095d0d3276a254c542905d1506081c0958447069904ae4a9833d150a0cb482e812b15050d3625f834c825704ac4228e148257022c83f812b01910cf637f9239067a0e54395861701161b0a19ec707140e015c39583951aa60cf41778a8520ba2a0c2bd86ff248648e430b43958e7e1c1c3958a8520ba2a0c37f857b140e022ca00881d20ba0e5430486d90ab2165239fc7070e562a1482e8a830dfe48e430b8a870bfa398c39dd32725311cae37f86df27aa1c1c4dd811d0f611c5e36490648e0f1bfc0458fc08e0b484458746ff94d6403491d46fb81163f5a1a6c34d07be28bc8698a76869b28e48698a7e85e70d3417946f185c20b240a543499f4e0d240a389f08dd70bbc12d46c3a2e22dca34ad1711739199e8b886948c1345c45fc4603a2e2212a064d17101910bce8b882f2822345c40884595a2e216522f3d17110d10c8e8b883228bbf45c452245c9a2e21722046d1710119164e8b885928b2345c42c84577a2e22e1a2b5d1710ad515168b893fc89ff45c49964497a2e21b0a0d7d171035d11763f8845d19f512060dd829b0b4a03046928a7a882f004c00f83c08813004c204418d8a920632209c32d26c9061e11981df03ba0e1a059c1c10a0602cc8598d73030d102600f8e6887833a241e043e7980e30342138c1084ef093c8dc4215a6ae113413b4057840e017402b421380b627f202bc3e70426015c2158b4680af084c1f38bcd040e015c2048417042a104c5de44178812084c02b83e7179a081c2098bc88813102410944138086454c24b841284270f9c5e68207082e08b410981e31b59105e1f38bcd040e105c10a81e317d9105e5e6820703c630ea02bc3e70812105c02b8996882f0f9c5e68417042a099c5de4417979a099c5e4405788120f9c5e68207082e08545de804304c61e9c5a3915317ca14a42e18411084e104c2c6940517de2fcc33a8057013649545f8441788120f9c5e682071792010c8a982df082510261f3822d042610221f3cbcd040e105c0f18d8107ce398420e8de687cf105c5e6821b09fe0f9c2408c6d04ce0b7c5dc4481882e081c5e681e31b02086c24044ff882e081c5e681e31b02086c2ac87a71df612062158d88882f081c5e681e3180e304420e8c0a87cf304c61e8d8a87ab07546cb43bf846633047bf43b5a2e63e348194175a2e205d430b4397a4fe1f5c125c7451ef2092a1c6c08b01990e1e1278e10862f2b442cf8acc860b24442cf890c84d313ac1c341eb8aca0c5a0e6d171008a24e20e5c1f11bf906263e5937b04e103d60d080f5008606248b4851283132dec8a940f5a2e203d406481e307e905ae70a82d91ca505a62a785491cc1059e68f840b1a2904ae0c783f4824b156c7b340e1897a2c7a049cd3326163bb202bc7e70fd61f8c2a285df108215dc30140539ad23d6c6258f591e6a170c27f400980a6002430490228013014c2f385ed04d2156c902921f03a20024811860700ae02c418290f70675015e81186070ab6481490f804703a2499c93d8cbd198a2e0a004c0530012181c811400981c2015c02985eb04d200240f182070ab6481490f861708f2049406a838b1866368477e816b012504962ad921f03a2492c5c1411b8f9a105a070c26921ed015e1338fe72046098c13380530bd609a400481e3040e156c902921f08f2181c3f9805701aa1f6c6198da11e0e3bf46ef83d51de5015e133855b243e07442878b8280a709a400481e3040e156c902921f03a20384086861b0c2a11e419b864909b2014c08d826704c61fcc1a880568237014c2ad80e10c2a078c19b861b08f204341348009040e481490f913501aa) (ReplayFast.packedGroup 6 0x28c3268ff90352265424e860702b23722051c04110ba03440e98153140a028c24e81171065028e0a98a0503420ebc0e9808b07da175c73680a316fa4064714425d82a601040e983cd1efd054e020885d03a60fb412e82ed0342022c02e80830312054c42382e909fa0cf493a91d7087d0bb622085b70889097642e804103a60fb41e6825d1cda022c7e985d7132601740b58e2d1c5e343c71182071425097623b8b0508c239ba12dce0d0c8638b20e9d02303a601040c785d283a7074c78885d71749074e4bf8a0507da022c7e9833b1e22175c8818ba5206e185c07b812f064a2d0c1768dc483534a4c2ba41a39d4e190c77b416b8f7205bc0f1816f0f9a05ac72987b90aae06a476f86b9245a18ec0e9849d1c9611e47278d170a92096c0d18c0b07da390426392172395068e0b58e530f72155c0d48edf0d7248b431d81a31c2a393c68b8549006e096c0b790171c823f2441b8d8284b705bc09e876083a706a40b58e530f72155c12d41a98352345a0b7c16f03a5096e0898ede82df05bc81187b883a73b7c68b816f02d6394c3dc8557022606a61648e02822717b4089861a82df074c0d48c0b02d6394c3dc849d1c96042c24f8e4d08f2081c6c1823f009e02440b787c50ed9074e0d483f302d6394c3dc855703a615cc1e1921f1a2e0b247018edf0bda2d7c177929b04b614fc03f857704b90f0e0d487b902d6394c24f8e15048a1edc45d866e83531ee4103808b07da005c04f83c7046e0b5470a409f82d6394c3dc849d1c963904256810b093e393423c8e4f0aae360c6c8880f078617b43c886e905ca1bbc3eb845908ae147426584cd2396391431d91d7013e06a40b191630d7240423dcc3f51c6a00e45d3816b1ca6393c2a387b90ab2481470a85212442360a3dcc7b91a2e38d45d383f51c32015c0ad416b82d60b8468b416b8bf21f4c0f1816b18161ef41198e4f0016360a0b5ca0502d51f4e2488e3500720fd401f8e4f0c7a0f2c16687811c061bb43de83bf1b06015c58d47cf840e1f3602e8cfc8f8b099c71347bd85b2385237ac6f507711ee60d18e148f6f0afc701466f82d64cbc35c82d11c4d167609f866e8a43148487083ca87d70fac2ce46ab8d561dac5c088848f6b2bc493d47b38f66262414887b084bb48b48b18aeb0d7209723d9c0cb1b891ebe04d82ae8f5b2d4c91d829b17491ea603f869c89374f0424d478d807200dc941449b8a26126c7c68fd30676144c24d8f8d1fa6028c22e83df10d6216a0d7ce251c42104471740a3893e144a04ec7c50146100497a809d035d1e2e40e886a8f0b06c40d98de1111d117627b845c8edb05b4645476180ba302a3afc62f2526439a3aac6cf0d962c822e4c425020d044608885c8825b0bbc0964749820a3d823a3c03100562f121a3c347128d038e02280e28e7f240c395c9ed1302112444e47138962264a2b0c44d088e22b2029c1d91eb6338c0198f5925de481c2e187330ea61c4c3958eef01f6014c2b0876104e6091411f8b5f24891cae67180331eb2481c39886ed1eb6153c1f691a31e691c9e4a5859f128d1c96204814c8b1f163c0ca471da2d21b52383c21f01ca432228dd0d90a351c0671d87af1c65184e170813d0c7a184c62c858718c5184e16c800b027a18f438381e3040e01b438e8587192617042c287df0e0201ec309921f18d91c76638921f19551c1e005806d059a0b6431e849107e21c1c8f487850f721322383cca5193234a4637400b8436002a37fc1fd00ad1ab60f281988d1f348c135453190fe248c0918940898b0fc42ab83f6886b1b3c1ca43db8a4635aa1e8c9830715030e2d2844707f210d482b80c307b50bee57f939a856f1c7414a8ef884bf007c154825e822717b41c082b7002a063c2f68381056e007c349811305661a3c34481d70d5a4ffc26286190a620bec2ac86ff196a3c5c55c83d08d5b17b41c082b7003e1a4c08983f501161ab493183d08dff1ab4361c08b07e91ae6349868f0a211abe49a832112511ab61c085ed206e4dba2d5d05d002e16aa03fc27300fe2bda327ce090592347a08fc11f0fa5190608f87248a37047c393450d823e1aba285c11f0ff1142608f87ce898b1a3c3448496898700dc01c8d108627193c189441b892a394420d8e5c892b125471a84211c6d125620e8d2c892740cc033401d8aca007222ac59d05de06b21eec49509250f5e19b8244878f08d468b43bb99be170c670411f878e115428583bb0072123c1ee83d7023e130c59b8b5d027a010c9158057098a2d843de804f2339130e08f83d7078e2d745bc826705a22dfa1ebc3dd0776123c01c83cb07ae1dfc09e813f165e130c59388bd1659130e1e38455008648ac1318b29165a2cac1258b3a87bb115408f8a1d1462113c1eb813f143d0f5e1dd848f0072142c8fb83ca823f0eec247811f14610eee1dd886f14ae0f1c22a8557008a0fb451987b7276621d208fc8bd023d0eee1eb8509091e0eec2618b3687af142422a850d0a16123c26183dd16ba113c5bc813f098a146c1eb43dd8a12123c2618555223e0f5c3bf813f0dd22de41ee8e1916c1142652b83c7008a1154284887910e9142623f94130f5a1e348b68a3088bb1ae4359845c878f285c1e3842b10f91176358845c830313ec0ab81c103010f1e52b86410d5a285c514816d08aa143428486c3078e))) (q (q (ReplayFast.packedGroup 6 0xb64731412f833a156c90282610bae028c1c383ed16021114168812f108a1be42d743878ab648140f382610146098c02381d105a21a343928599014a475c2e58d6b09ee1e621aec0d5070e36c20cec19d20450cfe997811522c5067624f8fd31176144428990fb07c21ac40ce932f067e33641ae44238e0a10942118ed48e0b32c42108cac8e030dcc4a546ff891e12446ad443b85b210ea19fc38b067d0ae615c8719056116de2db8a5b16b216dc557469f8d3e34fa36bc64d10d6439436b46f988fe124476946ef849e2eaa36bc64d16ee4062357c48f09223c72352ccb3058a1182350c2db05be2f8a34ac3c3281648b2337c79505050976357832704b9199e5b8889e8c6f48b40b186368ccb12f4260891686570cac510463789c621aa304c9a3051622aa200c4d509ae007c200441f880e3f1c20f42cf859e31222f9cc3f10ce30da1b3c7b112ca0d9c49645e7870242d22d7c9890b5e04744f945af931240dc4bf870513f62b3458890ef0ee61ff41b98547167a2c3219fc0d501450af67c082bd0b5e15cc5af8664857b0af45d841a5834a0cfa207cbdd13ad00862078f9f0041122e247848b1c6d174e2ac87a6881f263c20787008adf251c2b78121147515be5c990fb135912c6258909e85f727bc17d856e8b6f3dc4531828f11dd16c622693948b1f099c7f343db80ba08e440e422ba1ca09441ed4035845635e40f38dd10b1e3cac01a803900ba08e476e82ed1ec9163e1158d79140a444c3268edd1eb604fc2eb899b264e3992115c58f1eca0fb479c85631eb600dc115458f9eca3cac01a88bd1cc908ae1158e648447153c111457581161a520cac13d2681008e2d88ae70046117c0ca4107820e33b21dfc3bf002239fa2a3c4e90cfd14f619a8808888b1114419453b828e146a290c1b3015a01ca203ca43190a3bcc2038ee689eb24f425f8a24837f06ec2268b230d4a2f4a0c1c1bf02ae060a278c0cd145d1336272924d099713c429084e5099626c427484cd1355132e278852109ea13ac2658a4a89e3148465189a709ea28fa265c4e50996133649188bb09e1132e29084e509ea252c26584cd097e22ec07c45218dae1394288451d865a115a278c4cb09e212fc07c44f1935211744d544cd9496117452344c79ac21a840208061004912c69629054895b081c37f44818fee08b41108be088ef2ac455e8ae488e30b14683445988b239d4230c2df029511661628f0c86d71be41848321155103461b580d088af111c24041cb8022072a222c2d126951106318853a806300e401844138da21d521e3c02d0c110f0e35c922c875f06e420940758aae01d21c6c6d11731008e0118636838f14ac29e40cb8196071a1accfb502aa17cc1ac4323808a328215dc1d10ccd08ae110822a83ab07542f3420b96923ac20cac2bb0eb5063610f847082cb075419140f9831a27ec0b2819501f206320caca2b02ca0e340ca8949037229441058a4d21f628f41b9833c871b40dc4d78a2b06e228ac81b89af036a082c0b28a4d0da20e9c3bc908111962c9427883e114790cf62cf84ef052336a45ef420b82ca2934226844711960e3451a416582ca437c4d7416582ca063207cca4d1456210c1488a0d00ba03e20caca51135e0cf45268a2b011606541488fd7141906565268a51145626bc1ba81b5041613d42cf8194867b293419e8a2a841728ac105833da10e232a105ca2b06ea427c3b987fd0daa2be42238a49146a13dc1ef820a832b36a4835418d929204744d7416f9482416a06dc31f0642267a039c59f0e2d00ee01d80598116206a01dc05d0076022c02c820701b634ac7934059a6f60fb404c808f040e01cc11b805880e701cc76c405980b2036c79b8f491bee163c6e6405980e6398201dc05d007605bc01d808b26f6026402c854900ba081c0c68237067a316c0ca87d70fc2092c39b91bf1bc50cf69118f1a832b170c93f8c5a831b0164157403b81164dec02c805d032a1ebc1038237031a00ec20e822b0aca31820c6c33d081606346d7433d831a36920cacb3f00b301640ca840b07da152402e8207067a08dc0b78db50db21f8439b92ba867b0fb419e419587da022c02c854900ba081c0ca8ebf0ac638747678005845646a42198004832b4dec04c808f0a9201741038237032a39446c48e4315e64aea0cac1951e6636dc0c6c565031906562b181950b1e06346f841959b86063601b822a80b30174103819507da022c9bd80991e5e3b1c6f682371c9236ec02c8275006e06320cac3ed007a065404c808b01750656045805d26f6023c1d782071d8237ac79682370b1a05bc0ca8db8875f152402e82070b820ebc11b92bb06d21cbc6d98e3f049637a21d7c5c100ba081c1b48eba867b0cf4110884508160da475e433d88163852176c5470a410ba60dd81b712e9097649a831f13c5096e31d8b66806b123c2488f2a806700d401d8033197d00d601a8d5083a740dc2d14031806e00c462f41a38c5e2c1a0acc9711d71054e87d904081a3051c88240a3814628140e9808b21f60622051c1d30146193424f88ba81470fb405181d3011603440d185d709621cfa068c08b0146175c788899b120e04fc75340a383a621741f68e6d02a6281412e85d71e22028c22282ed0332383412d813f1335028e0e983ed10ba01041e68153140a097411a81a70356) (ReplayFast.packedGroup 6 0x3aaa02fc0a501b23c1c0228ef708423c04480805f1e1103660528ef70b923c1a052cee51dee1074783405f85c2352200cc5570785000600c820701b200046958c62800303641e4800107e900ce86882ba8003337c00c823518e2159411c8cab007e081c0b580d90792190c80487d70bae000467083bb0496029463c4001803208e4655823502d600042eb83bb24e24ac44cd87a506324cbc31f401982d6337c06c83c9003208b45cf8bc68003337c00080330c7a190c6718cab089e04f45e34033800200cc1938caa8067318c26f805f01b20f240198c63000218ec66f8271025a08dc0b58c71153e0d2c39a93050f0e11e41e5412d80be03641e48ea5047d017e631805d11ce00660b585d7077615ba009c0130032017a089c233077d000606c83c90002338c09f8cab07ea113c06c83c90066318c66f8e1900ae0c046384001822632ac00082d718c500060898cab02822f1c06c848d03ce31c40b5821119be15948d582ed0fae00047bc830d03d9044e1708c630226313c5e3411381b20f2403683f481b30364671811305c2318a089c0d919c6044c16c8caa822704b465f40d9804e32fc089809f178e04f466f819d1956190c0ca9293034605ac12180fb277e0eec2c287df01b21eec23c84c8834732fc08980470aae3dfa0cac19d032a32aa0ceccbf022604b604f8bc719be04f40968027243e33840b58c710a86170c4a14195997e044c04f8bc719be04f4321816b01f601f444f8957052604be2eb899a8227337c6318195025e19c46708cbf0bda044c65b867911023372089c5ed03ae318c65f8557025a009c08983c3093a18ec635929b16ce0c0416a855f0ac631c4655819102ca33240359219206619243238591057906566708c6319be152465f8557004e09c41648c9b078618ec95d87330e621f943768549004e0742097c2c9193504b621c802b013e2f1a07ac0ad025d029613182611f6232ac3b580a503460b9a06ccba50e960b9c0f788348193154c11140b59a4e09b412a91b08163093c29c92f280a307740ef81ef0455000e0458c77016e02c40288c4902d6436c05a8bdb04ce098c06c8c2d17fa16340648c4301ea000c2f982cf08a20d7c06a8671189200e4242935b061503d6045805118ee02d45ed8267185a04b48b480f4825b022c02880b517b6408c064819509490326045805118ee02d45ed8267185a02dc06480032046127407ac48118960b4c61240c98116219c23e82ce816b032463b8051016a03d40968879000504b6028808b019203d443382cf019a100207ac08b01e903260458051019203d61708c4a819307640b5808b25be022c0288c4303b231dc05b847b0006155c8b48c4509960b540648c2481b3099c05880b51f5203d44be405181160fd40ca80508193022c86d9315016202d41f9823f1e1e06742b98cbd025a33dc102405180a20b440b583c9004e31dc045905d01b20324326859d133601ec37e875305422d34190826726d90b46028819501922d340288195019231dc0b582670c720b4442241958e3a31da028c6fb00a2065409e83c9004e41748408726832b078c6b340518792009c06c80511f3a21942a78f5680a30f2401380d900a2013c0ca8f332546370a2ccc951023a26da2c0c59f15c9147e6b88c650856355225ccd1f05c23992240c0c903c510a6240912287df35c463484291ab10a9e15390e8872f04149664315a70e344217ac13d18210a762cf82908463150c7c1871483d33c442b741d182d6170c8ad419d80c201ac1f940f38e621bb48e583ed1d7901de2e18543072d009e00192130f9d000e2eb816b046201dc78c8003197e009c78c85431e35009e013820704e605ac0798d5105ea3acc0ce82611e36378c18a81e901ba369c11a8c38833b074475940f3840e09cc906829d0e661cc41ce87530dda0a7c93f85810b0a03746d3855f0c7630e40f7901d01e63aca001c07704e63c640b58f1b04620674013820707de098c6a884b9046e369c2b286d90fae1f847bc87370006481a25cc3ef04ca3b841318d5100ee093c78c816b0462009c1038f1b0a8609cc61c802d078e45ec39886ed0b020e74103851f0fa21c521f7cf1902d601dc1188027033a3c6c2a1827305ea12e4135402787de05ac013856f045a30e217ac239046630e439c8da6833b3acc0ce826703a30b44770407780ee074477082db1aa1074603b8d5103a23ec4136918d13060b2473d41d180ee3c6c0e882f509733a941328de31aa23c642a1820702d6369c125872f25750bd603b819d9aa20b54759407782d608c478d81d1040e3c640ce839d103a08cc6d382f500ee378a17ad1af04961d3a0cec1d102d608c478d8f190d8612e4770826704c232fc6f1819d1d660bd461c80dd11f60c7c8d0419d847208cc61c819d1b4d12e60e8816b1e323c6c2a1823105a23acc11c82331872369c01584b904c6378c125858d04ea1f8c53883730b4112e661c8f191e36150c1188cbf01ba2d6a0e8c3ef02d64a8c02b81d085eb05ac53c826704c2369c78d8f19197e07a46f141d1846215ba0cec0dd05e904be22490c2813f175c7e9855b240a06743269023025e011c0e881e700ba022c1f6809f09721c4c6c690fb07c2258c05182671f0a16c493844b99e2e12e439f409f80ae19345bb809f0dae40647688ebd1d9a3b3c233896a870f)) (q (ReplayFast.packedGroup 6 0xb84609404d80ba0fca025c26700ba2f3c015826519fe01a404280a91a3a012c02289011a4204f400582cd230233cc6858fc91a25012e5e78d11091e344468f8d1d0a8616345a784e506c60ee4003c7890e061dfc3a2813d0b7a2c5403d8007009601340d9853b049901a6042805d04ce09942c385a9030a347c5e783c71a4245a43be80571a2239f49dc848f0efe1eac2088d1509ae01a418e43c784ce06142c385a900ae0b3473e8d0a830b161c133805d078e061474743c780ae48bc080c2c91801021602e82670b0e021408083c70bc20f9c1f58227020a10a21f5cc0918210f9e68f8c151a350f1e20783c71a3e109c68843c787ce061611381fb00ae48bc6a741018996021402e82670b0e16a468d8e5d181a153c164813d1c0a39f41068d84810b0fac02e826704ca0fd402e840f0bc21d243b08085030a1d52042c549078e1cbc3a28f790eb63d1c6fa82c902023f8c0428e9904e60d0c6b18dca8ec335c43adc5c30eab175c2b743eb80ba099c2658429084e10545eb85e1020a08b41108bd883470fac2b74017802e068a028c01700a11d3e00b8b968007000c4174637802e18da304c0030c1116de00185b686bb000c1ae41978006065a0d2c0170349008e00b8022898f000c00b84c68e83000c4c340e38006038a39fc0030e7d1cf600187848ac3000c2b04739800635ba395c0030f591c76001872a8313000c0c440b3802e02ca182c0030609085600182148127000c04941cd8006073223ac00308e91c6600b894c8337000c0cd415d802e057217dc00305f5040e00181028a2f005c28b40a7802e029a22dc00308b51c5e00187768e27005c5d94705800639ca271c01709c5082e001820a8dfb000c44246fb8006264a36dc003120d1b660018e1e8713000c1c446d78006334a36ac00326f51b0e00b8b82896b005c25a46b3802e2eba34fc0031b7d19e600188ec8ccf000c6d8466580061d02308c0170c21074600181d085bb000c16e463f80062c2a31cc00311c516e600b85b88c63000c5a946258006214a2f9c0031069178e0018842826b000c09a40638006018a0c8c0170321178600187da8b97005c5844225800608922d8c00314a9086600182188b53000c8b745a1800646822cec0032031164600b8afc8b0f000c8d94575802e2baa2b3c01715d102ee00180ba8abf000c7b545538006225a29fc003113914e600188d08a13000c42644f180062122012c0170049137e00188c689b3000c45144c980062302258c00311d5127600188f0891b000c45f448580062242240c0170a7d11f600188d888f7000c45244398006233a200c00311bd0f9600188d287c7000c48443c5800622521dfc00311e50eee00188a0876b000c457434f800624421a5c003121d0d1e00188f48643000c48a4311800623ea185c00311150c0e00188b28603000c46b42ff8006223217bc00311b90bae001889885b3000c44742d78006227a169c00311990b4600188e8859f000c49042bd8006238215dc00311550a7e00188b484eb000c454425580062222125c003114d090600188b68477000c48e422b8006247a111c00311b5085e00188928423000c47b4201800623f20f6c003116107a600188ac838b000c45c41318006246207fc00311fd03ee001891a81b3000c44d40cd800623e200bc017000742047e98002816f04744fb400380061b52045c5c10b91000e9da8003011615d459a861680071b0c00181e301160fcc001855b008e022c0a980fb1faa1ad436a808b038a3efc001855b17ea3d9c27b85671fd60ed4121400396ae000c0e280ff25460362001d3b503d202dc409808b019a03e4001905d09820d1a05bc0b710264ed49f783111faa1acc9878130816f31dc05b93ef03d2417404582410ade21140f680a9078a1b5427b8651128907b682e85af03d2000c0458447047613c20f4c08b042d04c604582ff060604c408787b481c316a44cf80e11625075e14285af08ae480c4bd41d1869e19943338896836b2e3c16a869e83471b6c26c419d84ce2c020cac0a31afe38b47068e21091e00e4176418d80ee017c0518ee71a96123c45e8e2e8283175c9384077985a30cc0a08bd500ee0fd40238901031901de1fa8c3500be30b4619814117aa078c10382d9183e487c6028beb00ee2fec2128263178906362108c2e828330b40a08c2b083a30ca0a0cc33185a10842128c2f178a45a41708c34825b06d42f184b106ea106484640d981160fca052c34d0f620c3454b40998252189428485e105d501ae6a582711a8a01ac8b4883900be028c5ea813d0b0e343a035cd450842351a02fc05f0146029202fcf0701b2017c11f812c80bf30c40968207032a067404c80d91a92153c01681db0e661d4c0a080450bae3bdc02f885d1c5a0914788818d01ca0a84775829f073a01ac2b98273040a080417b899307ca261a0cec0d904d504b62eb812d03d1065677b8425197104b606c8d4916da38b206cc5d700be3bdc05280a3186204b4755813b01b238b20a0c1411ded04b677b8f07025a050620e8ee4825b04b465c80431dee017c051855b03c6487c2eb8c31040e38b478882631b3e03946ee804f04ea1cf490788db1dd6157c6fe852306a21d3431883e2825b3c1c2128ef681b33c44072889c80bf3bdc05280d9008a3c1c2108f0112023c2402f848105b2) (ReplayFast.packedGroup 6 0x5de2cf897482cf1b5c2fe859c828b0f7434041378352064209acbad170904ce2dd932a8007000c18f830d0579034e57a82ab03c21ea204ac0951fce175c1124095807a04d404a81330fba40dc1bf813705120a2c23a84b10402016c15e92ab026a04dc144809502661f7401e828b0402189425f80d2826f0254099813506fe40dc3ee803d0dc204dc17b82ff09823e940654137807a0d0414a82b708ea296c069805b14a612fc2ed820a82673f4c09a8137007a0d04099803d163104de09b8145026e047409a82891fa6034a09bc13508f60a24304837908f60a2430493ab038a00f4120827500b6092c12a84bf255607b204ac135044a0e0c09b809508f60a3414f4095828a0a3404a4145823a0bfa09bc29905162ea408e8954826b04d47e98145206e0dfc09b41459342268c14784d8826f00f47e986650682059c0a28657007a03e42fe84cd1db628442ed84bf026d04d609a881d023a199209ac03d026a0d020b3ca2d141e0a3c16941459432280c147848c826f24dc26f4135a75604d408e894a826b0de409a811d127504d601e80f90d8e17f409a8363023a0c2c26680ad0bb104d60d881b3061500f62eb803d1fa6089201ec05d007a0fd208ac5e90cd61202032c64b279649d43168492807b019408a833312fe078c2eb862f026a039c9f38961007a038a09ac065022a0ccc2eb812100c504c622383be822b3f4c19c80658c9a3fe408a860f00c904562eb811500c60484073411582621b7c7db81a1252604543c741319ff2017432683f10aae019694986dd10120ff403282530b9503ee07d856e824f0ac4159801b23b5046e08d8211052e0c8208dc29505322b5207dc4d90536268a069c21705162542061c077045a017a04cc40906a211040ee8ec8812b047429f408f9fa60eec047822b21be04740e2408f87760b3c168808f012a03fc1b18717075e1dd43d18807097e04c4260834f08ba03ec1ef83e30eba0c6c3b886cf0c460e442d2850b0132196406182cd0c89030e098845d01f60f7c1f1850909e215942bc87290f26030a04ac2cf06c61dec04a80ff075e0eea04ac76305a20b3c1dd831b06f20a9424e408f861e0b3a042c2271f2e42a4118407b8942165a039c27b100901be0038188809b075c0e8404b8b6e1b5c2ce805b0b61001e003817d02ee144a003c04d0096099c13285870b52001c2f08197011e01bc03d823f012a193c2d4858704ca099c025804d0bc2065c047806f00f608fc04a820700e6021468a8d0b059a34848b484151a3502160b492ba80e717841338265010a01cc0cb808f0e5e1d142b483430b1a17841038267006e05ac1f98aed071619c438a85c1020901ee2f083070076059c0b5406f840e09cc037807b010b3454205816a80f705a401b81db0e5e1d1492c80739ba6102c6ea406f9bae347c7248169006e4b42003c04d0096099c132858700e63eb4037823f00f6193c1328fad04ce012c11f807b009a1df4261820706c602a4497808519fe34745e784111a2a2ae42c68b4f084e346c26a8a0b000d0216133804b040e013411f807b1a5624ba03dc267009a012c1038587010a4714598922f0a6e39647cf8d3102b64e1a039c267009a012c2c385a9060e01cc042807b012b47946b14085840e161c1838e3b1a3e056c01d8b55245e08fa003c007079501ee11f805900760c52039c07b04ce01340258073047e2e84198833508aa09941c58bab009a058c7d78b3e80f7099c026804b00e608fc5ba826700960134039823f08aa1a4c20d4073860e016401d83151a3d013601e83850bae161c025807b009a0fd4037c2371cd500f6037803d00e501be0378379017602541328085050201a2042c04b046e01ce03d83f480df02ec025806f07160eac198813709fd01be0258ccf01760214037861707160eac24d406f860e00ec03d80370096333c04a808f040e099c1328363015215440ed872f0e661d143a9838b073a0eac19884ff0bbe049c08d806f00e604d487b407381a61cf403940d3828a0a4c4e280d31386016c4d94145838a09040c2805b049501ce0a2818500e604741dd4185893a167c37141458526034c039811d12b1034e124839880df154401b81c9011e081c05482a122f60e4c05f814501a61cf403740d389ca034a0a2c9c913fe084c4e9406f8a36051c0a2887b12ce1b9c03791de826b105c09a86bd0d7617dc0e3845f0a0d04d62ae880481a712a431985ae810b0e2c05d809b04ce01ec1d5804b066202542ef8ccf010a126c30b4085942a096420886e280f73f4c2c382670096065c034861d082e099435e807b081208dc67c407b808a2da4912864a80d3175c026c2fb023a1682025c04d00ba099c1328085009601a436080d300f60fc2069c057085216a42f08197020a02541168221095a0bbc1668bd080f7099c02e804d010a01a402b8fc91a5d01362eb807b009a012c042826501a60e143458691044a15ac3a682e30681034e2b7804d00ba099c2c380d307560de40d182b105e207341fa40d38096099c1328103044a167c3718fc925020a041418523032e06ac93a855d034901ee042805d00d345a41fa404b809601741fa404b809601a4042805d04ce09942c385a9032e01144808095009a034c03d816b0bae15bc0b4813d097208342e08d8681a707f49518fad01a615bc09a816a80f7)))) (q (q (q (ReplayFast.packedGroup 6 0x27ec1fd807f03be00e43a081731f5a015420f86af156d01fe2eb9023012a01740318341033604ac157813b189501561ac80b1214a07cc240404984ce3f9c2eb804900fe40dc02a80ae80ff0124133807f0122175c057c12305f501fe2eb804904c602bc7d6807e815f175c4bf86db09821c72048c5d70086408c05d803b019e0854203405584c6010c13390370d2e161c50040498bae16bc13182671fce024410c40398bae098c01c80550b5e086402480919f5a0b7202ac8bb04ce1a6c1318473028a32242f8805508ed01262eb88bb04ce1a6c2d7821900920144550867315a20a6c1a740498bae098c10c8fad0b5e077c0218267015208cc0c3835705060d441568ab7017a069c42386bb0c72017c83a876909c2170c5a58f028073175c45d82670d3602a4613819d0cee16bc1838ad1069e2c4c0dd93510ef21c3c0248435213202f401c4049801217044118f6c80730d5c065402f8bae1caa004c009007200bc608400981e600e460880490012487c7308e6500163622024c0f3007230440158d1f1cc205a4214810705c20b6c3278e651c5e17b435c80190aae186c086863b08f2395c63590170216390c05780910092013c6c482ef0dd640cc0998576815f347c1708e6505b638bc32786b9015e3974079816d000e324a083c03905e903ce01c8c11005e175c0b58e1d1cc2190c01c8c1102760b5468f80f305ae11344cd40f3835222ea01cc03901e6387416a809f1a3d03ce627864f00720fb402e82071cc2390c62784b91a3e00dc2b1825b0aae272c1f0922c807338ec247803900ba03cc70e82d51a3e08d46c482ed1cc103ce02e8207189e056c68f402f9c7603cc68f855527721e2439b8d1f0aaa00bc0368be903b503ce71d848f027a3414101841b0086098c04d803b04ce114481b81731c5e0d7c87d884e80672a8c019808727e903a60a38aac802748142948013080501562ff82c5029500ee04d80ba804f0e5c08286a7020d001600281d1173e383a002c1d1013e07440028027007603a40d1804100aa240421140e98d1a10842058ec322d21ada02ac425026900ee0e8805d03a2001420580f300aa109465485d7007619348b488ba80770fb401d816f0db5015600281a303ae081c0e8804107da175c7e981e104761b6c570844905d239b4548859d0b9215c421287d7194e1ba41ec87c904f2015407441e18c9a240445d41d78b82171470d40f3881634e40d18504804f3b342a18d3b004e075c76892bb03c203cc76641e18aae34ec31d862705b60f0c05141d78bf22d32002c1d11d9e3b640028ec71a7e0fb475f85631c3a1a8c0d18cb0800b3b6476781d7040e34fc2a48e1d15363afc2b1800483af07447828ecf07da3afc21984c71b321fb413980951c39074661281d1184230a420585950346308a0e8cc29083a30920e6c0170c99072e19a875e834b3eb48eb8f808257026c21840ef81820692068c26703ba0b0c05d40c585be304a043c71b002f005c241407f8242168200bc6050c16005c03f869301a240dc788808680ff034409190370c16181407785ab025618345d2903709f2181430580ef00fe16ac17d80930b221af42b081cd039611ec18181e90576031498f93508397182c30280ef0b2240dc06881cb024224aa0e6c30707f9072e81b860d08ae48ea095c6931fcd03be34986870aee03bc36983b081df182c34386d3092e18b434980d1206e03bc1b28371039e274425e81ca81df183409540d18906074430680d101de182c369857727fe40dc34981cd069a18c42968ea7089a16ba0e6c1cf0399074630693ab025740dc91d40ef81de139406886d30d721a62077c1d703a218349d586050c1601fc2d582190b5e032c2c881e1068e2afc0d980bf089607ac077871f0e16051c0a4879b15562b2c5da84f9025507ae30693ab03c20d1c05681d683c3183481b863103ae074430686050c1616ac2d793ab00fe086482487790b2202b4390811d0e71075e0e8860d27561814305807f0b5608642d78591206e0ed44ed89e7071206ec36883a711061de43d084191769074630686050c1616ac2d78591275640dc0e883b513b6279c22b831f125907461b1860d27561814305807f0b5608642d7859106e22afc1a3885915963c5407a41cfa7fe125c2f782570b95034606887650ee2198c30693ab206e4f0c049923b0b5e0734368872b074d034630585750cbe198433186890d0e194c30693ab206e1b4c91d81cd039e03441a482a3057e4f0c0e8872b0c62383428a819f066a200438c853100ee15cc03884c508d107464e3895c839f259408e89ce839b0d941b889ce81a3034488389f083970d941b8892683870d941b8831f124d05f63078607090216240b28ff30c1a18ec12982570566072c3b581c3039a081403089d51d0605f20e6c63b0c1e181c7f981650902162412982570566072c3b581c3047a090c131809f05f1070e02e81ff00ae070c6fd8e1b180635f470e8e13039e150c2b283bd054e07aa0e5c60f0c0e12040b2860d04ca098489a881d105107266ff82ce825b13ac09640f5836603d20c1c4fb0305071e00d81ca838b00f42f14035806a315a0ccc1990129007610d801c836308cc76241a9808e2e420d2c44704d1066e01e819a81bf01b406f41a3864617820c4c44b0ead06162dc8b1682fb389471784191905) (ReplayFast.packedGroup 6 0x1682099c5d70b3904ae2eb853e824f175c4b341258bae29c208bc5d712a9044e2eb8ac28217175c54441078bae0c42082c5d7053d03ee2eb89e081d3175c57040e78bae257a072c5d715b5037e2eb8a9081a7175c11140d18bae298a067c5d7138103162eb89748187175c56a40bf8bae267205ec5d715c5022e2eb8aa68097175c54940158bae2c82007c5d71519003600480bd017e003c00a804b192a10340848c8d001a321c1f68613177d005604580bd1202005405f804b191a135c206408b8bae02f424f80bf08fe16bc045816a817f45a403f400f817a04140848e55192200a405f81fb013e003a05fc0bd0052324408281091caa12dc007c00f181d02f605e816b0842102c0d18e46817b012c6478421191502de2eb85af15de0c5c22b834e80ff175c03f800b001205ac05b800701c625fc87d90370e3a02f405f80911eda19d473140bf8bae1b6c26085ae817b175c00481c9149e130418240b780fe002c00380e3008a068c7f3897f21f60f7c1fd905b1f020e8435a8443087e1c4c1f68ea3068102be170802a81231704004407f835a027c0b5807f001217043268d8d0bae19444cd407f870e386a021c007064900ae03f8043005601fe192807f035900ae04f8c130016078c1038e630056002409e8f130122362c90f864d01be0b5a048c565009e0ffc2c1402b9b1a0244502921f0056304a048cd8d064a01fe0038c950012012e212816a8077260c00e402b8076398c02b800900563c4c09e8943009317040b54043801624ca01dc2091b1500e681b8196803b0bbc093401384d6002e00583e10071002e2eb82670092002c01c801310a200742d0811d226a0bea00ec00b03be00e41318043003a161c69a8a010c0e49d200ed1350071004e00e80490026002c0ef803904c6010c133803b009601442c785d702ce1b649bf80b71d5e058c7d7404b8bae08cc11c8331055a01dc09e85a08077099c03f85d701220074024801304c6010c13380af0b1e02f42cf92b126fe20b404d803b086211447da804a817b21ac75640af803a004c01c804304ce02dc057839f10d502be13380430072004c00e803b09ee230a048c01d002600e40218267015e024405b858f06d502de9bf882d09fa00ea057c00b016e08cc05740b78bae0074024801304ce163c36b836b02564dfa057c01d0092004c02182670122175c057937f0d560daa057c5d70136053431f86d68123099c03fcfe7067500761338fe700fe0124005803904c6099c048801d038e02ca04bc4fd08ca1372049c5d71566127414d8aba803b175c00e86d6812301fc01c826702aa140c9e7407f8bae012402182670176163c06a80cf0ccd019628191352651012600480130072010c024803b0a061252024c16b0012004c9b940238bae05dc4bc40138bae099c7f380130012002c0ef803904c6010c0b590fb0bc202ec04b80230a22146424f8499033e01241af90a50d7612d4a0b93cb0e7d012606a840b1c49008e2eb80430176004c0b5809f0016099c35a80d1282e03542a5871c8027004c8b482630ece175c1338fe70072004c8b485a1023a0bec89981c109361bea009c5d70016077c021826700263f9c2d0811d02a60bea00ec36d0b6d004e13382630016077c01c8043002617d423382330889004e0058039094a175c13181c704ce01947d6809f0792077c1f9801d046607bc00981a910d600145c4813d0e3a3b3200ec2631f5a00e4021852305064a0401193608027175c1e4823303de06a44358005108a3b44072813d0a7d002e0f1800b012a174c01c82630086099c00987a70a4e129c08b88111f4237f43ff80cf01a5004e00e8263001602547d685d304ce175c0a586a5088a11641628f0b0b8610442b78ef50026030a00ec00b04ce175c7f381c50bfa040a005c5d304ce01245808113189e007416f805f1afe002c03b401d84ce2c0462781e31c7a099c58081131b16398c71887a70a56150401c8479018a0ee437a801d05ca1d0c2c382b48093174c1338d0708e2118201cc263008600e4024807f206e15640e986170b961d2c1fe85d727ea17ac66a922b0cd217ca03fc04904ce175c7f3872a809301244bf8090809300e41338091010e335403f8fe704c6010c024835b06de408c01d81ae809300e41338091010e01fc7f38263008645a402440918bae01fc2d782671fce00e413180430152185c81b90230b5200ec49f81af163a19e41b3813f027a197491d407f80fe408c245407f84ce00e48b483f51fce156462781e7120a2f9c019929310d6434441e8184809300ec04885068073408c01c8f890bae01244fd90370072002405485af060a0c5c2cf844d131a04f409f865c8093408c024826704c600e403f80930cee02dc4c6409384ce098c01c804900fe010c01d85071fce024667a81ae80ff010c34d8697024a175c04385af0152161c01d85a9140224fc58e81af01960d9c1c98fe709f2024c55a86790d9a02fc09f8139072a190407489da8093408c7c480398bae099c01c804900fe2144395407f84ce098c01c804900fe175c7f3874080ff175c39580658faa08cc3ac40498072163c2eb80e7024601242eb806513c20a5414f406585320a5c15d40498bae03ea01cc5d7007200f437985f3007200f40ef82631f5a1b74326823900ca0fda01cc5d7204640dc024826304ce)) (q (ReplayFast.packedGroup 6 0x4ac10b805b0006154c89a82d70b3e2c8a001c05b00b20eec10b837301e6029c05f860101e2036427383a3060e4f4c001405b80b20eec10b83730276018c04c80d900b6154c05380bf09ce1804242867f101a1d948838fa705b20a8c970891280b701641dd8503226a0b5c7d286b125e6121402d809705b10266031813b01e2154c384809881e313ec02c83bb0c0244cc0784099a78a49442428059077644d416b805b01320b62079c0590776195c242865501b203cc05390fb0aa503ce1bd818281e304ac23c86710c2e13ec11740bf8256167c30082eb017e1b7405384850cae03c409586c90cfa20543b783e9212a036205fc4bb05ad029e05380f1042e04ac17f813b0b3e13bc07980d90b4e02fc1e2845307be0baa079c37f09f638aa078c373042d02fe09586c9042e1954267818b029e423440584850276018c183824f017d038607a87110ba1036e09e8078812f07bc04b40bfa1ca000a058c09503d102a611e80330485029e1bf809f849e004a03cc06703a1013e904804f00f1024e01e800c80fb239417084888027004c13740658a3e10b494f405980b200341f090371fa600ba02cc3f5206e00cc241807d00b201bc0328067096e0b5403d407d9fa640dc1f0802f002901564fa807d040203a481b84fb02ae25dc5728581036e024c23183fb0d0a0154054800b04ca21840da80f314e60acc8728146812703a481b858115ca13ec56784ef0c2e443203ec1610cda01f40a381330dde494404984e10f3202660f787248127278c27b8123159d01f603e84f90bcd01f607485810011019601981ad0c9a019c01980910ff6019409f807d05ae0a4c4ab4065806602443fd864d00ca019a048c2d500cf019c036800501032b5c695406780da0014019843d1a7d00ce040844f0066002c04f9396807f05741b04033807e00cc31d80810ab2113c910878b0632024a01fc0330c76002c0408559089e027c01f85ed22aa4cbc1e180830c32502c137886b10e614049b84033801602042ac844f007e00cc8aa92210106024404c932f00ce21ac1e1903704de0974439819503864daa04cc081089e455404192210016156404f803f039a4a4c7fc8cd5013209bc05391630dba073a053c99510e6043c97b409984c20264040844f101102660409221089e4a4c14180910016061400a40918ab21e9434a8991067d00ce040803f22a6002c0408559089e00fc041823500660f6c049886b25263fe40e686dd0c562a8c30d9135012205f413740938fb2138c17e86370a024342048ccd902ba0e2a019c2350102113c0198067063206a40b982610cdd019e099805110d500ce11a8081089e4a4c7fc87d900663f4c36e875100ce0612019c081089e4a4c11a803304c20a0c40e8184806708d4040844f252621440c28523026e1b74019408187b6024c048809f00da079c02e8c4f03be19340408fad00a2026443585e5009902060e48f891b1a07844c580cb159e0d2c04080f08127024c1308c4f0765024e1308091001600fc02e8c4f01062c0426d802e812302441308093189e1112049c091013e00fc990805d01060f5497b4091989e024404f800b007e129c7d0805d03ce077c96985b3014d02466278091087600aa048c091189e00fc02e823503be193443183db02650246627800b013e00fc036863b012200d41ed8d8d026a017411a81df10c605bc21581588123313c04f803f0952129c02e823503be119c2808d8d0c7620740b3408f8b8e0242045c1130892041a032c13f025d008609e865c802b00346824011802200344bf9037002a0f7c87d80e0802b004400a8503004214a481b8064802b00544bf89fb206e023c05f89790776022c4c2408f802200244fd9037064e130405b401592fe27ec81b82cf002a2b94581808b81b6115a02ac181000e0fea008c9fb00aa40dc058801106fe024c0459135023d022e1b180db02d2074c047829b03ae02fc04583a502720a948a6401182da040c0e0811f0a063e9405990b30d6a00441e040b1a06e05b408181ef016216fc04b85030396038208fc11f05360eec090834e823f02fc09081e0812f3ee435a8283050e211c132896880ab40dc0b6810300aa3eb478b812903e22b440a180b304ca060202ad03701fe02f40b68103158e025c272850309f62b4456f80551d6e2a743ce81ef0f7e02c48418092812f40dc4bc816d02063ee435886dd02d24bcc049809702422b4204bc38f0d8a40dc07f8ac7018202f42d28979036e025c56f8eb707f2196c0a7879d0f3e143408f87bf0c422a7426983b715b1025e358861d0d6a055c82c80970bba0f04236869c825340dc4bc812903d5050e0d2816c825340dc0b684fb0349015681b897902520e4405e80ff089a06dc0b68103158e169406081ed09f62b7c1fc86f70286053c049837f049e01540ef826a83db40dc4bc81eb9f721b74260816883d3167c004411b8bae046a0b3c5d702cd01362eb804c83c7175c1ae41e18bae16ba0ebc5d705d1074e2eb84128393175c3a041c58bae1cfa0d7c5d70e4d06a62eb86aa834f175c3d941a38bae0c120cec5d7062d066e2eb82fa8207175c08141858bae116a0bbc5d70e0905ce2eb86fc82df175c36c416d8bae1b5a0b4c5d70d3d05562eb85d482a7175c2f9414b8bae0b9a0a3c5d70389018e2eb8062828b175c10c413b8bae) (ReplayFast.packedGroup 6 0x402581b900e200f404d801501631d54266844d0539026e02c8376812f26c43aa84cd089a2c9200ac07100b200f400a407180e20164169804b000203e40bb84cd25f501c604b80b10a0601c407c804b00021d5414d832d013502c692680978096016400080f901621d540de8779053602f4266844d0a3a2c9404b8a36817b012c02c800101f202c4843875481631d5414d81b913621334226851d0b3e2694148809787be12fc243407181f2012c02c84c1147d012e0258fe700b2018c000870100e1012e02c8363009600040318071800606ec4a58755035e13342268290809701644a580030eaa0e0c1bc89230a4224ea007cfd3001e012c065812112a1012e007812500b229d40258a7300e2025c536845d07be29bc534863d15a5025e0078951009612fc5394071801e25440258a7300e212fc5364071801e016453a812508ba0f7c53784d114d1012e00791350b31003e058839d009602f402c816d001e157c87784bf0ee61ff414d809709822be403880ca8163012c05e800f016202fc23d89c3097e26f41ef851d137102fe05f8059009602f40dc800f01820bdc54a844d067a43ec06540c1817a43ec26080ca817f016405e831f001e0e7499b8373012e115c53e90fb07be032c25e8a8a8163012c0078059016202fc17b40b180b202f418f800f097e03042008a8b07be02c2060c52f001d02fe8438a94817b012c007839d065e000c09d895700b2256404dc59f037d01c6180845d08f9012e05e913500e2026c0439337009502f6038809b010e003c05e897f018502f609080ca8163115c53e40718136021c20080710c02032c0019135023a11ea038c071016214f421c83090136021c20080bd12fe11ea05ec2cb001d026e05f8071016214f421c809b019601642008601001e0c2405e837f08f613cc2cf8682817b026c06580bf00b21004300839d017a0e2c32b91330006139476d40bf80b2026c0658363001e1b4414d93db0ee61ff405f80c106fe02f432b86011fea139489940c180b20d8c02540bf801e1b441b1829b27b61dc43b2807101621b7429e8a5900960d8c1bf9095017a441c547409b86c6016489a804b08f60474001404b801e06ec14d844d009627142cf8d9d0521012e00786d105364f6c3bc844d1b3a2c92007c00f00b2012a007c0bf019e045c338839d018244d406f809b21de17f43b987fd097e042c22e8547001d03060658121022d02fe08e8116817b02fc4da89fb017a29944a780d10a72296c28e8a5d07be12fc52f40bf823a253a05ecfd300b2299c05f80bd136902fe52d80d1210e14e205eca5b01a2016436e913514ce253c065837321de18043b987fd21fa42545304071840e3f4c0008059018202fc05e807101872564843892480e3025402c8009018202fc00080bd01620e3403887790e1e11342cf80ed1389030605f809503d2004205fc059000202f40dd80b1012a012c00686cb0012017408b832900e20ea46038779083a10ac2be40bd812a034c004859f00b21002058c059141e02c43aa40ad8b72145a053c0870da60e042a2409b80960dcc092409788020dcc1f2408b8006256c14d80e680b70b6c31a405583ca08fa011c00d104900560bb800880030054000802307be43ec1424023802a029c0118107018a0554038834100f1008e00a802300b2029c056805500b603844bc405b80b2008c00a80ad00aa022c053859f0b9a1fd402d83bf10ae033202dc059004600540568055014e016c560897280b7022c02c8023002a02b402a80a70b3e17343f787fd0002062432a84e912da0cac33d80710bf601e42bf8abe80ab2b942c08add04022b143648096800300540118059014e2084000809b015a016c02a8ae515ba080406c8ac480ab022c02a859f0b9a1fbc3fe861e815b029c0a38103053215ec1df84d10199026e0458821020e03ec05e811301ca03a405681b30d8e030440b814907f21f043e187c710061c343cb879f0e4603d4075842f086e05c4114822d0d5219d43224001802a0f7c04d80bf0002080410884bf000500062268001015a27744f184bf125102fe06280c3097e03a204dc0bf282e026c2dd809501dd02fe0cb86d507e9005601e800d12fe00542d4800b0dba029c05f860300ad02fe03783f4811702fc0454015807a005202dc2bb01f627944ec805b13bd03be0068b3e81c302f407f84b3158d008e011845d167a48ea05fc44d0261015607f80e1158d008e02a8023018a030c07884bd03c1008e02a8059004602fc56c80ef097a0674078c4f7117503be01e8008817f015401e81e8804700f402c80230011015602c8055014e03bc05f859f0012046c25f806281df031425f80c2817f443c4bc40a7817e24f405384c121f6288a05fc9a3014e02fc27a8059145a13243aa83df08ba288451380d98caa03ba05fc0a71446130449e40a78eaa016451684c9014e286429089a312fe03e2053c0f9014e28b41c08086814f051c0f4875480b7016c29a404f809e368a04cc59b0321025e2e7805b90ae1fd2001c05907763f4c095859f012e026406c800304aa085c1ba812d20ce04ec02d83c4812f026406c800304aa13b404b4099800618c4001825500b20eec09584f721ee22ec10b852f05ad025e02c83ba80b716ec06b812b0d92000c12a8fad20da091c1e9848480073f4c07980590776))) (q (q (ReplayFast.packedGroup 6 0x8c008d0fb00d1000600087cb04e200dc00883410676008c1fa8e1916821b5410e90370c2e03bc07a80d9009900de00883410676008c00082710f9601ac01c922501de03dc00f80d9019a03cc03a4001800e09b400883410676008c01780bd06fe00a406c85bf0f060002008c03700221f2c138834107ea020c05986d480231f2c138834106760f3c1e680e30072159c0088031245a1b0c0fa874e802309c4071806b0022007a01bc0070046016487d806901e1006607981e0802300442818018806b10ac01a402380fa00dc005802281f3003404fc03307e901f603e8341001a2dea03ec009001a014c20e816a80df02cc037403b80f2019c01b803b00fa2a64122875a80030714000400f813e003a02ac055001d00060008c5480f7000403d407380e6003a034c27300d101ae000806a81eb000437f40f3800235b2028c051001d03c64b0800e81df09cc0e440ed882e003a075c187001d03a60e3800e81cf09cc20240e584e6057a070c2730335037e1398184814309cc05040d99dfe003a06bced7001d034e139890a81a309cc0b740cf9a12003a066c6bf001d032e680800e81930ab400740c780022852062c001018d030e668800e8183000468140bf9712003a05ec27302a502de4f4800e816b053400740b18002221a057c273232502ae979800e814709cc0a2409b84e604ea04bc27323210256000928481232bec00740858002347203ec0011a7901c60f9800e80db09ec007406584a6003a02bc251001d014e0008d108077000469f40378002343201ac00118b100b606b800e805307bc0074027800201941f7401f80020b7c6bc401b8a2622ec0cf86c28033000433a8c80800b001421286e2800b2a94000c00500360002002c005043e088400f4005803200140ec8100803b09cc5ba401b800a0764122801b006a00a4003801b0032396c013842b003900a6003801b004e153c0ec8019003e353c00e80dd0a9a00a2013c0192581007600c84ae8037081c01d801d00ae0e7400c81d90626006c164802d00fa09c400980710b86083a00ec007040e0764002801d0f1a481c39a878700760e742a48019006e0fc4576827322f6170c5ca93b9004d00de0ec80050f1a481c39a87870a9200644978009085601b45df401d80760eb401b80070076155c0ec800507ae08fc00686ad1436007201dc2070076014c02bc019000a076418986e500ae006c3c682c9237e01f4398815b0b861bb423c80850b0a19c431d861680a700ec00d81d90032014c1038f970e621bb418982c900fa170c2c2863b000a004c96d807080fb006416d8e7680e3006c7cb87310dda076400c8313005a1b942ab85c30b0a021431d8671033218540b18aa3232220ec0714053807607640028f69047d00ee01d805280db00640ec93b9125d00ee003803703b2001411f826d007634640f9827d03aa0cea01dc0370592001400c8bc1040e00140ec8bbb240e1cc4376801900760d1431d8d4d0326161470085c31d0900ee00c803b027a04ea01dc00918fe10b4702403780321bc2013c019000a4b0a00fc019000a306200ecaa30c29006e00282db00ed006600c800503b2009c00c801f00a600dc00e801b00fd007604a9097003a012a01bc03b0033007c029800503b2091411f8ba3003201b401b809680330064038406d83b20014122823f1ed2007c0ec8005048a2e8c11f8037875a0eac1bc827e803700dc003801b0095007e00f803700da0ce201dc1d90076012a00fc07d03b20014122823f0122025c00dd22f0036007c02982ef22c6004c04f8355265608142bb803919b5025e02980c900fe00140ec82db00ee005438384aa812301f49e64081864a170c235407d80a607640028245047e0064003807c80331bac17785ed0aae1ae400c922f0c3619242bb801b0b6a3b8a03ec05303b20014122823f16620bbc05a826d1306094c13d9219056214ac08782c10736333c04684a508dd01c62ab8337066201c49169163093e0df203ac1e10b3e02da038c9cb010e2eda036c2ef0095014e00283f4806f00140ec802790be0002002c005004e0b6c0514027800a009c01ac2db00bd009e01382d500da01e40ec858b000a2b5c036803705b64aec39a87310f0e1bb40c685c30eaa49fc11b85251b35009e56b8d2b000a0b6c7104005800a001c013403180ea005c086402783b200c40028027006a0fb402982c900e232740558e9c80e30b2401b8ad70a92481c39886ed00e2170c3aa836924fe08dc6c740719d2646a47424053801205ac2128c16806b00644009163000e260a013c6f1000a00c400383ed15ae076405780710eaa08dc4c1826d0f06009c56b806d05c20da401a8053084a3332038c2e10e75001601883c9000900c6048800715ae01c4048809703b200c42c581db0e621bb404081d90b162b5c5ca8e5b0b861d5493f82371a6d01c60388007012101c656b81d9012201f435c809b02c6185c0008089130609b46de916326e2097c198827702f601c204dc8011031025e04880071a0901f60ec898304da01f43c182370075001603682d50009015e0ec805680e31ae42f68617022221b4154838b0a064dc202bc2db0b59012e02b8000802b04f403b40019fa6012c00081b900e200f400a8097016200041b9809780220054038803d009600040dc80590eaa026c8238779012e) (ReplayFast.packedGroup 5 0x3e00c801300020054006803d066a000c70c9035003a005c01e80070d1e003c01783fb02e9006600180c4802b00340098003000203d49e581e1014600bc81b80ab156e0054003808100bd0056009800301ea003405180010aba09b403286b2801b0034019800307e900360048013060e000c000808500a6003400b848f03c2023c2cf842b03460674010898c801b010c006401380060fd4019805d01060314009826500dd004e0038012801b014c01a8008800b00ec04a814a80070004001864d0aae0734002861b0c520ff2002c0010006193424f88bb0001000e0029023000a00cc0058015001a0004043921f008e156c89a81e316de3c44001811d02090056002902300020014130921f019e003404d9135023a0382002c00101260cd4002808704e201ac02280151c320064011801b0aae02e40f1401984e2000489a80e2802b0014138806b0002021c0098093047e005401180190aae06c430d4019803e016c07b85c316620062011c07f0626155c5db40158002024c11f800504e2011403587cb0026038c00680150c92191c0188165093e164c2b6807103f2327c2878097014200941aa8118802b08fc13880130d4203dc59884a502f2032c09e809a800b00040498335002a0014020818f0037006c04a81e101e63e84371929d0816031c08480b080370214015816b0922023c0f04005802a001400380010c92005c2ab861b15461cb4049823f066a034c02a4005800e00040498015066a00144c1846e802b00041e680151c32008c00b849f0035008e003826d279649d400286dd05e50056003826d079e0004049823f002a192400b803102ca181c24f807103f2327c0728352802b0004049823f000e09b419a801506fe001459880af28120ae4252806d16a2023200ac00124ea001c0498335000a029c1e84005800a4a72000c001002a034407c8009000202140248140802b0004183801101fa00a443540118152012a000c0010046004406d809a8023008c0008015005e40dc30b8011088a033406d86f9034d005600880130002008c01d800b001e0194033807901b6000c031896f17360374054807102a2184409a4011800200ec1308023001601e406d800300c625bc06e80a903be077402880e9195e32c409a80710116170c1e18c97054a049c08a803e8003008c00880ef00460cec0008b6b0682077c0ee8011002a002c07580d90b7e00bc0bf80c30a66408c8e1401584c203bc064401180460044011803700260d0400081dd03be2dac0058033040e0cec075806500ae02b402c932f21f6035402f80770e8e02fc00a804e806f0d0400081dd16d60cec0ef82610192)) (q (ReplayFast.packedGroup 3 0x4401480048007003c00480bd000e00040068017001e168c00185590b960ff2001c001001200f400380110052003400b800f0b46000c01d826d058e009c052805724aa0302007c001000e000c008903501ce0004004803d000e003c00582450112000c0089035252600343038cd7016e035c076809100e606840d5802d032202ec251809d0131003e001809f001a0004303800719ae002401e8011000600ec136807301be07dc7f982c6801b0004003864c8013000431d8003000e027c0048d53010a014c261848f07961e04376857102d5001e0018001001a00f45bd800d001e00640098003000e1f2c05e80b500f5) (ReplayFast.packedGroup 1 0x1fa600040038011001200f4001800b048a018407380070002002401e80030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27323 : (runProg 6 (evenMask 217) (s27323,get4 s27323 0) p27323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h26 h38 h44 h76 h86 h88 h90 h100 h102 h104 h108 h112 h116 h118
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s27323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z966,Z5192,Z966,Z966⟩,⟨(R Z1919 u102 102),(R Z6793 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u26 Z2984 26),(R Z7492 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u100 Z174 100),Z4544,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1176 u88 88),Z5489,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u10 Z2143 10),(R Z6947 u88 88),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3201,Z7596,Z3201,Z3201⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4876,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1390,Z5836,Z1390,Z1390⟩,⟨(R u112 Z2386 112),Z7189,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3357,(R Z7727 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z719 u74 74),(R Z5033 u76 76),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u86 Z1535 86),Z6535,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2670 u36 36),(R Z7310 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,Z5260,Z983,Z983⟩,⟨(R u38 Z1938 38),Z6819,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z3024 63),(R Z7512 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4750 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1208 u22 22),Z5636,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2183 u108 108),Z6970,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3234 63),(R Z7632 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u26 (R u10 Z475 10) 26),Z4903,(R u26 (R u10 Z475 10) 26),(R u26 (R u10 Z475 10) 26)⟩,⟨(R u26 Z1407 26),Z5872,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2515 49),(R Z7214 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,Z7758,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z744 79),Z5058,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1627,Z6627,Z1627,Z1627⟩,⟨(R Z2775 u22 22),(R Z7351 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4026,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1020 u116 116),Z5298,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6861 u118 118),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u44 Z3087 44),(R (R Z7532 u88 88) u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4773,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1292 26),Z5727,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u44 Z2258 44),Z6997,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3261 127),(R Z7660 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4930 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6051,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2541,Z7237,Z2541,Z2541⟩,⟨Z3506,(R Z7802 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5099,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6718,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2871,(R (R Z7380 u104 104) u116 116),Z2871,Z2871⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4210,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1107 86),Z5449,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2113,Z6909,Z2113,Z2113⟩,⟨(R u127 Z3153 127),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z369,Z4827,Z369,Z369⟩,⟨(R u26 (R u10 Z1308 10) 26),Z5750,(R u26 (R u10 Z1308 10) 26),(R u26 (R u10 Z1308 10) 26)⟩,⟨(R Z2345 u111 111),(R (R Z7020 u104 104) u118 118),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7690 u104 104),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4989 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,(R Z6283 u116 116),Z1499,Z1499⟩,⟨(R u49 Z2595 49),(R Z7270 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3578,(R (R Z7849 u116 116) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u86 Z909 86),Z5145,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u100 Z1797 100),(R Z6762 u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2930 49),Z7445,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,Z5216,Z971,Z971⟩,⟨(R u38 Z1926 38),(R Z6798 u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2997,(R (R Z7499 u88 88) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u100 Z183 100),(R Z4733 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1187,Z5496,Z1187,Z1187⟩,⟨(R u44 Z2148 44),(R Z6951 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3210,(R Z7605 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4882,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨(R u26 Z1395 26),Z5841,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7201,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3376,(R Z7731 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z723 u74 74),(R Z5039 u76 76),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u86 Z1546 86),Z6555,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2700,(R (R Z7318 u88 88) u118 118),Z2700,Z2700⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3978,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z987,Z5265,Z987,Z987⟩,⟨(R u38 Z1942 38),(R Z6827 u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3045 127),(R Z7516 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,Z4756,Z247,Z247⟩,⟨Z1273,Z5652,Z1273,Z1273⟩,⟨(R (R Z2188 u74 74) u108 108),Z6974,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u63 Z3241 63),Z7639,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4910 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1411,Z5967,Z1411,Z1411⟩,⟨(R u113 Z2526 113),Z7219,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3464,(R Z7767 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z749 79),Z5067,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1631,(R (R Z6647 u104 104) u118 118),Z1631,Z1631⟩,⟨(R u63 Z2826 63),Z7356,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3691⟩⟩,⟨⟨⟨Z88,Z4045,Z88,Z88⟩,⟨(R Z1044 u22 22),Z5305,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z2034 38),(R (R Z6867 u104 104) u118 118),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3110,(R (R Z7544 u88 88) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z331 79),Z4781,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 (R u10 Z1296 10) 26),Z5732,(R u26 (R u10 Z1296 10) 26),(R u26 (R u10 Z1296 10) 26)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R Z7002 u104 104),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨(R u63 Z3266 63),Z7666,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4935 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,Z6087,Z1470,Z1470⟩,⟨(R u49 Z2545 49),(R Z7245 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,(R (R Z7815 u116 116) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5124,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,(R Z6728 u116 116),Z1712,Z1712⟩,⟨Z2880,(R Z7392 u116 116),Z2880,Z2880⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4326,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u86 Z1123 86) u88 88),Z5456,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2121,(R Z6915 u118 118),Z2121,Z2121⟩,⟨(R u127 Z3164 127),Z7568,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z374,Z4837,Z374,Z374⟩,⟨Z1363,Z5818,Z1363,Z1363⟩,⟨(R u38 Z2356 38),(R Z7031 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3318,Z7696,Z3318,Z3318⟩⟩,⟨⟨(R u10 Z682 10),(R Z5000 u76 76),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1504,(R Z6371 u88 88),Z1504,Z1504⟩,⟨(R u49 Z2610 49),(R Z7277 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3593⟩,⟨⟨Z939,Z5166,Z939,Z939⟩,⟨Z1808,Z6767,Z1808,Z1808⟩,⟨(R u113 Z2943 113),Z7453,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z975,Z5236,Z975,Z975⟩,⟨(R u38 Z1930 38),(R (R Z6804 u88 88) u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3008,(R Z7503 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z200 1),(R Z4739 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1191,Z5506,Z1191,Z1191⟩,⟨(R u44 (R u10 Z2152 10) 44),(R (R Z6956 u88 88) u116 116),(R u44 (R u10 Z2152 10) 44),(R u44 (R u10 Z2152 10) 44)⟩,⟨Z3219,(R (R Z7615 u104 104) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z447 65),Z4888,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1399,Z5851,Z1399,Z1399⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R Z7205 u88 88),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,⟨Z3399,(R Z7745 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z730 15),(R Z5044 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6567,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),(R Z7325 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3991,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z994,Z5287,Z994,Z994⟩,⟨Z1977,(R Z6836 u116 116),Z1977,Z1977⟩,⟨(R u127 Z3056 127),(R Z7521 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4762,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1282 u90 90),Z5661,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6980 u118 118),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3248 127),Z7644,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4916 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1425,(R Z6003 u104 104),Z1425,Z1425⟩,⟨(R u113 Z2530 113),(R Z7225 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R (R Z7779 u104 104) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z759 15),Z5072,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1654 u88 88),(R Z6695 u118 118),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2841 127),Z7361,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4062 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1052 86),Z5312,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2083,(R Z6879 u118 118),Z2083,Z2083⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R (R Z7550 u88 88) u104 104) u118 118),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),Z4801,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 (R u10 Z1300 10) 26),Z5737,(R u26 (R u10 Z1300 10) 26),(R u26 (R u10 Z1300 10) 26)⟩,⟨Z2319,Z7010,Z2319,Z2319⟩,⟨(R u63 Z3273 63),(R Z7672 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4955 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,Z6195,Z1480,Z1480⟩,⟨(R u49 Z2549 49),(R Z7250 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3546,(R (R Z7821 u104 104) u118 118),Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5132,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1763 u102 102),Z6751,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2884,(R Z7397 u118 118),Z2884,Z2884⟩,Z3771⟩⟩,⟨⟨⟨Z158,Z4358,Z158,Z158⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z5461,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2131,(R Z6925 u104 104),Z2131,Z2131⟩,⟨Z3177,Z7577,Z3177,Z3177⟩⟩,⟨⟨Z378,Z4848,Z378,Z378⟩,⟨Z1370,Z5823,Z1370,Z1370⟩,⟨(R u38 Z2366 38),(R Z7036 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3325,(R Z7709 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z695,(R Z5006 u76 76),Z695,Z695⟩,⟨(R u26 Z1512 26),(R Z6399 u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2635 113),(R Z7288 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3614⟩,⟨⟨Z949,Z5173,Z949,Z949⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6773,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2955 113),(R (R Z7472 u104 104) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,Z5247,Z979,Z979⟩,⟨(R u38 Z1934 38),(R Z6815 u116 116),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z3015 u90 90),(R Z7508 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4745 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,Z5605,Z1201,Z1201⟩,⟨Z2167,Z6961,Z2167,Z2167⟩,⟨(R Z3227 u118 118),(R Z7628 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z455 u74 74),Z4893,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1403,Z5856,Z1403,Z1403⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R Z7209 u88 88),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,⟨Z3418,(R (R Z7751 u104 104) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z737 15),(R Z5049 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6595 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),(R Z7341 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4006,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1010,Z5292,Z1010,Z1010⟩,⟨Z2002,(R Z6841 u104 104),Z2002,Z2002⟩,⟨(R u127 Z3063 127),(R (R Z7528 u88 88) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4767,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1287,Z5705,Z1287,Z1287⟩,⟨(R Z2241 u111 111),(R Z6989 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3253 127),Z7651,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R Z4924 u76 76),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6021 u118 118),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2536 113),Z7230,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,(R Z7796 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z764 15),Z5094,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6711 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2850 127),(R Z7370 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1059 86),Z5442,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2107,(R Z6903 u88 88),Z2107,Z2107⟩,⟨(R u63 Z3138 63),(R Z7556 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z353,Z4808,Z353,Z353⟩,⟨(R u26 (R u10 Z1304 10) 26),Z5742,(R u26 (R u10 Z1304 10) 26),(R u26 (R u10 Z1304 10) 26)⟩,⟨Z2331,Z7015,Z2331,Z2331⟩,⟨(R u127 Z3294 127),(R (R Z7685 u116 116) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4965 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,Z6211,Z1494,Z1494⟩,⟨(R u113 Z2576 113),(R Z7255 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3572,(R (R Z7831 u104 104) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z864,Z5140,Z864,Z864⟩,⟨(R Z1788 u36 36),Z6756,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z7416 u104 104),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z3794⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4458,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1154,Z5483,Z1154,Z1154⟩,⟨Z2136,(R Z6939 u104 104),Z2136,Z2136⟩,⟨Z3197,Z7587,Z3197,Z3197⟩⟩,⟨⟨(R Z400 u88 88),Z4854,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1381,Z5829,Z1381,Z1381⟩,⟨(R u112 Z2377 112),(R Z7181 u104 104),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3351,(R (R Z7716 u104 104) u118 118),Z3351,Z3351⟩⟩,⟨⟨Z712,(R Z5011 u76 76),Z712,Z712⟩,⟨(R u86 Z1528 86),(R Z6483 u116 116),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2658,(R Z7292 u118 118),Z2658,Z2658⟩,Z3618⟩,⟨⟨Z953,Z5178,Z953,Z953⟩,⟨(R u38 Z1873 38),Z6778,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2965,(R Z7488 u118 118),Z2965,Z2965⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,Z5210,Z967,Z967⟩,⟨(R Z1920 u102 102),(R Z6794 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2986,(R (R Z7494 u88 88) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u100 Z177 100),Z4630,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1177 u88 88),Z5491,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2144,(R Z6948 u88 88),Z2144,Z2144⟩,⟨Z3202,(R Z7598 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z406,Z4877,Z406,Z406⟩,⟨Z1392,Z5837,Z1392,Z1392⟩,⟨(R u112 Z2387 112),Z7192,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3359,(R Z7728 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R Z720 u74 74),(R Z5034 u76 76),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u86 Z1540 86),Z6539,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2671 u36 36),(R (R Z7313 u88 88) u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,Z5261,Z984,Z984⟩,⟨(R u38 Z1939 38),Z6821,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z3025 63),(R Z7513 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4751,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,Z5640,Z1235,Z1235⟩,⟨(R (R Z2184 u74 74) u108 108),Z6971,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u63 Z3235 63),Z7633,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u26 (R u10 Z478 10) 26),(R Z4904 u76 76),(R u26 (R u10 Z478 10) 26),(R u26 (R u10 Z478 10) 26)⟩,⟨(R u26 Z1408 26),(R Z5899 u88 88),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2522 49),Z7215,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3458,(R Z7764 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z745 79),Z5062,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1628,(R Z6631 u104 104),Z1628,Z1628⟩,⟨Z2806,Z7352,Z2806,Z2806⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5300,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6863 u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u44 Z3091 44),(R (R Z7537 u88 88) u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z318 15),Z4776,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1293 26),Z5729,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z6998 u116 116),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7663,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z618,(R Z4931 u76 76),Z618,Z618⟩,⟨Z1447,Z6063,Z1447,Z1447⟩,⟨(R u49 Z2542 49),Z7238,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3510,(R Z7806 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z792 79),Z5100,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6719,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2872,(R (R Z7381 u104 104) u118 118),Z2872,Z2872⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4242,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1108 86),Z5451,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2115,(R Z6910 u104 104),Z2115,Z2115⟩,⟨(R u127 Z3154 127),(R (R Z7565 u88 88) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z370,Z4831,Z370,Z370⟩,⟨(R u26 Z1310 26),Z5751,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2347 u111 111),(R Z7021 u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3299 127),Z7693,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z669,(R Z4991 u76 76),Z669,Z669⟩,⟨Z1500,(R Z6285 u118 118),Z1500,Z1500⟩,⟨(R u49 Z2597 49),Z7271,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,(R Z7851 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R Z914 u90 90),Z5146,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u100 Z1799 100),Z6763,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2932 49),(R Z7446 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z972,Z5219,Z972,Z972⟩,⟨(R u38 Z1927 38),(R (R Z6799 u88 88) u104 104),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z3002,(R Z7500 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u100 Z186 100),(R Z4734 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1188,Z5498,Z1188,Z1188⟩,⟨(R u44 (R u10 Z2149 10) 44),(R (R Z6952 u88 88) u104 104),(R u44 (R u10 Z2149 10) 44),(R u44 (R u10 Z2149 10) 44)⟩,⟨Z3213,Z7611,Z3213,Z3213⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4883,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u26 Z1396 26),Z5842,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7202 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3392,(R Z7732 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z726 15),(R Z5040 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1549 u90 90),(R Z6557 u116 116),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2706 49),(R Z7319 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3979,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z988,Z5266,Z988,Z988⟩,⟨(R u38 Z1943 38),Z6829,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3049 127),(R Z7518 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z249,Z4757,Z249,Z249⟩,⟨Z1274,Z5656,Z1274,Z1274⟩,⟨Z2189,(R Z6975 u104 104),Z2189,Z2189⟩,⟨(R u63 Z3242 63),(R Z7640 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4913 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,Z5971,Z1412,Z1412⟩,⟨(R u113 Z2527 113),(R Z7220 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R Z7768 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z751 79),Z5068,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1644,(R Z6651 u104 104),Z1644,Z1644⟩,⟨(R u127 Z2834 127),Z7358,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4046,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1046 u22 22),Z5306,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2040,(R Z6868 u104 104),Z2040,Z2040⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7546 u88 88) u104 104),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),Z4782,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1297 26),Z5733,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2295,(R Z7006 u116 116),Z2295,Z2295⟩,⟨(R u63 Z3268 63),(R Z7667 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4936 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1471,(R Z6095 u118 118),Z1471,Z1471⟩,⟨(R u49 Z2546 49),(R Z7246 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3525,(R Z7816 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5125,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1736 u36 36),(R Z6729 u118 118),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2881,(R Z7393 u118 118),Z2881,Z2881⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4328,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z5457,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2122,Z6916,Z2122,Z2122⟩,⟨(R u127 Z3165 127),(R Z7571 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z375,Z4838,Z375,Z375⟩,⟨Z1364,Z5820,Z1364,Z1364⟩,⟨(R u38 Z2357 38),(R Z7032 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3319,(R Z7702 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u10 Z688 10),(R Z5001 u76 76),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u26 Z1506 26),(R (R Z6375 u88 88) u104 104),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2632 113),(R Z7281 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3595⟩,⟨⟨Z940,Z5167,Z940,Z940⟩,⟨Z1817,Z6768,Z1817,Z1817⟩,⟨(R u113 Z2946 113),(R Z7461 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,Z5239,Z976,Z976⟩,⟨(R u38 Z1931 38),(R Z6805 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3012,(R Z7504 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z213 1),(R Z4740 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1192,Z5507,Z1192,Z1192⟩,⟨(R u10 Z2154 10),(R (R Z6957 u88 88) u118 118),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3222,(R (R Z7616 u104 104) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z449 65),Z4889,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,Z5852,Z1400,Z1400⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R Z7206 u88 88),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,⟨Z3412,(R Z7746 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),(R Z5045 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6571,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),Z7331,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3992,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z998,Z5289,Z998,Z998⟩,⟨Z1978,(R Z6837 u118 118),Z1978,Z1978⟩,⟨(R u127 Z3057 127),(R Z7523 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4763,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1283 u90 90),Z5662,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6981,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3249 127),(R Z7645 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4918 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1427,Z6007,Z1427,Z1427⟩,⟨(R u113 Z2531 113),Z7226,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R (R Z7780 u104 104) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z760 15),Z5089,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1655,Z6699,Z1655,Z1655⟩,⟨(R u127 Z2846 127),Z7362,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4070 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1053 86),Z5432,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2084,(R (R Z6881 u116 116) u118 118),Z2084,Z2084⟩,⟨Z3124,(R (R Z7551 u88 88) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z343 79),Z4802,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1301 26),Z5738,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2321,Z7012,Z2321,Z2321⟩,⟨(R u127 Z3291 127),Z7677,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4959 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,Z6199,Z1482,Z1482⟩,⟨(R u49 Z2550 49),Z7251,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3547,(R (R Z7827 u104 104) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5135,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,Z6752,Z1765,Z1765⟩,⟨Z2885,(R Z7403 u88 88),Z2885,Z2885⟩,Z3773⟩⟩,⟨⟨⟨Z162,Z4360,Z162,Z162⟩,⟨Z1129,Z5462,Z1129,Z1129⟩,⟨Z2133,(R Z6929 u116 116),Z2133,Z2133⟩,⟨Z3194,Z7578,Z3194,Z3194⟩⟩,⟨⟨Z379,Z4851,Z379,Z379⟩,⟨Z1371,Z5825,Z1371,Z1371⟩,⟨Z2367,(R Z7174 u88 88),Z2367,Z2367⟩,⟨Z3327,(R Z7710 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z706,(R Z5007 u76 76),Z706,Z706⟩,⟨(R u26 Z1513 26),Z6446,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2636 113),Z7289,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3615⟩,⟨⟨Z950,Z5175,Z950,Z950⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z6775,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2956 113),(R Z7477 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z5251,Z980,Z980⟩,⟨(R u38 Z1935 38),(R Z6816 u118 118),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z3016 u90 90),(R (R Z7509 u88 88) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4746 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1202,Z5606,Z1202,Z1202⟩,⟨Z2168,(R Z6964 u104 104),Z2168,Z2168⟩,⟨(R Z3228 u118 118),Z7629,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u26 (R u10 Z465 10) 26),Z4897,(R u26 (R u10 Z465 10) 26),(R u26 (R u10 Z465 10) 26)⟩,⟨Z1404,Z5860,Z1404,Z1404⟩,⟨(R u49 Z2509 49),(R Z7211 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,(R (R Z7752 u104 104) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),(R Z5054 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6599,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2750 u118 118),Z7343,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1017 u88 88),Z5295,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2015,(R Z6845 u116 116),Z2015,Z2015⟩,⟨Z3071,(R (R Z7529 u88 88) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z295 u102 102),Z4769,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1289 26),Z5706,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u44 Z2245 44),(R Z6990 u118 118),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3254 127),Z7652,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4925 u76 76),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6023 u118 118),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2537 113),(R Z7231 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R Z7797 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z766 15),Z5095,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6714,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2852 127),(R Z7375 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3730⟩⟩,⟨⟨⟨Z113,Z4147,Z113,Z113⟩,⟨Z1063,Z5443,Z1063,Z1063⟩,⟨Z2108,Z6904,Z2108,Z2108⟩,⟨(R u63 Z3140 63),(R (R Z7561 u88 88) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z359,Z4810,Z359,Z359⟩,⟨(R u26 (R u10 Z1305 10) 26),Z5744,(R u26 (R u10 Z1305 10) 26),(R u26 (R u10 Z1305 10) 26)⟩,⟨Z2340,(R Z7016 u104 104),Z2340,Z2340⟩,⟨(R u127 Z3295 127),(R Z7686 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4980 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,Z6219,Z1495,Z1495⟩,⟨(R u113 Z2577 113),Z7256,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3574,(R (R Z7832 u104 104) u118 118),Z3574,Z3574⟩⟩,⟨⟨(R Z887 u22 22),Z5141,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1789 u36 36),(R Z6757 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z7422,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3795⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4503,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1167,Z5486,Z1167,Z1167⟩,⟨(R u44 Z2138 44),(R Z6943 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3198,(R Z7590 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4856,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1382,Z5830,Z1382,Z1382⟩,⟨(R u112 Z2378 112),(R Z7185 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3352,(R Z7717 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z713,(R Z5029 u76 76),Z713,Z713⟩,⟨Z1529,Z6495,Z1529,Z1529⟩,⟨Z2665,(R Z7305 u118 118),Z2665,Z2665⟩,Z3619⟩,⟨⟨Z960,Z5185,Z960,Z960⟩,⟨Z1911,Z6782,Z1911,Z1911⟩,⟨Z2977,(R Z7489 u88 88),Z2977,Z2977⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z5211,Z969,Z969⟩,⟨(R Z1922 u102 102),(R Z6795 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2992,(R Z7497 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z179,Z4638,Z179,Z179⟩,⟨(R Z1179 u88 88),Z5492,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u10 Z2145 10),(R Z6949 u88 88),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3203,(R Z7603 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4878,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1393,Z5838,Z1393,Z1393⟩,⟨(R u112 Z2390 112),(R Z7195 u104 104),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3373,Z7729,Z3373,Z3373⟩⟩,⟨⟨Z721,(R Z5035 u76 76),Z721,Z721⟩,⟨(R u86 Z1541 86),(R Z6543 u104 104),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2672 u36 36),(R Z7316 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,Z5262,Z985,Z985⟩,⟨(R u38 Z1940 38),(R Z6822 u104 104),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z3031 63),(R Z7514 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4753,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1236 26),Z5650,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6972,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u63 Z3238 63),Z7635,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4906 u76 76),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u26 Z1409 26),Z5955,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2524 49),Z7216,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,Z7765,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),Z5065,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,(R Z6639 u104 104),Z1629,Z1629⟩,⟨(R u63 Z2814 63),Z7354,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5301,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6865 u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3093,(R (R Z7539 u88 88) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z320 15),Z4777,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 (R u10 Z1294 10) 26),Z5730,(R u26 (R u10 Z1294 10) 26),(R u26 (R u10 Z1294 10) 26)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z6999 u118 118),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨Z3264,(R Z7664 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z619 15),(R Z4932 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1468,Z6071,Z1468,Z1468⟩,⟨(R u49 Z2543 49),(R Z7241 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,(R Z7812 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5101,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6720,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2875,(R Z7382 u104 104),Z2875,Z2875⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4318,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1110 86),Z5452,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2116,Z6913,Z2116,Z2116⟩,⟨(R u127 Z3162 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z372,Z4835,Z372,Z372⟩,⟨Z1341,Z5752,Z1341,Z1341⟩,⟨Z2348,(R Z7024 u116 116),Z2348,Z2348⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7694 u116 116),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z671,(R Z4995 u76 76),Z671,Z671⟩,⟨(R u26 Z1501 26),(R Z6287 u118 118),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2598 49),(R (R Z7275 u104 104) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,(R (R Z7852 u116 116) u118 118),Z3589,Z3589⟩⟩,⟨⟨Z917,Z5147,Z917,Z917⟩,⟨(R u100 Z1800 100),Z6764,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2935,(R Z7450 u116 116),Z2935,Z2935⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,Z5220,Z973,Z973⟩,⟨(R u38 Z1928 38),(R Z6802 u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3003,(R Z7501 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R Z188 u76 76),(R Z4736 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1189,Z5500,Z1189,Z1189⟩,⟨(R u44 Z2150 44),(R Z6953 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3215,(R Z7612 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z426 1),Z4886,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1397 26),Z5844,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7203 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R Z7741 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z727 15),(R Z5041 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6559 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),Z7322,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3982,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z5267,Z989,Z989⟩,⟨(R u38 Z1944 38),(R Z6832 u104 104),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3050 127),(R (R Z7519 u88 88) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4760,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1277,Z5658,Z1277,Z1277⟩,⟨(R u44 Z2191 44),Z6978,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3244 63),(R Z7641 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4914 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,(R Z5975 u88 88),Z1413,Z1413⟩,⟨(R u113 Z2528 113),Z7223,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,(R Z7769 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z754 79),Z5070,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1645,(R Z6667 u118 118),Z1645,Z1645⟩,⟨(R u127 Z2837 127),(R Z7359 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4047,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1048 u22 22),Z5310,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u38 Z2046 38),(R Z6872 u118 118),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7548 u88 88) u104 104),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z335 79),Z4783,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 (R u10 Z1298 10) 26),Z5735,(R u26 (R u10 Z1298 10) 26),(R u26 (R u10 Z1298 10) 26)⟩,⟨Z2300,Z7008,Z2300,Z2300⟩,⟨(R u63 Z3269 63),(R (R Z7670 u104 104) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4953 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1478,Z6099,Z1478,Z1478⟩,⟨(R u49 Z2547 49),Z7247,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3536,(R Z7817 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5127,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1752 100),Z6748,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2882,(R (R Z7395 u116 116) u118 118),Z2882,Z2882⟩,Z3765⟩⟩,⟨⟨⟨Z141,Z4346,Z141,Z141⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5458,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2125,(R Z6918 u88 88),Z2125,Z2125⟩,⟨(R u127 Z3166 127),Z7574,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z376,Z4842,Z376,Z376⟩,⟨Z1366,Z5821,Z1366,Z1366⟩,⟨Z2358,(R (R Z7034 u116 116) u118 118),Z2358,Z2358⟩,⟨Z3320,(R Z7705 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u10 Z689 10),(R Z5004 u76 76),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u26 Z1507 26),(R Z6387 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2633 113),Z7282,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3596⟩,⟨⟨Z941,Z5170,Z941,Z941⟩,⟨(R u100 Z1848 100),Z6769,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2947 113),(R Z7466 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z977,Z5244,Z977,Z977⟩,⟨(R u38 Z1932 38),Z6807,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z3013 u90 90),(R (R Z7505 u88 88) u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4743 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1199,Z5508,Z1199,Z1199⟩,⟨(R u10 Z2155 10),(R Z6958 u88 88),(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨(R Z3224 u118 118),(R Z7617 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4891,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,Z5854,Z1401,Z1401⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z7207 u88 88),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3413,Z7747,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z732 15),(R Z5046 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6575 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2743 113),(R Z7336 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3998,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,Z5290,Z999,Z999⟩,⟨Z1998,Z6838,Z1998,Z1998⟩,⟨(R u127 Z3061 127),(R (R Z7524 u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4765,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1285 u90 90),Z5691,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6982,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3250 127),(R Z7649 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4919 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1429,Z6015,Z1429,Z1429⟩,⟨(R u113 Z2533 113),Z7227,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,(R Z7781 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z761 15),Z5090,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1656 u88 88),(R (R Z6703 u116 116) u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2847 127),(R Z7363 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4114 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1057 86),Z5440,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2104,(R Z6882 u116 116),Z2104,Z2104⟩,⟨(R u63 Z3127 63),(R (R Z7554 u88 88) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4806,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 (R u10 Z1302 10) 26),Z5740,(R u26 (R u10 Z1302 10) 26),(R u26 (R u10 Z1302 10) 26)⟩,⟨Z2326,(R Z7013 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3292 127),(R Z7683 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4963 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,Z6203,Z1491,Z1491⟩,⟨(R u49 Z2551 49),Z7253,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3563,(R (R Z7828 u104 104) u118 118),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5136,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1786 u36 36),Z6753,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7404 u88 88) u104 104),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3774⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4362,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1130,Z5463,Z1130,Z1130⟩,⟨Z2134,(R Z6930 u118 118),Z2134,Z2134⟩,⟨Z3195,(R Z7585 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z380,Z4852,Z380,Z380⟩,⟨Z1375,Z5826,Z1375,Z1375⟩,⟨(R u38 Z2368 38),Z7176,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3328,Z7711,Z3328,Z3328⟩⟩,⟨⟨Z707,(R Z5009 u76 76),Z707,Z707⟩,⟨Z1516,Z6451,Z1516,Z1516⟩,⟨(R Z2645 u116 116),(R (R Z7290 u116 116) u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3616⟩,⟨⟨Z951,Z5176,Z951,Z951⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z6776 u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2958 113),(R Z7484 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,Z5255,Z981,Z981⟩,⟨(R u38 Z1936 38),Z6817,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z3017 u90 90),(R (R Z7510 u88 88) u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4748 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1204 u22 22),Z5607,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2170,(R Z6968 u116 116),Z2170,Z2170⟩,⟨(R Z3229 u118 118),(R (R Z7630 u116 116) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u26 (R u10 Z471 10) 26),Z4901,(R u26 (R u10 Z471 10) 26),(R u26 (R u10 Z471 10) 26)⟩,⟨(R u26 Z1405 26),Z5861,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2511 49),(R (R Z7212 u88 88) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,(R Z7753 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),(R Z5055 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1606,(R Z6603 u104 104),Z1606,Z1606⟩,⟨Z2755,(R Z7346 u104 104),Z2755,Z2755⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4022,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5296,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2016,(R Z6846 u118 118),Z2016,Z2016⟩,⟨(R u44 Z3085 44),(R Z7530 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z300,Z4771,Z300,Z300⟩,⟨(R u26 Z1290 26),Z5707,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u44 Z2246 44),Z6993,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3257 127),(R Z7653 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4926 u76 76),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6027,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2538 113),(R Z7235 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3501,(R (R Z7800 u104 104) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z786 79),Z5096,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6715,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2855,(R Z7377 u104 104),Z2855,Z2855⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4194,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1064,Z5446,Z1064,Z1064⟩,⟨Z2110,Z6905,Z2110,Z2110⟩,⟨(R u127 Z3151 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z365,Z4811,Z365,Z365⟩,⟨(R u26 Z1306 26),Z5745,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2343 u111 111),(R Z7018 u104 104),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7687 u118 118),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4984 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,(R Z6223 u116 116),Z1496,Z1496⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z7265 u104 104),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3575,Z7839,Z3575,Z3575⟩⟩,⟨⟨(R u86 Z902 86),Z5142,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1791,Z6760,Z1791,Z1791⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118),(R Z7441 u116 116),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118)⟩,Z3797⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4542,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1168,Z5487,Z1168,Z1168⟩,⟨(R u44 Z2139 44),(R Z6944 u118 118),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3199,(R Z7594 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4857,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1388,Z5831,Z1388,Z1388⟩,⟨Z2381,(R Z7186 u118 118),Z2381,Z2381⟩,⟨Z3353,(R Z7721 u118 118),Z3353,Z3353⟩⟩,⟨⟨Z717,(R Z5030 u76 76),Z717,Z717⟩,⟨Z1530,(R Z6507 u104 104),Z1530,Z1530⟩,⟨(R Z2668 u36 36),(R Z7308 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3620⟩,⟨⟨Z964,Z5190,Z964,Z964⟩,⟨Z1913,(R Z6786 u104 104),Z1913,Z1913⟩,⟨(R u26 Z2978 26),(R Z7490 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3864,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z5215,Z970,Z970⟩,⟨(R u38 Z1925 38),(R Z6796 u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2994,(R (R Z7498 u88 88) u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u100 Z180 100),Z4682,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1180 u88 88),Z5493,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u10 Z2146 10),(R Z6950 u88 88),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3209,Z7604,Z3209,Z3209⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4881,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1394,Z5840,Z1394,Z1394⟩,⟨(R Z2399 u102 102),(R Z7200 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3375,(R (R Z7730 u116 116) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R Z722 u74 74),(R Z5036 u76 76),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1542,Z6547,Z1542,Z1542⟩,⟨(R Z2673 u36 36),(R (R Z7317 u88 88) u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3639⟩⟩,⟨⟨⟨Z35,(R Z3974 u76 76),Z35,Z35⟩,⟨Z986,Z5263,Z986,Z986⟩,⟨(R u38 Z1941 38),(R Z6826 u116 116),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z3037 63),(R (R Z7515 u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z244,Z4755,Z244,Z244⟩,⟨(R u26 Z1239 26),Z5651,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R (R Z2186 u74 74) u108 108),Z6973,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u63 Z3239 63),(R Z7636 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z512,(R Z4909 u76 76),Z512,Z512⟩,⟨(R u26 Z1410 26),Z5963,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2525 113),Z7217,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,(R (R Z7766 u116 116) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z748 79),Z5066,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1630,(R (R Z6643 u104 104) u116 116),Z1630,Z1630⟩,⟨(R u63 Z2815 63),(R Z7355 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5302,Z1023,Z1023⟩,⟨(R u38 Z2033 38),(R (R Z6866 u104 104) u116 116),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3101,(R Z7542 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z328 79),Z4778,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1295 26),Z5731,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z7000,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3265 63),(R Z7665 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4934 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1469,(R Z6075 u104 104),Z1469,Z1469⟩,⟨(R u49 Z2544 49),Z7244,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3519,(R Z7813 u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5120,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6724 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2878,(R Z7386 u118 118),Z2878,Z2878⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4322,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1119 86),Z5453,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2119,(R Z6914 u116 116),Z2119,Z2119⟩,⟨(R u127 Z3163 127),Z7567,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z373,Z4836,Z373,Z373⟩,⟨Z1343,Z5817,Z1343,Z1343⟩,⟨Z2354,(R Z7025 u118 118),Z2354,Z2354⟩,⟨Z3317,(R Z7695 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u10 Z676 10),(R Z4999 u76 76),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1503,(R Z6354 u88 88),Z1503,Z1503⟩,⟨(R u49 Z2609 49),(R (R Z7276 u104 104) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3591⟩,⟨⟨Z938,Z5165,Z938,Z938⟩,⟨(R u100 Z1801 100),(R Z6765 u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2940 113),(R Z7451 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z974,Z5221,Z974,Z974⟩,⟨(R u38 Z1929 38),(R (R Z6803 u88 88) u116 116),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3005,(R Z7502 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z194,(R Z4738 u76 76),Z194,Z194⟩,⟨Z1190,Z5502,Z1190,Z1190⟩,⟨(R u44 (R u10 Z2151 10) 44),(R Z6955 u88 88),(R u44 (R u10 Z2151 10) 44),(R u44 (R u10 Z2151 10) 44)⟩,⟨Z3216,(R Z7614 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z446 65),Z4887,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1398 26),Z5850,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u112 Z2496 112),(R Z7204 u88 88),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3397,Z7744,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z728 15),(R Z5042 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6563 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),Z7323,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,Z5285,Z990,Z990⟩,⟨(R u38 Z1948 38),Z6835,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z3051 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4761,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1280,Z5660,Z1280,Z1280⟩,⟨Z2229,(R Z6979 u116 116),Z2229,Z2229⟩,⟨(R u63 Z3247 63),Z7642,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4915 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,Z5983,Z1414,Z1414⟩,⟨(R u113 Z2529 113),(R Z7224 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,(R Z7774 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5071,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1653 u88 88),Z6671,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2840 127),(R Z7360 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4054 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1051 86),Z5311,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z6878 u116 116),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R (R Z7549 u88 88) u104 104) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),Z4800,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1299 26),Z5736,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2318,(R Z7009 u104 104),Z2318,Z2318⟩,⟨(R u63 Z3271 63),(R (R Z7671 u104 104) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4954 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,(R Z6177 u88 88),Z1479,Z1479⟩,⟨(R u49 Z2548 49),Z7249,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3545,(R (R Z7820 u104 104) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5131,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1753 100),(R Z6750 u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2883,(R Z7396 u116 116),Z2883,Z2883⟩,Z3767⟩⟩,⟨⟨⟨Z146,Z4350,Z146,Z146⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5459,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2130,Z6922,Z2130,Z2130⟩,⟨Z3175,(R Z7576 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z377,Z4846,Z377,Z377⟩,⟨Z1369,Z5822,Z1369,Z1369⟩,⟨(R u38 Z2365 38),(R Z7035 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3324,Z7708,Z3324,Z3324⟩⟩,⟨⟨(R u10 Z690 10),(R Z5005 u76 76),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1510,(R (R Z6395 u88 88) u118 118),Z1510,Z1510⟩,⟨(R u113 Z2634 113),(R Z7287 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3613⟩,⟨⟨Z948,Z5172,Z948,Z948⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6771,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2953 113),(R (R Z7471 u104 104) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z978,Z5245,Z978,Z978⟩,⟨(R u38 Z1933 38),(R Z6811 u104 104),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z3014 u90 90),(R Z7506 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4744 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1200,Z5601,Z1200,Z1200⟩,⟨(R u10 Z2156 10),Z6959,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R Z3225 u118 118),Z7622,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4892,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,Z5855,Z1402,Z1402⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z7208 u88 88) u104 104),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3417,(R Z7750 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z734 15),(R Z5048 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6587,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),(R Z7340 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4002,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1004,Z5291,Z1004,Z1004⟩,⟨Z2001,Z6840,Z2001,Z2001⟩,⟨(R u127 Z3062 127),(R Z7527 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4766,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1286 u90 90),Z5692,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6985 u104 104),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3252 127),(R Z7650 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4922 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1438,(R Z6019 u116 116),Z1438,Z1438⟩,⟨(R u113 Z2534 113),Z7228,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R (R Z7794 u116 116) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z763 15),Z5091,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1657 u88 88),(R Z6707 u116 116),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2849 127),(R Z7368 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4116 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1058 86),Z5441,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2105,(R Z6883 u118 118),Z2105,Z2105⟩,⟨(R u63 Z3128 63),(R (R Z7555 u88 88) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4807,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1303 26),Z5741,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2329,(R Z7014 u118 118),Z2329,Z2329⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7684,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4964 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1493,(R Z6207 u104 104),Z1493,Z1493⟩,⟨(R u113 Z2575 113),(R Z7254 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3566,(R (R (R Z7830 u104 104) u116 116) u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5137,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1787 u36 36),Z6754,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118),(R (R Z7409 u88 88) u118 118),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118)⟩,Z3793⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4366,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1135,Z5481,Z1135,Z1135⟩,⟨Z2135,Z6936,Z2135,Z2135⟩,⟨Z3196,(R Z7586 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z390,Z4853,Z390,Z390⟩,⟨Z1376,Z5827,Z1376,Z1376⟩,⟨(R u112 Z2375 112),Z7178,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3345,(R (R Z7715 u104 104) u116 116),Z3345,Z3345⟩⟩,⟨⟨Z711,(R Z5010 u76 76),Z711,Z711⟩,⟨(R u26 Z1519 26),(R Z6467 u104 104),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2656,(R Z7291 u116 116),Z2656,Z2656⟩,Z3617⟩,⟨⟨Z952,Z5177,Z952,Z952⟩,⟨Z1871,(R Z6777 u118 118),Z1871,Z1871⟩,⟨Z2961,(R (R Z7486 u116 116) u118 118),Z2961,Z2961⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,Z5256,Z982,Z982⟩,⟨(R u38 Z1937 38),Z6818,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3018,(R Z7511 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),(R Z4749 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1205 u22 22),Z5629,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2179,(R Z6969 u118 118),Z2179,Z2179⟩,⟨(R u63 Z3232 63),(R Z7631 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u10 Z472 10),Z4902,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u26 Z1406 26),Z5862,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2514 49),(R (R Z7213 u88 88) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3455,Z7755,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z743 79),(R Z5056 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1617,(R Z6623 u118 118),Z1617,Z1617⟩,⟨(R u38 Z2767 38),(R Z7350 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5297,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6856 u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3086,(R Z7531 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),Z4772,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 (R u10 Z1291 10) 26),Z5725,(R u26 (R u10 Z1291 10) 26),(R u26 (R u10 Z1291 10) 26)⟩,⟨(R u44 Z2252 44),(R Z6994 u104 104),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3259 127),(R Z7658 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 (R u10 Z581 10) 44),(R Z4929 u76 76),(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨(R Z1445 u76 76),Z6035,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2540 113),(R Z7236 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,(R (R Z7801 u104 104) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z787 79),Z5097,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6717 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2860,(R Z7379 u104 104),Z2860,Z2860⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4202,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1075,Z5448,Z1075,Z1075⟩,⟨Z2112,Z6907,Z2112,Z2112⟩,⟨(R u127 Z3152 127),(R Z7563 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z366,Z4812,Z366,Z366⟩,⟨(R u26 (R u10 Z1307 10) 26),Z5746,(R u26 (R u10 Z1307 10) 26),(R u26 (R u10 Z1307 10) 26)⟩,⟨(R Z2344 u111 111),(R (R Z7019 u104 104) u116 116),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3297 127),Z7689,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4988 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,(R Z6227 u118 118),Z1497,Z1497⟩,⟨Z2594,(R Z7269 u116 116),Z2594,Z2594⟩,⟨Z3577,(R (R Z7840 u116 116) u118 118),Z3577,Z3577⟩⟩,⟨⟨(R u86 Z903 86),Z5143,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u100 Z1796 100),(R Z6761 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2920 49),(R Z7442 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩⟩,⟨⟨⟨Z173,Z4543,Z173,Z173⟩,⟨Z1174,Z5488,Z1174,Z1174⟩,⟨(R u44 (R u10 Z2140 10) 44),(R Z6946 u88 88),(R u44 (R u10 Z2140 10) 44),(R u44 (R u10 Z2140 10) 44)⟩,⟨Z3200,(R Z7595 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4858,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1389,Z5835,Z1389,Z1389⟩,⟨Z2384,(R Z7188 u88 88),Z2384,Z2384⟩,⟨Z3355,Z7722,Z3355,Z3355⟩⟩,⟨⟨(R Z718 u74 74),(R Z5031 u76 76),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u86 Z1534 86),(R Z6523 u116 116),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2669,(R Z7309 u88 88),Z2669,Z2669⟩,Z3632⟩,⟨⟨Z965,Z5191,Z965,Z965⟩,⟨(R Z1918 u102 102),(R Z6791 u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u26 Z2981 26),(R Z7491 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27323 ok27323)
