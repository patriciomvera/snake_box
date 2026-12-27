import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s37233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 801730896981262372) (lf 57349)) (node (lf 8486322021408760414342) (lf 954876376337989656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 663627) (lf 1008923970718318644) (lf 663627) (lf 663627)) (node (lf 1117024664621465768) (lf 127556167467056) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1171595) (lf 3506545) (lf 909820588183650346) (lf 1171595)) (node (lf 59927477755949) (lf 8265096193911231774748) (lf 59927477755949) (lf 59927477755949)) (node (lf 8929206034056095482002) (lf 8855446074954330406990) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 1004423676739420234) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670547) (lf 1008913530458210348) (lf 9002902918560800620594) (lf 117108525670547)) (node (lf 64324987297813) (lf 8043735271623384268840) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057755) (lf 1044909887320743944) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 9002749773083725561864) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826977) (lf 1116978477548142616) (lf 1826977) (lf 1826977)) (node (lf 8389107741) (lf 8855446056262632734764) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 105014367191076) (lf 1876131) (lf 1876131)) (node (lf 1056865) (lf 7748371182666264117268) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1335435) (lf 3359055) (lf 7674692301558441803812) (lf 1335435)) (node (lf 2751766537) (lf 1117024657037197336) (lf 2751766537) (lf 2751766537)) (node (lf 114912858300559) (lf 981884780365283382) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 990889780932476978) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 94568470102148) (lf 3383707) (lf 7674755355251759988778) (lf 94568470102148)) (node (lf 855780147877691534) (lf 7822194198753371848744) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 8855446081551400173658) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434676557187077582389300) (lf 114356457824336) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 963870385950048390) (lf 100066497314868) (lf 8560199080687033729084) (lf 963870385950048390)) (node (lf 8120623157) (lf 783720897994670124) (lf 8120623157) (lf 8120623157)) (node (lf 123709890978005) (lf 801722103908155412) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658288700) (lf 8560054936911655288840) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830169) (lf 94561490010136) (lf 6509830169) (lf 6509830169)) (node (lf 1564847) (lf 9297978763947629002798) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 1004413778718703654) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 945837291111579668) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3359067) (lf 8117513238520078680100) (lf 1351813)) (node (lf 127554691563656) (lf 774704902646890524) (lf 127554691563656) (lf 127554691563656)) (node (lf 53331750412361) (lf 9298113878533520130106) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911023) (lf 990895278490615868) (lf 16040911023) (lf 16040911023))) (node (node (lf 1712271) (lf 117660831105048) (lf 936852081955274800) (lf 1712271)) (node (lf 92484965266054652776169490) (lf 9297942731852075089960) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 118211661586583) (lf 134153237332063) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980628) (lf 120953527591004) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14698373275) (lf 136350381572148) (lf 9002920943954426413126) (lf 14698373275)) (node (lf 11511308763640348606488) (lf 1080958476085526572) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 1826911) (lf 1004423673115541524) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 7453331357280361742344) (lf 1056891) (lf 1056891))) (node (node (lf 88255274378863047984037892) (lf 981880382318559256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504451858438) (lf 9298167915131978907694) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040927463) (lf 860285396771553322) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 846758101054357524) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 9002812839971183280166) (lf 13356032135)) (node (lf 129205167055019) (lf 981870486713958428) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470404365078758055954) (lf 1008926169741606984) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 141303419314385) (lf 1004418178912763974) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161207443) (lf 1080971124227833896) (lf 945870276460675120) (lf 14161207443)) (node (lf 7852171315) (lf 9150404808059149271080) (lf 7852171315) (lf 7852171315)) (node (lf 104576584825608357357895706) (lf 860290892048072712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9150697582724241866934) (lf 6936642379230459625480) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14832378013) (lf 981901277938794580) (lf 8560235117180634153034) (lf 14832378013)) (node (lf 9224227824150620029098) (lf 1116987273641525292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821469) (lf 1004406082002976804) (lf 17248821469) (lf 17248821469)) (node (lf 2056383) (lf 7748569334452799012872) (lf 2056383) (lf 2056383))) (node (node (lf 56628540203047) (lf 100060390408216) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416009) (lf 1135009369000722484) (lf 5436416009) (lf 5436416009)) (node (lf 108807751488355205487820840) (lf 105015306240048) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244337) (lf 9003001981259928535060) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 936838887815643172) (lf 155659)) (node (lf 2751782949) (lf 981901273039798296) (lf 2751782949) (lf 2751782949)) (node (lf 7315628107) (lf 1080983764853276724) (lf 7315628107) (lf 7315628107)) (node (lf 7315742763) (lf 134153237332016) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3309941) (lf 93465736511530) (lf 11476787339)) (node (lf 11611234469) (lf 8265123215508996046876) (lf 11611234469) (lf 11611234469)) (node (lf 7852433491) (lf 8855401042256591503444) (lf 7852433491) (lf 7852433491)) (node (lf 16577880243) (lf 111063493083210) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558702747794) (lf 1135001675037114412) (lf 8117504239017405317170) (lf 116558702747794)) (node (lf 100617327796375) (lf 9298113868637915480104) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369947) (lf 1098983321566609416) (lf 8389369947) (lf 8389369947)) (node (lf 16846315739) (lf 7453232278088559411208) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826971) (lf 92362466721816) (lf 1826971) (lf 1826971)) (node (lf 103916399599773) (lf 819750793317351470) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892515) (lf 1098968476817285156) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 747678905225494548) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7674737337554715590692) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 756690502795198492) (lf 7046832169) (lf 7046832169)) (node (lf 131405532717255) (lf 8265069186607118663734) (lf 131405532717255) (lf 131405532717255)) (node (lf 110016824881924623630630956) (lf 122607492759602) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301723143) (lf 94568939094040) (lf 909820590465564714) (lf 5301723143)) (node (lf 8781505959233624260750) (lf 8855211866882985787432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206549) (lf 9298239996915272777818) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676557187076642734132) (lf 990907379560972370) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1946378259) (lf 13086818356) (lf 8560226102284798001212) (lf 1946378259)) (node (lf 3691323417) (lf 8264925065921484406828) (lf 3691323417) (lf 3691323417)) (node (lf 121510733455517) (lf 891794096455729172) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067245757) (lf 891787497708060680) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1843361) (lf 927836086473162776) (lf 1843361) (lf 1843361)) (node (lf 1441222253529661472) (lf 981880382318772270) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7852564517) (lf 945847187588923430) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 1098959680723877908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 1044925280752042020) (lf 2617319431)) (node (lf 58827831877675) (lf 9297933718055750565916) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965257) (lf 963883575726948424) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946225) (lf 103361341546556) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1712289) (lf 136350381572120) (lf 1098981670956531760) (lf 1712289)) (node (lf 102816619585683) (lf 927833887449972776) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711950551) (lf 860277697908342792) (lf 16711950551) (lf 16711950551)) (node (lf 7986798679) (lf 1099000919389798492) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477269) (lf 1116992774085738550) (lf 936857581392625734) (lf 33537319477269)) (node (lf 11585104750433446281242) (lf 7822239236948668891180) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 778319) (lf 81371108990996) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 846751503984590856) (lf 1007727) (lf 1007727))) (node (node (lf 125905692598437) (lf 1135002771930857496) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575865442498) (lf 954863182198259764) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 1004411579963850794) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 9002902902068126203924) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061028098481635332) (lf 3309929) (lf 846767996659007526) (lf 9740061028098481635332)) (node (lf 8633859947400709554314) (lf 1134992876326256668) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410953392339) (lf 1117024657037197384) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541456) (lf 1044943978019749958) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7748434236364146507923) (lf 107213926858796) (lf 1098992666072973360) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 927833887450136616) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 909832137216704520) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 8559955857719852957704) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14832607389) (lf 1135026965952036954) (lf 945870278205522000) (lf 14832607389)) (node (lf 1548349) (lf 8855364991469339918380) (lf 1548349) (lf 1548349)) (node (lf 9445746397716005126304) (lf 909832139095752740) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1958111) (lf 9002947931467330224136) (lf 1958111) (lf 1958111))) (node (node (lf 88859811120682653817520134) (lf 1080963973643681816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 123151745351732) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205353373736) (lf 122608834625584) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326259) (lf 747687701318516772) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1098968476816900132) (lf 1204357)) (node (lf 26940786663433) (lf 1135023662652096536) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495254456089575498) (lf 1117015860944044084) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 16846250187) (lf 1004406082942500914) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624500363) (lf 3449251) (lf 7674692304856976687146) (lf 13624500363)) (node (lf 1433647) (lf 9298167905236374257692) (lf 1433647) (lf 1433647)) (node (lf 6241820693) (lf 9298167936022699835476) (lf 6241820693) (lf 6241820693)) (node (lf 9224480056519836713138) (lf 1098989367538212938) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 878301994572759086) (lf 9003001997752602951730) (lf 1237015)) (node (lf 855784546461073558) (lf 9150593959243499175976) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725987057749) (lf 738671709124853780) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 8560036922513145774088) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564815) (lf 927833887449874456) (lf 1564815) (lf 1564815)) (node (lf 103916332482716) (lf 954858784151732270) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990851) (lf 122606686961702) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 9002758786880050085908) (lf 3162371) (lf 3162371)))) (node (node (node (lf 73733) (lf 3227987) (lf 7674755351953225105444) (lf 73733)) (node (lf 128104447402149) (lf 7600815248872875294748) (lf 128104447402149) (lf 128104447402149)) (node (lf 8191291231262545068174) (lf 8855392018564662329398) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 891816086688284732) (lf 7449731119) (lf 7449731119))) (node (node (lf 1433743) (lf 10939170840) (lf 936842188229836842) (lf 1433743)) (node (lf 7583703087) (lf 6715398561528040243240) (lf 7583703087) (lf 7583703087)) (node (lf 12618104422856248672278) (lf 9298276029010826690656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028069) (lf 115461539594322) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537361555) (lf 116561319460916) (lf 990895279363031100) (lf 10537361555)) (node (lf 434201) (lf 819749693805723692) (lf 434201) (lf 434201)) (node (lf 139103322218653) (lf 1004413777510744084) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224522429) (lf 990866690986606600) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 417827) (lf 1008900880973791256) (lf 417827) (lf 417827)) (node (lf 696393) (lf 8855364992568851546158) (lf 696393) (lf 696393)) (node (lf 16443547813) (lf 1044926379995160614) (lf 16443547813) (lf 16443547813)) (node (lf 3326229) (lf 8560090972305744085012) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 8560054953404329705510) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 8264925057125391384604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 981901273039798344) (lf 15101206735) (lf 15101206735)) (node (lf 62129454063665) (lf 909835989198389318) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 774711505823563816) (lf 1044943972181000240) (lf 3422724115)) (node (lf 837769598262853778) (lf 1080956277062271016) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354475983060) (lf 1004393985495842824) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130791) (lf 1099005865245966440) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164998020038606868) (lf 1080966176089964602) (lf 1044943972449714246) (lf 10478164998020038606868)) (node (lf 138001394393267) (lf 837764093523214380) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 860278799299035172) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 891787500258377736) (lf 2105595) (lf 2105595))) (node (node (lf 8412490009117514285188) (lf 113254932578328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489704943750) (lf 1080963973643681844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 945860936517435434) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 909808495837659156) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205152083657170950) (lf 3260781) (lf 8560226090190170095654) (lf 9740205152083657170950)) (node (lf 26941055131685) (lf 8855274910680699322396) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410819158163) (lf 8855392031758801862734) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986913395) (lf 122608834936902) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801155093) (lf 107213927022636) (lf 120953527566384) (lf 46732801155093)) (node (lf 4094074901) (lf 1080956277062434856) (lf 4094074901) (lf 4094074901)) (node (lf 138003407855771) (lf 936823495659749384) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249018101) (lf 6272631650169745866760) (lf 17249018101) (lf 17249018101))) (node (node (lf 221199) (lf 774704900767711256) (lf 1044949470007853136) (lf 221199)) (node (lf 8389107771) (lf 8265096202707324796972) (lf 8389107771) (lf 8389107771)) (node (lf 942183) (lf 1004417077119418404) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 1044909887589253128) (lf 8658067569) (lf 8658067569))) (node (node (lf 100616656707719) (lf 113254932742168) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519692063694858) (lf 1008919572671742004) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136905372803301) (lf 114355585286192) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 747687705345048612) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 8560090981101837107236) (lf 1204359)) (node (lf 57727112241161) (lf 1117012562409111576) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 1135043453861691444) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194667) (lf 936853737799548978) (lf 7584194667) (lf 7584194667))) (node (node (lf 1286277) (lf 3416479) (lf 7453376411968333201450) (lf 1286277)) (node (lf 11142328842871013425166) (lf 6715389554328785485864) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16443416787) (lf 8855419057754612645974) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867061) (lf 990906280049344592) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 963877534318641198) (lf 8560181066288524214332) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 9298275998224501112872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 860280997248581652) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 6936741458422261956616) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214830105) (lf 1080956277062172696) (lf 2214830105) (lf 2214830105)) (node (lf 1135011022429847708) (lf 1135002771930906670) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315726437) (lf 1004406082137194534) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 765693307761541140) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122437) (lf 3359063) (lf 8117504231320823922724) (lf 1122437)) (node (lf 127554691580068) (lf 8855193845887406506012) (lf 127554691580068) (lf 127554691580068)) (node (lf 1712209) (lf 9150666024534118629430) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 936853738470637628) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 13086818328) (lf 936846584397054000) (lf 11745222791)) (node (lf 11216124826914795126824) (lf 7895990182247599030312) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430134423) (lf 105015977697340) (lf 14430134423) (lf 14430134423)) (node (lf 9298276040563618513108) (lf 1099000918718709842) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12550627475) (lf 123158389325876) (lf 7748542346939895201862) (lf 12550627475)) (node (lf 335897) (lf 954857684640104492) (lf 335897) (lf 335897)) (node (lf 9298167940976811344028) (lf 945837291984273428) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345000124) (lf 7674647250169005228040) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1466531) (lf 95661001654296) (lf 1466531) (lf 1466531)) (node (lf 56630687899719) (lf 9150566940944269787182) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274535) (lf 122606687453222) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 7674692292762348781588) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 1044926379994775590) (lf 11208351879)) (node (lf 129204361732267) (lf 819740897712701468) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 1135023662652096584) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 936857580520210502) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10403094675) (lf 107213658423336) (lf 990902974870536240) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 7600878305864728363048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 74773166424072) (lf 1794139) (lf 1794139)) (node (lf 16577880247) (lf 6051198663690790535176) (lf 16577880247) (lf 16577880247))) (node (node (lf 12684861595) (lf 123158389325896) (lf 8117504252211544850506) (lf 12684861595)) (node (lf 138001260109995) (lf 927836086473392172) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 122606552743972) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 8117477194329896861704) (lf 2105535) (lf 2105535))) (node (node (lf 30239724216359) (lf 123151745187864) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 954865381221548084) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 105014769844266) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 9002947938064399990804) (lf 3359023) (lf 3359023)))) (node (node (node (lf 92368171745412) (lf 3408241) (lf 1044926380263669798) (lf 92368171745412)) (node (lf 59926403964965) (lf 1008892084880998428) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056162730178) (lf 8855401038958056620110) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896947) (lf 936859779543466058) (lf 7986896947) (lf 7986896947))) (node (node (lf 83418980840616371656237074) (lf 963864889196724268) (lf 134148204101680) (lf 83418980840616371656237074)) (node (lf 7852171285) (lf 8265069178910537269288) (lf 7852171285) (lf 7852171285)) (node (lf 9224371956933029609626) (lf 1004418174752014344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 7305649318299359805448) (lf 2056315) (lf 2056315))) (node (node (lf 1319067) (lf 85766739034136) (lf 1098999263142969436) (lf 1319067)) (node (lf 4094074909) (lf 8265105209906579554348) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 990896932388569124) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 6567779561946705330196) (lf 8658034785) (lf 8658034785))) (node (node (lf 127005338427527) (lf 123151745351704) (lf 127005338427527) (lf 127005338427527)) (node (lf 981897982089117834) (lf 1008922871206674484) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621465828) (lf 122609640030256) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408193) (lf 7453250307880231714852) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 846766893926055972) (lf 155653)) (node (lf 8486322024707295297670) (lf 981897974504865816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315529803) (lf 1080981565829988404) (lf 7315529803) (lf 7315529803)) (node (lf 1117024664621449384) (lf 12818677808) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1269899) (lf 3539313) (lf 936842186350526506) (lf 1269899)) (node (lf 59927477723173) (lf 8855392004271011168284) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 9150593980134220103758) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1044946177043005514) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 1080958479508570156) (lf 8560199075189475590194) (lf 117108525670533)) (node (lf 1499191) (lf 8265096200508301541416) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 105012488142856) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 6272640657369000624136) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269911) (lf 1134992876326060056) (lf 1269911) (lf 1269911)) (node (lf 68723570810925) (lf 9150593961442522431532) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925351) (lf 90167202013220) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 8560027921910960783380) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597579) (lf 3408207) (lf 8560136017098110894116) (lf 1597579)) (node (lf 7046766629) (lf 1135039055815114776) (lf 7046766629) (lf 7046766629)) (node (lf 131405666967751) (lf 1080963973643829302) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194605) (lf 1044940128856637490) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171471) (lf 3408255) (lf 7748542331546732412970) (lf 1171471)) (node (lf 1071961176664260774) (lf 7895981175048344272936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443482325) (lf 9150593986731289870426) (lf 16443482325) (lf 16443482325)) (node (lf 112434676557187077582258228) (lf 1098992671106433104) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1677893641) (lf 107214597963828) (lf 909830486070214716) (lf 1677893641)) (node (lf 450601) (lf 7600842279266732589100) (lf 450601) (lf 450601)) (node (lf 139103322218715) (lf 860290892853379092) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 765686710691774472) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 794657) (lf 819749693805658136) (lf 794657) (lf 794657)) (node (lf 499761) (lf 7822257252446690033710) (lf 499761) (lf 499761)) (node (lf 893029) (lf 936839988334166054) (lf 893029) (lf 893029)) (node (lf 3260681) (lf 990873288056373268) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 9002956954059747770404) (lf 11074183301)) (node (lf 1400875) (lf 7822194192156302082076) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 8855446063959214129210) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040714415) (lf 1004423675799896124) (lf 16040714415) (lf 16040714415))) (node (node (lf 14026924169) (lf 123156241842200) (lf 990895278289027120) (lf 14026924169)) (node (lf 92487031319406406334308386) (lf 819747494782468136) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798001593970114710) (lf 860268901815189512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982748884) (lf 122610311331932) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 8043618171440365453450) (lf 136352529055796) (lf 7748569368537659473990) (lf 8043618171440365453450)) (node (lf 1531963) (lf 1116987273641361452) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1044940126843371540) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 7674692286165279014920) (lf 1056887) (lf 1056887))) (node (node (lf 88255274414891845003001860) (lf 1008901980485435416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504854511622) (lf 9150666020136072118318) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16577798375) (lf 860290894329774122) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 9002857866071852417044) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3424615) (lf 7453331373773036159014) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 1008892084880834588) (lf 129205167022219) (lf 129205167022219)) (node (lf 12470512451469814947858) (lf 1080983764853276744) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1153054011731804368) (lf 990900782491205702) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013756563) (lf 783720904101576748) (lf 990906273405468720) (lf 12013756563)) (node (lf 33538661834789) (lf 9297978760649094119464) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439179) (lf 891817738707189768) (lf 121510733439179) (lf 121510733439179)) (node (lf 2039929) (lf 7305577260705321746440) (lf 2039929) (lf 2039929))) (node (node (lf 12684861589) (lf 1008922875703066708) (lf 8560280153176907939914) (lf 12684861589)) (node (lf 9224227824150620029082) (lf 1135001672419442732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304993) (lf 891817740586237988) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 8117504215927661133832) (lf 2023663) (lf 2023663))) (node (node (lf 88858040197222780681601030) (lf 954863182198259736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028745) (lf 113254932742196) (lf 7047028745) (lf 7047028745)) (node (lf 108807456308923179341512744) (lf 122607492284464) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162419) (lf 1044916484659019796) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 9518673074317735018500) (lf 3342661) (lf 990882084149395492) (lf 9518673074317735018500)) (node (lf 22542605918217) (lf 1008922871206674456) (lf 22542605918217) (lf 22542605918217)) (node (lf 761937) (lf 1117012562409111604) (lf 761937) (lf 761937)) (node (lf 7181262891) (lf 134148203995184) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3342709) (lf 7453286339975785627690) (lf 13624270987)) (node (lf 12684992683) (lf 8855419025868775440412) (lf 12684992683) (lf 12684992683)) (node (lf 5704933397) (lf 8265123246295321624660) (lf 5704933397) (lf 5704933397)) (node (lf 16846315731) (lf 111057922941002) (lf 16846315731) (lf 16846315731))) (node (node (lf 116558232961156) (lf 1135014320024813612) (lf 8560226096787239862322) (lf 116558232961156)) (node (lf 135801968418983) (lf 8265123222106065813544) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241869853) (lf 1098953083654496264) (lf 6241869853) (lf 6241869853)) (node (lf 16846315707) (lf 7674593206973476683784) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237135) (lf 819747494782369816) (lf 1237135) (lf 1237135)) (node (lf 139100906021037) (lf 837765192095268910) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990891) (lf 1099000915631702052) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 6936723450620822208532) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3539279) (lf 8560181053094384680996) (lf 1089541)) (node (lf 57727649128457) (lf 6715371533333206204444) (lf 57727649128457) (lf 57727649128457)) (node (lf 113813078204559) (lf 8855364996966898057270) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 1098983324385181746) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 107213926793240) (lf 9002920928561263624234) (lf 5301985295)) (node (lf 3288719405) (lf 9150359772062875484200) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269653364884) (lf 9298276025712291807322) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028083) (lf 990907373118521426) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3959660571) (lf 113260637044788) (lf 936852083834486844) (lf 3959660571)) (node (lf 8120623145) (lf 8855220876281263800364) (lf 8120623145) (lf 8120623145)) (node (lf 139103053766813) (lf 1004411578487455764) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067049149) (lf 909801896485978120) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 303139) (lf 954857684640038936) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1008901980485648430) (lf 1630403) (lf 1630403)) (node (lf 827429) (lf 1004418176765280294) (lf 827429) (lf 827429)) (node (lf 3195157) (lf 6936777493816350752788) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 9003056033251550101540) (lf 4764803079)) (node (lf 32438747488267) (lf 783712100559470620) (lf 32438747488267) (lf 32438747488267)) (node (lf 7584096337) (lf 1008919572671742024) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695761) (lf 122608163848252) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14027071625) (lf 136352529055768) (lf 936857579513495600) (lf 14027071625)) (node (lf 133603213631667) (lf 954855485616848936) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711950549) (lf 738665112055087112) (lf 16711950549) (lf 16711950549)) (node (lf 7986667575) (lf 127556167499880) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569877) (lf 927843788759089210) (lf 9002947965552190685254) (lf 51131384569877)) (node (lf 11585104750433446215706) (lf 8043600165833586163756) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1843423) (lf 122605479493652) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 9002857859474782650376) (lf 1007711) (lf 1007711))) (node (node (lf 125905424130181) (lf 100059182432280) (lf 125905424130181) (lf 125905424130181)) (node (lf 963883583311200390) (lf 963870381587218484) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 909832139498405930) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 7674755343157132083220) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205143286557491204) (lf 3342697) (lf 8560181054193896308774) (lf 9740205143286557491204)) (node (lf 8633913990596238000266) (lf 9297978754052024352796) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605092925651) (lf 1135039055815114824) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731804368) (lf 1044943972181205062) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1220629) (lf 819749701120606252) (lf 990907372917112880) (lf 1220629)) (node (lf 64324987412517) (lf 954855485617012776) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139035) (lf 909801897895477256) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130805) (lf 666607518889443336) (lf 16712130805) (lf 16712130805))) (node (node (lf 8117414157133615939732) (lf 1080987066810892384) (lf 8560280156475442823248) (lf 8117414157133615939732)) (node (lf 4094124085) (lf 9150512896649229615148) (lf 4094124085) (lf 4094124085)) (node (lf 843877) (lf 909817291058266148) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 9002956938666584981512) (lf 1958079) (lf 1958079))) (node (node (lf 100617059377319) (lf 1116992771199516696) (lf 100617059377319) (lf 100617059377319)) (node (lf 7181295691) (lf 131948912115764) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803303) (lf 111063492804656) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178809) (lf 6936723459416915230756) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 6936777502612443775012) (lf 1335429)) (node (lf 57727649128487) (lf 981902372551442456) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 1135030259721961524) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 891817741525762098) (lf 16846250155) (lf 16846250155))) (node (node (lf 1286283) (lf 3187075) (lf 7748479281151949111338) (lf 1286283)) (node (lf 26941189349415) (lf 9150666010240467468316) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045589) (lf 9150666041026793046100) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 945870283775557712) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 107214061240366) (lf 9003056040948131495986) (lf 5838675991)) (node (lf 1107989974220161190) (lf 9298167911833444024360) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389402717) (lf 1004392886789505044) (lf 8389402717) (lf 8389402717)) (node (lf 9298289549712696230074) (lf 747672312182259720) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826959) (lf 954855485616750616) (lf 1826959) (lf 1826959)) (node (lf 138551150198956) (lf 1008901980485484590) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990819) (lf 860285396503117862) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 765693303735009300) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3277139) (lf 8117477209723059650596) (lf 2483200005)) (node (lf 128104447402121) (lf 7822176177757792567324) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297806) (lf 9150539923744552026166) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 1004411581171810364) (lf 16175194347) (lf 16175194347))) (node (node (lf 1695887) (lf 13086654488) (lf 1044928579286925354) (lf 1695887)) (node (lf 3288703017) (lf 783718698971414568) (lf 3288703017) (lf 3288703017)) (node (lf 12618104422856248573974) (lf 9298276037806919712880) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028053) (lf 115455969452114) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537361547) (lf 117660831105076) (lf 1044938474891575356) (lf 10537361547)) (node (lf 991285) (lf 837764092583641132) (lf 991285) (lf 991285)) (node (lf 139103053717661) (lf 936830092729516052) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664395965) (lf 1044909887320358920) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351843) (lf 1080958476085461016) (lf 1351843) (lf 1351843)) (node (lf 1459221260487163908) (lf 8855392014166615818286) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 134155989721252) (lf 1044957720237375526) (lf 134155989721252) (lf 134155989721252)) (node (lf 3424537) (lf 9002812830075578630164) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 846767993437683750) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 8855220867485170778140) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16174948559) (lf 1008922871206674504) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991999184976) (lf 909835982755938374) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5570207763) (lf 783718705078321192) (lf 108858899480624) (lf 5570207763)) (node (lf 1089973376620322978) (lf 1116985074618105896) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16644751572) (lf 860280996443275272) (lf 16644751572) (lf 16644751572)) (node (lf 16712130775) (lf 134153237332076) (lf 16712130775) (lf 16712130775))) (node (node (lf 10478164998020239958036) (lf 113262784528456) (lf 9003056051943247773766) (lf 10478164998020239958036)) (node (lf 103916399583387) (lf 7822257251347178405932) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 1004393987374891044) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 9002902895471056437256) (lf 2105591) (lf 2105591))) (node (node (lf 1026913085091496068) (lf 116553870114840) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416071) (lf 1116992771199516724) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266164902) (lf 945849386612178986) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 9002920916466635718676) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205152083657170948) (lf 3309933) (lf 936839989206581286) (lf 9740205152083657170948)) (node (lf 33538393350187) (lf 9297996768450533867548) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605361377491) (lf 9150539936938691559502) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255348851) (lf 1098987173548294214) (lf 8255348851) (lf 8255348851))) (node (node (lf 46732801187861) (lf 927836092177694764) (lf 1098999263142838320) (lf 46732801187861)) (node (lf 7852236853) (lf 1116985074618269736) (lf 7852236853) (lf 7852236853)) (node (lf 9224371956933029675210) (lf 1004417075240370184) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712114409) (lf 738665108900970504) (lf 16712114409) (lf 16712114409))) (node (node (lf 778267) (lf 783712100156669976) (lf 9003056057440805912656) (lf 778267)) (node (lf 68723570860077) (lf 8855392013067104190508) (lf 68723570860077) (lf 68723570860077)) (node (lf 843811) (lf 945860936114782244) (lf 843811) (lf 843811)) (node (lf 8658067553) (lf 9003056017858387312648) (lf 8658067553) (lf 8658067553))) (node (node (lf 127005875314855) (lf 116553870278680) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 1080977167783411764) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789388457) (lf 122609505796144) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506491) (lf 765702099828031524) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 9002812838871671652388) (lf 1335431)) (node (lf 3288670245) (lf 1080987063388209176) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929432590) (lf 7822257256844736544822) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501035) (lf 936846585403932722) (lf 8389501035) (lf 8389501035))) (node (node (lf 1417349) (lf 3506557) (lf 7674737340853250474026) (lf 1417349)) (node (lf 96218744414351) (lf 6862963506918730334248) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916693) (lf 9150566962934502342742) (lf 14295916693) (lf 14295916693)) (node (lf 66528305913909) (lf 990906273606893648) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159239) (lf 981891932828155950) (lf 891816087560699964) (lf 12282159239)) (node (lf 450613) (lf 783720896652492844) (lf 450613) (lf 450613)) (node (lf 6241820701) (lf 105013292957716) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 7305676339897124077576) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270365) (lf 1116985074618007576) (lf 270365) (lf 270365)) (node (lf 138551150084252) (lf 7822239238048180518958) (lf 138551150084252) (lf 138551150084252)) (node (lf 7852597349) (lf 891803992060379174) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 801722100888240148) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 8560226089090658467876) (lf 10000343173)) (node (lf 1044928033423917192) (lf 9297915703657241051164) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465225) (lf 9298239977124063477814) (lf 5436465225) (lf 5436465225)) (node (lf 16040943823) (lf 936852082962071612) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 113262784528408) (lf 1098976173398310960) (lf 13892706439)) (node (lf 1466419) (lf 8264925063722461151272) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 115461539487826) (lf 16577650887) (lf 16577650887)) (node (lf 1135043461982863588) (lf 1044956072647655516) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14698111123) (lf 131952334995508) (lf 8117477228414757322822) (lf 14698111123)) (node (lf 991273) (lf 963864884029063212) (lf 991273) (lf 991273)) (node (lf 1135030266232520860) (lf 1004418175557320724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606779068) (lf 8560090965708674318344) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1351717) (lf 95662343831576) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854519879) (lf 9298140893534214635566) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7986798663) (lf 1098983323579875366) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 7748479269057321205780) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 91266713255974) (lf 13355835527)) (node (lf 102815948431499) (lf 837755296490618908) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033618231379) (lf 981902372551442504) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991730552880) (lf 1004417079401119814) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013707411) (lf 819747502097350696) (lf 1044946171204288560) (lf 12013707411)) (node (lf 4094074931) (lf 7822239234749645635624) (lf 4094074931) (lf 4094074931)) (node (lf 51133398278219) (lf 122604673695752) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781975) (lf 6124985639985762959368) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832345243) (lf 131952334995528) (lf 8560226109981379395658) (lf 14832345243)) (node (lf 138001260109979) (lf 954857684640268332) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095471648) (lf 860285396368900132) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 8560199052099731406856) (lf 2056439) (lf 2056439))) (node (node (lf 30239321546759) (lf 131948911951896) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535120453641) (lf 1008908577555300404) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642281) (lf 93465736896554) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506479) (lf 8117513229723985657876) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1138699) (lf 3441009) (lf 9003056034351061729318) (lf 1138699)) (node (lf 59927477723179) (lf 1080949679992668188) (lf 59927477723179) (lf 59927477723179)) (node (lf 8043744303020015894674) (lf 9150548944137946316878) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332403) (lf 1004417079669555274) (lf 8255332403) (lf 8255332403))) (node (node (lf 83418980840614172431630340) (lf 963877534184423468) (lf 7674692309255023198258) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 8855364989270316662824) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 990896930509520904) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 7674584199774221926408) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319063) (lf 954848888546885656) (lf 1319063) (lf 1319063)) (node (lf 8389107765) (lf 9150548925446248644652) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 990882084351082532) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 6936714443421567451156) (lf 1056889) (lf 1056889))) (node (node (lf 6715398561535624495238) (lf 131948912115736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053955576127045770) (lf 1080980466318344244) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579048063144) (lf 120959097602096) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473729) (lf 7674611236765148987428) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 891802890870849572) (lf 90119)) (node (lf 1384489) (lf 1008919572671741976) (lf 1384489) (lf 1384489)) (node (lf 761931) (lf 1117010363385823284) (lf 761931) (lf 761931)) (node (lf 1925227) (lf 7248535600) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 3178869) (lf 990885382684278826) (lf 1400971)) (node (lf 11068316686594672508964) (lf 9298113862040845713436) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6241820755) (lf 9298167932724164952142) (lf 6241820755) (lf 6241820755)) (node (lf 16443662515) (lf 1044946171204460618) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771907383428) (lf 1116987276527599660) (lf 9002920932959310135346) (lf 85771907383428)) (node (lf 3691405351) (lf 8855392010868080934952) (lf 3691405351) (lf 3691405351)) (node (lf 6241869909) (lf 74774039224328) (lf 6241869909) (lf 6241869909)) (node (lf 16980599003) (lf 747672308155727880) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269903) (lf 774711497837576216) (lf 1269903) (lf 1269903)) (node (lf 68723570810909) (lf 9150666019036560490540) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 122606553235492) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 738671709997269012) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3440975) (lf 846766897147379748) (lf 1335443)) (node (lf 57727112224777) (lf 1135043453861691416) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858267791) (lf 1116992771199664182) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501029) (lf 1044932977064927282) (lf 8389501029) (lf 8389501029))) (node (node (lf 3154239499) (lf 3506559) (lf 8117477213021594533930) (lf 3154239499)) (node (lf 1071961176664260750) (lf 8043555127638289121320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832803989) (lf 9298167939321234718810) (lf 14832803989) (lf 14832803989)) (node (lf 112434528969722038816768052) (lf 1098992666073096272) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10330320810210796666888) (lf 102265520603188) (lf 7748569363040101335100) (lf 10330320810210796666888)) (node (lf 450585) (lf 7822203208151649861676) (lf 450585) (lf 450585)) (node (lf 123709890977949) (lf 1004406080929234964) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792886373586534460) (lf 801715503818473480) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319069) (lf 837764092583575576) (lf 1319069) (lf 1319069)) (node (lf 401441) (lf 9297996778346138517550) (lf 401441) (lf 401441)) (node (lf 7315693605) (lf 1004417077253636134) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 1044916484390125588) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3490139) (lf 990882085223497764) (lf 1105927)) (node (lf 32438747504683) (lf 8264916049926136627228) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 9298239979323086733370) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 1044940129527726140) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1319049) (lf 123158389325848) (lf 1044938474622779440) (lf 1319049)) (node (lf 92487031301390908245950482) (lf 837761893560385576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101255893) (lf 666607518017028104) (lf 15101255893) (lf 15101255893)) (node (lf 2023543) (lf 1098999268176199772) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 138551552344116) (lf 8117504250012521594950) (lf 1286173)) (node (lf 33539064487979) (lf 1135001672419278892) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1044916484390510612) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 8117414143935113560072) (lf 1056879) (lf 1056879))) (node (node (lf 88255274414894044026257412) (lf 1080959575597105176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023109831) (lf 837769590141796404) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 891817740988891178) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 7674737328758622568468) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3178857) (lf 7674692302657953431590) (lf 1122313)) (node (lf 6862972516324592599178) (lf 1080949679992504348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12470512453668838203410) (lf 1117012562409111624) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 140753663541480) (lf 990900776048754758) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161240211) (lf 878297596391964716) (lf 1044949469739221040) (lf 14161240211)) (node (lf 33538661834773) (lf 837761894499958824) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439131) (lf 891787499385962504) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147509) (lf 7674512142180183867400) (lf 8121147509) (lf 8121147509))) (node (node (lf 14832345237) (lf 1008923975214694486) (lf 990902975944425546) (lf 14832345237)) (node (lf 9224227824150619963546) (lf 7822347323339725979692) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821457) (lf 891802892548751396) (lf 17248821457) (lf 17248821457)) (node (lf 2023647) (lf 8560226073697495678984) (lf 2023647) (lf 2023647))) (node (node (lf 88859811120685952419553314) (lf 981884780365135896) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12101532530700077023240) (lf 116553870278708) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 108807751456828358694338600) (lf 105015977410608) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195187) (lf 9003056024455457079316) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1044925280483147812) (lf 1106053)) (node (lf 57727112241189) (lf 1080980466318344216) (lf 57727112241189) (lf 57727112241189)) (node (lf 893009) (lf 1135026961187029044) (lf 893009) (lf 893009)) (node (lf 16040943819) (lf 134155384815664) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3252619) (lf 9002812842170206535722) (lf 11476885643)) (node (lf 12684992677) (lf 9298140883638609985564) (lf 12684992677) (lf 12684992677)) (node (lf 64327135158293) (lf 9150566961834990714964) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 122609103372362) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 95668450787374) (lf 9002947954557074407474) (lf 954848892909928580)) (node (lf 135801968418967) (lf 8855419032465845207080) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605853) (lf 1099000913752653832) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 7748380183268449107976) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564823) (lf 837761893560287256) (lf 1564823) (lf 1564823)) (node (lf 139100906021021) (lf 95662343880750) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 1004396186532397094) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 7748380189865518874644) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409359877) (lf 3162451) (lf 891802893421166628) (lf 1409359877)) (node (lf 7046766601) (lf 6862945485923151052828) (lf 7046766601) (lf 7046766601)) (node (lf 131405532717199) (lf 9150512902146787754038) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211023) (lf 1099000916571226162) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171595) (lf 95668450738200) (lf 8117504234619358806058) (lf 1171595)) (node (lf 62125695688749) (lf 9297933724652820332584) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 9150666047623862812768) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 1044950575089516626) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 6107144219) (lf 113262784528436) (lf 9002947960054632546364) (lf 6107144219)) (node (lf 8120623129) (lf 9150368781461153497132) (lf 8120623129) (lf 8120623129)) (node (lf 139103322218709) (lf 909832138022010900) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 936823494652854280) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 319523) (lf 963864884028997656) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1080959575597318190) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1004423674323501094) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 7305712375291212873748) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 1098968476817391652) (lf 2617368583)) (node (lf 58827831894059) (lf 6862972507520915324956) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 1080977167783411784) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 1098983325056270396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114359947870344) (lf 89620667072540) (lf 945864778902454320) (lf 114359947870344)) (node (lf 133602945163411) (lf 981877083783725096) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354475983060) (lf 1004392885984198664) (lf 136354475983060) (lf 136354475983060)) (node (lf 113038991888536552793096246) (lf 127550597431391) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 85837127663781805736280084) (lf 981886984287633466) (lf 8117513257211776352326) (lf 85837127663781805736280084)) (node (lf 103916399648939) (lf 8855256905078282829868) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 1098983322371915796) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 7674737322161552801800) (lf 974959) (lf 974959))) (node (node (lf 774711505958748292) (lf 102258474123288) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1035941177349128326) (lf 981884780365135924) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 909820589593149482) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 8117477200926966628372) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152082650513412) (lf 3178861) (lf 8560199068592405823526) (lf 9740205152082650513412)) (node (lf 8633913991695749628042) (lf 837755297430192156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211795902611) (lf 7896161339924160348238) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663492304) (lf 108864469827654) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 29139004497941) (lf 837764099630121004) (lf 115455969345584) (lf 29139004497941)) (node (lf 64324987412501) (lf 963862685005971496) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 1004413776705437704) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130793) (lf 9002677715489687502856) (lf 16712130793) (lf 16712130793))) (node (node (lf 270363) (lf 1135030264486920288) (lf 990906274479308880) (lf 270363)) (node (lf 4094124077) (lf 7896161321232462676012) (lf 4094124077) (lf 4094124077)) (node (lf 942181) (lf 936853736860024868) (lf 942181) (lf 942181)) (node (lf 1827007) (lf 8560280116893024223240) (lf 1827007) (lf 1827007))) (node (node (lf 96218610196615) (lf 1135007169977434136) (lf 96218610196615) (lf 96218610196615)) (node (lf 7181393995) (lf 136347495497780) (lf 7181393995) (lf 7181393995)) (node (lf 132506789404841) (lf 122609103093808) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277113) (lf 7674593222366639472676) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 7305712384087305895972) (lf 1597573)) (node (lf 2751782921) (lf 1008923970718318616) (lf 2751782921) (lf 2751782921)) (node (lf 44535523139655) (lf 1117024657037197364) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 1004411580500721714) (lf 15772246187) (lf 15772246187))) (node (node (lf 1417355) (lf 3219847) (lf 8560136020396645777450) (lf 1417355)) (node (lf 61026049810471) (lf 6420241649148895789096) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433429) (lf 9298239993616737894484) (lf 7852433429) (lf 7852433429)) (node (lf 66528306159701) (lf 945870277333106768) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838921751) (lf 927848737299611694) (lf 1098976173398786098) (lf 5838921751)) (node (lf 1107989974220161174) (lf 9150666016837537234984) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321693) (lf 860278798225293332) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 9002758780282980319240) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627507527822) (lf 963862685005709336) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 138551150198940) (lf 1080959575597154350) (lf 138551150198940) (lf 138551150198940)) (node (lf 8929278100447367282850) (lf 1004400584578973734) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 6936741465019331723284) (lf 3219847) (lf 3219847)))) (node (node (node (lf 172037) (lf 3293523) (lf 8560199067492894195748) (lf 172037)) (node (lf 128104447385737) (lf 8043537106642709839900) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125265038) (lf 8265123229802647207990) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 909832140706365500) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 100066497314840) (lf 1098971775352274986) (lf 11745222795)) (node (lf 7583703085) (lf 7600842277067709333544) (lf 7583703085) (lf 7583703085)) (node (lf 14430134471) (lf 105012488036360) (lf 14430134471) (lf 14430134471)) (node (lf 136905641205973) (lf 122609640243282) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550643867) (lf 119859854393396) (lf 1098981670956924988) (lf 12550643867)) (node (lf 3557105689) (lf 94562832252972) (lf 3557105689) (lf 3557105689)) (node (lf 1135030266232520916) (lf 1004417076045676564) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153060609606975708) (lf 74774038839304) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1368227) (lf 1116987273641295896) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 105014501408806) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 7305757411287486660628) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 891803990382477350) (lf 11208302727)) (node (lf 102816082665643) (lf 9150368772665060474908) (lf 102816082665643) (lf 102816082665643)) (node (lf 16175079633) (lf 1080980466318344264) (lf 16175079633) (lf 16175079633)) (node (lf 111225898279995991999184944) (lf 1004413780866187334) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5570453523) (lf 878297596123529256) (lf 1098987168514752560) (lf 5570453523)) (node (lf 1089971177395601554) (lf 1134999473396023336) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16644833494) (lf 765686709819359240) (lf 16644833494) (lf 16644833494)) (node (lf 16712130743) (lf 134148204101727) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361557) (lf 116559171977288) (lf 1098987168515063878) (lf 10537361557)) (node (lf 138001394393259) (lf 9150422824656682041388) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695248) (lf 860280998322323492) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105583) (lf 7674755336560062316552) (lf 2105583) (lf 2105583))) (node (node (lf 1026915284114751620) (lf 117653515960344) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028807) (lf 1135007169977434164) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 990896932791222314) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 8560226080294565445652) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11342520455) (lf 3285391) (lf 9002956955159259398182) (lf 11342520455)) (node (lf 59926672416811) (lf 954848888547246108) (lf 59926672416811) (lf 59926672416811)) (node (lf 120410953375891) (lf 8043744299713359953998) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 1098987168514957382) (lf 7852679251) (lf 7852679251))) (node (node (lf 83417800140907063963435012) (lf 927848737165393964) (lf 127550597431344) (lf 83417800140907063963435012)) (node (lf 3557072917) (lf 1134999473396187176) (lf 3557072917) (lf 3557072917)) (node (lf 8191345281055680184474) (lf 945860934235734024) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018089) (lf 6567779555349635563528) (lf 17249018089) (lf 17249018089))) (node (node (lf 188431) (lf 85765396856856) (lf 9003002015344788996178) (lf 188431)) (node (lf 68723570860061) (lf 9150539918246993887276) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 945846088077295652) (lf 942187) (lf 942187)) (node (lf 1056893) (lf 6272631656766815633428) (lf 1056893) (lf 1056893))) (node (node (lf 100617059360903) (lf 117653516124184) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 1117005965339246644) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835899561) (lf 115461539381296) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 6936741473815424745508) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 7305757420083579682852) (lf 1597575)) (node (lf 26940786647049) (lf 1117015860944044056) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858300615) (lf 9297996782744185028662) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315742765) (lf 945860937054306354) (lf 7315742765) (lf 7315742765))) (node (node (lf 1417373) (lf 3539325) (lf 8560181056392919564330) (lf 1417373)) (node (lf 131403384971431) (lf 774711499716657192) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206611) (lf 8855446079352376918102) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329169461) (lf 1044949475577888848) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 1008913530592428078) (lf 7674755365147364638780) (lf 14429642887)) (node (lf 3691421737) (lf 6715398563727063498796) (lf 3691421737) (lf 3691421737)) (node (lf 68725718556701) (lf 81370236190740) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329235005) (lf 7453250292487068925960) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6509830173) (lf 1134999473395925016) (lf 6509830173) (lf 6509830173)) (node (lf 1564859) (lf 8264961095818015064110) (lf 1564859) (lf 1564859)) (node (lf 860261) (lf 1004411579695415334) (lf 860261) (lf 860261)) (node (lf 3350935) (lf 846758097833033748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 936838889694953508) (lf 11074084997)) (node (lf 1044928033423917192) (lf 774704901304713244) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510223439) (lf 954865381221662778) (lf 6510223439) (lf 6510223439)) (node (lf 16040943791) (lf 945860937725395004) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 116561319460888) (lf 891816085010481200) (lf 13892968591)) (node (lf 32439284424723) (lf 8855220874082240544808) (lf 32439284424723) (lf 32439284424723)) (node (lf 14430036119) (lf 127556167467103) (lf 14430036119) (lf 14430036119)) (node (lf 1135043461982863572) (lf 1044956066809110620) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12550627467) (lf 131954482479156) (lf 8560199086184591867974) (lf 12550627467)) (node (lf 991257) (lf 981879282806980652) (lf 991257) (lf 991257)) (node (lf 1135028616763703452) (lf 990896931314827284) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1139548161054572732) (lf 9002812823478508863496) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88253503491431971867082756) (lf 927837185984806936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027664488512367419398) (lf 8855446057362144362542) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 6912794663) (lf 1099000915765919782) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 8117414150532183326740) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 1098969576328527910) (lf 11208417415)) (node (lf 129205167038635) (lf 85766739230748) (lf 129205167038635) (lf 129205167038635)) (node (lf 63228026216531) (lf 1008923970718318664) (lf 63228026216531) (lf 63228026216531)) (node (lf 111225898279994892218925104) (lf 945864786217418822) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14161191059) (lf 92369916067880) (lf 111057922768944) (lf 14161191059)) (node (lf 3557187621) (lf 8264961092519480180776) (lf 3557187621) (lf 3557187621)) (node (lf 104575551798932480008470554) (lf 860285394489851912) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577781943) (lf 666607514862911496) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805813397) (lf 138549404860488) (lf 936859780415881290) (lf 10805813397)) (node (lf 138001260044443) (lf 1008900880974020652) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450596896) (lf 1004400584444756004) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 909801898767892488) (lf 2056431) (lf 2056431))) (node (node (lf 56628540153895) (lf 136347495333912) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259986953) (lf 1080966172666970164) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 122606955888682) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522863) (lf 9002956945263654748180) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2885804043) (lf 3457393) (lf 846770192460939306) (lf 2885804043)) (node (lf 33538393350181) (lf 1134992876326420508) (lf 33538393350181) (lf 33538393350181)) (node (lf 8929188018558074372242) (lf 9298122896727891165262) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 945866978798223434) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840616371454885892) (lf 981879287706239020) (lf 846774593728774194) (lf 83418980840616371454885892)) (node (lf 64325524299813) (lf 9298086847040151207976) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810525) (lf 990866691188293640) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8560027915313891016712) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319055) (lf 1008892084880637976) (lf 1319055) (lf 1319055)) (node (lf 4094009373) (lf 8265123224305089069100) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 1044940127917113380) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 7305649324896429572116) (lf 8657969249) (lf 8657969249))) (node (node (lf 8486322024707362447522) (lf 136347495497752) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173196812426) (lf 1117009263874179124) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1080992019110461608) (lf 120952655151152) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506497) (lf 8117333094534983532580) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 909817289648767012) (lf 155655)) (node (lf 26940786663461) (lf 1080977167783411736) (lf 26940786663461) (lf 26940786663461)) (node (lf 893003) (lf 1008926169741606964) (lf 893003) (lf 893003)) (node (lf 7315742795) (lf 14966161456) (lf 7315742795) (lf 7315742795))) (node (node (lf 1663115) (lf 3277173) (lf 1044928579018031146) (lf 1663115)) (node (lf 103915460059301) (lf 8265105201110486532124) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995624981) (lf 8265105231896812109908) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 1044957722653294666) (lf 16577880275) (lf 16577880275))) (node (node (lf 954848892909928580) (lf 1116999921515298860) (lf 7748569357542543196210) (lf 954848892909928580)) (node (lf 30239992635415) (lf 9150539916047970631720) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 122604674187272) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980598971) (lf 6936723444023752441864) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564827) (lf 783718697226534936) (lf 1564827) (lf 1564827)) (node (lf 68723570745373) (lf 9298276000423524368428) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892547) (lf 1098983323445657636) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 9002749779680795328532) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3457359) (lf 9002857874867945439268) (lf 1597587)) (node (lf 3288670217) (lf 6420223628153316507676) (lf 3288670217) (lf 3288670217)) (node (lf 131405666967695) (lf 7822347328837284118582) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389500973) (lf 105015306715186) (lf 8389500973) (lf 8389500973))) (node (node (lf 5301723147) (lf 107213658325016) (lf 8560199070791429079082) (lf 5301723147)) (node (lf 1071961176664227982) (lf 8264916056523206393896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416725) (lf 9150666044325327929434) (lf 16443416725) (lf 16443416725)) (node (lf 112434676543674628493180980) (lf 1099000918584492112) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269787) (lf 107214866432052) (lf 8117504244514963456060) (lf 1269787)) (node (lf 991287) (lf 7895990184446622285868) (lf 991287) (lf 991287)) (node (lf 139103053766869) (lf 891817739512496148) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245789) (lf 846751500763267080) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15100813469) (lf 94562832187416) (lf 15100813469) (lf 15100813469)) (node (lf 1056817) (lf 954858784151896110) (lf 1056817) (lf 1056817)) (node (lf 958565) (lf 945860936248999974) (lf 958565) (lf 958565)) (node (lf 3326217) (lf 81371108605972) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 9003001990056021557284) (lf 1543577607)) (node (lf 32438613270539) (lf 9150359765465805717532) (lf 32438613270539) (lf 32438613270539)) (node (lf 6510223433) (lf 954876376337989704) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 105015977803836) (lf 1974385) (lf 1974385))) (node (node (lf 1712265) (lf 131954482479128) (lf 103361341259824) (lf 1712265)) (node (lf 92487031319405306755432466) (lf 92363808997416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711868629) (lf 1004384089891045384) (lf 16711868629) (lf 16711868629)) (node (lf 8121147479) (lf 1098999263142862940) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537051025429) (lf 981884785264377910) (lf 8560226107782356140102) (lf 33537051025429)) (node (lf 11584825526706189451290) (lf 819749695013699628) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 778327) (lf 105013293449236) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 8560136001704948105224) (lf 1056863) (lf 1056863))) (node (node (lf 95119098552453) (lf 1116988373152940056) (lf 95119098552453) (lf 95119098552453)) (node (lf 118211393151111) (lf 100060390408244) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 891806191083634730) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 8560181044298291658772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926082057) (lf 3211625) (lf 8560136018197622521894) (lf 40134926082057)) (node (lf 8633913991695816810658) (lf 1116978477548339228) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12470512453668972421138) (lf 1080987063388209224) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 132507124957392) (lf 1004423676470984774) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14161436819) (lf 94568939159596) (lf 114356457701424) (lf 14161436819)) (node (lf 64325524299827) (lf 7600896320263237877800) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 1004411577682149384) (lf 138003542139083) (lf 138003542139083)) (node (lf 8121131113) (lf 7748299118475156291592) (lf 8121131113) (lf 8121131113))) (node (node (lf 121508719730837) (lf 1008923977362178134) (lf 9003056054142271029322) (lf 121508719730837)) (node (lf 9224227823600260169882) (lf 8265069181109560524844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101206689) (lf 1004411579561197604) (lf 15101206689) (lf 15101206689)) (node (lf 2023615) (lf 936823496532164616) (lf 2023615) (lf 2023615))) (node (node (lf 88859811084653856798556166) (lf 1008906378532012056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 119852807815220) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 108864469516336) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309875) (lf 1098959680724369428) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 90167201628196) (lf 1138821)) (node (lf 3288670247) (lf 1117009263874179096) (lf 3288670247) (lf 3288670247)) (node (lf 893021) (lf 1080987063388209204) (lf 893021) (lf 893021)) (node (lf 16040943787) (lf 860290894866645042) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 3277175) (lf 7453331375972059414570) (lf 13624369291)) (node (lf 103365704237220) (lf 8855446047466539712540) (lf 103365704237220) (lf 103365704237220)) (node (lf 7852499029) (lf 8855446078252865290324) (lf 7852499029) (lf 7852499029)) (node (lf 16309182643) (lf 1098989372571549770) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558702747780) (lf 107214061076526) (lf 9002956961756329164850) (lf 116558702747780)) (node (lf 135801968320663) (lf 8855446054063609479208) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 860277698713649172) (lf 6510321749) (lf 6510321749)) (node (lf 16846250171) (lf 8117315064743311228936) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826967) (lf 92363808899096) (lf 1826967) (lf 1826967)) (node (lf 139100905906333) (lf 927837185984856110) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925283) (lf 105014500917286) (lf 1925283) (lf 1925283)) (node (lf 1157563659344281824) (lf 8560036929110215540756) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2483101701) (lf 3195219) (lf 9002902910864219226148) (lf 2483101701)) (node (lf 92919941079177) (lf 756690504137375772) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297862) (lf 8265096208204882935862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 891817742196850748) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171591) (lf 107214061027352) (lf 8560226092389193351210) (lf 1171591)) (node (lf 3288719401) (lf 783718697629237288) (lf 3288719401) (lf 3288719401)) (node (lf 12617996332616565440534) (lf 9298240000213807661152) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664576213) (lf 1044950569250971730) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6107389979) (lf 116559171977268) (lf 945859283089244220) (lf 6107389979)) (node (lf 434217) (lf 9297942734051098345516) (lf 434217) (lf 434217)) (node (lf 123709890928797) (lf 909808494965243924) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719037) (lf 945830694041813000) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 352291) (lf 981879282806915096) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 8265069182209072152622) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1044940128051331110) (lf 15638241445) (lf 15638241445)) (node (lf 3293461) (lf 7674647256766074994708) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 7453250308979743342630) (lf 4765048839)) (node (lf 90068884532267570048622626) (lf 783712101901647900) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 132506252353743) (lf 963886874261880904) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 1099000917242314812) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1204243) (lf 107212853116956) (lf 990900775847247920) (lf 1204243)) (node (lf 133603213598867) (lf 1008898681950601256) (lf 133603213598867) (lf 133603213598867)) (node (lf 15034138836) (lf 747672311309844488) (lf 15034138836) (lf 15034138836)) (node (lf 16712130803) (lf 127558314983528) (lf 16712130803) (lf 16712130803))) (node (node (lf 10478164998020239958042) (lf 1008908582051905594) (lf 990900776921169990) (lf 10478164998020239958042)) (node (lf 103916399648923) (lf 9150404810258172526636) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 1099000914557960212) (lf 1827031) (lf 1827031)) (node (lf 14093889000144529899614) (lf 8560181037701221892104) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1026915284316102818) (lf 4832264216) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1035945575395639430) (lf 1008906378532012084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 936842187357421610) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 8560199058696801173524) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869319544422404) (lf 3244397) (lf 909818391442309158) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 133605361361107) (lf 8265096221399022469198) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990771) (lf 108858899685446) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 94568939323436) (lf 1098993765584617520) (lf 46731190542357)) (node (lf 4094074917) (lf 1008898681950765096) (lf 4094074917) (lf 4094074917)) (node (lf 120410684874907) (lf 936853734980976648) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 6125057697579801018376) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778273) (lf 756690501989793816) (lf 9003002014245277368400) (lf 778273)) (node (lf 4094124061) (lf 8043735273822407524396) (lf 4094124061) (lf 4094124061)) (node (lf 876647) (lf 936838888822538276) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 990866692060708872) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 127005338443943) (lf 1135009369000722456) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979639883) (lf 138546787188788) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915945) (lf 114362027737136) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 8560036937906308562980) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 7674647265562168016932) (lf 1138823)) (node (lf 7046766631) (lf 1008926169741606936) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465414) (lf 1135039055815114804) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1126030764498567338) (lf 909832140035276850) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11611119755) (lf 3391869) (lf 846770195682263082) (lf 11611119755)) (node (lf 11142328842871013457934) (lf 774711498374479912) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14832804051) (lf 8265123247394833252438) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867093) (lf 1004418179583852624) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 954870335063883822) (lf 7674737350748855124028) (lf 12282159251)) (node (lf 1107989974220062870) (lf 9298239969427482083368) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725987057693) (lf 1004393986301149204) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084845) (lf 765686706665242632) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1318945) (lf 1008898681950502936) (lf 1318945) (lf 1318945)) (node (lf 1135011022429847708) (lf 1116988373152989230) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876069) (lf 860290894061338662) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 7453250299084138692628) (lf 3285391) (lf 3285391)))) (node (node (node (lf 303109) (lf 3342675) (lf 909817291930681380) (lf 303109)) (node (lf 92919873962120) (lf 8264898035527627112476) (lf 92919873962120) (lf 92919873962120)) (node (lf 8781650092016033906830) (lf 8855446061760190873654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 909830485197799484) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 107214597963800) (lf 846774590507466800) (lf 13892706443)) (node (lf 7583703081) (lf 7822203205952626606120) (lf 7583703081) (lf 7583703081)) (node (lf 16577650899) (lf 105015306608690) (lf 16577650899) (lf 16577650899)) (node (lf 139104664461525) (lf 1098993770618060882) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698127515) (lf 123156241842228) (lf 7674755370644922777670) (lf 14698127515)) (node (lf 8120606745) (lf 927836086473228332) (lf 8120606745) (lf 8120606745)) (node (lf 1008927827197329564) (lf 945860935041040404) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153060609606975676) (lf 1098953083654111240) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1400995) (lf 1135001672419213336) (lf 1400995) (lf 1400995)) (node (lf 47834058006599) (lf 8265123225404600696878) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 91266713640998) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 7453331363877431509012) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 936839987327270950) (lf 13355786375)) (node (lf 96218878664843) (lf 9297942725255005323292) (lf 96218878664843) (lf 96218878664843)) (node (lf 131956429430990) (lf 1117009263874179144) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225344864161882050265136) (lf 936857586962661446) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10134659219) (lf 92369915904040) (lf 936859778536783920) (lf 10134659219)) (node (lf 1089973376418857106) (lf 819747495990444072) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16644833492) (lf 105012487651336) (lf 16644833492) (lf 16644833492)) (node (lf 16577880279) (lf 134155384815724) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572230805) (lf 123156241842248) (lf 7748569370736682729546) (lf 121506572230805)) (node (lf 102816351084699) (lf 9297996777246626889772) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600452128) (lf 105014366699556) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105567) (lf 7748542312855034740744) (lf 2105567) (lf 2105567))) (node (node (lf 1368103) (lf 119852807651352) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 102259413696564) (lf 4899528713) (lf 4899528713)) (node (lf 66527500754985) (lf 1044940128319766570) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391789) (lf 936830093601931284) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11342520453) (lf 3375473) (lf 8560280133385698639910) (lf 11342520453)) (node (lf 33538124898341) (lf 963856087936204828) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092909203) (lf 8265105228598277226574) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 1099000917913403462) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980732527781374738436) (lf 954857689941966892) (lf 1099005860212703280) (lf 83418980732527781374738436)) (node (lf 7852171301) (lf 7822347321140702724136) (lf 7852171301) (lf 7852171301)) (node (lf 9224371956933029675162) (lf 945830694914506760) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 6936714436824497684488) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10551960966120767406094) (lf 837755296490422296) (lf 1044956067077619804) (lf 10551960966120767406094)) (node (lf 4094074925) (lf 9298113870836938735660) (lf 4094074925) (lf 4094074925)) (node (lf 13060808272824844976162) (lf 1004418176631062564) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8658034801) (lf 738671705970737172) (lf 8658034801) (lf 8658034801))) (node (node (lf 127005875364007) (lf 119852807815192) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212802) (lf 981901273039798324) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803241) (lf 115455096930352) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375425) (lf 7305676355290286866468) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 7453331372673524531236) (lf 1204363)) (node (lf 57727649128485) (lf 1135030259721961496) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967755) (lf 954863182198407222) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389533805) (lf 990896933328093234) (lf 8389533805) (lf 8389533805))) (node (node (lf 11611119749) (lf 3359103) (lf 891806191956049962) (lf 11611119749)) (node (lf 131403384938639) (lf 7600833269868454576168) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785941) (lf 9298167937122211463254) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676557187077582389332) (lf 1044949469739343952) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 8117477222917199183932) (lf 14429905047)) (node (lf 3691421721) (lf 6862972516317008347180) (lf 3691421721) (lf 3691421721)) (node (lf 8389369885) (lf 860285395295158292) (lf 8389369885) (lf 8389369885)) (node (lf 68726792364093) (lf 7674611221371986198536) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270361) (lf 783720896249823256) (lf 270361) (lf 270361)) (node (lf 1564855) (lf 9150404811357684154414) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 909818390569893926) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 936830091722620948) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3490135) (lf 9002947946860493013028) (lf 1220741)) (node (lf 127554691580040) (lf 6862963500321660567580) (lf 127554691580040) (lf 127554691580040)) (node (lf 7583965263) (lf 1080966172667084858) (lf 7583965263) (lf 7583965263)) (node (lf 16040911055) (lf 990896933999181884) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171593) (lf 117658683621400) (lf 909830483788398640) (lf 1171593)) (node (lf 63225878470707) (lf 9150368779262130241576) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577650839) (lf 12818677855) (lf 16577650839) (lf 16577650839)) (node (lf 1117027414004498644) (lf 120959097733212) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14698111115) (lf 136347495333923) (lf 909835983628353606) (lf 14698111115)) (node (lf 8120508441) (lf 1008900880973856812) (lf 8120508441) (lf 8120508441)) (node (lf 1135030266232471708) (lf 990873288258060308) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609204125884) (lf 7305757404690416893960) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 88255274414894044227608610) (lf 954858784151683096) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027736546106405347334) (lf 9150593962542034059310) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 108203214782563847118569510) (lf 105014769352746) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3522847) (lf 8560136008302017871892) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 8560090982201348735014) (lf 13355901063)) (node (lf 102816082649227) (lf 954848888547082268) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972429395) (lf 1135024762163740744) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 132507192074449) (lf 945864779774967878) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 1080956280485314600) (lf 1098989367538040880) (lf 12013723795)) (node (lf 3557187605) (lf 8855256902879259574312) (lf 3557187605) (lf 3557187605)) (node (lf 104576584825608357357961242) (lf 801715506838388744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577650871) (lf 6567707497755597504520) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684894365) (lf 1008919579315667022) (lf 8117513259410799607882) (lf 12684894365)) (node (lf 7010609527555859234970) (lf 1080958476085690412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305041) (lf 860290893927120932) (lf 15101305041) (lf 15101305041)) (node (lf 2056415) (lf 9002920909869565952008) (lf 2056415) (lf 2056415))) (node (node (lf 30239724199943) (lf 138546787024920) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047094345) (lf 1116994970222805044) (lf 7047094345) (lf 7047094345)) (node (lf 66527500509225) (lf 1098983323848310826) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178801) (lf 990873289130475540) (lf 3178801) (lf 3178801)))) (node (node (node (lf 5033517067) (lf 3482023) (lf 891806189405732906) (lf 5033517067)) (node (lf 59926672416805) (lf 8043735265026314502172) (lf 59926672416805) (lf 59926672416805)) (node (lf 8929206032956583854226) (lf 9150566958536455831630) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896691) (lf 990902975072010314) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840616371656237060) (lf 1008900885470511148) (lf 9002857882564526833714) (lf 83418980840616371656237060)) (node (lf 64325524299797) (lf 7896161319033439420456) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510321755) (lf 1044940126038065160) (lf 6510321755) (lf 6510321755)) (node (lf 8255135803) (lf 738665112927502344) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564833) (lf 1080949679992307736) (lf 1564833) (lf 1564833)) (node (lf 8389107757) (lf 9150566939844758159404) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 1044925280483532836) (lf 1876163) (lf 1876163)) (node (lf 1056881) (lf 7674584206371291693076) (lf 1056881) (lf 1056881))) (node (node (lf 8486285992611741450374) (lf 138546787188760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 1135023662652096564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117020816129425576) (lf 122610311200816) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522881) (lf 8560054952304818077732) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p37233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6d410041fd836a07f2101c1b5040509ae0db826a85a306e416842d583720b52240c3af090111ee1d7847a83f706d40fd43cf87560f3a261c54f09850c461cf8310862b0e7c18a42d983720b62169c1b905a50b5e0dc82d684db06dc13643d187560f421e6c3ab07990f261d583c887970eac1e543fb875a0fea1fec3ad07f911fe1d7847e89f7153427d44f78a9a13da27ac54d09e913e62a684f8a3230eb48c845698a9615a294ac3ab252949961d79264a4a306dc92852b18b6248828f4c1b923d1471e1cf91c6a4570344162922b01f94abe066805903fd1ece44887b2a55b037408652ab81620a82288c51124e94aa601a83b2a54f129c35e52a58b0a1aea951c24517bd20fe42a883ea54301640ca529f8c72199294ec1fb03fa00342bc81d2a5371a941d9880911113e4606892789f1b3e347c85299894a042294bc7af11110a7e3b7829f03294a5603085d107a14a4e05c80b500514a462a187810ab1462e09e918aa4bb49744c7832515ad497619c925c88fb0ebc23e4f8d891212547c6528f874202c48da528d836600f4933857903a14a2e09f9289815a06523ddc8010f7549d60d1927489bf04bc37f845b09bd4a1e3838360a50b09841b0455d8a861572941c5c70bfd4a0631a86330b2949fe19d833d064e262a93ec5c70bf545d67f0848b22e949ee3a9875b0e6949e601a80fb15c348d41d9447d8d1e11f24f5cae113d541d63c287369f233e442459074a4ef3ea424590ee88fb039c23e52758a861e042ac91f3075149ce1d686150b290d8e1ce83628fab1fd43ea4ae186720c9457049eb93d60c8c4cd527181ba11fa937c5cf24cd49b62a7854b09a149ae16c802904be04f41b252698eaa1cea933c055040149962a6854f08f1173e2e785cb0edd0b160d882c4a4c70ebc06e847ca4c31c1c1b151ed8f0a47b292fc3af08f9497619189e0a4b721a43d2c8490f49496618b811b00f1495e1d585c50799437e86a90df082a43a292ac1b50b8e07f21b2c39d06c9494e1ce870706c9494630a809104d50a9e1d082a683ab06cc2d881d4a49f16742f2524d8546492e320863d0b2949261f1859d0765491e8cb9247064a0cf45e95247a32e277419389caa48b010c08252439e263cd41098f70a4830e74340868506c148fe0d7807f04a548f60d9828d246d20264248808a47716c435d47af90921eba91cc04103990cfe19f86a4a46f01040ea523590161ec63fa87b0a337160c2c28712855317448cd41f98ec21d740fc82a88867152c22880b3086548ce3b886fb0c3e14243918659112e226443c523186fe0ea2917c62f0c421962916c7d30f8148ae3f187a8a453482c3c1876ea44f0eac2a8854f07a148960d49208a44701fc12847e391261f8a910c1b30086074a90fc0e7090148763d08804a43716bc0e852198052467c1668314a42f0a2490ac04103a1484e04383f8a42304dc09983f8a41f153c8d08029026206523fbc7f70fb322843ec520d909a1ede44c87b69037206c410520b8e061c042ca520981620332903d00920ae082c79652058c1a19120e8c1b303a107fe0da81fea407021c1fd519b836a466a900d0e7080e435a8ffc61107f60fdc01087090b2947f67b384071ea947ee382852b0e7547e609684e0a327154405e9192a3ef021c1fe51f58e1211bc27b51f38ffa214e42a8852a3e300fc8d68028a3df0e7438791ed8c661dba8f5c54d073a1c443b751e98d1e039c16a51e78cfe165436886bea3cb0bb424a80d101f9478e2cf81c2a3c316f402783c0a3bf07048eec06d112b1f0c3d0c8950f41476e31c8668a3b30bf414181c4a3af06ac3e0880310ca070c1d9869b0bc94756383876ea3a705a405051d18f26200a8e7c57f0af20f328e6c353032921be446886ea3970bf48e4c71b0d4d471e36f811f0629471624680d301f9470e2d4830103891ef60ce81770ab21ef4450884aa38303f48dfc7c70f5b21d43d651bd8dd21bbc3b751bb894e04228dcc6370cd146de0be817b054e1d8c18b51b58c720a9a0e7c70509ed043e2d781ce8213043c0088108a36717e48d8c6ed0dea1dba8d7c3ad235d19b68d681048ccf199c3aa866ca35f185404883faa35b036406b8194a3571f8c4498884a327190c21942a587420a9239fc5510c8610da39ec73d0ea21cfa419c1b923251f462a884328f3b1e743e848119092204240dc8a110ed2036449881a8f271e4c40647d391261f4a3cbc797106546a62db83be90cf17943cac79510cd203e2f285710d3d1f963ca880e8f9f1f3c44a87e4a34f22543e742a187420a823e6c8930f9946960d981d4a347037424d810ca343046408e8028a33f046c08b8028a33b1c1409b84f6a337018410046c380ea01dc01446bd8d8615f435e519986660c6c1978ae0a32f0ccc18d833113d546567b3840f1ec5464e06d868505a94646099813707f943ee87d82f305b6443287dd0fb05c244b28c7c1b5003a161c10141c1835607028c4c1b50b0a0b2c1015183a312460a8c6d18d05b60bbc80b518da1f60b748105183a306409c16e90fea3171d643a8825b06c9462617982db05de406a8c3c2f305de40428c2c7590ea204d41b1518385c20bdc8095181a302193c32590c4a303431c328913291970cc419988caa2ff1124225843f189545f602c805d032945ee01f810c9fe709ec14082831fe5) (ReplayFast.packedGroup 6 0x2f7c5338515068d4c76055841a868f1dfc095819b256a0da42ad91f310960ac43f78b970162491c0f582a1054e090c3b1834705760c4a93fd27f07354c6e38884faa62f11345f6527fa4fe3044985927f262e30541ca928b172e4c8495a894312822fb498e8bf50c6e02cc98d817b248e4c9c3a98668a64f0c5c18a81f105924c9604d9323812a00a298dd31b0ea6033404a86670d86491c11982c906254c8621c845317da2fd498eca671832304428b819d0ee6156c42588210c6202ac20c841b07ce0fa41db8c0b180a1c440a084fb09f211a429f531794ce306493f8c110a2e1dcc0ce92b506d2112c30f855b109a218c39186fd17be4c5c5cb825501624c7c150527f873649fc95a894312824c741ca531f83d6491a98ec78d0352115498d52ff8e164bfa98dc6690cce1d7431986350be6165404d809505164bfc3618029263302bc06652ff82720b3c1b3527fa5fe30645338369182a1dc430f927f0eaa0e6c1ca9317262a2e5a98bc62f05624c4298ac0b126270954152527f982a0e6c60c92ff14ce4c4c1ca861f035215a498a8bf501660a2c87382b124fd4c560d4839d0c3e1dc42a592b506d2250c4a0862d0fea4c4460582b1028214845cb9225016201dc0ca84d3012a4682989cc1914ce4bfc1ca861f0ee24ad41b4845117ea18b43fa8c0b0e22050498882b1172e02c412a82a106ce157c0f591e909ed4c4697592c30cb11fd630f87710a3e04b437d83e90e461fd4270530f828213e244ec7230f771eec44e52ffa57e4bfc60a530da1ce476c33482790c66099c841530b888e2fb2984c2b3013a2d0a983c05503fd4c163b985130c4e4926924855aa607171c0ff5301834e14c42b452ff8f1a4bf621c8bed087646e45fa52fb826e13e297cc5d1079d4bde096850d25eb1bec27052f3a4a22fd45cb80bd05494bc644187ff25b64b8a3fac7f511354afe2248beca5774afc32c489f8dfa227c317824510ee1f643f792bb052d1d160a0871109f11976077814c8caf19743a28656a5df144c2aa52ed833a156a975c19b25c54ba696c87fd10a61572973c36925cb067428a91f2a5c71dfc1d447d78cfe1652142c1a30f020ea43fc87d705094b860d1878107521ff442984470ab94b7e2a7846923394b7605882a4a5b7067c4ee52d98f020ea296bc03d03a54b56906814ea5a702c494251f38f020ea48f9855a8e831d042ad52d18b5a17fa967c8750cb54b3601c92cb810e0282964d20d0ab54b1e38284f8a58b18b41db841aa5871ffc44152c1807a486295fd2b70ab94af61db83e4a57705c41a552b9887211542288c1517ea1774316865aa56f214c44052b595a60ce44ee52b3856e0abc60a8b97251702c412a92858c720a9293fcb9724df190c152526b856e115460a52598c620a62926c28d24711e5e3cb8806a4931c8c917c8631099488e404879a8fab1f543df52198b5e074a028c05100a606523ccc7990f3547fe31b8434a3f3169c94d51ed8c6e19aa8f2c03d0399478e2d39010a3af039c34782d6a3971c842d08722a38706e493551b78b4e475a14fc3a1053d27ae1cf92188f7b150c3de480f8b36203a452c39f24b1228e1d0924c914306d4937489f8ee248ba44cc5a92395225e2a6928a89bf151426f489387424a12448c0312491223e38191ec911b49fc4f548878c16488a43fc54523f121f60bf91b690ab00cc8e148498356478a422c3ad23fd200601a91e4858306c416041bd835606f2127c1af049d094e0d7825284a306bc128455b8a86156a0f4c1ad03d107960d681e483cf06b40f341e3835a078a0e1c1ab038506fe0d581be838b06ac0e242c783620b1a161c1b1058513762a284dc89c3151427044198a9210620bbc80102ed1ffe40087fe8fbb20043ee47b990aa1ee2414c85510511fd642a884480171fd400547cb8fea1f2a3d3c7f50f4d1fa63fa87e88f3321243cc4835909220d243ac87f10f9209e43f8826903321fc40c45bf912216fa41ec8911079205e448881690c7226444b48439132210a40fc899103d1fc644c87f08faf22643eb485d91422172420c8a1108120e645088389043228441047ef91421fba366c8750d99218643a88868fdb21d43f6481d911a20723f0c88d0fc1216644988588f23224c3c8482d912620b23a7c8a30e9d217e452874e90bb227c3a746cd911e1b322dfc8630b7d15de42e857690b7216c2bb485990b215da3dfc8610aed1e6e42f857682ef1efc0bb400b8f36002a3ccc79900151e463c8800aa3b306ac2d091d88963151c25844af8a8e12ba259c5470965105e2a484168837152420d45598a8615622aac5430aa9155e2a18556a523068c948528d845e4a32943c39d250d073e2a681cea4d31d749345267836a499a939c1b724e549861ce9260a4e30ebc9385237836648da91cc1b3247148fe305923e83f302e40fc5211875a4842909c3ad2425487e347921ea3ef0eb48fb51cf80ae473a087c1b3021d480e1d69202a3eb15348fa51b5874246d28cec52b23390a8e1d082a283a706cc0e941cd8366073221bc551086d09960db826484d306dc1344267836e099a279c54d09e50ffe1d683fe87f30eb41fc43f7875a0fda218c551086110be2a8842e886b154421a4313873e0c4a18bc39f062d0c661cf831888f30ebc23c4367873a0d9a1b0c39d06c10d7e1ce835e8403)) (q (ReplayFast.packedGroup 6 0x2645e992a383ea49fe1648028a4d710643ee933d23f70a145a1841908aa304440f8a6711060dfc60c836d17be04d492982430f0a1e042298bf5172e18c405582970fb647ec429855a910710645f6845525c2304240fc51506fa47ca3eed3610832115460882850f02114c5fa85150ab647cc425838106de1f644108c1917be4a2c5cb80ab26664c3460582430282494a20ccc1508324d749358ad305622e5c15a932d1685106696d8c150efe4d742288bf50c5a06a42a582851286250420c8b97074202c43ee8b430c464d1c32c8c1911061e1c3ff92e306fa0db45338bdf269204d4383819506c605ac049809926a21ce23eed36108322e5c60a877f26ba11445fa8bed050a1f7456985dd2572220c3ff92e3103e0dbc60c8bdf262a095432092530c02050409e8c0b07f20fa486d47dd88324cb45cb4419a6ba11445fa8419015630543bf862d050a2d0c31193470cb23064440887710521f649514419a6ba11445fa8c150efe2fb420c87dd26c104ce09881330d851066055862d0ffa1fec4148875018e106c20c86590cb60f74204855f1e611f769ae845117ea02ac60a877f0c5a4bac40f836f18322f7c93f882b10421f7443b9358a6cf05040ca535da6ba30541588b97056a2d0c15b932d15a54d9605882851286250449f8bdf262a09543ae82a106ca07b409c9324a65b250c4a0932ca6c70264907535d9822068c60a8c1126ba299c0d2877d050a250c4a093631686188c9a38c1926ca196432b862b0c5a18bc5fa8b970aa202cc1d082a5054e2fb42ee92e115a60db40f68bdf026a1c1c12f819506c6037c04c8028a6cb069414289431282220444188530ffe156c96c84ff06da302c049809901822f7c2a68137233a1c141ce819506c6467c8f45363982a30449ae9361813a299a9afc131026600a29acd3590cb54d763be85150ab647cc428836f07020df443a8bdf18322d0c383877d050a250c4a0935f172e0e2498a82550c56196c2ea8737051e16c404d935d03a54d7e3be828512862504317865b0baa2fb42ee8ad326bb031c120823f0512494c09c932526b707c492353598baa0a640eb821715a6031c11f535786120b529aac84310454d4e09a9252a3f70a1428984ff23f630629a8d19f10654d3e098810102d54d363a9875b0e754c5e98b929ea54718c4986927f25454d2e253810aa6871e1c9a15349982a2d0c14285311832188c9a3c37f218d4d1606e849b02152f4e1918bd2a3f747ec60553438e0e1cea9a0c23125054cfe122907ca66b08c4958533387d218c420c532f8e160d8c344c6890edd4c363188296a60b010c8d252f18f2a1f0a8e5c61304d9277612a9313030a494a49fc12b06de053a40fc3810eea0ea2366c84f0ce3205c1f245778a2e1dcc2ad438984aa1d443aa8365030a4c4a1a3c75d06c90a161a392f1034a0a1421c81690ce24c2c142c347034a4bc41c48577050a19c660884118f1a15a2142c389068e069497892b506d219c45a1841118320e343c28bdf0d9a2e5c1558245261a0a12366c639016219ac99780cc882319c45a181a30f0215dc1a383690e2a4c14289862707261be437d855b026a302c42684f9103e0f9c2084671813a0d1a2bbc169068d0e2697892b5068e0da422a8c1117da0e2460c838f0aee4b822ddc1a30f0215721c4d2f108aa30440d192b506d2144c8f983890aef4cfc5a1438986d24bc422a8c110f02068c289855b109a218c1a3838917be1bf439091cb0e46186c978845518221e0442588210a86114c5fa8bed256a250c4a0893f13ba4cb41928b97015618c442e841b0ce216ec1db86cd0aed206640c8850a65f08cc8da53178ea6491c987c1eb062e062c8da52f1982a4afc60a92b51286250498792f0a5e720f425952f1868e4bcc60a83690efe4c5c1c7878716864c04311845117ea18b49785317982a1dfc1b48c190c3e4c5c978d2f10cb14c5e60a8c190c3e4bcc3168bf508a2439a979cc15068e0da4608877d262e4cbc1c6838f1686068c15a92e323e61fec27e88750c4613fc32c8c0b0c5618b43178705026e4bcc27c532f9832304460a851303464ad41b48943128247cc987c2b505624cbc5a152e7862e491a93fc707261d0d1e93f92e718221e1c1a392bf25fa30521a3d27f25ce30443c38bed03520d1c60a845526650d1e93f92e718221e1c5f681a926664b9c60883471686188c533836908a22fd431682b526231dfc98852e7a616299c1a38b43256a4cd460a92e7267f0aac5cb933d81624c7c8da5335868e2d0c15a9334a6770a84153863d04d54c3e20c83e707d2302c291930ea67304ac99bc14f0f6e21342ab5335a5ce299a994c7cb10150d1e93f83470f0a4ca460881a908aa4cc62b4933117d94ca693f83470f0a4bf499444e18dfe0fa42705329a4fe0e2c5ef8a670a2a1e04533812b03360da496a855a868f30545f68449068e304493f878717da06a499493338ad24cc62968bfd87622ff2994c36914ce0d1c6088bed182a4ad44a1894108a22fd4994851b17fa131460283b7266218b43bf92eb26221ff42048829082d4ca6533927f182a0e2c95a894312824ca4998c2b1265f2e5c996c0b1248e4cb40f58077038e08da996d24703d60a8415382570ec64cae8cf8316a6532f7c095819b06d24bac993c7fd26431ee40a74347982a4c5c60a927f0716) (q (ReplayFast.packedGroup 6 0x1a929cfcdaf040a0e741cf82d323d249243428da71a2a36ec2468301006616a40e187c710c24eac9cec6e3248d4e6e0e293958d4a36d643087c69b5f36bc6a893a1073e4e7c56183a1273536be9cf839f07424e749d88d931b6a4e7c6dd8daf1a2a4ea401a8495272a19dc9d9c2c50fce1f8c3d7888501f60cf435253b1873a0e7c16982d10afa4ebe00881d2a72b4e541768d929b5f36ec1ce839f249236bc1708d929b6b36d42d38dba9b6b4ebc6da8d50a75f4e7c1cf83a1273b4e74561939ba7362e226dac5a51b694eb633b86a4a7570e741cf82d30cde1a143528dbaa7530e741cf80cf01a20b446c9539fa73e4e9e1918325131136be6dd804303a616bc6d793a3274b1b9c09453a38eb21d9c37b53a1a72a0b746c9539fa72a364c9cf82dd1aa14e7e9ca8d93273a0b846dd539da72a364c95882df1a294e6e1578d8ea73300f49cbc5b103a54e561ce839f05a60b44924857d0d0a004468a81d31b760c046a85393873e0e8402a81faa3ff114c8ff5329a65207029c8c585079a11da9c7c1b7036a0a8a23bc47709854e363c485f70cc91a26346868897db00a49498bec837b00cc0de538b8f1a06a422a8568a7131abc35b924aa70f0a94153825903de16529c2c7530ec619929c1c02f044216a417b938180de22540e1537f82821c4427b537d815a02bc014434982561bf41a4537b8716494a9bcc4ff07d210f48ac53778a2e053a9bac1130d8e12c29b9d0251e92087486341998332227628f889ca6e31f2c3df536f87ae43429b6c22120194dae2d583b2913b0dd444e5369a6ae00a29b3c499098547c604281b723e14d9604280a0a6c30674096850325ab4b542ac4603833a180a3f7c12b06ea1bf43f7535d823e130a9acc6fb23f54d5e07280e103294d4e311861f170d2a36289851509fe2a329a8c9b70c3e26ca9a4c6270c46288a9a3c5130a2a260a998c5130a2a143c542532f801e4cb600b8078a64f003400b80a0a61717cc3335309873a04d40ca53018a4a15a296cc13506c91fde3a886688fe346249ab441984d218ec20c46ff8c8602f421a434b848a0db437f812f25b20d2c3f887f8852f1fdc14b52fd871a4d4a979c1a325b11fbe3f7834aa5c304d493047b98d0a1afa301c12b0dfe140c1a587b9029d180630085790c054ad695a813b05a14b6e02481e8a3e7190c8f952b5a3d24ad416952bf8c2609aa95cc7b902994ad634684f6a567045c188527f8542097c8cf526f85924a4a413c82710a1492606d82d0a45f120425551fb8ee649228f9c0bd054d30668c992510509305600c810498234bcc412482b822605dc4154c0b93d61652602c13b03292ff63a887550fe713e40c287d08f731ee43f9489d82561bf444e814e8f771eec3904bed84ae0a925cbc1eb05460a843b18b9697bf07ac1538b9783160c5a142c0bd24dd04a61428c15172e30443c692fd02512f4e6058236972f4c2c0944b438ec21cea208c1a708212b4e8d6810a94cf0e749974943a45e15624a0c1850199106630a87d0870f017c25e85cd079d0a1695f812982520a149848ad3013a2d0c15582b5070e2e5a14cc1a323e50a1609481a508320a144a189411be637bc860829916860dfc1b68c1917be04d4383836324a6024c04c8bd304d202c4066819500a2037c01447d781b6042a14cc09d02530a640948b4305560acc15a8b9715a60e1e99e8c1482530a1409482990832250c4a08387182a1f5c3c28b970cce19a4157875d0c6618d456990750be62fb42ca86af17f90e1e0948419180a0a641588b97056e2b4c3bf8a67033614542ad920d26c90a661c3812908320a64602cc1103521e1c9984299a56a0a14094878114ce066c28a855b10a221d442687b710961f64602809506de2f7c3838419128625049b28b9723f60a6460a87850cd218cc31b83fb24010a66317865b0baa0a628fdc6c3248e04e41648362853308fc12081d705120a6492980a302f203321c3c387168518962bd858b0d7d0e1e5338419050a0df4860412994ce10641428c1902522d0c1c38627225504a65338c190702306420c828523f630540948c110f1a0254312912a9817033412080af0bda080c2ca86d913d5189620c82850cd218cc31b83fb080e4472094ca67183247ec60a8775050a106428f912704de302c0cd89431282154c2ad853f0a76213424184d90f6e053c0a9893f024e04a45ef92b30e222b4c1b2828904ba40848958667006618942f985ed038a16543e0866f08de20b42329124a4d7096c93f51fb88320a1430f912a9817106414283812181301620c828521810ea699383a897eb4ca41d94bd38af648dc87382832011220e873881f881e438a3eec78726011f5e3c291da883310643ee87d716860aac5cb80b1236a0acc98f8ad28faf027420c845518220a140d1878108a62fd44a1894114ce14542ad884b0fde210440f8b97074218e4058928b236a0a945ef824304b204ac1b784e10696302c37c86fd0a9a30643c290750ede173c94f85ad0fad207e20c845518221e040d18a670a2a156c42687b7109620842298bf517da250c4a0863101564ccc20d8c0b076e153460280c10136032404a893f23422f7c1ce93668fbb106422a8c110346106422a8c11050a250c4a087dd1686207c533888306fe0db460c8bdf026a498492991fb04be02c48da926b15a6) (ReplayFast.packedGroup 6 0xe7c1d086191ae619d42448e510406160c2c282d9003e036c1368d0f1aaa00d40d7860924460eca728c3d5073a0e7c1d08045002e006402a82d91992162c448826d100635540d794068d2b0e741cf83a103f607f400c93fa8c3300dc0d583d50b6e070c8db87c90f8620243ca83b3276a178c34a861910b10f061e08e5126ea3a729fac04b27e7048c0374849a7de0e7c1d08e131ab6389c01b940903f60814a0688489d3b4fbc1ce839f07423a74a028d5b1c4e00dc9fa8583281207ec102940d038209bc13c93f2a81b08142db87c30f2a178c3268de0a8134fd42c18037073a0e8400b805504da33746e08225281209e40e053f5806e0e741cf83a103fa080c102801700aa3374a0481c104de09e49fa5405873a0e7c1d082d305a2161400c82029d3b0e741cf8e9ca6eb4fbc1ce839f07aa3a7670993c71ce539461ce839f1da24f1c71143c1878233a66748e5119fd395e042826c9ca34fbc73483d7009635f401b8ecb1c02087413f91de99d33b2c2068679818e3a721e0c3c10cf24fbc1cf83a1006e33a46818ed31cda4e4c02a83d5040a080c16e85790b0a21243e487c310121e541d993b5090637d637186be99d300dca0893ef080e217c6f58ce90c0a182472b8cd3272636fc32682dd1b8a0f541029405038933a6203885f10b619bc33e8df490bf00dca0893ef19d23944a07939307aa081442f4df5873e0e846fa820503f607f49c980170b0633d41fe84e3081e33ea6facdeb006e4fbc1cf83a11bea338c6698cf507aa09e40e087c910120ecc2078483281a33ea6fac03728224fbc1cf83a100aa080c2bc85831cae07043e287c310de1e549ba864d1bea103c9f08dfaa6eb178c2f0862907aa1b8c38a8e731cba126435c485b880e00dca0881b110b61efc3f287cb282608149ba5413a7de0e7c1d081fb03fa4e4c02280170b06338c67483fb07aa104c8d45411a7de0e7c1d085b50b6e080c02a8ce2a81f1d841ce876b073e0e841378e570b06185c101801704c9395e1ce83a104de09fc13c82671b7d19e61e093ef073e0e846648d631b0e36041ea939300aa16dc1028d57040619342c285e310ca19e42038d688cf306c46f58d550c12503c42c43c183624fbc1ce839f07420f04102822503f607f46b18d871b02011400b85830b0a16d41f1826d1aaa18242038d6907f6104c8d487e5281e216a1e0d3ef0cf20f046b18e6d1aa335442038e509aa30f8c01b93ef1bd6371413c81c10f921f143e1880910de1e541d9840d081e395c7318d510c9a379a6a8c48327de37ac6e28609031a1d9c2f486290dc61c542af84d10a6a138c26143c19aa236042038d69078210346b643c18b6e06c46f58d550c120f043cd866f281f19f46b9839f0742103c6bc849d281b138c043847f07fa00642c18202878337ac6aa8609006216dc1ee804b0362204440491a907820ecc20984ad0906103c9f58d7909c6157c6b984d10cfa1b8c42c8865276950260189408a81700bc40587cb26eb0b744244d51805e0f740258d511122364e40587a700d9354601783dd00960e742418d9326ea502442481c105d20b8c13782791a3235446e1540987ba012c8ee5375805e0f7402591dd073a21240e082e905c609bc6a38d511c8d3a3e01785b707ba012c3cf87c110ca01bc42483370bc9364e2db81b1073a0e7c1d08d9327920214137826d038218142c1858b0f82080c3c9885900320f0433e84ad24be3ac26f5c39d074219ea6c9c407010a0e741d0826d04ca1854137885f83821f0c6f58795107f19342f14679873a0e847398cc11b0e3b4c01b83e30cf2377c2038e8f0cf7021c6c946798b6e012c0d8860904f207043e087c90f861e4c42c87a50f2a46a41e0867d0cf619e403785e30bca18b49ba8777107e217aa03c5b70f2621648d4860b0c12104c1fd8e88a80b4bc42f154038c122162a00c7af01f94ffe3c887c103854ff62c183faa7f7161416c53f9912a01ba9fbc89503814fd61328dc0a7e7099c6e053f1906a1f229f7c39f07424fb62e8806104054ef601982f502464ef29f5c39f07420fdc1fc93e98b06005c10153e7851e02829f2c41d235d4f8e2db83baa7c3138c8fb53df896a4f7602b83cea7b7193431453d98abe133a9ebc7c710c21a829eac6830d714f4e1ce839f01ce1a3c16c53d18abe135a9e7c86f0c514f3622980cca7930e741d093bea7670c945a74d978cee03449d9833f864e0c946c7432b8cee034419582c50fce1f8c3d78885067e03ea195c3290656363e07d92970d4935460b183909a2b363c6cb8d151aa24f243b0839d0eb20a3491e83910b624f2e0b48734a79334546a8839d051a0e4a9e3c68505a54e7e1b78be09b2f0e8c6cb4d938c2a09b268ad39f1b260b7468a5395a72a070a9e2c5ad0d7d4f0e0b2917aa783296c1b88a68a77f021413253bd81f646fc42453bb87ba16dc9dcc04b07814ede01980fb237e070a9dac3d50b6e493a9d8c4b524c54eae25a85c5079d4ea633e80d508c536be5c682b117d534561cf92471a2a1bcc6d74dbb81ba042a6d7c1bb047236ba6d3c39f178f2f1c19289ce9a2b00dc6dd839f248e4ea468a8daf273e364c33b85a90dc608140e187c710c21a9424193ab0076042c24480dd1b4d4eae0dd82371b5d4ea61cf92471b5e4e7c6c986770b521b8c102803303861f1c43093a1892a)))) (q (q (ReplayFast.packedGroup 6 0x19bc0678d0927a61d843ac873703c237449d38dc283c30be40fd860903c21c6c19f82931bc90cfe24a803505f20e7c1d0833f171107860fd81ad073e0e845cc8bd503c20c9c42c88850d414f460fd87610eb20e8468c923d0e6e348c68d82f30e360a4c5cc53a7892a00d41ce82ff0e3647245f0888906de5002768c1231da14e0614493c8a6970e741cf82d30afa48f472383a31c054a763e681e69da30f8c93c4d098b4e0e741cf85a3278e3b4a674c5ab006e46dc9e981fb0412342469b923f1a9a0bdc244867503861f1c4308ce89d630e741c9809d072934260fd8209006e4f4c1ce839f05ea070c3e38861269634242458eb09a1307ec01b820905ea070c3e487a5243a1f143f08809076607ec104929d03f6162c3428ed11a1238246ef8449052609c415c537589a6128c2b4534b892a4a743378ce98d4a1b8c674529d873a0e7c169523f873a0e7c9e3521d8092048c03451c9891a19d48e451b7873a0e7c924424d83c2093442c4f918412070a768c39d0742395a765c4890d493ade37386a49d634f1c75b4d099a12031c751464b8b6e192c1ec85e29ce701b492d85e29cdb19442f1434b85560d2a68ac5b70bc533fe341925e99c719a42fc4cc3864a2c720fdcd15073e0e840fd9255046208cc6618ce319fe380601b8031199133fe1cf83a10b8e080c00c800d24aa08c467f8d571b0e38041d18d5e99ff0e7c1d085c7040600640068cff05de0b74a028e0f1c5638060b184a702193716192833d184933fe2d5839f074249541028cff0385358e0b180a099ff1f24404839f0742171c1018019001a49541198cff2696342267fc39f0742171c1018019001a4fbc6b18e7307ae33fc1d94d63873e0e842e38203003200349a54d038b1609b2671ccc319c533be37985f899c70e7c1d092550466171c1018019008a08149f78dc519c6358c6a64ce3806e16ac17a81c30f921ebc3d288091c020ecc67180fb01a2034c736806919b9338e0918ce31a120f4c3798cef1a06103c67d8e8f89464f42736c39d073e4f4c16c86851d6d38062d582f51c020ec44244e01873e358c6844dc5873e0e8492a82311b0e358e379924699870e7c1d085c70406011492a8205046608c49f78dc50b4e330c6b18cc91a1e0f5c0188123092a216c6d3d21d0765330e2d382f7006e070c3e487c7101221847368cc30246349c1eb8da69987169c0c6876719c6330c24a8e0107660f4c677855f1d1e130c67a84d50cea1b8c3524e8f99864f4c6cb8cdc9cdb169c01b82f703861f243d287af00d2330c24a80fb01a2034c66e93d319e9384e0e187c90f4a01a26e2c39f0742171c1018019008a003492a820504664fbc6e28cff0b4e38047098d929cc70bdc0e14e459abe0e8c6ab4e1387ae398c2078e6c9c0333ec2078d029b8b0e7c1d085c7040600640068165094a04326c9c0311b260eca67fc48302150f0637993d083f734540fd83c08fab126492f46798c161f5491f41fb836a0e7c1d081fb25390efe1168031101620143d3879500de0cb492741fba7de3a3c0fd8e011c8a50141df8cdd051a0a24669867919c10efe722940527de3a3c0fd8e01077e384c14682891b8a19e471743bf9c8a50141df8de1051a0e8c70743bf80623ac49f78e8f03f638041028e451d960ecc241804b0b6e07240d8828919fe01b43cf87a7077e21ac1f5c6bf0dc6493a1dfc5b70f260efc209839f07421614337858b04062164901801707d6501c6e54ecb8b6e0e7c4028795273a493a756c579234939a62bc92369c8b33fc711c5b1246d33fe3ac839f0ece33fa700c3d507c6338a6ebc00d234933fe37b924683f73ac474793ef073e0e847348cff00620f5c6eb81fb0f4e48dc40585790b620ecc0fe8ed1091e125424481cb1d76350c7568e011c46468a0fdc7590ece07ec2d886f719d107ee9f78e691d1e33fc1eb804b006207ec102806f02464c146a14e2382d20e8c72241fb873e0e840fd800d03a1375e7658dd727de39a47478cff07ae0a3472294050cf2388a765cdeb1d06101c7654267873a0e7c1d0826727d20992758c59d0b463b2a33cc2db0cf13a3e117939287830f042ce85ab1af90f061e08d149ca3138c23c4d51a74e2b0a674c39f248d217e24a8f908d2b00dc34a81c290b7012c03748498066048c11093808cf30e741a28bd68c33162c35d43c187821864a0286791afa0bac7114679a80a19e41708d5a8cf350149f7839f07420bac01b8e131c4e0f54a0481fb040a50340e0827f1bc1186e97885e08c330f049f7861b0cee33a430c8d631cda19e41128d508cf34fbc736840710b6217c3048deb1b89186667486191b0200dc33c8d03272608140e186e70d2b1f0c3ca93b48cf300dc1ea85b70cee06c402582251d1e502c3c9885907660efc247848908260fac75f8eb11d12138c9f5461999d20f5430c86930ed61d643b386651aae1bdc32686e718d1186633b839d073e0e8430c8205044a07ec0fe939310b6005c2c1860904da334a30dc3c127de186c7348d7d1c4600dc9e986951d5a081424481c30f9220241d983d707a619e467f461ba7de21246b18e131cda06ac01b93d30d2a397410286750912070c3e087c90f8e202443088910d4e504430d885890930f5442493d30d2a08147288d811d6200dc2448e9d97ea070a728c695040a4f4c1ea85b7073a) (q (ReplayFast.packedGroup 6 0x14b4293824d057e351c7228ed2857f07ec206830503f60e741cf83a1178a29645c48bcf179a0a641498602849b07ec0eb83a11b82389c6f08209081a0a4c5578e19018e08da125c761073a1d641258735072a051412680fc831b06346f582be831b06346f5824a831b1a840ed818d1c4e103c3dfc4a31c3d1e6624180fd01a6126470e46a18b5600dc7c881fa831b034401b848303f61f043e487cd0fc61ebc07e83050412063416241dd8a1635f20c6c67d0ae203440fd81dd058207a40228049009e06343b08187073e126425180e909ee3aa46e88cf51cba142c122803907562d2c4a393228adf125c70f43a99836347c1808e2a857f0afc6a382e91c4d0afe12582e91c5d09360688e2f1c4d092e69e840f1a8d091e2d4867703860b143f187c083bb07743e081c30ada15ac16287cf03c907763e687e31a110766350807d03c207640ee8d1f0922125470f8deb1c5507760ec81dd048e092c248848f090a350c6a6824f1a6d092e0ec81dd048e092c2458495049a3b1475d8ea9049f16b434186f30d7d093624a82e903ba37ac0fd839f07420c145c482931c11092e0fd8d3d1bd6306c6a6824b040e346a125c4891a6e16ac01b81fb038609343e0856f0b6a16f44068d27096a0f241e78413003211ec26c84e31a5a01fc1f84247848e092a126c5ab006e07ec0d6867705d612240e18d370f822164302860b27c234b2125c1fb0b7208342d58037060a0b740e187c10f9a2e7c0f2424783f608342d5803705d2124424a81c30f821f34123816903f616e41828d8703c9091e0fd820d0b5600dc0e187c510de1f043e687d30f960e7412383908493066c1d4424783f616e40d6826f048e3b4c704860905261efc12782bf03c9091e1ce8deb072a3afc6fd87150c124f6a0eec1db1a32124424a8dd51bd6377a0ecc1db03b234640ed8dc105d207741d08b9116720aac6df41dd83b6370406882e90b5600dc0fd826f038a37643e087e3105a101c207840d1b9637540ee8d811bbd077633b82bc83b70a2c9e441d983b207ec1268d1f1c560c041d08de105262e420ecc24d0496306c0ec824d183616ac01b8e3504e238220ecc0d10b5600dc0fd81ad073a0e8433b8e4510aa070c1378b9b03b607740ec8ba3048e09243cc4e458cee034470bc7c10fc60af618282c48497306c2d580371d26092c1388d1a84972e6c0fd839d07422d4c59282bd0496077a60dc2eb05d23532126c24d183637ac2028d3c983701fc0fd83a1080e389c17480d1236e2e6c5c881df8b5600dc0d681d903be4ffa5cdc39d073e0e8460d8b9b048a2d22126c24d0b5600dc70b8d2d05d23a2413c8e34849b39146a38e270b5600dc174824d038a09c470151b78b5600dc749c26f1c69391613c8e451a3e3a4c3e0882d081e34f40b487330a7a13642718d371afb03546be4e938b5600dc16e81c49c8b09e42d580371bd638bc1748e35838a093612687c09c5f103c70f4deb873a05a439983949b0f0a4c6fd4d8182d21ccc29e853f09b2138c6c080d31afa157c70c4d818abe3a4a6bec67d08c91a8603e81e10d42383c69180370b560ba46bc87c11c8e35f42038e351bd609346e14d7d9a461254726848b1c7a1a0c2488e3f1c8e00dc2d58e0f05d235e43e0879303f6101c71a840d0762138c71c921308f2107425691e11c5d09360fd81ad073a0e7c1d08bc917b22e4415f824c9af307ec0e182071bc935ce599836f14791a8603e81e10d41356e18283409aab00241634d0f83f6070c0e2820704de09dc9e48dbe973f0a4c68d46a1873a2e7c6878d1f05c62f641a286a09a1f0e7417d8bd906da0dbc59c809d14bd2e7e5cf8d1f05f616ac01b81fb0412070c3e487a51c4e0ec42068e19018e337402493f2973f07ec1ce839f05c60c145e28d6d06da027459846a19a320cfe6f58d2d080e351a03ec1e1067d01361c08b56801706b403e804d00150cfe1ce833f0d4239145cf8d730916343c0b18394973f3914350839d173e0e540b48d788d4339146ad8d7d1ae607ec182839d073e0e845cf8d790e6605a46c3839105c20a2c5c486a11aa92e7e2488d0f007e2e7a6bec489090a361c3998d789adb0e741cf8bc506de29625cfc16323450cfe19f85a31b010cfe6ad81fb060a0e7c19f8d0f173e2f246ad833f1a1e2e7c2538d871ada126c6b94d6d8cee07ec182839f01aa0b143f18885273a1a925cfc1fb060a0e741cf83a105b60b846af8d8702c60e541c8828b1aaa355c1498b9b06661acc5cf4d698f3a202a664c5c527bd0cfe6ad81fb060a075c1cf833f018e355c6648237041e048c4c54d0983ca33a62b882c4867f35b42068d8083c333a468481e1067d1e6e01a80fc867f4f4c6b9839d073e0e84168924905a6033c00f8d0f0b0a19bc2c5857d0d0a09b46c38d55067e35a41ca839302d21e6c6bc87191b0135a66c38d731a1e1d841ce87590e2a1e6c439d3cb07211e6e245826f1b0218246b481fb035a21cc444879b0c521a7c2dc86470dc617e46be4d69891620d423284d9080e47dc6b4433f873a162c1d0826d1aaa361c6b98d0f091607ec6af82ff067e1a861498d56867f0e741d08b91171612ac1b8836f173214cc52541e1873a0e7c91f82d30afa078491e8e4d074638220f0c39d073e0b4c2be923d236e48fc9a5839f073a0b4c2be858b07420b4400f826d27a2) (ReplayFast.packedGroup 6 0x36d40e151b7996639b26b6c03301f5339e70a92951b291ea62dc85b70a96153c6738e5d0f5233446b68ed701a64a9a76bc54f0aa236ac94a8e609adb175476b84028f531d5c2a5854f0eca17548db8ce71cba16dc76c8e611dae4f6c245803501a615c42a5854f0f521f043e4882d0f5e119407e850b099e128c9ce47a99cba16dc76c8e61091600d406985b90b6e3b646ce80550ad6152c2a784d5099e1ad435984a3273a1ea407e814b1c6600e491e80791cda08140e147a98ae21ea4416846509fe14246094ce78b7216dc6738d9d031e1d9418a85b51ada39b49e8822f24cd4f4676b93db0b6e16e46738e1501a2152c2a78cd1254f133c2b584831da1339e2da8ce69adb16d467385b90b6e088c76b93db031e1d9418a854b0a9e38540688d6d19a249149de4d6d8b7216dc6ce85b50ed2064c02a8203054a3a4c9e887570a96153c3b285d509aa133c37b84a31ad9339e2a78551079133462a7855119ce4a546684ed78a96153c76b84a7099d3b5e2ea87570a96153c3b291b69d931f343cf4eb5806e3a72736c54f0aa24fa2721c163020937fe04282689bdb036c0b1917a9bbb0b741778e109b031e9c4094d6d880a4e726a5c4a11ad9100e2018d4a9a63167c10f8e6c880715342a88d3108064a5c69a4d418a9a15441fb4d31a42634c2659c4091a9610242a8854d2426101c6984cb18a961534655c4a50a6d102620481650a96153429b84a5081131160b38108977706bc2cc940288131d7c3ab84090e6a469c39d44099a8210243b287571776311437b8ca9894e489a5ddc04303aa2eec6554c45851a31149538ca899573114654ced71d921c7c7274c4599521c6438e8c451c9532a6761871b1c8631161468bbb82c60e6a33cc2d506cd10266a087910ed21d7c3ab81890cca32ac2048bbb0cf23b0c14682890c9a390c1b28c4506d6305a5ddc769032615346548289054a2eea33cc40904de153c2a68cb10c9a500414682891c2e392c6ee8e8d1d6a06bc1d7921f1b0238a433783450b3a19e2658c54b281110262a685511c0e37fc20492131bd932ae3b487570cca010c3c8854b0eca15340ea86f71966502c70686e7195632c2a05d40b0c9a3b5c37382b5170d502e659854b0a9a32a4a04c4ff195d32ce7618dff1d9219343738cb29d6b3a3426d8eb49a8335046a5854d0aa2484c2048d30995713fc65554078932350a24ec49d1a85501600f810ca803153c2a885b90b6e4faa9ffc0db02094fee2529226a7e7059c29b53ef8b72012410c81e6857b19f415e53eb9ce24a546dc4e8982ce152c2a684a91d110efe1f183be99e70f8c1ea83df1cb63b6467953e98b7216dc6a992951acd4f6e2a785510b7216dc68b92951a554f4e137839aa7a3153c2a885b90b6e368494a8e54a797015403c53a78a9e15446de92951ced36062a7854d1b014e762a785510b7216dc6d692951ccd4ade95b8658a6971a14991c0db05ad077e2d581dea61b16c497cc03d23493b3e39985348f231e4476752cf8cea38f48e252978ed21d5c2a585510cca115a922c483099d48fe24192278a9647562a784cea36f1bdc26a51a7851a388a7c8c49b1ad93b7e02b92269db3153c2a88d1e9da7162c2404bbb85622eea749c54d0aa2024430a83fe9d131ccc29c4e878d0a0b5a3c8ce17080e3a1a053c0a701521e4272ec54f0a9a34da722c54b0a9e135271ed2970d4d38d6055930c9c5f0c5c1694e278086075270ecdeb0ab50a5e0558631052d385e2a68551242537ae95b865a9bb34b3c3fd4dd1a7ee01ca6c3c29303cd360606e84809af31b8c2684d6d8a9e153469e4d4781b649126a1c68324c934f606e847a9a6f0ebc90f4d2d8602070a693c6e309a9347e02b83ca9a331dcc3924d0f8e2205041b24d09836a06cc11c4cf580c24be2660c78523a91f569ab87d4907f08ac41f4c1b868609aa5edc04f03cd2e8e5d182eb05da3b625d1cedf06023bd25cfc8350fcd2e6e38284f296971b6c2ca4a598c2a0ff24a3c55f08ad21be3c4876e901b14d409b853e8f9f14d429f87bf826e13ea3ccc4d70da6133a350c6e309ad180e1a682d68adf12b426743a98c3e315219fc1ab106e20b43e5888510aa189c35343078dc6134a15fc08f01220d92126c6df26b9092e00b83fa83bf00dc0e241dd84b604f41af41db807e04340ecc01f0141063610381c08293070c0f491a70f85029603e81e103b2063405281db02920b8c1748d228293076c2d58037090605246918d7901a21f043e4882d0f5e03f42418499094638f40ee8e3e8293076c0fd83050291076e2d580371a3e383c17d8d0f0f921ebc3cc814b0f7d05261ce817f030e0e7c0ed40a58b5600dc1ce817f030e0e7c1d480a51c1e343c3e487af0292076e6b68bc502d614cc1b88bd48293383c68f84830292076c19280fe83b7347c0698e1d029615ba0a4c32501f502962d58037090607ec1ce83a103b635347268cc101a2343c3e487af101203f41d98145029605240a38d6d1d8a0c1c1b78b8b0702077c5f080a50a5a05dc5ed8857088e155a0edc1fb073a0e840ed8d23067e34641a28b9f1715076e33b85ab006e07ec06881db1c2e35e20edc0d10cee16ac01b8d0f0f821f243e387e30f5e2184163880106ea1a9a0c6c1d900fa07840c683a906d200dc24181fb073a076c35087c90f5e092c27e8169072a))) (q (ReplayFast.packedGroup 6 0x59c086511fa35a04327d8c03b02153eb62d686f325053e462e085c30edd356e10482dd1ab53d3e11b85af047d3d3612a8d0e9dbf021404082a49daf156c413841a9d3b08d490d4e93826e13da736c7630eba1a449404e6780be0f2a72ac01902324e42725c5c9079938ce02d81949c5307c418b4e07844e08b49b64dad834a02bc0ca4dab9b560f846d64ded87aa0f7c81441e78b72079a6f4cde905d20c048864de99fb20bac7d74dc99b920bac1748fc89b933eb418091009b7336e488983011f6136e617582e91fc936b61f183d7228d36ae6d58f6507aa3d326d5c3df07a63d3a6d0c2352581367610593f700d136460c481871b1b1a2416b4d858aa202cc0ca4d79836a0eac2e8920a918312649ae48bf917e23042ca4d6d881e101c88f4d598c7616526a9c56902f205f427c875d0fa1352e31087710cb1350e15a92ea9a83023c27483fc99cf02141354cd18eaa1d7439a4c058a9a3012654c12d033a053a49fc19b127d307e33b82c490230f54954464b8d0a1aea2f1c0332382070a26dc4a30a6d100e14382a4808f03dc2ea804709b6178c20184a71b0a088c32582dd05de38a46f68e4a8bc7136c02388110bc63612408c0f707aa167401a923f0766202c3e584cd1b09192e2ce854b0a9e175420184a7102236122f1c21f1c0d136e02380f707aa167405385d5196648fc01a83b310161e9c02085b10ae6074c10293f51a0d011e0538047044608b41148d590ae6336a023c0f707aa167402385d509b632cc91f80350766202c40287a70f2a178c325864d1be64fd40638cda89b703dc1ea859d008e175491f8ca9080600d41d9880b100a1f2c3ca85e30c9a3564266c2f50385029e023818f0eca17542668cb30806354c7c881ab0b3e36ac0538c1f19ce0c5c11188331b2a19f466881c31b721f0426d885899cf12246de4c1f8baa13342018cb31aa6029c2cf80f704460f546688e9c814f00fc0538dbd05d60bf46ca8d9901b6390a053c18f0eca0c5c16e80a6899b03dc91f8ce70b3a0f546a184cd1b7a35043378d4b24f2307c37186bf0b620bd46a94c1f99ce167491f80f707aa352c93c8d430baa33441d988050f2a4ed40c78765062e0c7460f4d4b9a8648fc07b83d50baa33442ce83b3100a1e540c787651a9649b437193b5062e0ca45e44d4b9a8648fc07b83d50baa33442ce83b3100a1e5493686e3066a4ed26a0d23f01ee0f542ea8cd10b3a0ecc4018d4b1b42101c6dc44cd9a8648fc07b83d50baa33442ce83b3100e21842668dab0a96153c33a8d410e2a35e434f4d419a86152c2a685510a6a35046d64d439b7213346d5923f01ee0f542ea8cd10b3a0ecc4018d431b5a128c6de86751a96101c6d04d4b808e3a4c6c68bbb1b71350e2a685511a8310149098da0899b48fc07b85d50b3a33441ea854f0a9a0ebc90f8d950a96133424c8dbd05da19dc693929a899b153c2a683af243e36542a584cd1a8649943718dbd0cde0bb494d4ce78a9e153406980d11b5634dc6ca4cd1806a00dc6598d52983706ac42a922d110d302612a937a902335e434a47a990221f22303c02d27e903de2ce86070aa2153c3d49295244e120c07b8cd1112220143ca83e3008e20fc6c847a9a44e120c07b8cd1112220143ca83e3008e181c41f8de88c0f153c2a893ea89b718143038d411b41117606d810c87df46fc6b641b1844a167c17a93bd000e212207bced918363b6407b8e331bd219443ab84390baa1da43358d9d036239b42c180470ae6359c2cf821f04fa350472a83ef080600cc17d87a887df06ac2a7854d0aa2352c76b82ef17e6300c60481bf07de11749b840f79db237a43288757087217543b4866b1b3a06c473685830a9a15cc6b3821f19ce100c6a58e891a823b5c7338e5509b62c3460481f310660b7407b4ce79db206c46ce85731ace1d5c21c85d50ed219ac6f4803305ea1ea632880470a9615445f98c0f08821ea20d8ce6d0b0e4e9c6738ed90361339e2a7854d0cea19dc76b921f01ed06c676f8d670356367402a93a70b3639b42c485870b06011c2ea92d725e2100c673803b05ee350472a88590c1637240428029019e036c6f481b101ed4bc676f8d67274e0c04019859b1bd2087c0e187c710c2391437193a0a5af1f042cd8ce705ee46de01b81c29dbf36747368579045e4b5a738c2f9274939b676f854d0aa2484c72a84011837031c72d42c7891a1a920d8c1b1010a39b414587e3036221641638605183539b67498e551c6609f40df87c110b2181c7384e15961e110457d4ce7843e37a23d4c59f043e34c497881c2808f17542da85b90b6e011c6688edf0f52100c8db8e15094e4e9a3d4c5b90b6e011c66887a91b3a0bd4736857305f24e9a2b9c22f273103de2a7855119cd011e2db85b90f52063c2a787650aa217548db93a7008e32cc2018e6d094e0b7470a9295062e029e4198d94808f16dc2dc91b7274e0f8c018856b0ae2048c0238483094612641d9939d1dae200c40580d3105a1ec4232850b01ed011e09185b70b7246dc9d3822d07c600c42b585730a9615342a88d4324da3b5c371848b01a60ecc5058a011412200c4058805014e1ec43d3879501ee01bc2f4812d0a06011c3be87bc9c2b1ea42db85d51966100c73682dd05de38546f68e32a36f1ea42ea82f705f246da9e8c22503854a9e01e93caa4cf) (q (ReplayFast.packedGroup 6 0x40569378ce69efb40bc7be82ed20293fde7fb8275205951ee02984c2a70f266458b9387161e2c340d092f0a8f315ec6ff946528be0f84a39c2b528e551de77f83e120792af615a8abca8d70ad4a355475a40640caa39c2ab175951c60a08366a08b189c6355033a06640dc2029044a8cf519c8244abd85660aac55e546f80c207faa36d469283a51ae1598af0a8d315ec9fb94610566385670a8af0a83b15e49ac94391fff5194a0e82751ffe0f747fb546784ea3ffaa08c0b52821519677f8ef184ea3bc2a31cba31e015186a2f829d1bfd517e81e82751ff540a68148efaa76b1d743aa93b4a8470614a1182a09ee73d4c1ea8f72a8bb017c25e83cea4ff0d3c16b526fa4de062c93f526f8ed61da43b1819524de0c62a2dc36710e551661558bbca8a70aac5ca5451a8a65142a2bc64308ad515622893f6a8a719443278fe2a8a33f5c3268fd4a89f02c432181a52897115c0664b4f969e4e9a5c2cb8504815026a048aa8a88f01540298318a8370d9c1c84b4fa8360afc5a7944aa88b40fc1709016969f51142be8763288217d4119940b288e2d3c5cb8317062651361a6811705ad512ea0d9445288217d4a248236969f0ccc18d8b4ea88b5104a229430a893502c92381eb288f50bc19b9426a88b031c1205443966a0cc44d35441856e505e54b8331282d50fe1a68ce69ad335a440853f5a7ea3bfa8e6ceff07ae40b43b587690c86495c00b80b900be4cec8e682a0a87b0034a1b543580f21dac3b4801700a250d4955543b8c3e2d8aa18d43b0c9e50c2a1dd0490ca240f2a1cc42300c20f32a1bc08302b20282a1ac353267550ce9019036a83b4124a0e8efea863193481d411180ca0c9c4d489a3062e044408f89ad0d8e12ca338c671104950be158899ea0530f5c8144b4796c20ac41938b2103d62d1a40ac04b1b2512ce1db92bd096620e440a542d867a2d82a15c2b1064a2cb40f58b4ea8530c9c4d1542785622cb2a12d257079212f40fa8316903320642ae53f7835215ec2bc922527ed508e1a9808d267550861a9826aa83b0f74816541b8b5e16c4a0d941d283f0ccc4d0541d866e1d8c3aa86f72815506e2d785b10ec61d5437b89b50ec61d5437b9419866204a2a0bc2b7130950563b5876905aa0b4c1a780df0329504e30f8b44a8230214150540f876e12caa06c2b1056e2a52a05c129067a26829fbc0cd0166191292dd25b00d94ed62968734a6db0ac4590429f8eba1d540f5829d053e1cd40b48391014219e600f80830cf10a7e14e875d0ed21d543b18393073604d40af936d053d4e662be857b0ed61d741c9839b026a057c6c2809304d24db69cc8366a4874d5c240516587d2459287ec22b24850afe87e93b526da0a049fb9023056a0afc2fa93e8857f0a0413a8ff50af60214134829d1fd6083c15f53f78eaa1d8c2d885af0dee0ad49f4536da1fa4ed49b693f70746408ca048aa9170b17d45c25409865e2d02a03c1eb062d4fde1d187550eba408c2d687370c3e4fdc2fa9406a6db1d543ae87630b6216bc39b86f728122e169b68b84a81316c43b187550b5e1bdc30f9407970e0ccc5a24a4381e2290aa01c4a309ad40ce203840f2065500602b9256a7ef0adc556507ba0f608447b953b5a1fa0e8c9da53f587ae40b29dad1330b5e409287ec57b0baa43f432693b5050209d49fa85b11fea02141148269053a08e415f53f5a1fa17543b187550dee4fae32693e9a7d20ccc1988a20a7d304a49edc33d13b54f463138c16962b2c5419e8998a76b19349d3cb41066226ca9b6c333168143f687e85b1276943f69d393b50eaa1d7439b936d0baa1d8c3aa86f70afe15f43ae91350dce08a49de81cb02520b8417c90fd1f82036c99182d51c5200a409e836504be0ad41558bc2a77b0ad458a53a7a74e4ed61d19024a74f1d542ea87630b621bdc1d193a6a7630a743225391a7222d5e1bd836b16ad4e9e89a86e7274b04a419889b4a74302c40d280cca73b05940ed539981be0b529c9c36525b204f40505391968a0dc459942bf8af62aa414082751fea101c2068ce7203e0afc8104ec980620f8c02493ef1d9201b215fc75d083e0afc1fd53878c4e2c5a9bdc41f24054db615a936ca6ef2ab41bd8a96a6e3015c1e6536d86fe0ddc60b53598af615e49ac535d8086073260fc0d1183d4d6614e81ff002e09a2999d333050209cc8585333a25609d48484d9d805e3672967c48d259d3b462ce8ed08fab501c3ea432b85f20caa6cbc2f91b2d2fb69c78beca603492c9c347f78eba1fda951c1b9254527ae2c889ea9d6f166c75b521d842a48728e4c2ff2391091e1758246907f166441f52f18a024d6296bc22d27791a562ce869490930bd442447f180ba1fc244fc19d26ed0dce1b9889e91434e4c4504d9181c63642654c50319514b162cf93d0899b00cc26648118b3a2042660c39d198113860559332825f04bc27052c188864b127d6c2331f5938a608d8e2891831b7c4604d4386fa350a23bc6d708ed0d261ba8348a3ff126c9d84893834e4c022bbc19d0aed221e3878892835f06bc44348558356215274ec03d1d3910260758408a33b02cc8ff4db38a9a4672053c0a71b654a6e857829320e1234615582af11a149960dc81b7245b0e4c90fc39b026a0d9a90dc21b04523bf28e0c60904a146fe27183fca28f4cec132410d8086) (ReplayFast.packedGroup 6 0x17d414e81eb1ba2308c1938c68968f160414f806904e209fc0dd815328e63d5c7ac8239018e03145a34f598bea2f0a7abc57b046e37fc6e8c5791e460f8485883d72872427a5c2c2b500d12dc61ab819496b300bc6e84b47817e01dc03a85810afe15ec2bc876b0ed21d8c5a3864480d301a49d34b4784060444361919f062a16fe0718194822302cc088406980d216040a985f5053e06ec11c85bf03d619cc43dc9a30dcb0c6c4d0467386620c9459845bf856250bc0d5c331163501a62c08153053e06ec03494490471044604180871b0a5174218406980d250b44d340698b02054c03482b10222110c0d5833d165a190c5b541aba85e190c4d44111a74a08cc2ea8763067a50bc321811080d301a42c08153053e06ec5c240698b02054c14f81bb048208dc2fa8b470af22d642c0829f0376054c11b9439048217d4102857b0b2e4dec0d582910c860a7422b8069052215e42cb803703821f043e985bf238606bc7ae45bf880e157c2078f5880d3081401781c10f821f243e987a5040a0f5c9e7941700d247020d5c57b16b24dec2bc8581053e06ec0a98237287209042fa85ad0baa10e410285970c5619146ff942728aa1ddc0d585bf0ca63d74440840510a615549b645bf8eee187c01b83b1080e103c0e08ceb1ebe3d643e382f70dca218435386730cea21745b88f568357509c3bb81d7040a06ac2cb862b005e07043e0909b0ca621ec43b83d7213e39bc8aa913f0dca182c2df927f10b9426e2cb8205005e07043e38861284e1ddc315861f07ae0ec4203840f2282394c89d82f70dca1a9c339867510ba44e45b8c84b092e15545b84b598b02054c14f81bb0b2e4fdc12082370bea2d1c5ac909aa4ff19cc42c509b837609042fa942705620cf44cf4b59837608dc5ac87630522190c05881ed21360334725817b2856508c304927ea8570afc8ca5423840a00bc0e087c10f921f4c3d2825100d30014034833d28552d665ac8443089a2d9c321936d85622ca25accb5d088a2d64321936ca82f101c84c43c38b7a0f0a9e7c3d7227e157c202914ea70f047c18b529da53a1f029accf23053a3c4a84dc643053a07b4725909aa2a33dc41eb9150a65b4f3c3e251c3853a470a93fc3d722912f6e2de8bdaa137426c1eb8f1ea2cb038c93f4b0d89921802554cabd281a2aa20a9d4170566054c0d49417157a190c14f827104fe09f42bd875d270e50d457d9203286628e499680c715e24d64a11855f09f24594586532da65a4fdaa19c0b10afe024c04c943328f950d615a9416a2cb142c8b2538783522af405886430af61dac3ae8769212e339c15a8afb2406448c1f48b0d028213e427d8363032a148425c847c82a7505c159829f282e2af40a982b50c8609f457d8b0f1472068c3c08515087a156c42687b702a20bd456853598af24d648e1d4391e460f5c84f4153a82e2af40588643053e09c413f827d0afe15ec3ae81a501260264a1992032386054c0ac816909f20ad410d8afb161e10f49c351c381320694058857f0afa15ec3ae8769212e339c984813506c6037c8e18053289d2e8e0dd8ba31dda0ba479e52c9a59232a2a0bc29f0436505a996c039265a02820a9c0b10afe15e43b58769034a024c04c8159071a0654a198152a82f505c554416da262157c8954153a39a4cea0a8c15102da054aa19c76b0ed2467c9848195267604c40fa8028a733145c2bb920d02a549be1e680b905413fdea3780610c86392a5a7c4ad09a90afe26b84d5092e130a14fd26f053e2d3c15f8039018a3fdc2fa823317864056a119015248d3fde14f80c724de01d415f8b4f273215ec2bc8239286251847fb8dff28e60f7ca334ff78472190c0f5829d079a519c7fb83d9284b308c19289faa73300e42bf857b0af216c42d7822f00ea031c05f80c5284a19149cc815901060e44a0ac1390d854e662bf85790ed61da40ca9399023e467c1e7808708614e662bd8dff0afa1d743aa9399282a516aa12c0bf018a00e406387630eaa1bdc2bf876b0ed2508c9558195010a46843aa84d509a615a49da941d82d20e6a80ac57f0af640545cb53bd856a51f2937c29f169e0afc01c8abd24de031c05f80c5286a16bc55e86430af64d64a30946b28025072937c2bf169e0a7c92680390afe15ec55e80c7018a50c49de92ab2846339c937947d27eb08a41078feea77b15ec9ac946128ce0f7ca354e159c2a04a45e8832d13b5385670a8337064227a270acc39063e288214fcb4f057e15ec2bc8e151e9e0a7c2d793bd28724fd4a398dff28c94fd62d7857b0c86115c901855f20654ef62d7857b28c251e42bd8643081a1004a19429f8ec61d5412085b10dee01047a7857d053e2f0e15a945305560ccc5e151cd80ba080270acb4f057e4ef48e687630b5e51ac55e86430af615e4a1293f51c2a5204955943f06253856a358abd0c864fdc8148e150c9e51a28e6c5af28d62af4a2680c929024734311947ea90315e49ac943928cb51941eb8ff6a89b16bca35944d056a51fea36947d95be0c6c5684e15a052193c70a946d844e083c777544d8af64d64a3082a9283b0f4c7fb53bd857e2d3c9268abd277a51ac55e857d0ec62234a36941d062e0c4ca2692aaa8db2af4058864328620334a36887ca8eb41241f18efea77b190c2bd87550ec61bdc358839b02d251d2817c2b32779))))) (q (q (q (ReplayFast.packedGroup 6 0x18e42fc8a430ec6135490dc1eb1772047c9b88319175e093285ac1eb270d32a623784f2977307ac91b823a976b0cf49d94baf83720ebc347859497570b44348487d83d621f25d4c8a911561652482c905120e165247ac8f311ea1652480c8ff12021652525c15b0141291634286f6948718e44e0d441281126f601c807892871ab437b482387ae40aa3a0c46b09ad1c960db81b52555137652189a1135603cc4b844598e661af220bc227243506ae525945e829b1dcc977410d81b61294086406980d218dc31c875d0eaa05340d5841708b242d435b87370e6a0da427e85270a66507c4de82ab12e627043c081a32591116603481ab029a18e422c845527491166034863903560534a0685f3284e105e03481ab029a1c9431c82ab139106ae0a6872500d218dc31c875d0eaa26dc4cf89a9035642d435b89b113e21cd427e85270a6626bc4b884e107d2067441188211086212c3a0887e835705340348725136e18e40d591c0829b0534155806926aa250c2f9866708aa10e431b86390eba1d543158ba9148a1adc39b873506d213f42938533033e2eac5d78bb714a20fa4096814f0f6a2084420841709ba0ed41db8459176a131c126924697571e0419e942b14aa4d845dc4ba980d24d544a185f30cce115421c86390eba1d545d5819f0f02291435b87370e6a0da427e85270a66156c5d48a4f109a1edc6544a4580d24d544a181ab8be6199c22a9426829b01a49aa89430be6199c22a84390c6e18e43ae8755035650b435b87370e6a13f42938533286a0da40cf943316fa2914270812d10462cfc3db80ed029950ce0cf8781067a156ca15884b28662dfaa1ad42b067a2daaa16c5f3284d50ae3aa876328594d6604482689287250c155894300d24d5431c8b2126b242d415783b115414d660348639285617c49ac542b80d24d5431c87550ec650ac35b86f726b150ce41084e0a6b30cf49ac542ba6aa509e3aa8763285a135a4a1c0690c72509ca1585f1128550ae9aa87550ec650aca16c6b10ded50ae03486391286509e31c833915294d563929355055601a431c833117314d561988b44a16304bc9aa84e0982313ec0c184c2957f03c45194a4b84fe2afa44bc0f101de292a08ac0ab022a3042392d0b100d21c9422a88970c724e92858c069112e18e485885f10be6250a858c069260e1c9255fd0b104e240f2392c89700d218e43928abf274b4c2ca0649bd855610f44de49f1887a111c4f84abf8e4a01a49d28abea847003400b81a501412afe392889700d24c2c55f4ed7887a3b5aa0cc1d704712afe034863912870cf455f4779887a111c5744725912e01a431c84390cbe250ca0f87790ee61d543b1837f0346189c289855b109a218ca0c8724a83f0aac4e14779912e0aac4a180690872225c31c8778928701a432f88970c72505c4a182ab06622e4a34ec5190d3a1c924a1c7730eaa1d8c313837f1286506634986f6a82f0cf4a0c540d85660aac4c34779938e144c3b98555109a218c3bc89b898230edc3658c10a7ef125c27d4abf85660aac55f53cf85660aac5595155a2aa135a44bc069112e11549858069112e115492d93cea55f4abc4d3489780d2225c985889724b601a49e7c63926b24e962f88666912f496c03486370c7218ac21c865f274a225c4cf89a9136a26c44d380ab0eea068c2898ed7076e26b426391c3876226aa44bc5790eaa1d8ca0c86f70b621ad48e182390482133c02a80c30196225c08f8202a74b01a431c91c106724e0e1988a96a6b32aac1578b2c96432c8454e530788aa199a957c43b135149fe1988b34a4b70cf4a0f51c3a8724dc411d51418ec650e4101805d09852c861578b20a27744ec8a04b29954e0abc59451c1930a0abc4cf515588d209328a0d03b040e41c289fd307255d250e28981a1128544ee10f82131fd944e61388f22a16b1adc9da504b8a564bea3bcc7790706189c34c85130e4940661f190ae9a3313ec24b853e9287250c68c44b1822a12c26dcd41126752a0e6dc8a8314c936e607680ef17f52a0e0788a82948736e45218a3c9b7303b40778b388ab348342ac4b859b722e1480c904a9bd337a481f8f7f05da405a84dc04b277636040364ba39746518a80cc2ed06024062608cc1108351d0e3a1940e98730cf41928c38912f16042bf857d0ed61da43b184c326ae1b0c44b847ea02b37b481d4f83834a36127bec44b16522d74321844316cd3d667ac822b043e3bea7acd03b043a3d926e8c77d0ab937263be8554970b36e47c14b2b9b923df2554caa9157a50341578b2a968f3bec1f1903a853f267c15889b282a70ad44fd40699eb215e46e8858102a62d1c3219371170a0a7c034827104fe06ec0639015053a08e280ad0b3213e42c432883d913f53d662c08153168e0a7c034827104fe0ad47ac4f57856a0aac4e24dd18b020a7c0a9806904fe09c45c28f570c8606ec12082370b5a075c0f6829d216a4d647258dd12706012c84f4f5f8096496c68a4f578af615e43228581053e01a4138827f28e615ec6ff8f2307c20f5c8588423213d2e162c08b85053e01a4138827f0376054c2bc8b470c863d5c9b88f5904720a740f590b3213e031c85883d918470c946114f5983763d5c11992ab0bea01dc05885810afe15ec3b5875d0ed20314a088ce70d8604e40ca80df202a0d8a7abc241046e) (ReplayFast.packedGroup 6 0x1d04590846b08a2470447287630366286426984c3023204749924a1988d623940e38b2108a24d542af81a914321dac3ae87690eaa1cec91d84ab013a03043364a19851a23923a0cb2108d6114490d85c9287208fa235c8e50ec6135426b8095231e18ec0598a1908d64af421884c308d20ff2235c0c91432463c059863f0e82239404a809b09ae13545908a55075e12e424c846d08d62efc5ba858100522f769ad8bdc977f08ec2d981b5120d29561269141046d28668c7863b0e82239404a809b013a135c26a8b210eba0eac2148423078e12d44a084fb04822dd42d68581005228643ae8755051e1cdc136853b263a0d8a50cc75d09f60da41d392e7177e04a452a833126c2286298ec0db09554b9e19e833313b60ac44dc518f8e822c8490d82408e83239404a809b09aa2c843b181b303922dd48c792e7257a1d041d583c7120e08fc4f58f0aa5cf06cc211823f0e82047408f8f0a8e831d8c3a0518f91ca07245908b750366025404d84d709aa1d8c8e091a12512130c23693251c52491a605d35b00c51d062618741075e241a4f5ce2913d52f4e92388cb1c52302a590c8e50c66025404d8b210cbe17cc8c792bd25ce4c740d48237036a2f4c465c8cb02520cf44595367837216541669324a63b4c740da8236a5cf2394590865f257a1d8c11892e694e70dac1bc837b14e54c7698e84d4a57b05ec95e531d8ec6130c3a083af2501463e4728b210c6e18d48c783c89faf101c7eb518f8c6e18cc2f98635120a491a590c0950136199c22a931d0482135431986350c6e06cc0e48905047e463c8d08b20a63b18dc94452b9867a0ccc4e752899c96018411f4b2189ae13543b1874116424a0493fc1c90b65293e53d82b1149d2a4e0ce939894ab29541588a9294a32944547521b8ed61d743b487551f222dd48e1c57b0c8929461588a5092b3257c21d895897bb1dac3b4876300c6130c1d7936894e329c4532836f17b929c61bc836b14e147062c3927e9e171dac3ae87690eaa3c2a656c60d07f52efe65682b1177d44e660782b11725427e342923aa05f020c9444fff81c60d3c168405b80b60f32525c08314953fd689c8efe9f33183c1344f759ffe09c413f90b3213e0f747914f0b8b9e080a626c27f212d30e60aa80a091cb12bca0b88e5187212bc1558333137130e615589c6975725f407989d8928305e44a04b298c1a480a590d36709a92a8e25184971cd92a56297938a928714c49c5490b8a5a4e2a3dec4731755140e281812d0f79227e7ba82751f09156628b8559113d23d60778aca91cb18e4257890b11ca0ad451048e5921601a431c8b75095e2394159899911ea0c9c4f4490b80d218e45ba84af067a239481788f518711d063a084c2920310f462648f583d608fc11c8077234923c631c945691cb0ad425748e384ea3fd243dc27f04e23e62372c529238512be92d84af11e217dc31a863300d21d543b1887b09961b944a189008dcb01a492d84af11e221ec2fb86350c6e18cc37287550c561d8c37b84c70d5a1acc4728ba911ea238c477890b03421dcc413487b80d2496c25788f10bee21ec98389b1099e18d431b8633152921ee03484af11e218d431b86330aa6133c482887b0c6618dc31a8553099e2a5633989058ec638a48e3811f1c9623e65d784c291e31b948e088f1095e18d43728763165211540d4913f11f20ce447dc325153123e60d48455062e062c08d89bd019923c637288f9238212bc31b925b0dca18ac0d08b21098e2a8c19c8a95153e1e0441348ef91e223bc2ca48f98dca47042a984af0c6a18cc37280690ec623e419293b291f34bbc5d784cf25724e1a472c8fb11f24a02471c8e511c64a023d9cf0b043a3fb2257d21b120a26ca092c3b702264c7441287b3107a049424584ae920b486c48253b58b9250e2413c441076e209c2ae4b278b8217f2413c82726392a8e55182af164d0f6e6f48ba307b62caa9d9cb1d055e2a629d2c1b5036608da9c4cd0f0a6d4d562c2858b0c89496ea0b925b136935ce21e84e0947f35cc1bc836b147d4d4e35d9182a5df0c54189811b03fd4af60c580cca57351bc126490b9212242c2ca521b8dca486ca17527f8b1a191290dc6e506622d328fac03f02092c8e1588b22a16b06d40dc83129efb183c6ff4d598eba1d5439b474f90861d3a1a4c51d06920dd409592b896eb17042fc4b2585622c925a6c2b11635241e31f8d588dcb1b9431c93a6920b0cc45a047f593660c945a646e58dca1fd426590b524fe0ec41988b388feb01a4372872516ea496c31e86410c861d745b08b6b120e24147be8b8726a61fd4262852f07922dec1db914f0a122dfc8e1c46f1d251fd65c38a4707021fd428f8b7f0a4247d48988141072d2dd68e18b6107622dd28e1c33d216b470c4d34f7da7124ed2372c6e5177326c41988b3e948b26c4521c33d17051b9614894431efa290c0348bb924361b940d18dd1109e205c31e86410c861d543b18ba9216a4bbc03289a9134626b40f592bd0626175452252ef934607ac964d237046d42d685a89a2a437290c03487252436492c339863d0ec607ac95583130596339a90dc33111d12ee614894431efa290c31c863d0c82190c034876303463744427881725922ee419389b4977317e44d18bb9243626a44da8065135a176495e52c9976a01a432186410c7a)) (q (ReplayFast.packedGroup 6 0x460486048298be217ac90547db90521f6aa6dc5ed0be6482a14bc29725e5011e0238790a9b317dc3c4866a81ff16ac24580d3276d03e607f800301f1535e2e285fc8b33012c3268599045616dc1ee8e729c3b1df40ce8e1c944f289c1588a38a9ab17046774bbd87aa3f12572cae506de28ba470cbbd11c14876016921ca39316848e447f181be1fc21a5c1a306950dce1568372a763183c9d854ab8b5652aaa51c1652945522e3c3948a9cab1b5c72a52c5805e4b12372c7090dc9412e382904aa70f1b7c9c3546f8ba251ba9bdc60d26f511de08c8476a5c30e34970547b80ae51eaa67c039018e533a6f5cdeb1ba1534e82c820920193fde2e58ff6a9a3108c72554cf8fba0282a66c3390676283aa65c1a90ad153260638666a98f004400c8078a98b13940a143f78c1a0fdaa5ccaf108962bba89dd13b2971530e009801b00f1530602b8e4a975b17043224ab395660adc1578baca97f112458754a987a60f7c88c4c818892111c21d8c80a94b0154a54549f8eba1d8c261818309ed49de2858515191537262258dc89f033e04a528f869f03122424a8f809f43527c7d09276a97b12442478fa8a9770abc15b8bb2a9734024872820d20ad4ade1578bb0905702ac2a484e1025a20aa6e4c77d256e3722a5bc5cb03f92ef615782b71779517e3be945ea96b2bcc19e898ea9672664158898695bf2ac41588adea763172c9d84ff18b8216bc2fe4f138b3e0f7402591dc9557261419e8aaa9dff3c4c7f88efe9e273fc41048f129fe3088410a8ff0a5872a741be8a2ea2a74b0c97145df87c60f5c8a945dd8bbe177464952c3a586518aa58c1b703660a3a55bcab705622c125fac1df0b5600dc5fa54af84423c12a56c0d3091649e2777cfef23fa3bf410b8eeea3fb088c1048f109fdf08b410a82211fdd3d768fe8401081a3d72a55c5a30b3a4122837c40120dd52a62e581fea94f40f42039030a3c743e424a8fa69ed716ac8f14ec984323b22773cf6b1dce12247764f6b892a122c7b554a58916410aa43c20b290d528e01f849f2559528679982231de5527e24a927683b300440ec549d8cea1a9a55ac2ab1569526e79a94999de609e478b50d1a1a20f841e98f28a1a343447965497a1ce09e484153378a2a2aee0ce933691c32c3c1588aba91ab235415b82af123d235647082b111a95256a4a8f2d07c64392a4ac3df07c23ccaa49d2bd128203346c2805a9b3b01246ce536fa6de3ccc1ea8f28a6df0f8c9b74ab395660ac4578549195e210fc574542986de50a2a47c96b12ae112c4ad496b888e11244b5548d8c7647dc8c7548b8a5a15a280cd0191e420f7c78f501987c24062a44d4891e8e0f7c7a1548987c60f84894548780924772a42c29d1f31477601791dd0385520e2149204a85f06e4a1754818cea51fe01a849523f1509e3479426a8f316940e150d187ae432a615d0d307ae3cd2611c9f118560ad46114c2b93e211241928c37087a30aa83ecff320f9421e806908704f243d283fd00504f241fa844d08907be0f4c8685089a1960f548724ff39fe6422413b900ea0fb41f48638279200537ae3be8deaa673067499c4dd98efe37649754b51a8f20df41b78b50a8f329041b68a6ca85304ac1244bb5976a50a44da52bb8efa4aeaa34c0130042028295dc44b0c464aeaa33c1a3033e27e28bfd17f18cd3f6e2448fdaa8cb130c26a54638efe19627d0c4891f4130de61b8325143551863be92baa8bf4adc2ab545b867a0c9c45a545783464ba63c092e88cab1dfc32a9455a5864b8aa27c1a3033e066c4be544d89ae11b426a544984aa0e2c14754438eba04e4a0a8366a733505416c446f88de14fa044c76b0ed2183c136939901120652a20c5270e6907a68eb824c809f013c0f4465d8a3a1972a1fc2fb1fb150e6042828ea86b068c2ae54338d0a128c35f542fa82a00a2950c76b0ed22c849508202a85b036c8fa542781ce11fa5e9c5230e692a5681482f7138f452c1eb8f688787013c1e149598a7a15a24a9ca9509a524164ac843d088e254a235c763248e239423589c7120a42d4319863508aa4c2c03b809517a530463ae8763182127c64f889f908762812482c9c7248e18dc3198635284e2412a15c3d51a29509e063846a920b4c2c48284d4a83f0f5459554158ed61da406f85bea81304f4a0a53b3845e0c5a9ccc08d14a9206640c83e4a6d306e407186c2a6b716242c78644a63b126427b52f1a25619348944bc185622f02973c61f25e14a2630f91faa387470c328864d1ecd470e7b2864f1ee1470634282d4a31f02cc2185141815e018a634c75d05160d8c52a4c0b8b6e20fa4e3d2e7138d2f760258bbf805e477a590c05d1e152a2e28a84ff15152956307826c949f16b45ba4a218b920f2250cc0af0236018a4e3c1290662271c51047418af2470a240c01b002e00340f8919f00c511ae59088e50ed61d5423581a909024af44a080cd0ad202746c280af2436392c6d58a4f253236bc3a092e718d11d06a2880ed143112062358b2108a2486c1208741164211ac228921b23824d542af81a911ca1dac3ae8769036602540608cad26ae4c9452a848109f2060c9448c0a94ab23940d98b2108d611448e081a90e821dac3b480c126ae4c940e38095234212d45ee4741964211ac228921b0e8209024e3c2b1138d286615889ba8e83) (q (ReplayFast.packedGroup 6 0xf9ca9485410eba1dac31b94f32a6531ce63984492a7e324a638c4c50992550c1f395290a9210e42248c7129ee49c4a655543aa86315a638d38b18e149c63aa878d0bf202cc9385543867a27ca015c40b005654eaa7bc40b1d793236241843909a61e2ca65430789060c1a63cc5490a8e31242a385430a9231dc224938b18f128262628545191a0cf4504486f87a639aa3cbc5a70f2d00ae01585490a8a151c437954329ee31d462d8449233a3262aa1c5490a8e150c63b8c5d0892467464e54f7805615242a3852129ee31b41d88c48a9ef00ac43784e30a4254742a394f70c6e550ca9ccc4f08923222a7bc439196b02cc21a486f80560eb42a485470a8654e427184e72a8e53dc63b8c5d085232d4437954188923272437c5470a862594a94854109aa54044374cb587ce54743ac954927ba32d2a7bc4e909ce138c01583e72a3a15042b1856129ee10ac214954928ba4f740ca8cb5aa8200c465a55498a8217142e68cbd0edd53de2a083c929ee171465e55478b060fcc1e45539805615242a285470a8610e463a8c9718b610a42b084490cd23262a97c449194154365ba85f924e3171421a4ce3811e0ff25a5c337180d1a863b18429098510b625e842b032900ae0158ce323ed00ae67183e72a3a150427184e709d2169ca9c83f50d4213142b18561099214949388cbd1d5e54bc1f38eaf197a0eb4a94854129fa00ac8d08195085610b4261950d169500aea8e85a707ce00ac01d87972a8b0f8468055418b4e32ec65a83e10f2d49c6a948541081a32fca7986370ede12fc6c246a18d421294938840d1a9149c6aa283ad19c65474a9495390d421294263954124e2169c27480350f2e10341f0919d0b8a17fcaa380a5046a32d2aa3c4bd2a623412aa2d51d0d425504252953907ce338c2d38541197a54be6a280350f2e0f4c1f08e6b1a0212f4a97527187ce54a42a1843912ae54cc2fc8b750dae49c2aa0c4e32a8149c62e292708d43547427186a12a871224aa0c40d1d651a8620684e31d6654742069537106e1ec4350853f028a05a40b28e491a9200d417f91c48d4354dc41688850cea169c38a86a10d3d314e2a18c52991f323c2248c52aa73338c90154fd802600940835405801e50124abc96b12ad1b5e2e186d70b2949c6a7e82be99c7160c67184e307e610341f3951d0a92151c7668eb30b4e1224a9b882f0fca49c43cb800100620ef468293711cdd49c61e983e11cde50046824ce38c1a18542c183e72a5215142a1840d1d9a376c67184c7098a17e4a878c6107c234149698233176e38141498db699c754a41f38ecd0b06547421c8ce30a8a150c6458537092a05946a44ce38ac2132467143e7881a0f9a41ac4b5092e138c8df858b08f10f9e1ef951d0b36175421c83e709121e5c01a8d491c0a199c20586511d82129462a43e787ce127e2008e8a87cf102c1f38eb31d8254e4271858b093e49c46a443f1892a0fc2305c83511110fc673f8e7d294634ba03fc5490a8a01fc30583f0aa7f18dc2194e43807e390a75bc2f91d6d54f625a8e7c9cc7088c731542d82c650b2a94d5292a6954ee2068ec0aa6b10342058ec0aa5354d4a8e95290b0215fc2bd85970a8254ec24487972a6e00ac0188035105e1f949f1840d080235247378cbf1a0a3a2ca9e8087240600a406b952eaa7713f4a9d5271892a125c9385535aa3a54a4a9a52718a8a314224fc49f24e154f62a48547008a015c1de8e6e8f2f12243cb5535aa6a123c244953b881a1004a9d55358b2e102c20684012a6a54ec3cbc3b30f2e54daa9dc57b2a733b0474593e11d6554de2a285470cea117aa9ac0372a6616bc6c15533881a3b32a98c0c51b0954be8fb842b09d203140ca552d82ca4a62a95c087005154a61f083d30b0215fc2bd8579081a100465f8e6f1a0a3a2c901842b0072015ca2e91f7010e00a40628c048103020404387d0a7c715242a393e2aa4f088c26655258f2e548e2a2854701a61182a90c0dd0051547e02583bcaa3b103476a551b8cfa0b120c6c5ab0319477e01780a104de477a1dfc5b90092200c1df87cd25b5156e3be855a8c531c6c2d08628aa331aac3588906aa2f0e7c36a876e94b3024452c51b588a602c48da951180c25442a8ac5f10bd61652a89c6d30ded4afe3c686370ad205f421a517da2fa080a411d2bf07c6208aa88c5d107994afe77e83d51df10d561aa92beaa1f160c2bd85fea7371a241694fdf8b524e6a7e8cfdf080a3f42530c51f0a122982343c68b0d0e1dbaa86c6d70ede1a2c261504189124102a85c5c704011a06340867f0edd54262d886c0aa0f1c1c1b355058f12476a92cc0ab24b1540e3c6845523b5540636886cf0b2953fe27e8568a9fb062c21a54fb8f061cd2a7cc02107f9534e229863709831e1433440738982017c1e7407180e600040384e3d8b4e200433b8e3c842f534c11182171fd1538ea718aeaa9ef0f2451094f58b9a1dbaa79cf910bf153c6a758600a9df33d4153864314414e3e9c78029252601541534fd5927624f49254bbd977a3f52a76d0e309223e7aa75c2370b8e17e2a74d0d10b8a17e25a9d4e916720dac5a954e986ee0db45ec4b63a9ce2cd41bd8b62a9cf0ddc1bf8beea9cb161402d54bda97a43cc24a8fa2a9c72c1c2ec8b04a9c343ac2458fa282930cc41928148a9bf1d743a88664a9bb) (ReplayFast.packedGroup 6 0x4523a3cec31c2e101c740472188962d9a372c54f0aa204fa36dc5a924ce5272335c03f1ac5156e225855a8cc7034c246865d8cea11922b0d29d038115064cc8a3901da2b4228ed46f017a54420d3c137034e14940b5449fa5c204d40b5842d807e1f5a196c84310750af635a86ad0b29055e1d086410edd041e0ce92d48057151c2a28549020e0cb40158c750992280c19e8c7e827f17141e4402baa6a0cb4083802b0a92151c09f84c90de631240ab8d1f0cb904fe19685230a420af209dc13f027510ae01c952a865b0cb408385430a9254442a38c77270e2814614831f17e10cb62a181070a92151c63b802b140a10ac64184d711820cb4614442b8a86041c2a48c4b00561bcc0ab41738b5a17e2083d5350056128c083802b0de2158426b416f88d210d2083c02b2a6a128c015816f093e041c2a181730c6e323a1c2c0ed17f105ce34285410a861a041cf81fb196e0c14617416faa6a05bc24f81070056150c21c8173070a128c4b1851d120e49c41f985950db610ac216451d8a86127c083802b2a6a128c21c85ad23da323a1c2c3af075a0eac6394173aa6a127c083802b0a8a150c2518c8a82df127c083802b0a8a151c2a18439192e259c4b28c8702de05cc64f86af0e0a1adc48387f307e616541c284352a920f7c62e43858a86151c24f8107190e00ac0b98c9f0a8a325c0b78705030a4c720b9c49f0a86151c0b98c9d0a86151c437417382de041c24f85430a8e321c2a28c97005610e40b98a8712ce259431b86630dca04dc1c287150d7617ac33543858e1216541f984f882e71c540b7849f0a86151c0a28173070a0e5428f8e40870b150c2a3802b093e151464b87150c6e051428e84390cc605bc4b289670e8a47ac1f995010d7505be083849f0a86151c6438545192e149c2948c9f150e05bc0b9c385180105be015849f020e150c2a38c870a8a325c2938529150e327c27e86930e9605cc0b787470e424c8444d451d8a8e150c5438c9f0a8a325c2a0867f0d0230048f58385072a32e224fc02b2a6a128c24f81070a8e54e424f8439016606a48ce91ed0b8a4f74066449faa6a00ac2518107093e1324504449f899254d424f802a860f15142a3833d1425041e28e8107060d1a860a0871106c5147628e81070a8e150c3508a1490df112462e46a18a3a041c2a385430662300228ec10708721a84449851d020e00ac24184390a82134c37586f302ae19749ee85790b0a18fc36087050a461dbc0bf85688a3b00ac349874b02e605bc3a3854714ee27d428e8c5f0a46323228ec3810a391eee2e293dc8d43041c2a285471936316c2a281070a8e10e401586f323da112464c41078166041a331c5ad0cc519761ef9544893f148c35e442b8322062c2a084390ede1974215849e8cbb130c276842e8643120c26b41078642041c015849f0f761bac32e854108161a843b784e72a7519761fa83ad0a8618dc4ab840b081a19723ddc4830642135a350c40d197d197676084e30d424684759848b007e352228ec51d0f761972190c10708720c8434bc52329950c862648483057b1af40154107893e0eb415e8439090600ac2a28543020e11fc25a8025086a241c2d6815718c2132434b41078a8a0c84083869798ca1a5c4fb46998b5a1ae234bc33717cd10b631f83c50869041e1908439085a10d41e28106885b00ac31b8429149e055e1ef886e820f0f7c21c843509761a6424182bd064200ac2a083e113ae1dbc34b8eaf1a02122c2428d451d7a00ec2b1842d235a055c08346978c220eb42d6869693af32f42d691b90bf11a6624184d7064300ac2a28543087213243798a1718c20c84331952e864310a41268c35063e301a15ec02b0a8a150c3428699057a132460391c7142e0c7c61a42bd8a8615140158b4b0a820c844eb82bd0d01275e2a286370892329a190c54500561a0c3428541057a1a04214824d06420cb419b8bcc857b1a0c342866f0a8a151c1cf81fb197632dc06a8467106e1fa48cb82bc8643471c4f2832113ad2d2e3428b4a8d3300ac34285450a8610e43e886370d322d2e63084c913ee319419691c718411a66015857d29aa0f7c5fe449f881a127a1d4c3a918b104ee09d80288d2f53e42ca44698316130a1f8c18509f50d26077834887cf050498d402b87e21a5c01585490a8e150c34c8b4b07ce31dc6378c8508d2149c5cd4b4b8d2e15142a38543192e322c2638a171946150c2a28b4a8d331a5c636951d0a92150c1f38c6f098e320c34c8bf087cf10e40158c712a5200ac63683e70a821d543ae876b0c6e31e426394f31d0a101c7664c798c6e1a5c2a18c8e98db151c2a18697087200ac2a48c7718ba31b4638c0b30fa131b62a385430a9231dc31b95408d2f00ac2a4854718e21a5c26583f118da313c224953f19112ff62008e848d2f31c401585490a8e2ff42b08c790a46148434b8c9318d91a5e63d951d0d2e31f263dc5490a8e324c63d4c7d8a92151c6498c7c98f315142a38c5b0a8e15142a48c75089254fc64c4bfd98e215142a38bfd18b611249c58c9897fb00ac21c8c7917fa354a63ccc7918e331c41f8c02b2a3a102c244840107e149c621787d1096a0f140c2870909f531ce608842e98e313242628c712a851c26384870d0b2931c626484c5005615246398c71067a2802638c02b099231c42b08c938866)))) (q (q (ReplayFast.packedGroup 6 0x243c8ce88271259191609287e906624c1c49e41258fd2005400e80790046232c19283310d2a08e40cf80650c8a13240ba84cb0c8e24a44918933125a546c49881eb088604944874695845e1a52322c7e9002a007403c88cb0662067c192802307560ebc11c8929124624e449386c9049a1b540f58cbb121e251415886448fd3005400e807906620c9401182330d291b261d583ad0872110c226918f12bd1a564658591004e0b5c97e89228ce30db4974464586e24ba2283c6952011140e10494ae88b7232c2c8802703d6116a280c2e10fd112ce1f1909c88b70b5c97e41718cea02a62448fde80470c9401180a8814712cc2ae402381460cc419c819f075e0eb41f383ab049a24d449988d90226116c8f68ae127ea05c40ba890f127a18ac49c82b109fe140c75a88cf0046251222dc3ab075e093449988cb0daa15fc00a892d08b607ac5cb930f04aa24f48d28239046e17540328929076e4b04221867088b724b41d583af049a24cc0cf890f08b624e43c08827125112ce42588211ae5116e49683ab075e0934494845b07560ebc1268933125a0edc465878b0a960eb41f389350b1a161c38395170c8a0fa421d8455226d116e4948933075e0eb41f383b7119624d41d583ad099624c41f4843b12d2116c8af913682eb0eac1d68be682e31e043bf92671271028e0518149864a02a619889228147232c36a83ab075e0934192819f06720cc405191ed02ea16442bf8015126623644968b9703d62f7c98780a904aa3f548d288e9047208dc15a85d500ca24a41db84430966415480286c9006e16ac0a440a3875e0eb41f388cb0756248c12686d50146243c49a939f015624b48c78ae1004610e4228893d119e24e465d82b109fe3872051c94502e2243c0518ed713e905c60b888cb075e0eb41f383ab0a0227d448a891d1236244448f84cb1226245c22183b70a0e116c8a6855f228527d6055892c8a030eb41d5918f08a224e20b8c93d02e20ebc1d683e72a56246c28092911096210497a85012522214443a89f507d2112c30f83a3122a518c31593f4aa570ebc1d683e70c5e0ac449a85011d6954a636a8316a2bf0eb41d7855f22bd5486383838b20e954761d790eba1e612248754249a1e2101c86c412d825a142c1be8248aa3724f4316892ca9f335b48918405226112c622d84b0a4e310f49384023a3da008aa7bc4891fb1517e41693a8a447167440885b724454fd61d583ad26394f06317862d115e47b445d539f875618bc318893d233a24b2933d26712792f360588bcc904f18c44135329855e49d246ac3ab23da467446a49198f1a1154334491187560ebc488824d123138762ea8e1c92db1e043ba896c927f1edc49f532188ae4c760598436a6371dfc158865aa36f06243b74ecb8b5646da3f4c5a70cee275c3f4888b1d954bf636a83129ab7151c2a2846699071b8c6ad4a73990629ca2acc7730ab14bc616b8255172d4b9e1188200a5ab16ac0e0404f8b7a013a968c6f725771d6c39b4217996e085a94ec6b30e6d0ab631782ad257549c627f90b08047008c2c692fd013a09a2933c3ab075a18dc227842e97cf11448c742e397ce0b8a8fdc1450a7545662039158a3db190c1d583ad017a10da7d9c18302f605aa76bc3ab075a18dc21b49698a3214144b4473f817a1cfa761c5790b0a17ac41d4eb58896187ca2f4e818a3a0a92539cb4b14e64e7a725d03f05de44b2720c99906622b426e8cfc1204a0c0489a4d8f9b1e0bf41714d8f9b1e3e1c1738f789b1f0b9417f901a9ac747cc72582a69aab1a1c23f4d538b9a1b7c9ee4cbf88a6199a65ec44515d129fe27f85150a1e29fa28bc517033a47ea65dc7830dee1acc2674cb98b9a1b4c9ee4cb784364fd2653c05713792b7ea59832515bd237e2208c0e91a7237c15888d299472b441588aae9937326c5544c9f815618c476b4c9d95ee4de45804c8d8b56323264dc8e518bd2dc61848b7092ff2a0c4bf80f313b532663a88690992f4d7c0d281950126467a644c2b3056a2c3a151d1f3195a0a8a30cc57b0c310a8e8d782a293d327a41928c8899271a0c23f4c8f8d561ac42ca4c8d806e4ca41d94c898636276a642d1f3235d320e1c08b4a98ff460497849e997a20cc44f44c7d8e66542263dc26904ca184c1b141e784ea0a4c30481e7000a094261ac58b186931e605980ad07f531d676f80a098e70a246ff4c6f868a35541294c6d843631962d58eb498bf02c41534ae1816618dc22987d08d9b11343668dd081f32b8407c4c5b895e1992625d0bb05d23ea2624c4e3284d30d612c88a29853184427383fc98431074a884c0194b20a141fc408b811610841fc4bfd8b0a15f42fc4bf980aa08cc03c4be785d60bf41808faa85c70b8c17482fb21fd0b8e7e182e31f652f360f582a69737112c70e41e983d2471a5a5ca7327812a1e9c080a494ef0a349654a398b0a15f42ff4a158d120b62509c67501a6363a504c34f05b128160d4808708661dac31f8110940706940b549f7807654824fac44b25cd206e176901089c3206c27042c38cee0d1416149e5a84e09324ebc0d52a35259e2fb866692cb17bc2fa859492af16242c085f89137188c3138c949127160c2bd85f88b7f0e7c08b85bf10df1b5418a48438eba0d8a41dd2810cc9041600f800f02091fce3c486688e971bcc96841158c62) (q (ReplayFast.packedGroup 6 0x17fa122c2050b0216244568789052e09bc4548439048a24a43ae86688ab306742ac48d38c5e4c6a463c8c711a524f61c589dc92730da46c7493588a22812161c2e705850efe10a83be92671c14a2049318b3e398a0c6c037031924b62d694d4925708848fe48d9810a2362467c593119d24a69328020924f00dc96a492581c62822491c59f2a4d247e22792be91a323443ed4027810a009a48ec02b1a65246e0158df0922f00ac678491580563a7a489c02b1d3524460158da2921f00ac70d490d8056373a484c02b1add24160158ea091ef00ac73c48ef80563a52476c02b1d4923ae0158e5891d3005414887db2525239e640917e91c7523465a48d998d23df2467c6d913d5232e1ee909a8fab1a0c3ea48c98a3649da45ec2251e2522e62e592a091530a5c0d981b50822031c250c5031fd208547794411836606dc1a5d49720110a5e1228297013a0d2c484802106d20e9e289829886970d2c22a88fe852f10e414b809d0697008447f816908210a5e04e85930b02163c2c4844711dd0916010838f03724b8414b832f0fb6249412288e6852f250ca69832f00420da43ed8937052e24aa010c7db036e23241d388cb069622a4a6981b3036e0a3c45488bd0b1e00841fd904b11921f6c0da81b711e623f41f4908f20c60a4c85f434b917222f404e8903119e23241a588ff25e61ff442981a31152156c28784ff11ee23f496f84a0869722e445e809d1206233c1a588c9115200842c787dd08a20fec46acd6d218d0d2e45e809d074e232445487db0b2600940db85310a6614ac23f834b11aa0914849848b02ca3e5246ac8a9117a14c427e809d1192240c47f88cf08960a621a5c7db12c2258c1a588f6894322f44548593004a36cc295813724be1cf42508a02919722ec99f43a7917a06e40db88a9250e23541d384390fba232a1d3c7db037206dc454928711aa254415888c9117a00842c788d9129e1f74298845107f6252c8258d6d074e253246cc7db037206dc454928711aa2544158862f117a23240d191530c46027447648d5837206dc4549287119222f43ed80210b1e250ca69809d129e0fec46a88ed20960aac4a684ff053123564a7843d1295233e15887da91972544225894e919323240dc81b711524a1ca5888ed06ee2492464c1b3036e0db41b5828f11cd22dea2d88b71291231e15787da918b0ac43f448bfa41a156a45ed4b128d122ee15587da915322a445cc7db036606dc155907c916f0c9419388c8915352c40dc81b5115222dc97e832511d522dea5888e70b2606e40d9858126a522ce0dc81b525f922be0158e3a915b17fc45647db8e4a1f6a456c1b3036a3bba455d0b9068a420a453d5070721220680b82df1efd20e6311861f1211137e0d98581036a162411b85fc865b0cb426f482184e2313240cc8e320491fa622592e48fb722b4198890c8b1b05042c6474d802a0e7c08f86df062a3614041936888370edc410883908361d34a0746f1990a4aaa368c64319591b2e25a8cf48d930d8c1af86b58c2637fa34ac0b3279919c637586f10edd08362dc859f041a17922e9c6d10ba5196e322840b08024362322d0d7080a438a2c8c0150e161c3ca8a458d837206dc38883668b0f13ec27a87050a7d15fe2bf837b06f22a122bfcbff0702297a2b7c11f0dbe0afa270c3d707aa3d1a258c0150d5a1ad4980445b8b4e0eca1d7c62322a50eb6241856e8757507c5c241258f124a7a013c28b06a9008e36584b0802b009c01188cb075615fc00a85f72112031c9b7401588b6031c2bf81250046116c00a88c704de009c46586e307560eb41d7918f211222ec11a86f30886437c80490e1015319d417b80370151116e013802307564344465845b0de6175400a88c727821dfc01384390cb61384440858710a650d44624587804e005446584cb0abe22f4242951c8aff0054453832f1165116e013802307564dba092c45b024a005446380150b2215fc2c685871752009c00a83ab233a241446281a325d20ddc45944e1804e008c1d583af1e5e0f5c86641258046116c364845b002a16442bf858d0b0e04945d4445b9196008c00a84cb076222f21d3c62f09c2518a092c125002a2312092c02703464ba41bb80151165009e00a8027024a229c15788ae824b009c00a81252a06229c15b88c6824b009c46a83a7074a008c00a85910afe16342c383ab075e229c45d88c50452089c1918441103222dc1db8124804f009c00a88ab056a0aac46388af251e07ac45b831b1165009e1d383a50046005446585910afe16342c383ab075e22cc013831b115e22dc158824d118e22fc8ce85f71176209c98388c482eb1e242fb929e82930a241204125849a22fa013c0151196164401388b3063622dc0f592f125f9008e45c8015824a05d446584c9002a008c2c8802705ae052497e81d706720cc446c8933125224b40f5890f0156116c49e82b125821f6c92c445b91960eac22a85f71b5504962c88023004e0b5c465814925fa0eac1d7824d033e0ce419888d91272249c0f58781121e24441d583ad0562049421c8445231e24b2092c12525d223a41b7809d119d049615a8670803b1e242fb86f6802b0cc41928023003a005403c87e90d2a08e409286451226116c4914913833e232c00e858707560ebc101824d0daa32ec4b68911875624a449e89391266) (ReplayFast.packedGroup 6 0x378ca3f4c1f83023054689449d9d421d1c24a848b1a1a127467c4c159d424fec3a34a13808e3a843a3859d07c652b46bb849d1cba362c1768d5c8bf715f42fd46c18a9e153470686c10cee19d469b42ed8b4e0bb20c0d22709060a1c75087470eae1d9460f8497094a426c72286f70dca06041138e0d0dc6011c5098d3b1a5619d41eb91f894271b8c11385a71d3637e20c0c2870eca1d5c72286f70dca489c3718c151d421d1c252909b092e060424180470a9e15444ca8991131e10241db8d2b1cc2169c5094cb18b4e49e260ad2271d421d1c252909b092e307c2418287008e152c2a78123213a32cc69d86e50cea30546954c1f9a0e101c70b8cec982b0f5c69391f8832719dc1828c1f23563ada0c0c2870eca064c00e818083273a843a39227092e120c1438047031e1d940949247062e08c43c88cb30dce343475c80d31da106060c9854b03021544a2542878a96153c14384ce97770a246ff857b246d1db614492388ed319d45dd475f8b0a1afa360c04723f23832201cd69009d0a1e75084a30e8d07fe0178049041601ba0c4c4a30d81059e10e8c8c814f003460a4063808612a43eb404780c6011c0c7876502ce0c54053416780c6059c02385af0eda1da43af81930eae06246e78231242a074c006801103fe4c4c743418980c6011c0c78765062e029e379919680c7059c02385af014e075c143840319620b84179923d00861d940c783171b4206cc3af818900c63842658c167008e16bc2018043050e1d940c780a703ae0c5c6d081b30ebe062491e8e4f05b638b4031c0db24920d9412d80290dca018a2e9c31b1315100e0b380470b5e100c22cc04103a5102668683d71ced100e0c78167008e36843b280a703ae0c5c2a5854f040a1b9426784830806343484e8e7707ae0c6c4f0440382ce011c6d082f9198e34ac2d383d70092364a143c167008e03de2d79236814f059c02385af014e043c98282311b7a0be468b40a782ce011c7508747014e0be417082f301ee43346ca810d1b3103de2d787690326345c69282310b8e0a1c0e982a5001a07fa053c167008e16bc3b481931b7a433411885c71a9e074c178800d1c9e100c0ff404782ce1e442048cb305f20bc422c8047014e48fc07b8e4f051a063c3b283d51022202c3d385d3251a4ecc8f245d3a13a3ad4686445988b21d943ab86f7031e075c18b919688b3059c65982df05e216c40eb8ea10e8e152c2a684a308b2174c7678e108ba73a843a384a30b621d940c7831703661da43af81890d0a542416a82d30e6600441b291a503a60974626823f1db2174a22ccea10e8e116435f86851c21217e750885f0e8d14e637987b882cf3a843a3854b0a9a14e46ee8cb11b160bcc6b08167195532c629c8ddd05ee0bbc7278ea10e8e059c65845398a723a843a3804710bf128c76b453990be424c75087471bba1ccc2a5854d094605a429c4ddd9bba362c17c8d129bbb0bd417b8d4e90bf1d940c781d7062e3a843a3854b0a9a217c2528ddd05ee0bbc9f98e4e9bbb217c7f48ea10e8e357406d93c290bf3a843a388331d1237746ae82db1ac10bb6176885e9d6b08b4016806f0c0e3ad284ed09d1a9d43362d78231244142760918d0ca13700d40188cc6a127424c17a82ef1a49424e68982f11ac1418e18289d6a0ab171c9734fe985c20b746c54fd5865e3e6e198898e9e27171c2fe4ed39da60ffa07cc03501f1378e33a86771aee39746ae4d379a6e378a71ec2ed1c793b5e379926c9d870ac48a94d379a6e37e275ac04901ed3a960d18e1c9d43385c20784051d1925de3b1938c90830e742a587870e0e0cb20a6c38106e225da097c12f087a2104425814c9d3f44fca1181fe98df19dc2d0871b0c121a9c44287d30fc631ba74dc2f90246284a74ac0d30916118a603c5130a12301a73cc7c128f139b631785e8916b0c6c45a4e639f523e6c1758f7680c7063c0c980629cb316b43604e3380be38ca71dc77d25d9387615a91529c37024430a82689be30ff4308873a875f18b415a83ae9b9f075c2e785c7008d368e81382ed202502ee05d80289b1f0df414c4d73a8de464ca8840018002001c07d4d6f806e08849fc8eca88cb034c2324d6d8be2164438481429a671c1439b4c39810630e2678d20307cd325e0f49511270d323e3b187550ded31a62ca888f0bf117a62898eb48bcf171c0da85ad0dde46f434086130b2915ae2f4856b0bcd0cb62e494f480470cb40114015802a325a626c015191d30d600a8ec297db005461a49f7802a27da4b2c01512c90af600a82bc885700542154709802a1c2236bc0150dad20ee00a883a8277005409d4be7802a4e3a5efc01526c52ea600a935e970b0054a6d4829802a20a2551c0152a01282600a932a940b0054a8c49f5802a50ba4f5c01524d5277600a9408826700540994481802a12024b6c01526cd241e00a890692d300545514963802a39b24b0c01517d9257e00a937c92a30054980494f802a47c24a6c0152495252e00a92a2929300549924945802a4a02451c0151145250e00a9228925300549074921802a479a458c015241522b600a919e903700548d046c3802a1b0a014c0150051165600a8594865300548de861305790c7640d9000848b091445a833512410916194831d1161004e1028013003601e412248a9830e46da14bc5810b12))) (q (ReplayFast.packedGroup 6 0x3f04897848b03613ad614e829b2266087c04283a1007201545f380c50eae1d1c7e0912f1d4f122c17a8c6499e733cc7e04ea18242065274bd11907c63cfa746c2b518a93a2602a89bc9cc30e8414e85c71cc13a0616785949cf70ad45684bf197e244b273bd11707ae3d0a730c5f91a2b2a8c32e486b806e167c68a886910d61e9440487cb10b6224407892c49cbb0c0c25686e087b30f6480e4e5b897a0f2a727d02307c63bda722c765264d312e02485b91ce5098e13783a31032386c1318ab5a03e101c812426384de206470d83a3189609fc13193c91efa37fc7a491230b0615ec3098ab51c8a08dc2d5854f15c2544488d804b07ae364c424840509063f049ce91309c8b09bc6ff86131efa4f2460a950e956b0e8c13f82631e92090489983e3279d098e13f826f1032386c1d18c4b27923df46ff80c71c8a448c63885830c2644ac9b8911b082a2ad411c8c1504c5391601c80550d91208617c90268d9337fc04285830d92099240cc3a310422062719c7f706c920861d188209c5b173c1014e178eca0282364c0210052080c09c82c90d91098e04282651bfe008401c807513ba1b2413192469c23036c0144c4b8436083c11382291fd63bdc37290228e3f1c6438f90c8863b312c18e4e0d9d0e0b4c08b8bb09bf322c439a4b4d969a2d026f9c2f505f240426f1c2f520110fbe4d1899f134e26a408a89ac84c70b241318028837b0fbc0de4ddd9b7a0c5a6e8c81b0985373e12e86169b7b1d4c3b186689b5b052c38f8a689b4b037c0904da385ea0be481f4655856219525d8d529062e170c2fc4af997622be2625c3011895366613f82751ff9365683f90d29b1b402c842827921e134b626384c30ea61d6c3b187670cd2284a5e5c5a9006634b24eac9d5064a2f2a45ac33111691fce134950f04d23e642c187f30bf935b6107821b1fd90d2e0d5834a9763238415782b7156611045d84bf186023ee246fc68905a9006e00c801b002e17ac6b64445888a2fc422188de97e311145f9844d17e113c627888a89b171c2427c4591873a16442044d7788121cd41ce83949ae30bd416e8fae888b2fac5f1844517d135a609e8d67827200a26b0c637164d217e42f93269abb4224a6094949aab48046a7c40d0802437269dd49321a134de22991b89a6b045c0744cbda43e0d82587c1a50ec90b8e1718da31ef52be65878af915de32d465e4af9889a110c65a8af8961f2bc45878441196a2bea1f8c3f30e1a0fc421b434784be04f41a382a49a57102402394d09a4f107494a4d2585c2418a02cc05d00b2065268bc1852422464431d84349a270f8c1128c649a1b0a247114d078cea3a520b6cfc11e9208b488d804b07ba33e43cf87a70f26202c43591a9277612b468385b71e920f742ce8811249e345424186e3087e05b42684d079e9233e43d3880b0922204267cc04b045a0f74091802d00dd33ce89a8dd1092a3192390c43f0e4133b62d392a890031254400923508b5336e7fb8e8128dd33364478155032912a625493c2998f39341758e0e807700ec2a64cc1998212142478fdc99833f6c7f04cb3996650ec5af4cb38c464112266c3fb07f2184427b432b81921d5a174c5a905d200cc9d6832b11161f2c266418f818a02fc0c781949587466456183270251011e0238e328bcf011c2f3432d808e0cb2634c04718d10ca602383288ce3011c3384c6d808e4e6a60fc0471aa92dc60238b70802b011c00a4ad3808e2b4a60ac047236128560238a1482af011c0ab45bf808e16fa533c0471b19284e02394f2929f011c8174687808e1a1a340c0470d01250e023917c9143011ca8b488f808e447a42fc0471b591e460238f908edf011c6604689808e1a223b2c04726111d5e023894e8e8f011c9ab46db808e299a028c04700a11b06023888e8b9f011c2e7466d808e228232ec0471285180e02391bc8aa3011c8f7454f808e46ca2a6c0470cd9152e02391ac8813011c3b74195808e06521f6ce07082e52821dcc0470d0e490a0c7c04702aa19b20c0c0471c660f32023c047081a100470b8e8c808f30542048181008e34d20c0c18f081206041dc826f1d3a35c410d8df2808f3a843a39227092e102474b80d3090600d40c0818f077209bc74e8d7110be3a9c02386db0e2a180a0c7c18f0f224a5c67943b9982a15442a78181031e347c0238ea10e8e152c2a684091cb634d442f80351d4e169c24a9227092e3a5c33a80d309aa1b8c7ef86a51ae2221401e8235105a2fe49978e950cba36941dc81ad10b20fe41f68e7a8c0716ac0238ea10e8e152c2a691fb0bc50a1e3428602831f391414386e31d421d1c3ab854b0a9e1d9437b84cf0906129424b8a13031e102469a418f8302011c0c78765006a307ca3f86c124ba31b418b92a71bc5307e0c08047031e1d94360925d18da0c5c9538d8a942706040238205046a31946bb8d132902362a372c05504664c0a24ec5850afa17f2204c0c703030a1c750874727f610240c08d0d0b52011c75087470a96153c66384cf09aa127424b86e319f219d4352888b0f963b2c10d8cda881306040238ea10e8e1d5c2a5854f0eca00bc11082871426489c241849709aa1b8c37b86e5081216a49ca867507ae3982509c54b23aa06041108047090631920c0c181199a391460f81230dc6011c50987910dca1bcc6b38d8b07ae) (q (ReplayFast.packedGroup 6 0x72c11f81ef03d60a7468a924684d709bc32791a504de01a463a415384de193c058815304c700f411782732349054e058817304de0e6c0d2839304be098432782910fb60e840208263234e05a40b1826b18be07b40148747095633d40a98c951982048c7734fc78e8e497a746c731081132567468f510c4e0ad464a415382a64d247a84c31941a0c946184ee3865a0f3244fc89f1dd20f5c7e3489f87c60f5477146dd8dba1b642ca44bf896e12fc0ca83530732050c928852709e521ee43d889e9f5f1844204464f8c9e08e27c8c78b0ad13c8e13788e5263e317a78cc0770141208e411827f1ea13b7e2bd8ce69db3317c3ae876300ea01dc05882910fb60e84a0880c50d8627d43a386909cef12fc26a426b85221f6c1d0826b10360d4c0ca41d1807a07440348c5e84e701a4153417382e609bc139923897f339dc1f083d31e7d193e0f58be68503471c26a427384de05cc91b857b0c9e37fc2d78205004209cca398647197e532467992031e9e539c5fc95111f223c6478d911a84e709cc7c88faf07be031c999427384e60a0485983df07c64ccc0638f228c9f09bc0b9923700d23b7c1d085af0af615e4020802118be4b74058822f03d607b4673802902723f6c76c864f261619940ec80c9125246146d281949db3522474b80c91db1193e1378173246e15ec03492dd19ce04e405883a10b5e388c32790250192065406f8ed706c5409663f902397d60cc44fd4fdb82e60104010826f246e01a476f8c5f03da00a411785af1fb6539c67990229fb70a041378173246e15ec03492dd19ce04e40588edf074216bc02080211ea253bc40d8195019206949658fdaa04709bc0b992370af601a496e8ce718be07ac71194e70e0e1cdc3c1864ea03f05fc0c880cca03b03340c89492a0174e1c26a4ffd8556294a7f5c7590ed619927d7cf191fd60f8c7d74feda95244a41ea91169ebf206c7334f51a2a20f8c1ea8f509e3700c42ce8f5e89673fb42598f1a9fdb0f541eb8f209fd70f8c8994fe9a89a51927eecaa30ded3a5e2708e969fb71f44a888daa9f5f09d484a4f91a12a09d489945598256156278ccf4904ea3c627c2c08518f53bf6647938c9c9f1b5437b4cf38f0a199403488e5128a1aac6474bf984ea101c8474be7856a27a255ac08707f602842c192110829206629d853f0e124fda0b6c16d2265193e15a8e148b0f161c29b441583ae07ec0ca88ad12850f663c1873684fb010405881d703f648542bc857b00d23b7c96e80a104d60ffc02e876484c701a491b417384fa05cc131826f0162031c1ec928f054e01a420a864f05023bf4727464f882a09f4137826301620f641538069251e031c0b98efd28e9105613e826307b24a3c063823728d50f6613e881907b2114c8d7817307462ad21ffc201175222b40ca43d984fa031c0b9864f07463bdc81283d7203a3084203901e859f00645f3427d84c62fe48f9827d059e2064042817304de02c49478db9054e01a432094c1041a17f4a3583ff07b2408a1ffc17304de2fe413180b1054e01a49478641103202146dc827d041a17f4a1891f30eba0ffca6082cf050233cc8168415206d2fe613e8bf90cce3ad61198e8897f309f401c864f17f20b3c0b98eb505020f7c8114eb587be4122327c2b504c651ac0f59424859f05cc8108281207909f6131827d02e609bc058928f12824e8415382cf00d247d475a864f1dfb08dc593464f9dde08eca18854084fb09f40b9864e84fb098c9d0881904fa0a74334878502e63334812840d204109f61318173274209f4327d47705023bdc1f0902084fb05cc131946b03d609f481290210c9e509276cd45d03293b5e3ad87510ded2d1e5a383df07c23bf2666c37f06fa29f20adc16102b606521ffc61507fe3334277861524a233345d783629d9f0dfc1be8a849d6f032475b4eb981620e8404c813525c21d944a580591036369275ac1731f0a0a047bd4ea7896a4a52167c0211b720a9c3ae806906c60b3c4a64cf385662bea678cda31efd3336042861524a233c41ff48bd87ba3d7a13ec2b506fa29ea138c0572a22358a0d8c37d06fe28ea0b9c26304de09f4138827f212e02140d880b102e64a3c153914700d22c9c11b820d8eba008401c80c500ea27744fa836282e706c413f827d04e2425c131817301620e842d5820d1e924dcc1eb83e1223644ac03086cb065644bc7e080d30246122c17a93b6841b031c119912b194e0f4c88d417384c606c413f827d04e2425c13780b1074216ac1068f4926e622f406481732236012c6c9848319e600fc195805d199933ce2d588491f8105ce2e3829d01620e848da8061065633cc2f38172917b08349b985c7053a02c4042912b128203340d288bd18321f4413080a123ee00fc3888cf306c616b43429272917b10048d79122841b0a740588085074200e402a80c517ce1d5c3a38fc1225e086c75341b184fe09f4131829104de44cc10f81b123e641a405882a711ca1b8c75a87cd10ca22f41064eb5a7de2f6c7a494c1223506c613e827f226606c445ec3df07c644ac0638f48836309fc13e8271212e098c1378eb51e920a6c899821f074206c406488bd1d6f00fc75b48bd9f820bd463288bd0916446c365912e9d6f0cac61c805883633ad47a4829b2266021489580cd034a100420580a1224644c401f861527c2) (ReplayFast.packedGroup 6 0x153e2bd854e917716bc982481596562e8c40a887b96560f5c5d148179e9e48f411b44bf8b8e250a15acbe707310aae01f8c3884ff048c07f41a1897e22ec03c826f034208cc13f8c5f00d225344968ed884ff0684063807904de3a7425f81731eae51cc5e186f503560d2c2238ffd0996532c15581691ae6076c69641aba79241120d0c4bf00f205cc13781a1074206ac2fa86f3247a08dc40b887b08ae251c2658c2304fe40bc0918d99056a2832611c027010a521460a487b87420a1432180271829205e03c823703d60e8425f88bb02e609bc9d09225204a190c14e8c23069506ae79181a1897e01e40b9826f1eae205c5e181a1099608dc0eb81fb208a40dc13f41a1897e01e45e19473102e3d5c0b9826f1ffa111c11b81d703f6411413f81ab0246030422b887b007e058ca1681a0a08b009c7be8c14a06f048c817c87b02c6076a5e1c4bf1785213e6ff834a902f01e40b983e58b5e48f20d0d4731ffa111c0d0817304de50dc1b48d73014214540438557109e213440b87b702a20f9421b875d28350f96a3980790baa0ed409183e4a05b0a7411b502b84fe048c43d49f793ee02943a350258bea1bb42f7865d182a0e5c73bc70b0e1e2592696c0ef10f52396668865c897f01e42fb8173097e05a49c584d5204a058c0528093013206944728075017e22ec49448e580f217dc0b984bf02d24e2c26b84d5204a058c0528159012602640d2826f11ca17cc2f68695030234b4330864f1cee12e440d84090956164c39486ba9a5b135c26a807904de4af442f8d2d289a22ec01444bf84de01e42fb88e51232135403c85f704de239448c84d703b251a42f985ed02e60e441ce902b0cc2114c06480c1097e2f9c3ad8e770dae185c327814124252f9e1ce84090aa22f9a25fc027010a12fc204502b84de01e42fb88e502e639ec33450278dae1b7c101826125a540960b980790be648f280cc70b06cd054e3ad81528397135436f924680f3072ca648078a02b115426a9387248d3ff615a945897bf024c5ef41538c2e1b7203cc0791eae0cc40a94ff593ba206c0ca47118e2251c26f6cded202a0f4c8154fe3929e02827bac139032a037c1b34ef1928a18cc3ae9215234a08fc006800f1e1609a46444cf38d0e497a411d511047d072e0e58feb0cce33cc0d2807902e609bc049809902b2193c41181b3247a48e44568579128608fa411c1cb19e60694049809902e605643338feb0c9e090434a88229d1b3a3446f482380f209bc46893cf1ebe208a679ccf304de05cc0e58ead00d2485433380791efa4c9ca688f75279d33ce0e5817304de0e6c12081b319e53ab63328e7b8f0a0e6a4bfca8312fe2832439c68124751cae02383ce8967009c1a98bb284eb193c4a78142839705cc778804104de50dc395839f1de201040d9807928e609bc0e5864f0236047c456808509663ab41e741cb8e560e7c77880411fc601e4a39817304de36ac0a991a50af215eca498dff034a40641c88f5704ea541c6a38e7b03951cae0b98ef1008209bca1b826f02e63f8c77891a700f251cc0208873234a15ec6ff84b30af23fd439548738eb20e743b088729feb5174327472b9de205cc03c94731fc6010413791a50af637fc259857d0af2407ca4981a50e553f8e03c94731de201040d9807902e609bc75883930736469409a81a5012615e42bd8dff0966524c02380c117be0f3a778c07904822af2746c30b047d2ece2e7894285570ad41558bb29cf703b46b9c2b51ff91cae1c881d905aa541a13fcff504fe3bc2336c72b1d19193e06480c10329054e15a945280f3054c6b9807905221f6c0b9826f25ba4aac3aa875d00d219b44a6864f191135ce03c92d300f2054ca3592ab00f20a14a8884b299371b742044c8987260b2c65e42cf802e0b3a58ac00d1dc5105e02383ca856702641ff427d8a7e14ec24b83e680f301e413781530cce031c94f878905221f6c94791b5019209f420b8823296901e60a982b3034a0e840b9815901322c540288078962b021413781530566026414887db034a0e84058817302b2065440d8b1523e60a9c034921528d6399c4114b15810a09bc0a982b301320a443ed81a5074202c40b98159032a22b413e841727790ace7f1826f02e6009c99390250566193c7ed42b39fc609bc993902502e6009c0a980b10742239464d82b301920e441a68353238e065418784090f0e1352159cfe304de4c9c04280a1008200e401f902502a60a443ed8173257a48946b9834d04c2471c1598417062a322436e84d10d6e2c526b9c26f02a6021405080391cf6326c9288d72a04b05cc013826f02a602c41d090250f063b7c32782a6a04b054c4464fe384de0e6c0b94fdb8f062282327c6410c9d39ee6d5946a9bd307648fa4b159bd2112c58a42b3856639ea775c63905221f6c1d087891546102258cc1a909a92b8e4ce8b1911420c945714b19933a0cf458c4edf8b9e08026ccc4911b3212548bc4cc18922330264accc1092a45d25f3c70b0b290b3e00682ce82eb1e6425584b709a9054e0a98175262e054a097c513025d12ce25982751ea1054e0a98b9717cd193e14887db11ca18f4139cc4d191d09ae97f83670e1e16520e5cfe307c63baa0a9c64f02e609bc0a981cb071a098e76f923c8397054c137864f0162098c14887db074205cc1c8826104d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x266a0d8c26704de48e406381b110b24b4c14080c101921154229826710d601a483e826f056a3fbc56141b18502031c13381b1117909a61be8b4a83634e141378269010a06dc7f580c10192099c034864707da0d4c36482b3097e06c404c88ad0ec912fe9c287850ede4a7c7cc42b3810a06dc133826f277e339c8a381f703ea1b0415981b086a702140db8feb270a12fc1a9834d0c9e0c4c456948501323ab225fc4bf19cd22f61f68ac285031154229826705022234435c67f00d241f426a811f238e325c1a7864e8503099ca8780c10192115413793c91bfe339c947886b16e20a02435c5c72a164734722485980d2526a134c085036e03040648453236a2d44134800d0b060f32411c0691b2a30ac1eb94988cff01a46df8e0304f2355a30ed1c7248d0c3e0a6898284cf0c3c133826f117a199a133c267061e1874229867f018e17dc034885910464dba42cd4df10d519fe18784530c3a099c010806904de19fc8da80410182032442c8feb29be2d449c992371c4615e41e683c9030212d4993815514963e842558b5296a302149df8f5f1c2d22f62f992368cff19fc187861d04ce01a442c94df26de21ae1378e2320ea539a42ccbd1061d19fe187822f2029187630e896704ce01a430e85f7218a0c3c323820504de114c2ce867f217a544482988591e4e0f8c0188c4a90b3114c8e792f88cff01a433f90c48c3b187413380690dc11876133864700d2114c30e90c50b3a081433f90bd2a22414c2dc80c71e4e00c41f180491ce519fe10283d51e36031c793461d84ce0c3c229820504de17cc2f68231046a197c330861d1bae0f3230ec069218e168c793803120a601240d68de5217a30b42de83d7108a01b4204879f0c3a1e4c3e6885923c2013c3378e5c861f19fc2fb830f0476075c0fd82670c8e0814034826f0cce32fc83e80c12a223adc364806926de21ac8068ef31e364012435c06926de0a0c79a90f521a621ac7d346c9a006431479390bd0b3e00bc45e467f861e08dc133806904de41f404294850cfe19a43c286e1248e07c40f586c91c3602645708ccd2a224342370d0c1081a431a33fc26f061e08dc133806920fa0214a428919048217b42f980210cc219fc0f881eb1bfe4efc2a8902709a919fe1878241046e114ca88806904ce41f48d7826f03ae07ec6168c890cc20214a4285ed0be60084a738b850e76102439b867f0d7e1b842999327204e2d42644c06918560a0c61ccef307ae4012616d0c7080e42fa187c30f184b17dca64430f818e0c3c3334bb39b8a27f419389e084ef01a4804827721050c3e119928f04ce01a4137830f20f9099e5d9826f04ce30940d987890bee4e3494f8c351dfa18cc2d88c4d1de130965d982670bee09bc611d30d1df92ece13385f72992090245bc6d302410ad6a6f82b50eaa1e1475683930eca1fc465e42b583ae07ec716943d1765099e61186671846099c13788b708aa08fc1cd8c2509a9099e15a804104de099c45b8c23286e3fac32791a70f0a1994668816925a608fc1c887f12a0d308e5e882b5856a199c45b82b50476114ca8880c908aa099c969826f09aa135c61193d3184b075c0fd81b50126056404c881b0c9d308e3c2866512163c2ca1e88b8921723042b78cd091f301a469b86690c66480c6aa42b5916e0ad495e8941046e075c0fd826f10be22dc11b85ed04ce4b4c10182b5257a075c0fd93a50be609bc3fb86d709aa246426989451216322236bc5ed0be61b7c8e386d70736471c049809900520b241c946d78f0a1b0469b8ee311f10ad645b8237274a17b42f9826725a609bc22984550182032432f866109aa1b5c15a809302b2026420a46d783ae07ec20486d70dbe185c716800d156922de13780c7116e3a7433348b7a992099c96986e5017e031c062807700ea01a413788b7271605a4601d2cd1aa922de1a5826f09aa4e1c45b8c030c6e34dc040875912520282601c9f1064a0cf4612843b18592f0e11994c884cf4cf413344bf8d820e4a133c1b704de099c33380851bfe4efca6480c90182160c1a98241047e010420a44b3818a2f0a133cbd104de0c3c9df834d06a64f242f685f3046e099c3a987850cc20e6c95e81a5062a12fa187c077036e4f247be8085277e031405f89191fea1352133c267036e3df49df83530cd22f9c064864f061e12ca5e8c5f304de48da55eccf11b460bdc7ec48d18dba0c52237c3e11dcd0ffe1a682d30b16339a15ac5f30bda1d6c5c282b4835712fc11b41a1862e22320b9c59525fe257a03cc46f0a7501a60d580b10742068413788d100f205cc55e81a50126056404c83ff054e4a3c03443ff8b8e01641ff4abd835602c41d081a104de01e40b98abd0c0201a41538c2325b901a60348b26957b0e84969928f0c72009c04285c7264e08043f9866108122284187950f2842193a3f9ce7b23b517fe2f585910cba0e5a0d5c26f02e606ac0b18de8835706840b985ff02b20694a06826f00f206840878173014a1fcc6ff81ab2a1d1fce1378079021e40ac0288bd08bff09bc99381a1281a2af4468807917a237fc9df8f7d0fe6160c2bd866117ce1bb42ff4bd184de01e408789bd20551fce0d0826f00f202146ff857b0fe52f0e05f854b0d8525ce5ca8bd117e604546014897912e25cc07989b89747169c2d585a320992cae2d687291425) (ReplayFast.packedGroup 6 0x4a3c25f8013024a2ed40f58aaa824b028ca8186390e4a12fc0098789024a17dc2f885eb130a2ab45538d37064a2a7c54c86d5025d049609280a3904e110400980a308aa4e2c0d4878d23722a6c2ac86d712a6134c2908453060e067c19e8b2d16d62dec523882b16fd0c1e3bd89b5136e267c4d489ad12e226bc18386310d8e1bec1f4874f25ed114e229833d255d1b5e1cf878d035211549c386df238e131412681b50b8e44fca13868f0be61c244a284088ab3495ca00931888a72d8421d8b6a8147004c2208a4508a62a6c5c19417133e368c4d480a30ef6068c7164453802611045c18a9b073e209c570919d08a6386c2e28aa529264af44a081a510be51a41e7938728de46e43a886d71c661564521833d170e381c523851326722d52552c6e5270e1eea413c44100262a94333843908a61154a888a9b282e028e0519155104d2e0e611833d16c2111c5c14c23934e111c4d84559936236642ac4aa58882199c22a900b153711040098bb4888312fc0098789184606d473985f70b8e49542f88aad28de1b54977919d153e110422a865f154e04be4508be70e122a6c0978aa4888312fc009946f233a2a7c54e81b50cd244fc72284af128a069455382cb088228fca2b4e739846075c0fd81b50f1239cc333845308aa54449c2938d186a3bf431982bd099e39ec8e3811f049a325c3429427028254241208e898196030c0ca4e7b96423c2c26180550d0654241204c23897e004c61185f71cb9308e7398239184608fa739c4bf002639769c189849cb7075c0fd805512820162722c1a92a0644fc2e386669baf375c5a2431d81d60c72716c3b5193d0d9ea0a82d082e705cc0dc83669b8b18e4a5b45038436140a6b6c08f07f123766b688dc9a5b003402c8a4b286e1cf262dc497094a34d258ac71b1ed126960498099005112fe0098d2d134a17ac2f88e2d0daa1e2458a865f114237140da8be718b612fc9694c5b9c5a269458a865f1b8a1e2410285eb0daa17c40da8be7073e4c0c00c8c5a9b8b2c543c48e2d1a6e1154009928f270e37126b9c21b28d9316e53392ee962b1e2410289a50bd6476c74f8e2d162a4af4a944b15840a38b43c4866923b61b5499794c3294a00e450449a59c5a1e241cf80130cce114c4d28c5b29be2c5477795111ae52c5610281cd162a35ca587c39b161e0e4a6b9d36f1ae526960928789040a2694a528664934b08148f282168ab326dc4d2855912e10eae59c83ab16b538d608e8bde9c5b004c7164695a33a329c34a4e2d86720c8c4d14e17888e0a62709c6812789381e5238381170d01361b7804c9baf0e0451e40a3933e26c44d489af0f02068c0514dc58672209e41389b09b47144c4db477b8ef61dd45c34d99936e0e044b8482783461e044d6899f134e209c4d44a4986f60de45244d738672269a453c8a7073534b619d8339136933c699681c491f723ec4c24ce387e62b822e7c1fb0b9d33362009006997f04ec27a4cbd86ee0dfc5344a3589fe145451a4c899312312e19e812895af144c56b4a5b86da0df452d4bd186ca04e446f836086330e7c4568029032a038c18c4b8d8276338a5c2c4e70e252dc616a922c95bb265c1928adc96a30c9456d4b4b80a23a82585c5150a1e28ca579c77b28512bbe585850b146d2b5e28f8a3695932b145648acf155e49c45664ac3865e0cec09449839c6a2b2247cc9f500521d1c4b148dda012082482b4267873a0652009c01304ce199a45ec021189a1cda435c03f111d21a60178e128adf15bc26a48238432312a35cc5790b0a1ae23f9d14907aa45c2364c02d1d351a6e17b8c6484cf099c3c4801311f115ae837907289d305a4965431f810e13a41fc426784ce09bc0878069063e1b24807431f863e15ac96982670b8e09bc0098e9e863f1fcc364831f04ce28e4034905b0b56521c024820b15e6364c241869b278a43e23f9c56b25a6099c137810f0fe61b9442c47f38ad609bc133810f10b2004c6de826700720a5c3f9932f14111fce133888c8d9310342b5826704de043c009834a8ad70c7c133950f04de37fc2b5801323b61e14133928f1d124e84666826f00d20e6c863456b84ce0c7ca87826f1bfe103400991db0f0a099c9478e892742333413780690736430218fc267002609bc087831f0ad60d2c2ffc3e110b115ae18f826f04ce043c009834b00d20f4c6538d94863f099ca87826f021e004c6ff928f1d124e843f9831f07c201a47798f3505063c9a18fc0692012430414190e68363184c204401384ce09bc229845503621e2418f80130ad6199431a92390192031c1cf843900d209bc42c907d1fe6421c3648d9507ba381ca2b8aee8b232fa49948b8c8ad7004c0d8878904de021494f8f990cc9004e0d8831f0daa0e7c229826700d209bc32f85eb0b22031c064810f20fa17fc3b7809301320564411864f115a004c46e431f83621e24371845304ce01a41378647018e032491c886b1fd64a7c33286351efa52dc42c908720fa3bbc3648d9507ba2b1c56b856b10d21e9418f807090d7099c13792390192031c0d8845300d217ac2c8907d0cfe1dbc411925c8bff17c43c494690bfd164613781b10cbe1642364c6c929a11dbe92b86c9a87a06022c8c6ed0f1206dc9e48591182a12fe3098ce686a7515c58942b5808e396c0ca42b39a6614fa140c9890666)) (q (ReplayFast.packedGroup 6 0x15ac4ca898b022a261a2b5c32507622b6a1a4caf713222b9c518834915f9155e46e8d4f041e10342b5430f872a0a3a14bc0130352115414b80cd123218cc63c950308da004c48c8297035211546de85c12a0644fc44692bd062d0a5e00989190c6611543c68d372a06480c236801308aa06a4a8186e501460c3c05f8095013636f414b888d288e0c6225fc47709a50c3e0518013123236843b581a90136025405f89f500ea014451c830f273224942ac401b897e0dec1c08a628027155c00986d50036028c04d8095059517b62f68331065e265a2f6c9d906722b3a275c4eb1faa0ce44e745919afa2e7c4eb42cb862a42d4456427391a206d4188401b84e6155c3c48013073e1b54051809d018202540dc809b115a03240ca80e31292006c332863329be30d4165828d117a23e2165c5ed01c60b2a00dc7890cbe006c20442cb9d0e323a139c2730cce0b2c166c04124310b2e05181b90026155c3c486690cce17c44a282cd0d0a0b2c61a8633175e54143fb8d3704e602749018e5723ea0a3c1b4839529f613f42f9894109f614dc263813f0c622af456485912052086c868463193e2267c1988ac88be70c3c00945ed869e15661ab828e8aaf09cc140cac319120cc4140430f814602540dc809b115a0e7c063830f1bb9140e1d1936e89f32c1c19e8992861f06e406280bf00aa0c3c0ca44f396220cf44cb44eb9faa2b1a25fca9106f2304a236c46b1aa90ee626a944d049909ce00980a30136025413980c7178636f41b3d0b5141109ce00983670bee09ca1b3c0a3013602549d288ad073e199c11f93850c9e07c418a830f81c62522139c5ed274a004c051809b012a233c2f98595013a0e7c26a84d7238e4e1c36f93ff03e231a44a486bb08da0b242558c9719c614ea092c3330662283a00ec33113f9004e92380130f1217dc092929f0026028c2fb8d0912ee00743c4809d184a08fc12081d7051a0a240e481fb271a259ca6f8c35107618cc9bd8f0b1642032415e86832482006413a853f09e5091612289d90636279a122c32506622f3a0c0cbc706360cc44f0412f864a30ba009c88d002609cc2f585f1061e04bc122885e825f004c13986f301461e144148735030217c42f5809b03a6027437692551a6e4a64052865d0cbe04bc6a88add0ef22af20c0c0a3002609cc2f8809d0de65484376818084e71e1494f86650c6618d4a5b82730366085c42f430f87421c9431c89691a2906063c28d37018a031c05f84c10fee33441b394c30c622512009c01311190536010855906c9022607181948027028c04e84bf0f1217ac2f88013074218e494789690cd2542c8e686d71dd5004e25f80a30f12026c04a809d1a6e022427c84390cbe0324060814d002617ac3c486ed0be200845f38a730de6060456e944f24ba1bcc60a8ae303f607846708e471c9a383c3b983d70e320c145588c9f15b1004e25f814d09f20304064865f087202243c48d370146026c04a809d00260da4145828d0de61bb42f885eb061e06063b0818110be21143b08add289e1e24275870913522a341dc84cf0aae12ac42680eb0f6e05444d7430f95ba1e243238c1515c6029436080eb152626b20a6c4f9097e197c04487891a6e495405185f10bd6027429086ed182a2114281802117ce13aca7c8339029a0c3a4d4c4c710360fa42614503851a2114281824509d640ca290c1fb042a083c66b41818bd61e2409f925703021b4c00d88a889f302244a080a3012a1e2469b8669195a1fdc04e844109f2148456e8a8d0ef245648b645218146022425f92550be2026c0e9812f91ba103477f40898f1212fc05185f10136025406280c7017e19a43b5812f00421bcc290805300a249744d48add088e3684147808906ae46346a849a9897e1e2469b92551b4226a2097c7891a6e12fc92a80a3051a26a442f84bf0be249543c48d37018e19a4051828d012a026c06280bf1b7a1dac37989a906d232b43fb809d128a1484028925d15ba049c223812f098e51ec239853f07623272097cadd099e04bc55d89af92de26b61928a2a9353031c46e899f867227c24b4c0a304b24b4a4a9cb51132520ae832820f218108260fd8209041e355a2a8c3390646278a25fc88d12a6008441594c9014602743c48667270a30d433286f70aa20af49bd84bf0a7e0fb46a894f905de40ca4a9c88d10565324051828d07da199c06080c90872537c9c2828b06d20274945839d0f121bdc33285510c6a52dca21885f057a254c6958add024e2c2c55d896f066228a24a9c2bd1292450408e84ce91f34e143c48c350dee0af4342950891b728bc1c08af490bf235c18d88da9057217c44648279056209a42fc0a30f124e14332929f0dee18cc04e809b1cae0e549cb828e861f0ce418789ee90570abc1c0836f1749209e1578a4d06e2295a3decded2276087c10383d320d51dee28d851f19211d3e09c894889d7206427588a88daf006c32746c78e121a42318c9690c611b060fd807d1c0216ac0e08d9d0f8a335c66987e105260ae2318c4cf0a6e39543de455984ba3a041b144eb89d614ea290c76b11f112fe14492412a11114e52e838117dd110668c853a87d31d1c60f430f86de0c3a183cf6307c645aa097c4fd19522a32051c01324b6028c25f80131cba04962fb8d090f0a3fac9c28c351dfa1b0462640a38146) (q (ReplayFast.packedGroup 6 0x339a4fec37f06ee2b524f9c9fd066227ca50ec70707212826252853e93fb04a419e89d893e70ccc50e49f188e23a4a357d457154d027e35786b70b29025e04f809706cd27be97e85d289f3533427c49eb93d60bdc1708ef493d73cf416e8f0093cf4064145836293c3086c1138efa93971c4429d45d38646174c6a841438032050a4e2c40521b91c4e30987128b9b54442e649bd81120b52194c1b706511cae2e2872a9233461c48c90c886530ca437443e987d206524dad00904423cb2250cd73094126be3c885948b9b4e1c1e48e670b9a0c5a0a1c0170286016236ec6dd06251aa6977925480d700c403546a38d5215b435141a183424a524d6c0692461174e19885d286470cbc19c8323139526a602c93028dd31bbc374865d0d02396232bc0690c42195a4a9c62f28c124e6058935892330bdc80148dd81120b5a422c919065e2112464c4a30a7d0d5e0ca874706ad223625294ca8d2b0dec1bc8a7c80a7014c1e746698896144c635437185fa50fa171cbf1204108261b8838106de31020e8c8c91501063e09d8d6c80af24e41714053a3360cb2028c039137a4f2c00980c700ae01441d0839f0eb21dac1ce8761196a014c9c0818f03a22acc04e828d07621b9444684c709962be494e8694831f01441cf89bd00ae031c6f78de707a64972029c051073e0e84009805304122b7a029c9bd00ae031c028876b196a0e7c0098def04124974a3e84430cd101464de80530072063c02847bd888e112461b4551888e52fa167c447181d01464de80510502132c0298039279654a492e83b10aa1085e2188cb50c763502028c281137a014c02b80c700724f2c16780510de654a46d0801324ba085c4a988dc842f254c55e8d5080a30b3c028809d137a015c063801300724f2c10b828925560abc55984e511c2111c5de82e981da254210bc2cf050226f40298057018e004c01c93cb05d237b43de9529042e11245de82f51aa1254e64084470dfe2382174c01300724f2c65b8952859f0a044de8057018e0ba41678da121110b3e01c93cb137a0a0402982ce85d31b8c4de805300ae031c00980392796531c4d4849d0de654a416a925d05d211244f449a9a1120b3ea94925c80a3004c06289bd00a2015c0638039265e0b3c52580a11a2e196a4cfc13b09f52656010816329f91546a94855086331b5418c499180262aa40b98c5e84d704e413541df85f6077a0afc15f02b206524c5c39f01124aca0a9c76302a5261e2bc92a492ef0b5c9aa8a6692d3078404442afa9660adc15789c4887b10f45b4408981be02224b3c4cb0501258e6608c9492a73e6c5f582b7158d25464158ca289e301a410f8c8c87d313c41f449258672274a48cc9a106722a5a133c0e301be099c16948f9914a0ff246cca83141920ae15b882a91a31e0c37b48c793e62f940768a74914b18347d748a382e64b74554447b89c611ea42fcdf31eee0bdc7d448458662261241dc229043640ea167c173059e2aa2415c2af17290ba67cf900921d242e424a82e89053378c7cf48279a3e4f7431f8c709003228476f47f78d6219723dbcf9f060243a218ec31d1cc51e26224843b15f51dee3c18fdc8ef310749fe93708ee70e7c64d464785461b5a272c647056e289a1abc4e508fd0b661ab8d0305b107de12c81f6842f014c02a9529042e51f23a5c5830af617f2372d4bb156d07460e88aa889273e7c24990e88daf2964350867a8d931d8c360c75d0d22241a34bd0c9092a3e722b7c55f0add17ee2c285fa8d2b2acc34a8a7320ca445c848866905260edc55c4695904e20aa334c991064a2b622a8c55112a5199639288c686e329bc1b88a848cbf241c21a42a7929a0a9a323ca27055e294a260c4c1200107de0fb85948c6b1b741b3463387aa3c6a318c0691b1917de0348d9486570304195419385f2064a2f9c48d0d910ebe21f83ae8be30b9c63744b18e4a12c22f5c069210d173e31194128ad7148c51f455786ee2922291c37714b50ffe14583fe84c70a2c13144c1806a2002208c069082104b6034812c895f15ec5f6449f892a38f2236c06920f911560348d4a87ef1c944a843f18e4a228a15cc06905710d1e31d83f0816b02d41a343db8f0e1a5a1d2c03726d50636034818c8693075c2e742bb871a127a14bc5151735083e0dc89ea8343464ca37417380d212ba0a6d3310ef62a02051c1390299004e009845502e613049c5878d1a6e148c1fb95030576004c0d48455052e033405181730982540c33385c10e96026c90c913f0f1a34dc0579257257a18cc9c5852307ee36f4296853125320c5c0d085f124ba083c5d783db0aae3542107d25d041e354455e846f08762bda0d0c01302e611543338dbd052e4af4a8181a90982170489f81a0852f004c22a817309824e2c3c68d370a460fdca8182970577259c23642978146004c22a817309821dac33381a9271614c404a85c10a461d2ca9089bd298e050c0284173802611543338013052e17dc0d486950be217ac26595032716115405189190fee18cc15d80cd1282027404d92030a7a13ec5d788d902e6486418742bb802624643b5845503520a5c2fb86952a0617ac89f86f30be21bb426584c92716028ca6194c7265e32b404e809b017e45ec29e88a5169605042728963057649741a4820f9aaa083c7c68550869335541d283490876) (ReplayFast.packedGroup 6 0x1c7438f90f88d1343c438d90f286b31a241ac8408853f01a4009829e964b01a40b98b7318be2c92619c8a518f10ace1598536985f1bcc5ad443d80d2309421e82e297df2fec30f8bfe8bf717ec9e24535a5c214d2559cbef0c3e2faa3d9cab30f6530960348b4c8cbf15ec32f4bc198fe53725b2ccb3218d29b638387870e6d0cb619683ce945b28b41bc8a6c96b72ff49e24501809201aa0e8c1fb0ec2061c27b81d11c3e3aa476283050a011c86a2b872095c73e945718edc952b061c0c28ba693d72a541f089ea95872b0c5fd45dd96b62dcc2218b648bb7538c2ee85da9147004c45149e593ca471a0d5c1ab0481140e2818e9695e30de459c4a9d945e2ba457892c317822a72611cdff1f0a162c133435d86ba22a2603c72d0e4e22a21aec35d03612e9e3a38ba697ef06d40308028964f1d045934a1d8e6a287439e4bf18c5a4c425d3cfc726aa33ca1b9cb5b174e30f462a837318b11d7e2bc875e89f7022427d473f81721cfa587c09d02d2057c58787590ec21cd253cca7b089629e25cdcb9b1e692fa613d8f3a97af43d47b8821120f12d0e3ac8b4295c3112c5f445578aae2f5a520c37706f22902534cae114d12fb67b48efb05d63ce2035c06b0062369a5f3c4cb11cd2f5e59e8dd6937b0a6439044fb937a4d5427d4bd1a2e642bc8b8910b04f644a254bca97056e2d025e3cb3f06fa298a047c0e5011d2cee59a8115966e2cec59881151635023e04784ef1da52f0e5cc82b1182d29a65348515182515462a894b88e432e4c6078bc314c510f6390843d170102360ca808901192f0e3178dd89783066c1d74bbd84ba0a3a5cfc299159d086610c90f697373c5c7938f3704f63c925cad12722de45b4884827b21592aee55d822b04263c3a5c3c40f080e3f32283d0e50a0e432a5c1c1eb23e52cf61be8cbc91bf368c4d844fb89f6237a57dcb3716362cf48588b3289833194260901089eb133427a4aa3891e121487744c198ca13047bb48819ae22202546c4ad28bd272e4e5839494fb2a3453e49e18a86151c2a48c76936b27844da483b90764394111900882af3134551815695af00fc0854ab78692080a548c6511c292a3660384ff18192a2656b8ab714751c2e7a3821120cd14263858a8d1522142454441dd86be07746b34ae18a26147c5314ab78a2a2c4a363cafb025101e629d80790d8d295e1108ee692fb4d1c4be49e785922b820dec0d30379079e10981e687a70f4c81448e79902239a385c515156d17c63798a5685b31c2c4f3408d811a0b62153c725054d09ae012826a84f709ec2f84b5786ee2d5a4f8c52913e126b63ba89ac895f1c942574b7f8372384249dc0131275256e009895a9207004c481476f8b8a1dba5bdc7531d1927de01289f696d71a147064ab5836a2ad25b4d01f1a7509d6064827496c306d47304b5581263ae200ac39f00292cae3978b2a882b06d420a420d817e08325a8c0871be122f63c188bc954b2a942be9262965b1ddc9ff91828207040c080802884ef09dc8604b2194be2ce45fd8bf70efe04b2011cb3316762ce459e802316612c460f593868db3161436c92ee91d323a44a682a491571224a4e4821915643023bbc777162220847bd4b1185e60bc47c34b079c960bcc17b90208eef0bd417782f71f85194e3bb865295fb2bf47d482f121912bf617982f91f392bee19e897495f302241684ab78a3e2ada2ecc5d91ec92bbe0c8876b0fa12b9e96c938888631f44218863f079d2b8e10c8f888927124c8714ae1a31600a2552cd3d026e2a9256fd2ff07290fa625c84b707d102ee05d843495bb19d423344fb873a0b4209dc13b09f52b6e12b8aac8bb731542ed8c5695b34f5c0df4ac9a1aa0f5c79b44179b0a105a562c78729952b0e1588b9087e34fb405ec28507e102e6a7780b9017a0f2a55dcf6d042241da1f8c3f12a2215e49374ab9898a48ba55bc50b19492ace10882071df52ac6642867a955b23a41504aab842608ac78a4aa98c5e2e4a541c55f12c51cfe1428a590e7d240624894e091cf239c225890081b300fc8fa93ff01b20d7a53fd1f501ae03643274a2d97ae0dbc52e41d194fe2a0c0e8436b86d628b2553cbc1195d2a969318d3d0b0a362a1f8c2852a220fc4a7282a0953f075c0fd4a9b9eb2402487282251e592a661ce8a72817702dc05d4a859b6a1a8a536c36b14d929d651a8aee93fb35044fe4505998e357a1adc19506b62372011c5050045109e53a8a8485a70b4463682d30112109c9aa4a938a36146451d4a85a082411a0e8ca7f03a12a0e282851b151129f66038c1294eb123c242904286e30dc4169935518d90dc61b28bd1030a4d544de426784ce0b52171c2e306e240fc17f8f7e94df184490149d182520cf44e84a67958a0dbc51445df8bbe3dca27dc70909f50c9e1938333063630ca193c129064e2f2252dca5b05f20b847d54a5b9f860b7c87f4a57894e4f12529cf3107ae433a526cdff08d92926458873687a70f4c1f08ef8948f036c5334a458b9a174a507ca0f0666274a125c3c90796160c1254a4389920f2a51fc069176927f621081948e2727f49bb435986b21c4a29ac6a10a6928c686490c70e32430a510c4b5144128ae88e840722551a561e98f52803b4ae400e81288c8f3cb48048d1321c90246048864688a71a542294a279e9e48da0d8d3c90362)))) (q (q (ReplayFast.packedGroup 6 0x17e260839a807703a402f940100a204542fa85ef00ae08cc11a85d50026239c08880c5017e01441028105285a390c01d80cf03f601f47518e19006e069a082c111020a029455e836900a2513c06280bf00ea01dc0328013014208344a4828b063227dc04492ab04d607441ca87831bf213f44de9139002636bc4b982b10d9a27541db8b8e820b0da40099411012a041455e8c250e4104460098111010e504404a8085020a239c21e9083157a43a413b900920ae3e7c86b8c1b168228f459f8295052d044601080c5017e0144371807500ee081436189f703a2004c0ec88e704de2c1c088854b011205bc8748fa1024240220e8c6d31ba105be9228b0702de04847bf90170b4e00d46cb416f874644b2090c5a9037e1f1c43086a5275a19d488341119bde0e8c71c40e9818a02fc02f8051022a17d42f78057046601d411a8077040a17540098093013a239c090816f01d2008458386c30266005408883a1184a37ba088c021013a2f7c044884318460442074c013013a239c049866b02d2056455e8c8903a2104407441d1817e027404980c500a201d436189f712c612ac2668b250cb505be38a86e302de19ac0b4838d157a4cec61294bd21d240247cf8a85179505be3c1802114910486379811482230d2c59d405f822a1bcc02f40e9920620e4090405f822a014403a823501d2017c3b58aef014a32d42158995098e1eea02fc051046604542f780e903a24bf406280b300ae01d403b81110052008445a86ed042e091ca34943702be2d2c02f84b902de527c471424780a201dc02b811501d208cc2f781d125fa03140888075005222d404e820c842f00840b4820d80420da43ed89371276231446641d1818a06e40f081110d8503a606280b312d2014411a80b300ea031400f89f7022a01dc2fa8025041a32d43dd881b098e32e4638823323e6015c00981d1026602745ef876501d22ac433581650cfe2d0c8c18b4d272214420e8c1150dea014403a80b3018a007c012823513ee1b8c02b82170ec20294348896507e632ac0e8421780a201d4062802500ee06544528b8c841b1d8c4fa86c0834f0c14123412180420da43ed862f0ca9045608a801312ae0144119805100ea02fc0628c9b12910456009805700a208cc03a8235040a031c08a829123e602c462f8d6311ce05cc52790cb21ce402482b90e917b600dc17b87cd1cf1045606380131126255c02b8051046601d411a8077022a01a442788e7016631dc236867f018a50dc0ca84d5023210ac6a74115976a014402b82332015015e0638057012a024c6f481150de6015c04a8c9d24b5045602b8083017e014411a893501260254043820d04664aac090839b022a2b12090c0130eee30946aa4115835202940ca8013114e0e6c3c38c8507b60ffca13830d0cda05cc42f8fa11641015e05f80510466083495581a900ea08d400980570d8606e42c9802112ae22cc265878b09921bb44ca925f29961eec09080a502d2065410b83e726b619b202bc20d00a208d403b895914aa015c8e9846c80af014411a80bf035229544ac823313160834955820500263114265878b09921bcc3dd8c6b028a05a40b281a70eee02944718057166e0452635cf1900a13116028823500ea29544ac802500ee028405f81a90a5e059426980a5125129564ac94cf0352014411980bf1316083411a85690ea21d643c58089245a11b45da49598352014405f820d046a0274147895914aa15a43a887591eea0e52561c40f22b129564ac8051046a08341478eb1017e06a40448959041a014411a828f013a08cc4c583950e2214f4265924692b3014411a80bf00ea06a44fb820d051e0274119898b0f0e32141ed8ac5188a1ccc0528089248e0144119820d255608d400986ed11f235544f48181089222046358ac30562225ca7b420d8352014411981b7193e02fc4c5820d0a9f17bc923420d8352014411981b7193e02fc4c58013041a0e8462f80890e8e1d8c3ae860f125a1a444b29246841b01440db8c9f003e08d42a7809d051631bc4ac820d14a931be3ac80a5111a04224acc051046a02fc03a81a9036e327c00f854f13ee0a2c04e8233131601dc0448091248e06dc0d485f50f160ca4637813b12b1153e0098dff1f324f2435a854e993f02143614c9d8026180403489571126355463c8075085606a41198c9b9316491a64cc40d080e44da1f3c3950a7a0f9c8d78710928f004c4a3405f897a017a4c8c173114626440138801001a50dc02c4bd7a1fa2f5a385c70b0456084c7834c9582c629fa648c7531931210e0588c5f108636e2644c1a3033e27622a7c5830a9d32160d4948a98ff14b439e4b5d97c62d7263bc0b323e61062637c0210f0e292255ccab909a52e06034936d170113ee158890287ff004c1ff92ab09f506663b8819898db06a40598451019931ae8b4840722ad226e44d8c2a98d3004c4fd844b13f10b3e22482ce908321041e6451196722d142888b3e974f2e9c59a4419810a106259bcb41087e2cda4acc4cb12b12d765af844b16b92fae2e4948297c7111c2248b8080bf017c0904ba78026273c5f58be3033e0eba56fc013269113061458ade80af13ec02b8c2509822e9c7d04c598eba009c96e4c578026239a62ac55f297931063268f6c987b206c2674b2580262c9261bc4b91f8d30d60b98d548e3f) (q (ReplayFast.packedGroup 6 0x14544ac809d0a0a2d124acc97d064a29aa1f2c8f5073e0f949d1924692430784146892092af07ec1ce83a112b10f9649d81e1002623d43b0875907ca1ce44ab495985260d145d24957a70207ec1ce839f12ae38246f08dbf1bca0c141a2871d1839255e9c081fb12b20c144ab82930746370a4acc3a1000a383c38e82f31785255e1cf83a11742144c5ce493ba702078400988f503f60e741d08dd51c3e37ec149893b07ca38fc16d8345171524ee0fd8dfb27023754149839f1d763b2467d80c71d324e8c5484521840a01442904505873a2d5c28248f591ea087e10f8e2691eb23d41cf85d291eb07ec0eb88f5126f00ec11b4921a792061c481c163114d1de6043877891f700ec46648f5a83207ea466c0c5017e21ac54f8654918b095c14e8763205a071c1b348b78026328a44ac013181d210e52785ad0d0625123e1c0b1048d0db65ab87c3168a0db45f047c38e2a0dfc9c8477381721bfa353c5a70d4d1b6e009924705021dcc0f593548ca300846b486da8ac335a4929435986b22afc514435981da23d2139c61328ba1974384835904e5119e11482271e8d0b1e33a82c6837b12e42e384a0808b42a40228f1d081a119a022c045037909fe0a98312841712546764045808a3fe410583e5214d082e105904f006216741f1882321021934854420b9b96082c7cb81bd2152103464a90a0837b06f4847421f894e0274084420b808a3fe41058231214e0f8c8408205024601c43d3880b1122120c2458491092a428c85290ab0d0631f41d1908e841701147fc81bd211e0a344519080837b0e8c840418d84623c4a048c069043a2efa044c22105ea09fa022c18d209e06d46e5820b1e3a087c06080c9210201a410e804507ae42642e8806119ea0fc4365945d238e428c327808912920aac7cb82f50246122c0de404584163c7410f9081043a01a406480c10b56063482781b51b962efc64680450096120c84c80911f2e152c4d2886a8123122c048421f843e4282103c2251246048c103421f881a42a2105c18d209e06d40098dcb0076031c853908100a242841ef86510fba13c44fd809d012a29ec25980ef1f2d0636105803b214e16e4840818d0f861e5410f8467818e428210fc3df1a61082e0eb8f1d005e082c10f90ab08ce0124009806d07ae0f8c84c90a70b8a13a62d68cee88cf1e843e1818d210109460098600843f0bdc2d4904f290e087c1f190a6843f070c3e487a5209e0bdc2d49487243a3e5c00987c10fc601940dd83d72132420411b849d114647fc14790a3285a349484541c38b5200bc17b82210385081e44a807081231b2c85140099aa60c4a002c005221a103488a4005a176087c83084e9203600143e0818c800b210c882809109d2406c88a85a5043e418410380690fa61f344168bdb22024f9420e908d006e182412880050012484c2b084d9049615c42568467096a443a048c21f20c20a4c846829110864414048828b1c35210e2039114843f210c88990bb043e193488a421fa22a13a480d90bb1086444c10f859f00d2249c3e18795080e50ac8829101081a30848864843908642ec46288b72202012c88a84e92036087403485a5177d23161eb9101116f01842e383cf2a221fdc85d80691c56471c9f683f10c86009c14591c7116b30545da48439d6a3cf241cc6d511a113a63fb828d0fee010488a840f080e444427491048fef43fc1d190ba8feb33d48e383f08fbb01a43288b5e8f67004c4f4473587020dec51446fd955641ea1bac6fd06ea145a1c7c5ad0de6128c1c786988e4323e400f8c1e8d9b1024338862512411b062538fb08d4b02fc11f40978daa025a092ca0f024a312a298c0210f0617bc2fa8a48899b0c145e243e98ea64aea1c7c72d0e4e1a044d7435d8026035a18bc459051d035e06b84510fb905ae5c38fd081af035c3ee85670a620e3c0b58135030a1e1c9a692690e7a3ecc21c809d018e0d7415283172a223644711831508da0fa41f7c67307dd0fa606b87dd0ace14c40b5818524d22d0c3c384c507d2133218bc3171c4611b4250823711f50e3e1c787dd02b21b04063864f0132024c27586a50301144639a85110e061c044b246c181ae1e1c2988761014a469c39a438f8fba0e3c265924705020e7c0ac8099018e024c32786a5a74a22b21c7c1590fba0e3c06b85670f0e14c404c80c1018e024c35280a50c9e0ad436684df103622b426986c10ba51b36120936f13220a02352c0d70a621f7404980c101321e1c0d991a7247a0f9439a8b0f0a2215f43b0870510361a92360c1ab0de6316439a46a58ace134c55c84ab01821d1a0cacc37032919fe55190ea8cab08e402840d7813a035a283d36f0301035e3ee85310a0e132c0b18b4305562b5c06b864e8a233b5c39a450782c61e1c298873d0e7649a45a184a70e0e291c30e84d2899b00843ee85670a624d345a18e35098513062e6824c8973081402883ec88af050438887f1032910f68f4937f25690d5639e835529f510ae3d992068823075c0fd81b50fed0ffe41d88290a0d0f9e45088b6876f059443543198026115a14bc971052b0cc451e427780ea0142123c0510199085e0b28a7e82df42d418986850b2904864f78280822b0ac4a2a88d28223303c1988a1a81d303a41588cc28077031c01d41058b522b62074c0130fe900ee08a86f30075) (ReplayFast.packedGroup 6 0x229a126c0bf01821a3ca4a818b049a1a7e437801c849b039c164830b049a1a7c41c83928d3f03040c584d31fd212ac642941c8d1f02cca88466ba1ca43a47388f9e899b43942db90ca8743015c0be81851cd2250a1cfc40d1f4d0d2e03480c106961b821cec231021d0d2e13781fb05ca01a41a2c057036601044af80bf016602c4060818b02fa061400992391c4648dc11894950af21d044a1801d10de3b5c7ed82c906d90b9613781fb04cb02fc513923883f709bc0fd80b11c3601a40608d5483f702fc42c80c1069611b4034826f016602b43358d55081a102c1fc900f1f4e18c4271808921d9078613281b1053a451a052c4830d45015e05281fb073a0e7c1d080570d3e078468d8dbf1bc20b941a284cc87430e8c052c0a503f60e7c1d08de500ae1a7c0f08d231b86383c149868e8d3f015c543468f860a0b7c5c440a580ae0294347828d07420a7c034839f01d11a3e02b8d1b006a07840528de1234e38242d384951b2d175e24a81928b0f1a0c8ff44bd8abe128c267894708461a9c2af84a3096a12f425d83c50bae161c7c184a32806161c3b087cf0e66027445e93c90c2d175e603880c8b3721c4430886d0b3619d43b485d70d3d18e62e386a88c1706d44a286390db237122dec4b519fd168617093ac8a83048c4ab4505813a351a1abc4b506ad11ee20e92028883010414493648733012c2de82111b0d0e1e24b808a86b331b49094357892e11ec00f8834842f126426b41778abe05a4022416791621cea0a3c5a5106e20b43e58885038a189ca4e400b880e002a035d3b7000e21a2022c7331191002e206915b081e458c10b8fcf006a168c74180c7019203047ad90db00d201140058145013a05a4890806b22ce0bfc38d92cf093e458488184970d1e1682035c4a3024626aa022ce8309061254245916722c21a0c2828356801710348ad80c71eb603242079163042e3f3c741855f00d60f5c4a3913d08460d648b381670a02125c8b0867500161d4402287830e62135489084ad2392182c74a4045808214ec22084d91496198c146882d224222148e4400ba2c63a0c280849722c20d648b3800b0a7609f426c8663105a22148e49121051a0e62005c04122ce458c741852700160e1c1f4828d1fc5002e38a80d3006a458c2d18e831d0a19b420491210df21c0c17f91c9289e4b3c44288891116051c41687af0cc6341c07d887f095a044c4238cf50e7e05dc8368c7300160112280c3590a7e14dc26b87990f0619b469943598946232439687270f3210220b3c40d22b6168c2079163042e031c86d80691f9e3d6c81a821d006a07043e388610026459c120830113120d642a084970c3e52748b0406ba2b6436c03480c71eb601ac0b3903480d73f3c2d180350766202c3d3915b018e3d6c09180c71eb61404035807120da012c102913d0eda336a10bce83042d16860b08c3702b50cfe18085a10cea123419f866292b32b7c00993508967015c2594435834a10d23e1c7c3227d15860108560923f015c10b48f5873a3dd2474c40d158506460c88c3286b71d841ad432b80ae0caa3abc0570ead1e363c388f48dd316b4374468d8ec62dea343c5ad16d5113e0d28bde886b06d45aa442f8e4a23a21adc68d06b50ca602b8a7e83ef16b419441b7836e07da05bc44f0c6e1e342178435123e064405b868711f2125c25b8e5092af0be4658493b989a53ea490c6b329f523d63828bd28fef004c3fb83311b5d1fde4dd82b113f51efe23984ce884f3e041db84268ef74ec411f476b810a533a3b3c73515aa0de451d4759a9d6090239cd1890b2a07cc16a45eb89063f7a0abc78302ae1dea1efc3df0bd51c7e05883f6806700bc0198ee48e3b0f7c7df4689a3e6174437f408ba7c2138c2c5808b08fe03243a3432186423f642068fe686433f9c2d180131a9a101c2078fd31fc24dec043855f018e30a477686a71f92012c34483d71fca305430082050642364a344cfe70d123ea2353c41d128d1a260188598831b16bc0c64677840a0142290c22f00a111a616e8004886f30443df84370eb611a2282c683186d13de53e8b9487e33dbc1eb914e87cb28c438f868885cf046c18842c3881e27120f1d0b705c243220c3c4a5280905fe16d82f30009035e11f83f11d2d01f63a9875b0ec61b3202bc0d7021212940bf83e50eb215a40638c6d0ec2061c01f80d7234613dc909805700fa248447a8739153253e206bc17f07ca1d640b28569018e004c1f288f501ae059402b807d12424e040f0850505860b9c0f1871d19ae33744ab8cd285cf4e040fd839d074238243fb8ddf00d20a4c1a2809d163d0b0e02b893b00f9078e282852100260f9406b805700fa4e040f081fb07421c740f18de11b8201a4149809d165d078e38e848f03f6012417386770d4e22143e687e3060a07ec1cf82c303c630ec1588dbe8a0b015c03e8921270207840fd839f0742383c6f28dc300d20a4c182809d1639015e0dd83e503c223d40fd81d7073e491c09093a300ae08da1f2d52d07ca37ec2078e0287cb0f940b188f50ec21dac3ac87671aed0f9647a83e51c7e078470f8ec50eb21d8439c8959013a14124acd3c91baa3afc38d89568a0b38fc3ac87610e722a621f2c75911ea1d8439c801307420f945c08aa7013a147c52843e587ca1d6447a87610e7201a40f0839f0a26))) (q (ReplayFast.packedGroup 6 0x178602b8a148b47015ca98459b80ae284a2ccc057129d153e02b86808a9b015c602454b80ae1e4228ec0570fa9141602b87468a07015c32e44f780ae24a227ac0570c0512a602b854c8813015c204419580ae0652222c0570f0a1c143c8441f83521e3a20dc057053a179a1d0ca390d3109a631692c10836209443b883d0e861962026c269009a0a5a1b8c94d25b90d2e79a81231f4d0d162bd85af14990c4602b8c14843312cc028400f801e086217fc0130c864ec4816803b0471096e35886ab0e3d05e6058872502f1095e0588725172e07ac4c5825718be1b0c4624219803e2b6a109c4c713c9084632188e6841f1d7431e893a839b004416482ca835b015c3c88349047d036602b937b083a036418c8a6f056a12ec2b288a881b3107412540ad840a01440d68eef040a073410780ad01b2125402093970df902b61078219039a120c0d68eef040a01049cb86fd015a1254774420f839a120c0d68eef040a08ac1088041249a4e5c37e80ad092a3e3a0e6c1ad1dde08140e682190e16083c06c8ee925622f5c37e935d0eda14145f48f2081b306b410c870b1dde08141098edb26ba1db45eb8013013a193406c8a7084333bbc102924c841f07340d680691dde0814107821300821db422c8bd7272e3c0c2bd864d080e103c37e86090c523c2455d871b0b36021c8df8f0c841f07340d68eef040a3c440208bd7272e002c20786fd0eda11640438abb0e360bfc790857b05460a4c8fb8b990a4e2e420e6c057035a3bbc102822b04220104926906720f2074c9cb876d0af615f437e905104f6417c20690710016480c8fb84211a1e032446e41ad835a08b410a9058835b3bbc10281ad04b63cda0d6ceef0d26083c5718041040a3bbc7828f33092a06b40e981cd0af63cd41448f170c121034203840f1e5a3cac79893e108f63cbc79486752445083e1028eef041e010c10c935d05120a342828b9a843312249a28f2e841f3cdc10c905c827b083c0f8813c85cb28aca5382fb021605747eb8fca82bb036c254410b91d24574202916c815b015c01f80ad021604240ae854a83cf1f4c3e681e685b317d4923427380ae16bc2e28231031a3fdc67a851d25060aa4a37866109764a141398c1481233e747e080911dc2031c172409181220b641478f7b1f82168c137840d043a3ee4188833587ae2f72188cfb5080e4f947db42d99f820cd47df8f9d0c9a0c44770822b05b10c4619a8fbf1f823e7432683110642168c0488013004200f4028820524fe08bc7c586e713d216e418185e110ca1f4c3e681e703ca101c7ca82911f6e04f433d4335866a015c0488fc1081a3ee404a840f080e3ef47db937b1852305219ac05700763b842d7831106423f042d18013068a0d2c7c580491f3a08442068d931f72103c203848309123ef47db808b1f750c462d88311066a3efc00e834b80763b8400983d70bf217147da4345846249f219ac31100263f049f58f9c862302440098fc104b6071c7ce86f31f7e19341888ee10ae627a436a809506cd0c467ce8fc10c9a081416cc633081a3ed416c8fb884b716c422c40919f3a015c7e0802100d205cc12d8ee1062202447bd840f080e3ef47db80870082292c614864f103622b419a88b51f7d0cd60188fc10b4619341f1859910463ed46938f8a84b7004c01d80c704b63ee2048c09106233f04172c40d1f7102467e085a505b23ed402583d701210b667e0840f080e3ef43538fb684cb05cc96e87f684b73efc38e87dc849b1b4496e41e394822cd41be8a5c83a308fc67a936e82f3095415282a103da1d743a78364827b097412d863481470e2c536403394e6155c1b480a3006604f4020828e827b015c3ae803306ca04f409c817906c21d543b1802100520744714837083a307b455640a394e60da42ab8033059a0a3a019c25504ba2eb200dc033083e114400d8a730baa18ac31b84390846114c01d944f074609f46f587451516294a019c45300661d9c31b86430076078c4158335055d00ce01d875d14e6155c1b4803312820a241b240338c8600ec229863b0b821d7459e8a730aae0da40109439046e078c23586e30bea25944a0809b18da028c33791f505b2233c5fb801b23822ebc1e98447165a074426780330bd6271a0f1d0d1085235520c2c1e3015905fe3c49490815b07ec0bf81b30082257c06d80b1018206140098bbb06be02b445d8265166609345a08821068a4602056c1b30082257c06d8185016205fc10f80b3018202b4009809d02120b94265888d0ea60b2c92342e58906036c5dd80dd088a129439e84f509ed05fe10f817f016206cc020895f01b602fc05980c1015a078c87d824d013a04241728121047e030405f817f03c602c40d9804112be036c126809d031602b405990fb02120b94188834b0b5e004c5f385f8869715e4910854f047d0b9686682e505964fb46d587f685cb004c3a9888d11cd093602b817d03c606cc020895f01b602bc05f80b30162061491b88bb04ca15e44a191c707a2140c3fb41e381622eec0d9804112be036c0c2828d120505fe0d9804112be036c0f1821f02fe09920f1c0b1036601044af80db017e03040c5817d030a087c126817f851a05fc0f1424d80ae433491b94950af21a7c4a141fb81620614137806903f606cc020895f05ca0e741a591a707422eec1268163285a) (q (ReplayFast.packedGroup 6 0x31402885050d8512be0209537105a101c44288f72392021c457828d23a511ee020843502ca061406284a8886b24142078912878715242a383c2811f12d420e83cb13c2023c2b3804687db151c2a187972a7a31721edc5a708b647e4402857110cd0f468e893e28447088c665822d1afd088e11182211a010ef6a51891c875f123c24a8d3e863f0f549f1406d9daa0c7c6c481b3080e01b4748431f863e382a1d5c5490a8e012c1eb83bc863f23b42038e91063e16940e08e75081e1a9c763431f9a16031c47641c180d200dc2a48547043a012c1eb81c10f520ef2036c8ed00da031c685406d91da382c2078ec70082021c064806d1cea107423d831f0b06180c023881b07a101b601885490a8e012c1eb83bd10261e9c113806c86b71d6c1ad83148753184c188438187020ce4a3389bb13f639b44fc43858b9e4f445a04381867227fa191c09d0646081414086d5216a01440d292390132024c1f681bd094222b416587c3034a004c060849d0eca1a3a1b1c069152d0bfe00989e91bd60912150c5bf09022522045c08b0d7909a6005917084bf1b9c30d8930833f1d44916414d8dca0a4405a4113822609a2097c0691b1d04b608c8948816b04bc096400f816a003c028809d025a004c0a6922518da10e40cf8209941a0cc45fd419f8afe0adc19c8a110c3e097a0a6c0b5013a0424096853f029a082415b819f1f4609865058385150108260098208833f04b415b819f142225ec1c087e8833f0ce4096c00f01af264c1988aca816b003c06b812f025a02d41bb8aca816b2c0c4c9819f00262c143bf80b525c61ff4429844b0ab904b6007812f1326067c0098b050efe035c0d48aeb04c21fe43fd886310ea04b4584837f05421124310865708aa176c3a4878b29fe1c8a150c013160a10e422884550c5a2bda096c993033e004c582877f06ba28cc096837d16020ebc1ed845115ed09864d68d4316120d74519425b83f60332104c339141904be197892481af003c5508339135502d60348b73056e2a82007c6a9001e017c0cc81eb1c460bfa02fc00f0d521f6c02f82090331017e05a805f244a01dc01d81d918ea327c6478b97064d017e05a805f002610e4097845104b630c406b80690c46097c0cf8325075e309a12fc97b17e228020ccc19913c60c6c4e9425b972e07ac22082fe825f017c21c812f04132c44267412f825e515c03480d796920c944d540b5816a02c46dc80d7016a02c40f6844f072607be1ae84ce82db3dbc6208f3081af02d40588db9034a02c42f380b500be07ac3708a5b0e7d02d60d280b1026a035c0f781ed041202d42f38099140600a44b4816d230a221c29a86510b2a157c9d0803b045e16ca104c0d703da07ac0d280b10eca0e342f382090132316422789a511ea3694282826103da07ac0f780130172096c2cb825f030206647a88adf1355097e1029055102a1cfa12dc595234a1a4464882410d9e166a104c093034a02c42f380d7045e01dc01d81ed03d61b0c27b896901720eac034885f0e7d05b6a42944281af06940588c5f05421d8c3aa825f01ae205c01d807500ee13dc37b84d281af02c4150825f18be1d7409a81a506c625a4361902d01323d3c8d2405f86d2035c02f816c81af2d4c06b843502db05b41bb837f17fd05b65bb837b1671035e06b837d15e1035e14b837714bd003e35487db001e035a02fcd5918bd003e1b4817901620274104805f23e6317c15084af001e1d743208d59117a0bfc0e483f702da4dc425f86c282db004c5ad877a80bf05b41b48179013a08241d4805f0abe1cf412d8124875305b41b48179013a0824912805f89ae1e6412d805f11a105b61b48179013a08240b6812481af027406b420f90364f620ccc3310e61035e354874103da04943ed80d700ee05b40588095005206641ca931304aa0314a214199807604240098091018e2f0446c416d807602c412d88d10d9e49fc1fb40d78d521d0409287db01ae017e0b680b10bea0fdc367858b03da07ac82a81ef0026252402f8b610a06083c1428e55128e4894267405f8212004c02f81790eee2fec0cc89d282db02c42fa83f703da07ac82a825b0836252402f828e81af090408486a90e8207ac092801303921d0c12d8441247a02f406b83a902d91d0e647828925b91d0635480b105420a2417fc0b118be0bfc150473f93a61cc61928bc8825f04bc50546a9937e0cc45c8419994be2ffc5ec8bef033117ee3b8889c8bcf00fc2f3408b8bf61e14354405780ae022a213c057084d140602b8500870f015c1c3407d80ae01f2395c0571f051c8602b888e876f015c1db46cd80ae1b321c7c057071d1c7602b872088af015c22b470b80ae3252196c05706591bf602b8c368df3015c43546e980ae23920d5c05703551b8602b8af8811b015c046441780ae105a169c05705a51b6602b89fc8d53015c709415b80ae056a34fc0571351014e02b80528d33015c374468f80ae2372346c0570e55050e02b814283ef015c0fb468180ae23e2227c057089d19c602b8fc68cdb015c4bb415f80ae057a330c0571149197602b88008cb3015c744464f80ae34b231ec0570edd0ad602b82b48c6f015c336463580ae2caa13ac05704e918ce02b88728c53015c346460980ae3f8a301c0570c9d016602b8058808f015c02345eb80ae19c22f3c05715a5) (ReplayFast.packedGroup 6 0x65403281df07c601b42d8813b047e116209dc06d0b62469c02081b30a8a150c36585d119ea018461082030276471c63086850aca13240b386ba83bf000c7358915070e3af42078ecc832b06540e0c915018e34020cac003032a07046728917199e308467584071a0907060ca85210006366c4888db70ef2101c6cf419580da070468681948383246c0638cd8832b000c0ca890d1b8e376c66a8779080e37320cac1951a0a031c48241958526075c05681e70c9a1f7c15c4177891654944484161807e01b471380c90182027425440b78b3a00c41d98803105a15142a3822509e237dc23080071b25000e001816103be02dc1ea83d71a0102de0368499049d000e0b080b700060f5c0638cf682c305dc00181611aea37dc2d581c103be33da0b0c00302ee37dc03480b7076a01b40d980410b62065473e808726f63acc2078eab0abe30a42f581610512374c0638cf70756204c3c9879d10ca0e646058da926823aba0b0c5490a8a151c2a192cb16fa2d9c0b08b78832b000c24f8177816e031c0ca817700da126434186bf0de60d6468088130f4e0a0c3038d45007e36ea141c20508b2088a0cac17700da126434185d50b3a16dc18f879310ca077c35f81950dc6088c2f241df818e02da0cac06d0d7e116437182050bc905de0368499016e05dc03685ad1d9a002c20780571d7905de03685b1016e0c7c40987cb03be360c0bb81951d1505de03684051d8205dc48f8e491a920bec96280c71a09077e18f88130f9601b42d880b7080e103c0ca8e7f1ad605dc48f8e371a5e0a0c0ef419580da15ec24c8683016e4dec8fb920309da13bc21085eb032a159c26b40b7800623bc05b857b120a101c47b840f27c2244a05bc0b7122e0f041ea803b12290f0605b891707861e4c432800311de00ec48a85b70cee493c371806d09324f54482806d09321a0c20383c0816f01b400188ef09320ed42a2854307ae0f4448a86f327aa241420388f7081e021c48987270e5a138c2cd8c61016e0fe21e8c3ab0f2621941eb806d000623bc24c86830b6e08b41f543c380da0f0c18f8472878323dc20780871226138c1e88e50875f16b41a3c6f30935000e00184850916120c1a383ed106e20bc3e587e5091d0d1e1d783c1096e0eac3c985b710ca0f5c6a4883f1a3905861a38161086e1b64043881a896f00fc0ae891f0fae38820aec06d121e057448943c1878200fc25b891f02ca117448744b780da3af471085ad0a710f06036891d1a8a0f0469f43af875e12f401c80c70fae243a1d7c917198a247c67e40038006200c4058793105a1f2ca91848e800701b42a28547075e548c230845f0006033c2b6866f07660f541eb84b7198a17c468044b7896e12f6063891c896f1b0403643af906e20bc3e587e5075e123e18f848f0076031c48a448f87860eac6678cc5091e34041ea8358891f01b425385ad0de64cd494187b91a0a332c1028cdf006e0b74a3c43af905e1f941e183ab00da0ebc2478d01199e12be2d686f30b8e126e00985f8891f0ebc41787e5078601b4063847392223eb448a44358916548a212c4bb08110d669f183591a010fb633e80d51ab50f4625b872d0d010ebe1ea83d110210e1e25e806c86b315242a3951e85d73994105c40f1cdd01fe0478d2e80db01fc1ac820b00fe01b41c382eb091e12241d78eab077b00fc9a242eb80620bac0368407019203042078e7f01b239941eb83ab23a2116a1c3cd4905d63814034806d1d82123c01f80c1019215142a383871d66468c24d8155013a06545b7847316d90e1e03680310f2e0f5c1de420b80fe0bac03683870192030410583bd080e103c73f80d91cc90ef61758ec11cde101406c8e8a84170f5c1d591d104150e1e03f835985d6031c139ccfd081e341203fc2eb123e0bac1c383bd00fe021c3538c2904e633141eb8d2884e70bac9bd855f00da151424a835904e60f541eb8d011a0a33dc1888663067e20bc66587e50b5e0f0c9a08cce84e70bac353806d0a8a39bc21a8663067e20b46b2888500824724718816914ed01fe1de838705d6157c036854500fe101c6758d2f07ae0f8c24a8e531d0a17141f68e7d0cc60cfc4168d6b110a06cc2d782732392004c71b88170bf90fb62a38543092e12d4643407f877a0bac1c389470abe01b42a28d491d1634141eb83e31cde3b3421284230b8a51740ad85011c0a125c0348eb30cc620dc41887cb103a215403f8d830882376a1dec0c705d50e1e17580c705d6157c03685470a860ef43cb8387086a1a9c62e83ed096a127e2038eb2870f01b41de879705d6157c24f84af070e34e2257c49504160d642578802893f01b41de879705d6157c24f84950416314c4018497095f1e4c1d58cf6893f35242038d2e886b0bac2af806d1a52397c737849506b2101c72943bd806200d466243598a8a150c24b84e319150bae036843505d61224477849507790bae21a806d120a0d6448482eb11de101c47b847b89c6484c1ab88e285d700dc2a29537067e051c48e82eb05fa243ca1688ae86b310d4482806d08f60d6447784af2a5a24721acc49f0a8a150c203844111ee138c9f083590c1a004c96e8bb719420ac448d449f828a05940b4891d115e1c6c24f890f092e312429a447b886a01b4482847b123a12bc25f88ee8a6b101c47b44bf8366101c47b8087017e))))) (q (q (q (ReplayFast.packedGroup 6 0x9b20b0c30b046d05668fb8c7081bf135449084ce8023004c008868522ca1ccc1b481b9015e469c0ac84390c06031c06480c1023e0c2406f811b061a205c250851d0d1e0a1c4a4813b039e05cc0b0845110822a74496936e82c31abc53a863082b31ca439787330022532c0b088a102b1058639787332996004c00887290d0a06e40b08907129a059c49084cf0b9a07a49c38213069248143a2416789aa135c2e688c082c31ac435b84d680231a1416a8011278e0e2c0ea834d0e5e1ca40dc92470ba61ac4379837100a905764c0833312e9056e14887db1299015611c824100aa2ada0acc4d50dbe04ea001c00310b904ee3978729081104067cf84cd1e5a432c9dc8d810c0d03e607c90e7081643c207cc40d103d018e17782db05e2402485c80631f3d03865bf82ca81731e0c28840af815e02e407086b70d660a0404e8e23018e004c3ac40e181c202bc06080930132031c04e81a50e7a33441c6815901f2098c91b924d25ba15e420a8f4e81f302bc06080e10e7a057c93d8093013203e42c2857d0b261ba4456924681f3038439e838d24f602bc06080930132069434782cb0ba6024c070927b013202bc06081a50e7a0e3434782cb02be056466880c7013a0d749d281ab10360a941aa84d4817303e4057809301320304070873d02be02740d285e70172206c0f740b9836606e405c831d297a24ba07cc0af018e03e42c085930d7e4e9445985d281f3026404e8e2301c2069415d80af0182179c049801306ba135c3c186b10d5603e409b813102b22ea45a8847f269a059c39d81e103f211b40b5903329f20bec5a98b4d120103e6057809901260d7461e860281c302bc0b485330132008404980c1041e056a05cc7db00d213ea057c13b0162026400980b9013a038407c895f015e24e49df91af03f615ec970838d01b635548d28b4d05ca0b8a057c13b013202e404e80e101f2257c057818b02ba495c0b08d55114605cc08085ef0bea1bb42814101834a004c1ae84d71fd214cc9a781010c6a05d20b0c093002631e41fc8a6f195a224c29584f529f5057609d80af01c202740ae83cd0ba2160c63c86a5114635520aec13b017e02e41ae809d1b56099487290cb1e5a0c8c018859d0096364c1d688ca827704ec04980e1034a091c06680130172027407c86c30a0a36cc1fc896925c201d404c84f70796005409984b30076451c946888102ba0da45d390890fe627a4326800a82bb0d740ae413b834a091c066807501c2024c04c80b9013a03e427b813309660d7409d815d940614cc267413b834a091c06680930172027407080f90d8614146d983f900ea026427b801502d204ec034864482770fbc61a92dc81f30d742c781b300421c9490181692096213c47e88ff26f223ca070c1a50166091c066803b1a12038205cc1a500260d7405c80b3048e0334a4780e081cf112c4ad40e181ce05640b480750166024c04c81a50d8613dc2828431039e0382073c0750166024c04c81a5004212cc09984f7140610c429580e1a3ee238c2c193dc81730d7462b40b782120d7430e84d0811f004c0b98363179a309203fc069002626cc0b9829f056e2f344c2406d893233fa015c5ad0a9e1652001c02b000601b402bc5ad0b8a0d1a001c003005623ac03686f300ae3a3c73240578006082a015c0b9000600ac6b28e6b11d603841f180571a5200fc48f8e65268a01fa02bc003005639ac07081771cbe0bac001802b00da126402b88ea80ff02dc72f402b81c202e403f8909122a0f8c015808f11de02de24280b6811f01b42c3808f123a033c24892d6805701fc48a80e107c602e4484806500562a6c03680e711de161c103891c81cf05dc48e815d05ba3b2c9f883ec80ff01fc0708065017201b42a4838701ce03e475e8eaf044602242428d45094e1014742841d184208f457b40f981ce0e1c03f80e100ca02e42a483e3044a04ec07c8e7f080e3b0207cc22507c600c42a2854701f212144488d131006202c402882d0f4e1e54230845f000e15c40378337249d04ee20e8c21047a2ba207cc4051cf9039e1c3807f01c202e403685490a8a151c6bf8d751af60f8c0bb84851a2200fc2538c4712aa313c62883c7083a32fa03fc0e100ca02e42a3807f1afe12d436583e3045a039a03fc0b901c2019409d807f0a8e0e1c25a86cb01f23af209dc6cb125503e61f180e7847a2bb203fc06d00fe023e24c85bc80ff038406e80e701f23b2c03f87c707c61fb46a28e250d96023c0918c831b6103e617a82dd1a4101fe6328491080a01fa047c38700da1a0c24c84b50b7a023c23c801901ca4b1c35c83ce81c3038448b800319ca0e1c13940e1838202e4001806d018e23ac48480f9123a248c3e0882d086a23bc24c84b50b7a347c07080e50b4503e6028806d094e265447d8093096502e60ca800300da077c09d80b9094603e4475891d02ee23bc34184b51ca223dc203890481f301b42518003070e34a40bb8e5f00af015c72984071cdd02e60ca80650276077c1f1806d234e000c2a380f9017237f469f8e65045605dc75584b50d9608fc57640f9915e244c07c891c8277087c03640f987c6167407c40b9832a077c1f1859d00da469c0018161017234a471880f982460bc4248814b01f102e60ca806500da16c40d9813b017a02e490b8441047e02c40f6844e8277) (ReplayFast.packedGroup 6 0x1d406380bf00a6020c29789a50ad2049c4b4819e8107031c05f80c3035200ec02880770aae0e6c0508083126a03b415a8fec81db09940764053817e031c06180510076342403a805b00a61e2c0ab839b0249055e05f844f09a5014e05f805b018e030c028803b1a1206a403a80770026532ca0e8a4b024a14944d2844f12d20d7c1b680531fda09945b241258026155c0488bc112fd030e028803b1a1206a403a8077015e1e1c06183910e0e35a43b588a70022287429694cf0c1224d4092857d0b6619e411793871072134a092c70700a200ec6848077234a195413c87f10b16055c36d40c38ed6014403b80af0f0e030c03a803b0ac20b5497c85b118fe0fa4468925b00d2148c34b812485ab11b4028807500ee1584057878701860b5426e84cb24b50b562b58090818706a408484a901862232169c6c3017e25a2164c2f305e20c82045c5c7036a1a6404542bb8b5a106c35682b982b60a9214acf9f05f220a416f90e9213e42e2149c5830af6126a0fcc1f9138d095e43e8256850f0c44141c54b093509f63c1893283831bd437681c084f3014406280bf04ce25a4361859906121952139c00b22ed09b617b8468838b045c4a441af910a222c3e987cb038a40c40d78ffa84c739dc188424f99ea08da11ec5cd090108ae3e687e319d24b6a112c3511709088e0a182008427276c30f89de841f267430f899884170ae414887f6840f01a400989c081db004c5b2408d811a03b44bc41f987c21a520afc15f08d907b619d833d1339076e01f80e082eb54a42e9415583e20b9a093c1a5269e00844d2411d89da1c72079c47d270e47a2076c0ef01e6273a046c0ef01e22972044d0e5045a3cb203cc3a912c901ae7968f9f0112438200dc11d006610e42e08013019203040358173013a026c04a83190652190c0aa8415024e006c47082af09ca2544076933705e60c8200dc0c900d605cc04d80330632190c04a80c10b82055420a8013031a06d4211863b013a0ca49bd811d0ec600ec23585f512ca0a843fb820300320234364887b003601e4668838b298901e60098079178629a41f8861f13d1006e2e087631ab2006c03c94f8811b060c7ff808d27cd0556019806b02e60c6432185c1012a026c04e80c926f604743aa87630076004c0aa8f4f274a205c1b389071ab2006ca7c807904fa0b4a0aac03300d605cc18c84230c860274194809501360304064811d0ec600ec009849d1fe20d9c3fb895104ce21ea035c11d0066004c03583190c8605543008ff10076004c25081ed02e905560198319084601ac06080c908721704315803b0baa004c7a793a5046e17e491b809d0542513c17f406b807600cc08e8013031a1d8c0aa88f1276a06d406080c9087218ac2ea81ed03f201ac150849d0d3e18e48b285590d1d01ae2ea862b08721d54019811d0026063401d81ed03f223c47b593b501921d740ed80af0e6e193c6f4806b260507b648c870b10bd076e00983851e6a434c615900f00960e048ee4155823a4ed401d803300260634300801d159230e417b8c2b0ec6491c71481b50772135c26a894912160e1209fc1990562225a096c63b0631016e08481a50bcd00ce22885c1002600cca8883c9161a170401d80131e9e13242fc4033823a157c668805b0136030404e81a9002600cc300849d025a132c264814d0e4219c44b14033823a157c66880130076137c02d80c108a22ca404e81a9006608dc9d8813f03da2524a21830e827f016c04d801308a20274594855f023a33443aa8033012a00ec11b84df018206a42e0921b082a0a8426584c9152a1c84541819880670a3401994f8825b016c04d80c1013a047422880130c022c9c265829103521c8462a800e823b004c496405f823a04b202dc013125a016c00984510076017c3008b75243616bc7a7902d10b254440f58bb307ae17da02fc05b002605cc0d484510076137c2af84cb0992334409f8155018233440b981a908a210e43ae80131652076c02f829126aa3df4103820b1d9e0e6c46a420b91ea024c04c92d90eca22b45b8420791360dca0edcc550cfe2a940ed41558026127459382910162003c338867e80b7004c0b98451007624b42af8cd100b6081c65990f116520b0a02dc013125a33440b981a90b820f341e4805b056a288431e9327098a05544b183e516ed081e0b98c2b081e294a0fccc8905fd07be31b80b880d70da40b9862b040a205c0f58f7d00d607bc0fc885916820a542068dd883f305cc31581231eee3e4c13c8b3516820a541f08dd883df268431189da80d72e8c8078fa71e6a048c8f1806a83cf0a3412041e1958e0dec57a41df8eb61b4c19641c188121c24340419d8022192a0cac40f081a40e20c5ca7329f105de35886ab129a3f6a0bacacf02ea02bc56a851302ed05d60ba8acd159e2b442258aaf11ae28a428a8e3b109621443ec887503162b543828783116e2e7c0b488d30ba60da42ea88a11a1e20e41218a051305062e5688acf155e18bc514819d12a217a20bacad1159e136427f818b032a2b5437d8174832b2b3c557877d0896155442888750f0622dc5cf816911a6174c1b487070baa1cec26d883883172b3c27f8177015e2b520bbcad1155e18bc30f89511b9105d6225861f14521cd428b416994ce0de41b540cb8372196406180cb13ba1a3a0b3c01f0592)) (q (ReplayFast.packedGroup 6 0x2487280010069018e87080d300123cb4016812301f61eac3d080631da24392031c00900ae01260388f2c807b015c868400980fa3e7c01d803521ca012485c800921d2175c2909056801301f47cf8049007600d42d8803d03a615cc004404980fa3e7c01d8063006b00d4024816501f10126024803501f212944664049809220ec01a949504823cb480485ab007e01ec8ef8087030e196a03dc0af02c6078486040499e5a0124025905721960904154946f00c206d401a8d5501f21294043803f16fe22b491291c710de134201ac83b1f3e20a401a406f9aaa0d5c07c4007816e1af2000cf2d0366175444888030fa600047cf8043000e42e406d8089077e415c03790e91c4e4ac42d8868510664d2c137813d0c5210bc0f880e106861ce4841807b0c0a094a037c891100a1e54403886107c600c4061400780023e7c79683e30baa00c4044800717ca03b425390e8800f0b8416d80f321d1000679680012172034416f8ed0800303ac796889110161e9c3d883e30baa00c40448123077e33e403790572196001c0008cf50a820bc487490c10d0a004414a84c72a1103d625180f88187167437383db101e168417980c32172430408690e280c7018c02840098012415a076c6e707b501f6a9680f880d7438401d8f2d21d2169c03e90e10916034c79680eb00d6150480480cba1a2025e2d785c5093501f637185f2806b402476587c9012e00d403e4097a1ca1e9480480eb1e5a090403594950c8e048c67c81ff29da432c82b84b506ae068203ed0091d961f1c430807d21d21f043c980eb012e032c24194ed091643849ef8683219642242668d551ca2138c04384ad07f2104c1dd40cb98ca42249ef90e1067a03fa04bd0091d961f1c430807d21d21f0441685ab01d60ffc9ef945d27ba438425684bb01a6122c23085e309b2051428590e3094614dc29e8d550ac61e1c2cc868080fb439480485ab01d61b9c163849507fe43849ef8646806b43948048ecb0f8e21842d580350b6a01f487486e704be1254351861f21cd01f603e85d10ca901f687290091d961f2440480eb07fe432c371881109061d7a027c00920ae42e416f80d1040a3cb4091804f0482402400985c70b564edc24a84e921d101c6868885b2195013e102800920ae08c48728f2d024642e416f80d101d6525476882ed0916120ca7690e921c21a0c027830300e204042568e511aa901c675384b527da39448c9404fa1720b7c0688ed102461244016804f01ea1eac3d08070809f048c16f80d100e21e7c3d187e30fda0b045798340801342e416f80d1040a075c1828009047e3cb47a78013005a048c024822b0f3e1fac03783410dc653a2004d0b903ae0814004823920120c1416f8ecb0f821f343f1804f13ae432c66490e0801308d487290b90012175c87440098baa075c11f8239012e01f485c830505be08142518403219600245e440978b6201f41179057046a0814241848b21c21a0c63e8df521ca167485c830501a20b7c2dc809710ca179484493df096a17247288d1f0866133a04bd0b90b721f343f1804f03ca0b0486582910686208425a867b104d01f607594ed046a439411790572172025c2d890e3060a0b7c0d9807d01964bf45e48bd50996144c5e740cba0ae42e418280d105be186435d86dd0cde1a0c5ea82c521c21f9c2c887af0a1a1e6a03ed05721720c1416f80cb006a01f424c90e10cfa1644285922a80fb1d7c193862500fa05ba065d2fd0d662f2204bc0eb21d2124c0c9406380c608d4117803d21c603b4065809705e203ce8d390c0812f075434290e301e6542426591a721c6047c04b843d14f9047e8608dad21cd03ce05780110d664304079814b21c2121c52f40ed81d619ac84f80af00224304178814b0d8d018e075823500c619ac2d8943280c708d411780ed21c2122c0d980cb0b621a14251818918fa1c9c86085eb00c628146ae8be4819708d487280350b3a08bc82b86e3040a43a464782f90bae1254a6c90b907b6422465c86f711a2317c3c58c890196438c07690e1058e2214444882d0f5e198c8e284d923f503b624b80f281970be40618c13182e2e64207895281871c64873408f806e05c2046c21b04423c9a041c08d118d005606180af0106023c034805100763424029807500ee004c065838501da315c16780b3002a0602076c0ed064a3224028801321ce0c64a2b8bcf181e2e0c554915281db27644ef89cf0a26385a065c331018e02bc56f806900a201d403b90e718ae31a40598015088e0912061c0c7010601a4601408f810601a4029801306ee0df404781e314ca0b3c31180ca811f020c0348053002602bc1c28b63059e032a041c05300262d74041807f06620c94598808f018602bc1c280cb818e439a061c05324b60144041801316ba01fc19883251662023ca2b83690daa00ec684807500ee155c2b58839197635a493086ab023e032c601407f802626844d985bb10ae1ffc06180af052e0de403f92ea8187237c4db837b24ea01fe18d807f1345020e5dc805380a200ec6848083018606a403a8077018e02fc00a8053283a15a43c5924680a7020c063805100ee02fc01d8d0900ea00540d48053010a0b4c3ab81330186280c63d852f0522003c07683b116c503b601d8013178227a2041c05300a201dc9b240538186014401d8d090352) (q (ReplayFast.packedGroup 6 0x1417b8072816f0b2452d40ab945610342009122801f035c05780d70026003c0558b13162e112c07e80ff06a502ae00785130bd9003e4b38101016e003c58483b115e9003e06b81a509fa1e2c2b48451087213244b380130a32003c5828993029a2bac57f8af70c3e02aa080c9670dc607b428c84f881ff027410340fd813a1c4a06bc0fd01ae2a4c519851f161103f606b8a8901fe03f44b740ff81ae2a2428f80fd1339035e07f81010a36035c53a8b0301d613ca055c0ab0225035e080851b12ce035a07ec4cb01f904060808a33076228ba080c101016e0cf44b7410181fe132c51b40ff89fa145451a8b0b0e0a25bc49080fd867a02da07dc6f3075e261c2e185c1027503e60ba828081eb0de41bb829680df01bc70d40f38e1e373a076c26f068901c6038805080971c3c02540eb8d6609f2007c00f0d51007e00f81cc81d3004c20f40e7805a0a7a070c013264103761f3840881b700b407440d58042279a068c02103b901ce17082f91ef1001619082df0009009e2a9801301aa004c03980db0aa6315c05980d1087206940138cb50eba27c44d28277019901ce2a9896b01cd009e068855318ae04dc39581a501b6011c01387051b6627c403985891349009e2a98c57087213f406880b301ba036c0d28137008e049c1fa801301d625ac08180e1134a1a344f88471013a009c2558b5d234e0f7a075c0130cd103763e8875d25f5036e00980d10aa6315c21c80db026e02bc06e8cb501d625ac4ae851912a903ae0d28047099e0386059844e81bb154c27e80d101b604dc3ae8e930f7e069462b80b30dfa1caa06dc0130aa6035628a844714f10346223844b09fe004c63140c38a264a2205bd417133502360468ef6816b10e465a8c568117505c512833313bd01fe30f85fa80fb014403e803b1a12031403a80bf12d2252400a407d80fa025400a407d8376014401d80c7002601ec01c80a1011601f4028803b1a1200e403a8029018a031c05f80130b7e471c9f4801d104e01fa045c0510076342401c8075005202840dd823900f61fd404588ad062a1d4c01d8d0902a6471c06280bf0b7e031c01d927f26ea0ee2045c0c70376014403d803b04721fd401d8013011327a40c0807f88923554134864d0fe501f614589e9030211245e083a3000101ee01c8087014200ec05f8075018e03140388d09047200a4259807b14b246bc037854d02321dca03dc7f500f61b44152407b80f6160c2c584150cbe063a03dc02907f62e3465a8d35117101c606281b905a501be14586d680db0cc44c0406b8f16393a02dc02d184a0cc414f404f8daa17d4281404b84ba0d82024c5ef0d31010e1b48179145900f636a8366806b1e0c67a81df0822544a016c02d02e6081c5e68a3e805b00b401a80691362004c4d9844b00fd00d61488069005a132c05a83b1134d00be37a82630dda06c2016c32502e6081c5e680690ce6268a004c5ad0935001e04882f505be404a000c02f006a001c07c84971f3e0004004804f08fa12d486584ad1e5a048c0168205009243443cf81010f2608c48f09056806b0024796800701f2125c7cf8001009e11f425a90cb0096048c804882921a235ba012c24100261bcc2d694f0800300040038483006a009401e90e9092a3e7c01f8001000e120c01a8025007a43a424a93451f3d00f637983af0742324c2228600804b001c02d8001090600d401e802501ba11dc7cf8043052653b424a90e910860e3a02dc0070002120c02d80dd09a6010e01a86f30085016e0008483000e00d492f8013093900f62e284b527560f2400c925f0afa1a2c51c8d61062100d601a806f000d00d601a90e500123cb4021822d0079010e7cf8001092a43a201ec035007a002479690e521960f7400385b1020212b49d7806c807b002479690e521960f740258f9f2012167c4244035806a001c0219344800300047cf802f877a001a000c0091e5a048c0048f2d005a00bc3d68001201203ac01e87b701f6034485c800700b612d423e84971105016e804800921a226d4632403d800e126400080091bc626d456540018012000416690e4805f00bc403900900b643a40048f2d11220e9401e90e480b7402440387c700123cb40168007179610ac22d86cb21a100be40380091e5a00b401790e90012000422d90e521a216bc00994d6805f01c43798250800f001c01780f521d100be01790090d26001c241800900b63e7c3db806b0c8d016e2528882805f1a4c003848300120004872806b1f3e129407c4007a1c20024796800721d219d402d9009005e16a403d8f9f0f6e034c246807d0f821f243e3882d0f5e218423280fd293a13640a2850d0e2a14f4871407d80f63e7c02d9009000e43a40048bcb00d62a6a03dc0091e5a016c804802f000e43a4870842d2172035403d90570856069a03dc00921c2001c874805b085a42e424490091e5a26d434d81c321a21f045468cf480b701ec7cf818500b501ee003806b000e43a4870848d001200048724007a1c2001c03e821f00f501f68708009201226d401a86f30b5a1ee485c82dd1d961f043f189d7060a12bc82b407b89163e7a031c42b095e2a6a003c00700123cb44da8089042a1bcc82b80630d0a4f12031c2050b6249f4305808a800f018c7cf80710de617c4342800680c7018c03886f3278a1a1416f90b880e3) (ReplayFast.packedGroup 6 0x39dc384804d01fe0e5c184846d000e2d145308afa8013021c029839d018e004ca78807f00a6021c2e38009000a0264228839b0f0e251c50e4005810e171c02981a9000a15ec2fa8dff00464c9c304820303060c24453807f81da496a011c005010e17d42e380c7274a03040d48451012610545d4823d248d001604385c700a60e7401980c7274a03040d484510872004ca78878b00fe024c26584150992060c1558ba9026204dc09a823d277e178402b815f000a008a03fc5c7073a175400981d9264e182405080dd010a22c473b804d072e11b49d3829703360454597807f163d021e0638053018206a4228823f048254440208089156a004c711808726de0604035801c81131144063823f2a22014c01681eb0a0d021e3fb80891ea1014e02980c10352157c06393a508a213240c980e51486021c05c80e303420602072c0c708a203049d284c90abe021c07280b9851a090402b80b881cb038c0d2823e81c7015c2984087813a021a029c09d010e026c04a80c7274a03042289247115a08f4301894901ca038c260831500a6134a043c0c7274a03042af8451010e025404d819d248e22b411e8603129204e40c78395031506760638451035203049d28087012a13240ce819f047e069467a8949034216fc0c041a5847a060403081a19d2e0e8c0e8419f8abe00cc2f785f50382098c0c5419d818e4e941ca828d048200cc13141938b9a0a820c4c5bf1291021e2b2855f08a2031c2ab839b29f24dec0438a6f07f602842bd8041050e09020c3c6670476470c7204175843a00020b8cf67162a3d0a0b7c03f16fd05a6188829282cf1e3c2044165813a00ec03a8d0900f9058e4a092090355057619880e682b31e043bf889482af225407e8b92827b01a45914105802600b4612406d8d8e057419b806c82071b445f540f1975603bc0788a6281f7169467840bb807e12a202bc0fb00261bcc1d785c10b120a4c2c2838f0b8e170c4c3805726861a1c08140578de6015c0098c2f09aa230492340b591c6484a052c5c700ba126a051c0130b8e17f402ec05d003213ac2fa801c80bb017416c85d280bb0304051857d00ba0324347809501360a2c16586d524f61fd42b740a380ba16bc2bd80a30bea0a3c98f8e568147028c2d7828f0af6017472b829b28721cf41f4857d0b8e0274064809b0d1e0b2c11187050f1a149c45e84d681470064275405d8b5e51241c581050b8e02948c5873d0e0e15ec45e8d590146548430087f70176017405a40bb836a02ea082c5c7014a0e2c8c5873d0af635640519521036a00641c480bb8192030404d84151a8235a40309320814b1c1c1c587368033029405d81eb0026006405e825905b22d8205dc01900c2544467a80a50466171c009818d036a4fb48e3805d0176013c2fa863b12d902ee1c591c723ae1b7c0098bfd0526459499180bb10be000463682ce817711ac31b81cf02b1017667a93ed238e01840c681b5024a0a3c1498167129100660528013031a06d405d801903e2017409283e9051e0a4c72b801f1291017600c80a5046607e4009818d07a62e8c38a838b03d201740be81570dc60bdc0fc820504de06fc3e38861027901761c58019014a07a411981f9002606341e98ba300ba2c64066405d840a09bc38a86e305ee06fc3e380cd10c206a492286a2803302ec052823303f2004c0c683d3040a2e8c2e3826f0e2a080c00c805d020a0e2c16889eb037e1f1c43092470dc604f61d886a2820b04941f4873d051e0a4c72b80a3057d02ee052931f014a004c0c6823303f20f4c10281b504de1c5437185310bea1bb40f7815b0cde0bdc08240a58076004c3008783014a33d4a3780611fee197462c873d0c021e0c04e813c814b004c30087830e96171c0c681b50dda0294006801902ca356445e816301761c1c336863882cb029402e80190026180424e838b05ae21bc2e940a5802606349818163071605a437f85c70402325c14881f907a61804371874b174609bc38a8165053a480c9128c57099e00dc0d780a482d307e417b83d282cb180462c831082c7004c04e8d5917f224f45388169089226d20abc4d52916134a0aad1f7015502d605a800082a715ac38385568297004c2a8414580d218841a5413d898e132415941338e061c044b28ed6824b1e0c29892d0823f480c08b402b80561bbc00441198f76093a08bc2c30491040e189924681d710a420e8ca7257a0a2c96e946f01f1005e006801703ea0d9a044c103001501f605f80c51292141403e40779b56014403a80151a1201dc05f80c5013a2524282898b00fa14846f64077a48e36ac8448015011232d431f863b012a027405986ff00a201d403b80131a12323c01491bb057a03142df89e9027e5142044cdab002a02546d5805100ee01d468480290026045c0448cad01d5045e08b86d500e20c52075c013211236ac028801502261fcc03b80751a1200a44f480890c9a46bc1fd83f90762160c2bd861103320274038826b0bd603ac1ca8bd08227112421d8a0706622fca086cc5b09a5040e3268069274d040600982af05d2139207fc1d904e9037e21f89d080a703fc35b84a3269a06743a9875b0506491c00e82810dbe055406f832d158a014c06381e680a7004c9f4925b0c46014c7a840ff839614b493d40fd8c5e3b0a06bc5ef009d01ce1369444800b)))) (q (q (ReplayFast.packedGroup 6 0xa0403693e913e605640949361005e3032008c007001a0274002850900160a3406080c90176003413780c70026015ca558241097239040b6816b206609cc09183e316b1002e00580110036003404e8007000a015c46483a3001a027400380c7022e047c20e936f08a5006e006809d0022001c002801b218e103c46490c280370034060809d019202ec04880110016031c00d94f92406107401a80571d2d00d600e84eb010612c43fb401b801a02740088005000e2322008c00b001a030404e80c90176001c0028011003600d4048800d012a026c06480c1000e00140638013009200fc0918f4b1e92103c17c84071e8a3d04614937b01b2102479f878f0dea13845594049840a089c2339219011900fe0488021001a03240608007002600fc3bb80b705f20a244b491351a1e25241078e290dc100fe006809d000e001421c8013131227644ef821312ea276c1588375137205e44e640358122001c063801315fa3c9c86381230425006e29d91f729f10046006809d000e0014008800d013a001c53980c702823d343508d0f0c0631cc3f8823709421d9a008c53b23ee0e8c08b400b8b1615ec00680c1012a001c00582a70022186400d83170c1e09748e585ea8037004400580c7009900462c5857b0182002c1538583018e006c11f849b0b1615ec060800b054e006c0048010803715ec00680c1013a032405d8007062e185412e8a730122040461640118b1615ec060800b0b060084002800d013a032404a809b000e031c11b8367047e0a24133804b14e6070430b94f90e1a14ea005c58b00420034060809d019202ec04a8007000a031c009800b051e2ef430782590c2a472c539840901221e3c616810100f20902005c00b0b1615ec2c1800d0182027406480950136001c002801308b20fdc20a818300221e3c09686610b061024079870d06b6050c1014011801a03042bd858b08b20fdc11880210192323c00d80108017162c2bd8021001a03240608007000a1864005845907ee006c0968010803707c40c440118b16160c006809d0192030400293ed04ce080c025814306320fcc070400b800e18642c58583001a025404d80c90182031c1478bbd0c1e09640fb868f02920b2c0fe400780360a0400586ab0d62001c0ad87630036003400985d3006a42d40088a05002e0c5c9d880f8806b174c3b192ef0b960482003c00b0dd6003400586ab0d621e0c00d813b08120c5c38187071cae001c2e9401b8016001406393a500a61acc00d8035099d006e00d8048806b031c9d2804f00a600fc002823f006a130c18c800b0d661ac43c18a05263a04743664035aa22108c1e383c50069014e0058057007e003406393a50016001411f82410b6213540298c212a22108c1e28d7909ae027c144861680a7013c00282170985013e02f800c807f001401f81ca809b015c11f403f8dd6002e005804d000a135402680c7001a0a049d2803f002e02bc8e3938703e607c4052927f048222c40e3804f0716035439b404fa38e02cc0f491d7083a267c064896904e9013601f86d5216a00247ed81331072003400b80a301f100fe00680c7248e174c09293a50266002418881e6802f046c0e2400d802e00fc0068005087202bc0298783143a13f40268299048a17b445988390012035a026c36902a60f6200bc005001a014c057944f0d66042401f8439009e0914026805b1772005c36a80910c4604ec3159152809f003402980af0d6600fc21c804f01ea0cc414c92e50a1e25ea027c005001a014c05786b3021200fc0638013009e299414b89750c460d2a027c0af041a1acc3c1843925ca14541b4837d0ad6054c027873b15ce19cc45081771ef9016e07a8bc680a700fc0068005002602bc4f9806d27d21fa407a806d06fa502a027c9a1025e25d2026c0f104c100fe009805a802f00140098110801b004c0068385000a3224082803f002e304c60b89df01160ce41928ad517aa1b54714804d055a2e62026c0c7172e0cac1a54017807e004c0068385020a00140638439009a0dfc1d385ed048a27cc4ec8c0f0daa2e5c00b832b028901360028c8908720dfc1d38156807f00140068c89020a004c9d38b3f13422d1442285e90ce618ac3178bcd163500360ae804d000a10e4009804f065e0cc418d837712b2267450f8a2313da0a64752803f0019013e198804d0706189c002843900261dd41d385ed048a27cc46186d51c52286c02784552466387443c8a17289e218c34e8a0b0a52049c1c9801f1349013e315862f179a270a026c0050872013419889b111be0dec14c404d866226da01fc62b179900c601883b28067190c98a402f887215dc4288875018e187c06187490482175432940238036098a006c439034603f428989c88017001418c40098036323a003c1b718bd001600280c7002600242ea8007001608a4720864d1ea213aa005c00508a22912004c00b000f001c004855f022d002e0038009000a1144063800b0026001401982070136025433280070f1603040d4800d115a0d6c450400d800a174a005c00b1ee2089c007894722ed00263c5800508a24dec53788a10ba5001e1408005818e014c0438033000a2f3496e9247274a00ba002c0c7000a08dc0298a26800b021c01980c7274a014c2288439073a171c002800d007e026410180090f1617d402788a10d6a) (q (ReplayFast.packedGroup 6 0xa3400483e300160e8c894400b800a026c90c800f000a0a3402b85310015003e009800d00ca000c95e8005031a16bc5d89246801717bc0018005002600342d7800b051200241eb800f051a06cc04a809d0dea1bb40e0868117d6343c53991168017000c002800d00120ec41f18065051a06cc4a092bd013a026c009810b04d206342d78bb1248e074c0cc85ef01c6132c40c4009800a00340328289051a000c0008941012a02743fb92dd049a1d740558365145900160018001000a0254006806500120a2c0058b47294e09343fb400b800a000c0068065001240f41458001012a027400994a7032a30a412687f707a61714081805706224074300829317fa1d640d4801b00ba04643fa84bb002100260018005207a002402b80030002002c3fb80052042025404e8195051e529c12a86d118521bc453983110149002e0018009000a025404e800d00ca004c1e985c5203a0a3c81e94a70352065452c810318521404188852709aa03a42124009800600148108001013a00340328a9b168e000c4a087f70086005a002c00d000605d40dd8095013a026c0068065000609bc002828b000200242d58335001e002c00d8bf727da33d43fb82410dbe000c00f805700320e5200dc9370475002e00680650006001414581bb001209bc2d58335001e025404e9149081e32640058c29003632d41fd81690481006e00180b509c6450c0008b2908d631b437180450152452a007c003017a4b74142914916523262004c003000a0004145800d00ca2504009826f003618042d5833509d60ec40a684cb001e0abc00480bd2291003e002801b013a004c3008003000213ac1d8814d0996513c006826f0b560cd40078e4105160da40dd8123004202c405e92ab0576002c7e280191411008627288e1117e054200dc0131c82003400180050002027413785ab124e1f24404801b131e28bc018848301de0424a28401b8006003c0098e4100020a2c0068065012a0f8c03b830704d245c405e80eb195a187ca37824b253612ec31b8ac0800b02540068003002609bc002801b1c8200840018bc08043003c89386010e96055405585ab066a139c88b81030621006e00280210376025404d800d00ca000c009826f000216ac49383350f821f1488b882d0fc2006c49b85c502320a3c0558bf7095a18541fe8103019e00ac26c8475225a2b74892401ba9122f0410540058746001200bc7f715ca302446d400d801a00e40628051017e09dc04e8095002e006c0da822f00520096282807a8037014401d8239002e025403882a300de000c000809d04ee00e401d81b3051a00a406892b30fee0ec403b803b0006491c3d9819919722f0426584c7197629ca00bc09500e2000c000809d04ee014401c803b0026005c11c81b3051a0a240e4821901564aac068827f14e251445399247027e1acc0924017813a09dc0288003036a08bc03e94a6802314fc11284c702cd003600680110006018c0018011001a004c0008017004a3902006c0031ed2026c04e802f012a004477d803704de3d9c00d80011eba00347b080351dca50b45f68f39028e023c6be93a90dc6136425680b507fa33d414980ad030d00d633a8037067e0c0406984d9028e023c1fc84630dc631b45a7400d80060032017c003091212547b091a31dc9006e7b38f690b5600dc7a1817105fa47643e3886111563d8400d8483092a4ab4772401b8b560bf401b91d90f8e21844558f61080e3d545fa840f11321a8c7b185750dc646fc07d82930bb1004600180130366006c7b4809d012a0a341448f671e863c7c00092bd12823d748ca8c2906ca28b45398a7107620f641f491c304f62ff414985af1e7200442ca401b8006004c04e8095051a0a247a1800112823d748ca8c2906ca29c400bc057238500367ae847b2329002e0019039066a4512004c00f000602c412381970026390404e896f041e265c604855b131a24fc4264007802611249d340058002000e00480030dda001400440038006002400b82810007003404e80090006001600281ca80070014a2780c700121d6c3a9802f035a006c11f800d03921d8c36280070872004c36786d50e3e080c9f680a713d209143c0855d109600d42ef800b113e3d4417c8bc30c921c5c001403580121b540c0402f803600243b1875b0ea6001c2f586328037031c120801b0011008e376805480370a0400bc6d50ba500462c285c71c5d002e188936e801300d42e980170b1603240608007001a0274002800b072a0a2c2bd82b90b1e1c3c47a8949004600bc1468369018e004c1208011007e03cc004801a807f198437a878e8023001c006809d00160e5414580c10192005c2c5857b0572163c38788f51292008c017861900221bbc3304035800e003404e800b072a005c2c78095013622b4301834f0595008e0038395000a031c29d89cb0282115c13380471431005e006800b05160a34003809d072a03040648005018e008c29d89cb028216344b486031292005c02c82370ba5008e006800b0516001c04e8395004600be00681410b1a1c4430180170879008e006800b051a0da48fb801b001a002c145828d000e02741ca80c1019202ec04a809b000a045c0b5903305ea083401181010ba64aac4a582ca8047031c01182408037001c006809d000a513c06080c90176004c0b5903305ea) (ReplayFast.packedGroup 5 0x600480030002004c00880150c020014007800317c63204059950d170616bc005800f0bfd00160088013002a1804004800f00060014868809500ae025c2e68237023231b40f891c702de217c167401580220024007800300261b5400a85ef1c52005c002809501362da4165816f007a015c0d482cf031a217a00bc015002217bc004800f00062da400a86d5002200240078003002605ec0be81a92a52501c000818d17c6320420c85fe802b0044007801500ae043c009849d0006005c0d48f91099613240068449274e390410481fb0ce20edc52b8426802f002400180010022003c00a810f00261d2c36a800317c61124223814b190207ec50d80671eba47dc00b841910b1005e37a8003002608448f58c18802b1b540088013000a025404e809b007a0b2c78985ad0892111c00b80151435005e00780130996132423e845d08de082200ac33902950046004800f00065252007c00f002a014413b80bf018a027400280090076059468489490a0a01ec666400f802a02540388277000a06cc29089492566060422487b2801b000c0048000801709041498dfe8013002c01680050162000c04e87250026002404a809b0892111c00691f30c861a2414291930dfe1dcc019806112c2090c12c828b1802206c5c685a30a9a48940cb8a8f18860dbc0959489081600ac0a780190f6a1fbc657400d801600b400280b10006002462b9225007609c403b400b801e002c006839d001201a400993a702e6000c0088cb5027a110c02b810500e62af4a168b06801b01a4009800b00060034103800f257a039c7a78bb101b50046006800b040e00447a792c88023002c001820702e654449f681f119ea020436f81db001e015c005839d0012004c001800d0b8a40740d48b8100d24e9c2268abd1849003e00680030016003c103823f2a2202cc0b9808108324fb40f880e700d2004c9d391c304821fd4091804116fe5142007c00300ee0022006c0150017004c00280090892111c006800b18da286c19882ce8017001400484490026002c720800d0166003c0628095000a002422481b30a421b0c4c587b2801f00ec009800b000a00242248e411a12031400680b30026002c00280090892390401d80750006003c3e884310eaa1d743a68054801f027404a80130016001400484491c82003406280b3004a1b0a006c009000a004c089400b80260024102820700a20014223843b0892238463692b680131fdc0018009040a0144103809d000a004c9128c5714f200cc15b8c67187e1e04013812b06de041a004c7f7005a002c0048ac680171fdc0168331131e002612b8180800b00340018001000a))) (q (ReplayFast.packedGroup 3 0x6a40b180050016003c0d4800324121e2c003875b0daa008a003c011000606a400484c90996002c003800d001e004c12092bd02c631b472d825b00ae166443785dd08fa076c7d04011801606a4006800f0006090406680110f161bb40c880091a9d00460d4800b0006003c0b18007013603340da895f128200443a981610dbe0434a6540118352002c001800f02c6033400381b50136257c120805718da027400f80a500260e54596812927b6037c006400b800e06a400780030f8606f40084007800e002c008c00f18da004c0bf800c8017003c11b4007801e1282002c01d0003003c0018005000206a4006825b000d) (q (ReplayFast.packedGroup 2 0x2b82001c009000e003c001800b000a032c00840058016001c0028009035200440078003021e17bc5b440118006002c004800f2929002e0028007003a03dc711806b030100160048007035200340078003000a132c264809d00164af44a0841721a2020c1cf4005800a491a005c1850df1001e007800b0006) (ReplayFast.packedGroup 0 0x260034002800300021ef2002c003001a004c63490230662)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37233 : (runProg 6 (evenMask 217) (s37233,get4 s37233 0) p37233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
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
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h28 h32 h34 h38 h70 h72 h76 h88 h90 h96 h98 h100 h102 h108 h118
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z7202 u88 88),(R u1 Z3 1)⟩,⟨Z967,(R Z5029 u76 76),Z967,Z967⟩,⟨(R u38 (R u34 Z1925 34) 38),(R Z5573 u90 90),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R Z2698 u100 100),(R Z6390 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3831,(R Z7403 u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1091,Z5174,Z1091,Z1091⟩,⟨Z2135,Z5832,Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6616,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z492,Z4300,Z7604,Z492⟩,⟨Z1308,Z5293,Z1308,Z1308⟩,⟨Z2351,Z6019,Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z6763,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4919 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 Z1516 32),Z5412,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2529 113),(R Z6226 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7047,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,Z7241,(R u65 Z29 65)⟩,⟨(R u28 Z984 28),(R Z5054 u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2007,(R Z5612 u100 100),Z2007,Z2007⟩,⟨Z2768,Z6435,Z2768,Z2768⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z3881,Z7461,(R (R u70 Z298 70) u102 102)⟩,⟨(R Z1176 u88 88),Z5201,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2172,Z5863,Z2172,Z2172⟩,⟨Z2987,(R Z6647 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R Z562 u76 76),(R Z4370 u90 90),Z7709,(R Z562 u76 76)⟩,⟨(R u28 Z1398 28),(R Z5317 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2375,Z6119,Z2375,Z2375⟩,⟨Z3200,Z6790,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4938 u76 76) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5442,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),Z6264,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R Z7089 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3733,Z7279,(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5078 u100 100),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2035,Z5692,Z2035,Z2035⟩,⟨(R u127 Z2850 127),Z6519,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(R Z4100 u76 76),(R Z7515 u88 88),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1256,Z5221,Z1256,Z1256⟩,⟨Z2230,Z5951,Z2230,Z2230⟩,⟨(R Z3016 u90 90),(R Z6695 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4414 u90 90),Z7775,(R u79 Z660 79)⟩,⟨(R u28 Z1418 28),(R Z5337 u90 90),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2401,Z6156,Z2401,Z2401⟩,⟨(R u63 Z3232 63),Z6831,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z887,(R Z4961 u76 76),Z887,Z887⟩,⟨(R Z1789 u33 33),Z5505,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2621 113),Z6298,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,(R Z7126 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,Z7331,(R u65 Z130 65)⟩,⟨Z1064,(R Z5110 u90 90),Z1064,Z1064⟩,⟨(R Z2105 u33 33),(R Z5779 u100 100),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2902,Z6580,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z447 65),Z4244,(R Z7546 u88 88),(R u65 Z447 65)⟩,⟨(R u28 Z1292 28),Z5245,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2319,Z5986,Z2319,Z2319⟩,⟨Z3068,Z6737,Z3068,Z3068⟩⟩,⟨⟨(R u70 Z712 70),Z4654,Z7805,(R u70 Z712 70)⟩,⟨Z1495,(R Z5380 u100 100),Z1495,Z1495⟩,⟨(R u108 Z2492 108),Z6192,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3256 127),Z6863,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z935,(R (R Z4981 u76 76) u100 100),Z935,Z935⟩,⟨(R u34 Z1831 34),(R Z5531 u90 90),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2669,(R Z6350 u88 88),Z2669,Z2669⟩,⟨Z3547,Z7169,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7208 u88 88),(R u1 Z12 1)⟩,⟨(R u28 Z972 28),(R Z5037 u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u38 Z1932 38),(R Z5578 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2707 49),(R Z6398 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R (R Z7409 u88 88) u118 118),(R u65 Z232 65)⟩,⟨(R u70 Z1108 70),Z5183,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R u34 Z2144 34),Z5840,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2953 113),(R Z6622 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4310,Z7614,(R (R Z508 u76 76) u90 90)⟩,⟨Z1381,Z5297,Z1381,Z1381⟩,⟨(R u38 Z2356 38),Z6026,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3162 127),Z6771,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4923 u76 76) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1534,(R Z5418 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2533 113),Z6231,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z7054 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,Z7258,(R u65 Z34 65)⟩,⟨(R u28 Z988 28),(R Z5059 u90 90),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2015,Z5628,Z2015,Z2015⟩,⟨Z2775,(R Z6444 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u15 Z318 15),(R Z4058 u76 76),(R Z7466 u118 118),(R u15 Z318 15)⟩,⟨Z1181,Z5205,Z1181,Z1181⟩,⟨Z2181,Z5867,Z2181,Z2181⟩,⟨Z2991,Z6658,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4384 u90 90) u100 100),Z7715,(R u15 Z619 15)⟩,⟨(R u28 Z1402 28),Z5323,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2381,Z6135,Z2381,Z2381⟩,⟨Z3210,(R Z6797 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z4944 u76 76),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5468 u100 100),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2550 49),Z6271,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,(R Z7094 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R Z7290 u118 118),(R u1 Z91 1)⟩,⟨Z1032,Z5087,Z1032,Z1032⟩,⟨(R u38 Z2042 38),(R Z5762 u100 100),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2863,(R Z6527 u118 118),Z2863,Z2863⟩⟩,⟨⟨(R u72 (R u70 Z394 70) 72),(R Z4114 u76 76),(R Z7521 u88 88),(R u72 (R u70 Z394 70) 72)⟩,⟨Z1273,(R Z5227 u90 90),Z1273,Z1273⟩,⟨(R u108 Z2274 108),Z5962,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3035 63),Z6700,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z683,Z4462,(R Z7780 u118 118),Z683⟩,⟨(R Z1470 u31 31),Z5345,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6163 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6837 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z903,(R Z4965 u76 76),Z903,Z903⟩,⟨(R Z1812 u100 100),(R Z5514 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z6316,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z7144,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3799,(R Z7351 u118 118),(R Z162 u8 8)⟩,⟨Z1072,(R Z5114 u90 90),Z1072,Z1072⟩,⟨Z2110,(R Z5786 u100 100),Z2110,Z2110⟩,⟨(R (R Z2909 u88 88) u118 118),Z6590,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z455,(R Z4260 u90 90),(R Z7551 u88 88),Z455⟩,⟨Z1296,(R Z5269 u100 100),Z1296,Z1296⟩,⟨Z2330,Z5998,Z2330,Z2330⟩,⟨Z3099,Z6745,Z3099,Z3099⟩⟩,⟨⟨(R u70 Z717 70),Z4708,(R Z7821 u118 118),(R u70 Z717 70)⟩,⟨Z1500,Z5394,Z1500,Z1500⟩,⟨Z2504,Z6202,Z2504,Z2504⟩,⟨(R u127 Z3260 127),Z6868,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z941,(R Z4988 u76 76),Z941,Z941⟩,⟨(R u38 Z1873 38),(R (R Z5547 u90 90) u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2673,(R Z6368 u88 88),Z2673,Z2673⟩,⟨Z3561,(R Z7174 u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7214 u88 88),(R u65 Z21 65)⟩,⟨Z976,(R Z5041 u76 76),Z976,Z976⟩,⟨(R u38 (R Z1948 u6 6) 38),(R Z5582 u90 90),(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R u113 Z2743 113),Z6408,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,Z7437,(R u65 Z239 65)⟩,⟨Z1129,Z5189,Z1129,Z1129⟩,⟨(R u34 Z2154 34),Z5849,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2961,Z6627,Z2961,Z2961⟩⟩,⟨⟨Z512,Z4320,Z7629,Z512⟩,⟨(R Z1388 u92 92),Z5308,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2360,Z6103,Z2360,Z2360⟩,⟨(R u127 Z3166 127),Z6776,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4929 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5424 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),(R Z6240 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,Z7067,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3701,Z7265,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1000,Z5065,Z1000,Z1000⟩,⟨Z2025,Z5635,Z2025,Z2025⟩,⟨(R u63 Z2826 63),Z6499,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R (R Z4066 u76 76) u90 90),(R Z7472 u118 118),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u32 Z1191 32),Z5209,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2212 u44 44),Z5871,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3002,(R Z6666 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z645 79),(R Z4396 u90 90),(R Z7728 u118 118),(R u79 Z645 79)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5327 u90 90),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2390,Z6140,Z2390,Z2390⟩,⟨Z3219,(R Z6802 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4948 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 (R u34 Z1723 34) 38),Z5485,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u113 Z2576 113),Z6283,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3420,Z7104,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,Z7304,(R u65 Z115 65)⟩,⟨Z1046,Z5098,Z1046,Z1046⟩,⟨(R u72 Z2065 72),(R Z5769 u100 100),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2878,Z6570,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z414 1),Z4190,(R Z7536 u88 88),(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),(R Z5232 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5968,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3049 127),Z6706,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z696 u6 6),Z4502,(R Z7794 u118 118),(R Z696 u6 6)⟩,⟨Z1480,(R Z5353 u100 100),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6170,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6854 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z913,(R (R Z4971 u76 76) u90 90),Z913,Z913⟩,⟨Z1817,(R Z5518 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6326,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,(R Z7150 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3814,Z7380,(R Z166 u8 8)⟩,⟨Z1077,Z5135,Z1077,Z1077⟩,⟨Z2116,Z5820,Z2116,Z2116⟩,⟨(R u49 Z2914 49),(R Z6596 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z475,(R Z4276 u100 100),(R (R Z7562 u88 88) u118 118),Z475⟩,⟨(R u28 Z1300 28),(R Z5274 u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2340,Z6003,Z2340,Z2340⟩,⟨(R u108 Z3109 108),Z6749,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4905 u76 76),(R Z7830 u118 118),(R u15 Z732 15)⟩,⟨(R u32 Z1504 32),Z5399,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2515 49),Z6208,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z6881 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z951,(R (R Z5013 u76 76) u100 100),Z951,Z951⟩,⟨(R Z1897 u33 33),(R Z5562 u90 90),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2684,(R Z6375 u88 88),Z2684,Z2684⟩,⟨Z3591,(R Z7186 u118 118),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,Z7224,(R u65 Z25 65)⟩,⟨Z980,(R Z5049 u76 76),Z980,Z980⟩,⟨Z2001,(R Z5586 u90 90),Z2001,Z2001⟩,⟨(R u38 Z2756 38),Z6422,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u72 (R u70 Z284 70) 72),Z3875,Z7453,(R u72 (R u70 Z284 70) 72)⟩,⟨(R Z1154 u31 31),Z5195,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2165 108),Z5854,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2978,Z6638,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),Z4348,Z7702,(R u79 Z551 79)⟩,⟨Z1393,Z5312,Z1393,Z1393⟩,⟨(R u38 Z2365 38),Z6110,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3194,Z6782,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z759 15),(R Z4934 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1551 u90 90),(R Z5430 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2542 49),Z6252,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R Z7080 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3716,Z7274,(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5070,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2030,Z5650,Z2030,Z2030⟩,⟨(R u127 Z2841 127),Z6506,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4084 u76 76) u100 100),(R Z7494 u88 88),(R u79 Z343 79)⟩,⟨(R Z1205 u8 8),Z5216,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u108 Z2219 108),Z5911,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3012,Z6672,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z656 79),(R Z4408 u90 90),Z7770,(R u79 Z656 79)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5333 u90 90),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2397,Z6147,Z2397,Z2397⟩,⟨Z3226,Z6811,Z3226,Z3226⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4952 u76 76) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1773,Z5501,Z1773,Z1773⟩,⟨(R u49 Z2598 49),(R Z6288 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,Z7121,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R Z7317 u88 88),(R u65 Z126 65)⟩,⟨Z1053,(R Z5102 u90 90),Z1053,Z1053⟩,⟨Z2083,(R Z5773 u100 100),Z2083,Z2083⟩,⟨Z2883,Z6575,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z437 65),(R Z4200 u90 90),(R Z7542 u88 88),(R u65 Z437 65)⟩,⟨Z1287,Z5239,Z1287,Z1287⟩,⟨Z2295,(R Z5975 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3057 127),Z6731,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4576 u100 100),Z7799,(R u70 Z705 70)⟩,⟨Z1491,(R Z5374 u100 100),Z1491,Z1491⟩,⟨(R Z2477 u44 44),(R Z6180 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),Z6859,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z922,(R (R Z4975 u76 76) u90 90),Z922,Z922⟩,⟨Z1824,(R Z5525 u90 90),Z1824,Z1824⟩,⟨Z2664,(R Z6342 u118 118),Z2664,Z2664⟩,⟨Z3536,Z7157,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3827,(R Z7395 u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨Z1083,(R Z5153 u100 100),Z1083,Z1083⟩,⟨Z2130,Z5825,Z2130,Z2130⟩,⟨(R u49 Z2927 49),Z6603,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z482,Z4290,(R (R Z7566 u88 88) u118 118),Z482⟩,⟨(R u28 Z1304 28),Z5288,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2345,Z6008,Z2345,Z2345⟩,⟨Z3124,Z6755,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4911 u76 76) u100 100),(R Z7851 u118 118),(R u79 Z742 79)⟩,⟨(R u32 Z1512 32),Z5404,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2525 113),Z6218,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),Z7040,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z962,(R (R Z5017 u76 76) u100 100),Z962,Z962⟩,⟨(R Z1919 u102 102),(R Z5568 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2694 u100 100),(R Z6380 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3615,Z7194,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7204 u88 88),(R u1 Z5 1)⟩,⟨Z969,(R Z5031 u76 76),Z969,Z969⟩,⟨(R u38 Z1927 38),(R Z5574 u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2699 u100 100),(R (R Z6394 u88 88) u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3832,(R Z7404 u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1094,Z5175,Z1094,Z1094⟩,⟨Z2136,Z5833,Z2136,Z2136⟩,⟨(R u113 Z2946 113),Z6618,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z503,Z4302,Z7609,Z503⟩,⟨Z1341,Z5294,Z1341,Z1341⟩,⟨Z2352,(R Z6022 u118 118),Z2352,Z2352⟩,⟨(R u127 Z3152 127),Z6764,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4920 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1518,Z5413,Z1518,Z1518⟩,⟨(R u113 Z2530 113),(R Z6227 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z7050,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,Z7245,(R u65 Z30 65)⟩,⟨(R u28 Z985 28),(R Z5055 u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2009,(R Z5614 u100 100),Z2009,Z2009⟩,⟨(R u38 Z2769 38),Z6438,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z300,Z3882,Z7462,Z300⟩,⟨(R Z1177 u88 88),Z5202,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2174 108),Z5864,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2988,Z6650,Z2988,Z2988⟩⟩,⟨⟨(R u28 Z579 28),(R Z4372 u90 90),(R Z7710 u118 118),(R u28 Z579 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5319,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2377,Z6126,Z2377,Z2377⟩,⟨Z3201,(R Z6791 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4939 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5447,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6267,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3355,(R Z7091 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,Z7282,(R u65 Z69 65)⟩,⟨Z1023,Z5081,Z1023,Z1023⟩,⟨Z2036,Z5702,Z2036,Z2036⟩,⟨(R u127 Z2852 127),Z6520,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4106 u76 76),(R Z7518 u88 88),(R u72 Z386 72)⟩,⟨Z1257,(R Z5222 u90 90),Z1257,Z1257⟩,⟨Z2241,Z5958,Z2241,Z2241⟩,⟨(R Z3017 u90 90),(R Z6696 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z669,(R Z4416 u90 90),Z7776,Z669⟩,⟨Z1447,(R Z5338 u90 90),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6158,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z6832,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z888,(R Z4962 u76 76),Z888,Z888⟩,⟨(R Z1791 u33 33),Z5506,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2622 113),Z6306,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,Z7127,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3787,Z7345,Z139⟩,⟨Z1069,(R Z5111 u90 90),Z1069,Z1069⟩,⟨(R Z2107 u33 33),(R Z5780 u100 100),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2906 u118 118),Z6586,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4254,(R Z7548 u88 88),(R u65 Z449 65)⟩,⟨Z1293,Z5246,Z1293,Z1293⟩,⟨Z2326,Z5994,Z2326,Z2326⟩,⟨Z3071,Z6739,Z3071,Z3071⟩⟩,⟨⟨(R u70 Z714 70),Z4658,Z7812,(R u70 Z714 70)⟩,⟨Z1496,(R Z5381 u100 100),Z1496,Z1496⟩,⟨(R u108 Z2493 108),Z6198,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3257 127),Z6865,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z938,(R Z4984 u76 76),Z938,Z938⟩,⟨(R u34 Z1834 34),(R (R Z5543 u90 90) u100 100),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2670,(R Z6352 u88 88),Z2670,Z2670⟩,⟨Z3553,(R Z7170 u118 118),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3641,(R Z7211 u88 88),(R (R u1 Z18 1) u33 33)⟩,⟨Z973,(R Z5038 u76 76),Z973,Z973⟩,⟨(R u38 (R u34 Z1935 34) 38),(R Z5579 u90 90),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u49 Z2719 49),(R Z6399 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,Z7415,(R u65 Z233 65)⟩,⟨(R u70 Z1110 70),Z5184,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u34 Z2145 34),Z5843,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u113 Z2955 113),(R Z6623 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4312,Z7615,(R (R Z509 u76 76) u90 90)⟩,⟨Z1382,Z5303,Z1382,Z1382⟩,⟨(R u38 Z2357 38),Z6027,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3163 127),Z6772,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4924 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1535,(R Z5419 u90 90),Z1535,Z1535⟩,⟨(R u113 Z2534 113),Z6232,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),Z7057,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z35,Z3688,Z7262,Z35⟩,⟨Z989,Z5060,Z989,Z989⟩,⟨Z2016,Z5629,Z2016,Z2016⟩,⟨Z2806,Z6446,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),(R Z4060 u76 76),Z7467,(R u15 Z320 15)⟩,⟨(R u32 Z1184 32),Z5206,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2187 u98 98),Z5868,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2992,Z6659,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z621 15),(R Z4390 u90 90),(R Z7716 u118 118),(R u15 Z621 15)⟩,⟨(R u28 Z1403 28),Z5324,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2384,Z6136,Z2384,Z2384⟩,⟨Z3213,(R Z6798 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4945 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5469 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6272,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3413,Z7096,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7291,(R u1 Z92 1)⟩,⟨Z1037,(R Z5088 u90 90),Z1037,Z1037⟩,⟨(R u38 Z2044 38),(R Z5764 u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2871,(R Z6528 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u72 Z397 72),(R Z4116 u76 76),(R Z7532 u88 88),(R u72 Z397 72)⟩,⟨Z1274,(R Z5228 u90 90),Z1274,Z1274⟩,⟨(R u108 Z2280 108),Z5963,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3037 63),(R Z6702 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z690,Z4482,Z7781,Z690⟩,⟨(R Z1471 u31 31),Z5347,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6164 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),Z6838,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z906,(R (R Z4966 u76 76) u90 90),Z906,Z906⟩,⟨(R Z1813 u100 100),(R Z5515 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),Z6318,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,Z7145,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3800,Z7367,(R Z163 u8 8)⟩,⟨Z1074,Z5126,Z1074,Z1074⟩,⟨Z2112,(R Z5787 u100 100),Z2112,Z2112⟩,⟨(R Z2910 u88 88),Z6591,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z459,Z4262,(R Z7553 u88 88),Z459⟩,⟨Z1297,(R Z5270 u100 100),Z1297,Z1297⟩,⟨Z2331,Z5999,Z2331,Z2331⟩,⟨(R u108 Z3100 108),(R Z6746 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z720,Z4710,Z7827,Z720⟩,⟨(R u32 Z1501 32),Z5395,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2509 49),Z6203,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),Z6873,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z948,(R Z4989 u76 76),Z948,Z948⟩,⟨(R u38 Z1874 38),(R (R Z5548 u90 90) u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2678,(R Z6370 u88 88),Z2678,Z2678⟩,⟨Z3581,Z7177,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7216,(R u65 Z22 65)⟩,⟨Z977,(R Z5042 u76 76),Z977,Z977⟩,⟨Z1977,(R Z5583 u90 90),Z1977,Z1977⟩,⟨(R u113 Z2744 113),Z6414,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u72 (R u70 Z275 70) 72),Z3866,Z7438,(R u72 (R u70 Z275 70) 72)⟩,⟨Z1130,Z5190,Z1130,Z1130⟩,⟨Z2155,Z5850,Z2155,Z2155⟩,⟨Z2965,Z6630,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z519 15),(R Z4332 u100 100),Z7631,(R u15 Z519 15)⟩,⟨(R Z1389 u92 92),Z5309,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u38 Z2362 38),Z6104,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3175,(R Z6777 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z755 79),(R Z4930 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5427 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2538 113),Z6242,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z7068 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,Z7268,(R u1 Z43 1)⟩,⟨Z1006,Z5066,Z1006,Z1006⟩,⟨Z2027,Z5636,Z2027,Z2027⟩,⟨(R u127 Z2834 127),Z6500,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R (R Z4068 u76 76) u90 90),(R Z7486 u118 118),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u32 Z1193 32),(R Z5212 u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2214 u44 44),Z5872,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3003,(R Z6667 u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z646 79),(R Z4400 u90 90),(R Z7730 u118 118),(R u79 Z646 79)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5328 u90 90),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2393,Z6143,Z2393,Z2393⟩,⟨Z3222,(R Z6803 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4949 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5491,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R (R Z2593 u98 98) u118 118),Z6284,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3434,Z7106,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R Z7309 u88 88),(R u65 Z116 65)⟩,⟨Z1048,Z5099,Z1048,Z1048⟩,⟨(R u72 Z2066 72),(R Z5770 u100 100),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2880,Z6571,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z415 1),Z4194,(R (R Z7537 u88 88) u118 118),(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),(R Z5233 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5970,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3050 127),(R Z6710 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4560 u100 100),Z7795,(R Z697 u6 6)⟩,⟨Z1481,Z5356,Z1481,Z1481⟩,⟨Z2454,Z6172,Z2454,Z2454⟩,⟨(R u127 Z3249 127),Z6855,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4972 u76 76) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u34 Z1819 34),(R Z5519 u90 90),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2645,Z6327,Z2645,Z2645⟩,⟨Z3517,Z7151,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3816,(R Z7381 u118 118),(R Z167 u8 8)⟩,⟨Z1078,Z5137,Z1078,Z1078⟩,⟨Z2121,Z5821,Z2121,Z2121⟩,⟨(R u49 Z2917 49),Z6598,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z478,Z4282,(R Z7563 u88 88),Z478⟩,⟨(R u28 Z1301 28),(R Z5275 u100 100),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2342,Z6004,Z2342,Z2342⟩,⟨(R u108 Z3111 108),(R Z6750 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4906 u76 76),Z7831,(R u15 Z734 15)⟩,⟨Z1509,Z5400,Z1509,Z1509⟩,⟨(R u49 Z2517 49),Z6210,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3267 63),Z6882,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z952,(R (R Z5014 u76 76) u100 100),Z952,Z952⟩,⟨Z1911,(R Z5563 u90 90),Z1911,Z1911⟩,⟨Z2686,(R Z6376 u88 88),Z2686,Z2686⟩,⟨Z3595,(R Z7188 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,Z7226,(R u65 Z26 65)⟩,⟨(R u28 Z981 28),(R Z5051 u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2002,Z5591,Z2002,Z2002⟩,⟨(R u38 Z2761 38),Z6423,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u72 (R u70 Z285 70) 72),Z3878,Z7454,(R u72 (R u70 Z285 70) 72)⟩,⟨Z1167,Z5196,Z1167,Z1167⟩,⟨(R u108 Z2166 108),Z5855,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2981,Z6639,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z555 79),Z4352,(R Z7703 u118 118),(R u79 Z555 79)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5313 u90 90),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u38 Z2366 38),(R Z6114 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3195,Z6784,Z3195,Z3195⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4935 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5436,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2543 49),Z6259,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R Z7082 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,Z7275,(R u65 Z63 65)⟩,⟨(R Z1019 u88 88),Z5072,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u38 Z2031 38),Z5651,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2846 127),Z6507,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4092 u76 76),(R Z7500 u88 88),(R u79 Z344 79)⟩,⟨Z1235,Z5218,Z1235,Z1235⟩,⟨(R u108 Z2223 108),Z5931,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3013 u90 90),Z6690,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4410 u90 90),Z7772,(R u79 Z657 79)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5334 u90 90),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R Z2398 u102 102),Z6148,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3227 u118 118),Z6815,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z864,(R (R Z4956 u76 76) u100 100),Z864,Z864⟩,⟨(R Z1786 u33 33),Z5502,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2608 49),Z6290,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3458,Z7122,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R (R Z7318 u88 88) u118 118),(R u65 Z127 65)⟩,⟨Z1057,(R Z5103 u90 90),Z1057,Z1057⟩,⟨Z2084,(R Z5774 u100 100),Z2084,Z2084⟩,⟨Z2884,Z6576,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z440 65),Z4202,(R Z7543 u88 88),(R u65 Z440 65)⟩,⟨(R u28 Z1289 28),Z5240,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2300,(R Z5976 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3061 127),Z6732,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4578 u100 100),Z7800,(R u70 Z706 70)⟩,⟨Z1492,(R Z5375 u100 100),Z1492,Z1492⟩,⟨Z2478,Z6182,Z2478,Z2478⟩,⟨(R u127 Z3253 127),Z6860,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z925,(R (R Z4976 u76 76) u90 90),Z925,Z925⟩,⟨Z1825,(R Z5528 u90 90),Z1825,Z1825⟩,⟨Z2665,(R Z6343 u118 118),Z2665,Z2665⟩,⟨Z3542,Z7159,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z194,Z3828,Z7396,Z194⟩,⟨Z1085,(R Z5154 u100 100),Z1085,Z1085⟩,⟨Z2131,Z5826,Z2131,Z2131⟩,⟨(R u49 Z2930 49),Z6604,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z483,Z4292,Z7581,Z483⟩,⟨Z1305,Z5289,Z1305,Z1305⟩,⟨Z2347,Z6014,Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6757,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4914 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1513 32),Z5406,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2526 113),Z6219,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7042,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z964,(R (R Z5018 u76 76) u100 100),Z964,Z964⟩,⟨(R Z1920 u102 102),(R Z5569 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2695,(R Z6386 u88 88),Z2695,Z2695⟩,⟨Z3617,Z7195,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7206 u88 88),(R u1 Z8 1)⟩,⟨Z970,(R Z5032 u76 76),Z970,Z970⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z5575 u90 90),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨Z2700,(R (R Z6395 u88 88) u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3842,(R Z7407 u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1097 u6 6),Z5177,(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨(R u34 Z2141 34),Z5834,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2947 113),Z6619,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4306,Z7611,(R (R Z506 u76 76) u90 90)⟩,⟨(R u28 Z1343 28),Z5295,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u38 Z2353 38),(R Z6023 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3153 127),(R Z6765 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4921 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1519,Z5415,Z1519,Z1519⟩,⟨(R u113 Z2531 113),(R Z6228 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R Z7051 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R Z7246 u118 118),(R u65 Z31 65)⟩,⟨Z986,(R Z5056 u76 76),Z986,Z986⟩,⟨Z2010,(R Z5615 u100 100),Z2010,Z2010⟩,⟨(R u38 Z2770 38),Z6439,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u15 Z314 15),Z3885,Z7464,(R u15 Z314 15)⟩,⟨(R Z1179 u88 88),Z5203,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2175 108),Z5865,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2989,Z6651,Z2989,Z2989⟩⟩,⟨⟨(R Z587 u44 44),(R Z4374 u90 90),Z7712,(R Z587 u44 44)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5320,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2378,Z6128,Z2378,Z2378⟩,⟨Z3203,(R Z6793 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z4940 u76 76),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5453,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u49 Z2548 49),Z6268,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,(R Z7092 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R Z7288 u118 118),Z88⟩,⟨Z1025,Z5084,Z1025,Z1025⟩,⟨Z2038,Z5706,Z2038,Z2038⟩,⟨Z2855,Z6522,Z2855,Z2855⟩⟩,⟨⟨(R u72 (R u70 Z390 70) 72),(R Z4108 u76 76),(R Z7519 u88 88),(R u72 (R u70 Z390 70) 72)⟩,⟨Z1259,(R Z5223 u90 90),Z1259,Z1259⟩,⟨(R u108 Z2269 108),Z5959,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3018,Z6698,Z3018,Z3018⟩⟩,⟨⟨Z671,(R Z4420 u90 90),Z7778,Z671⟩,⟨Z1452,(R Z5339 u90 90),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6159,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z6835,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z889,(R Z4963 u76 76),Z889,Z889⟩,⟨Z1808,(R Z5509 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6314,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,Z7138,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z7346,Z141⟩,⟨Z1070,(R Z5112 u90 90),Z1070,Z1070⟩,⟨(R Z2108 u33 33),(R Z5781 u100 100),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6587,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4256,(R Z7549 u88 88),(R u65 Z450 65)⟩,⟨Z1294,(R Z5248 u100 100),Z1294,Z1294⟩,⟨Z2328,Z5995,Z2328,Z2328⟩,⟨(R u28 Z3075 28),Z6741,(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R u70 Z715 70),Z4678,(R Z7813 u118 118),(R u70 Z715 70)⟩,⟨Z1497,Z5390,Z1497,Z1497⟩,⟨(R u108 Z2497 108),Z6199,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3258 127),Z6866,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z939,(R Z4986 u76 76),Z939,Z939⟩,⟨(R Z1843 u44 44),(R (R Z5544 u90 90) u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2671,(R Z6358 u88 88),Z2671,Z2671⟩,⟨Z3555,Z7171,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7212 u88 88),(R u65 Z19 65)⟩,⟨Z974,(R Z5039 u76 76),Z974,Z974⟩,⟨(R u38 (R u34 Z1936 34) 38),(R Z5580 u90 90),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u113 Z2738 113),(R Z6400 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,Z7422,(R u65 Z237 65)⟩,⟨(R u70 Z1119 70),Z5186,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2146,Z5845,Z2146,Z2146⟩,⟨(R u113 Z2956 113),(R Z6624 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4314 u90 90),Z7617,(R Z510 u90 90)⟩,⟨Z1383,Z5304,Z1383,Z1383⟩,⟨Z2358,Z6028,Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z6773,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4925 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1536,(R (R Z5421 u90 90) u100 100),Z1536,Z1536⟩,⟨(R u113 Z2535 113),Z6236,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),Z7062,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,(R Z7263 u118 118),(R u1 Z37 1)⟩,⟨(R u28 Z990 28),Z5061,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2019,Z5630,Z2019,Z2019⟩,⟨(R u63 Z2814 63),Z6448,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4062 u76 76),Z7470,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1186,Z5207,Z1186,Z1186⟩,⟨Z2189,Z5869,Z2189,Z2189⟩,⟨Z2994,Z6662,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z622 15),(R Z4392 u90 90),Z7717,(R u15 Z622 15)⟩,⟨(R u28 Z1404 28),Z5325,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2386,Z6138,Z2386,Z2386⟩,⟨Z3215,(R Z6799 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4946 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5470 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),Z6280,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3417,Z7098,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R Z7292 u118 118),(R u1 Z100 1)⟩,⟨Z1038,Z5090,Z1038,Z1038⟩,⟨Z2047,(R Z5765 u100 100),Z2047,Z2047⟩,⟨Z2872,Z6530,Z2872,Z2872⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R Z4134 u90 90),(R Z7533 u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1277,(R Z5230 u90 90),Z1277,Z1277⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5964,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3042,(R Z6703 u118 118),Z3042,Z3042⟩⟩,⟨⟨Z694,Z4494,Z7783,Z694⟩,⟨Z1478,Z5349,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6166,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z6849,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4967 u76 76) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1814 u100 100),(R Z5516 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z6319,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z7148,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3810,Z7374,(R Z164 u8 8)⟩,⟨Z1075,(R Z5128 u100 100),Z1075,Z1075⟩,⟨Z2113,Z5817,Z2113,Z2113⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6594 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z471,Z4266,(R (R Z7555 u88 88) u118 118),Z471⟩,⟨Z1298,(R Z5271 u100 100),Z1298,Z1298⟩,⟨Z2338,Z6000,Z2338,Z2338⟩,⟨(R u108 Z3105 108),Z6747,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z726 15),Z4720,(R Z7828 u118 118),(R u15 Z726 15)⟩,⟨(R u32 Z1502 32),Z5397,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2511 49),Z6206,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3262 127),Z6878,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z949,(R Z4990 u76 76),Z949,Z949⟩,⟨(R u38 Z1879 38),(R (R Z5549 u90 90) u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2680,(R Z6372 u88 88),Z2680,Z2680⟩,⟨Z3585,Z7181,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,Z7218,(R u65 Z23 65)⟩,⟨(R u28 Z978 28),(R Z5043 u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1978,(R Z5584 u90 90),Z1978,Z1978⟩,⟨(R u113 Z2745 113),Z6416,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u72 (R u70 Z276 70) 72),Z3868,Z7441,(R u72 (R u70 Z276 70) 72)⟩,⟨Z1142,Z5193,Z1142,Z1142⟩,⟨(R u34 Z2156 34),Z5851,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2968,Z6631,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z531 15),Z4340,(R Z7632 u118 118),(R u15 Z531 15)⟩,⟨(R Z1390 u92 92),Z5310,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u38 Z2363 38),Z6106,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3177,Z6778,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z757 79),(R Z4931 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5428 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2540 113),Z6244,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z7071,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3704,Z7269,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1012,Z5068,Z1012,Z1012⟩,⟨Z2028,Z5643,Z2028,Z2028⟩,⟨(R u127 Z2837 127),Z6502,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4070 u76 76),(R Z7488 u118 118),(R u79 Z340 79)⟩,⟨(R u32 Z1197 32),Z5214,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u108 Z2217 108),Z5875,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3005,(R Z6668 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z647 79),(R Z4404 u90 90),(R Z7732 u118 118),(R u79 Z647 79)⟩,⟨(R u28 Z1408 28),(R (R Z5330 u90 90) u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R Z2395 u102 102),Z6144,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3224 u118 118),(R (R Z6804 u88 88) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4950 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,Z5495,Z1765,Z1765⟩,⟨Z2594,(R Z6286 u118 118),Z2594,Z2594⟩,⟨Z3451,Z7119,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R Z7311 u88 88),(R u65 Z117 65)⟩,⟨Z1051,Z5100,Z1051,Z1051⟩,⟨(R u72 Z2076 72),(R Z5771 u100 100),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2881,Z6572,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z426 1),Z4196,(R Z7538 u88 88),(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),(R Z5234 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5971,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3051 127),(R Z6711 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4562 u100 100),(R Z7796 u118 118),(R u70 Z702 70)⟩,⟨Z1482,Z5361,Z1482,Z1482⟩,⟨(R Z2475 u44 44),Z6174,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3250 127),Z6856,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4973 u76 76) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u34 Z1821 34),(R Z5520 u90 90),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2647,Z6334,Z2647,Z2647⟩,⟨Z3525,Z7155,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3823,Z7387,(R u72 Z173 72)⟩,⟨Z1080,(R Z5150 u100 100),Z1080,Z1080⟩,⟨Z2122,Z5823,Z2122,Z2122⟩,⟨(R u49 Z2920 49),Z6599,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z480,Z4284,(R (R Z7564 u88 88) u118 118),Z480⟩,⟨(R u28 Z1302 28),(R Z5276 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2343,Z6006,Z2343,Z2343⟩,⟨(R u108 Z3114 108),Z6751,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4907 u76 76) u90 90),Z7839,(R u15 Z735 15)⟩,⟨Z1510,Z5401,Z1510,Z1510⟩,⟨(R u49 Z2518 49),Z6211,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7038,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z960,(R (R Z5015 u76 76) u100 100),Z960,Z960⟩,⟨Z1912,(R Z5564 u90 90),Z1912,Z1912⟩,⟨Z2688,(R Z6378 u88 88),Z2688,Z2688⟩,⟨Z3613,Z7191,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,Z7239,(R u65 Z27 65)⟩,⟨Z982,(R Z5052 u76 76),Z982,Z982⟩,⟨Z2004,Z5597,Z2004,Z2004⟩,⟨(R u38 Z2763 38),Z6426,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u72 (R u70 Z287 70) 72),Z3879,Z7458,(R u72 (R u70 Z287 70) 72)⟩,⟨Z1168,(R Z5198 u100 100),Z1168,Z1168⟩,⟨Z2168,Z5857,Z2168,Z2168⟩,⟨Z2984,Z6642,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z556 79),Z4356,Z7705,(R u79 Z556 79)⟩,⟨(R u28 Z1396 28),Z5314,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2367,(R Z6115 u88 88),Z2367,Z2367⟩,⟨Z3196,Z6785,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z762 15),(R Z4936 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5439,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6260,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3328,(R Z7084 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R Z7276 u118 118),(R u65 Z64 65)⟩,⟨(R Z1020 u92 92),(R Z5074 u90 90),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u38 Z2032 38),(R Z5665 u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2847 127),Z6510,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4096 u76 76),(R Z7513 u88 88),(R u79 Z346 79)⟩,⟨Z1247,Z5219,Z1247,Z1247⟩,⟨(R u108 Z2224 108),Z5943,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3014 u90 90),Z6691,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4412 u90 90),Z7773,(R u79 Z658 79)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5335 u90 90),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R Z2399 u102 102),Z6154,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3228 u118 118),Z6817,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z885,(R Z4958 u76 76),Z885,Z885⟩,⟨(R Z1787 u33 33),Z5503,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 Z2610 49),Z6292,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,Z7124,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R Z7319 u88 88),(R u65 Z128 65)⟩,⟨Z1058,(R (R Z5105 u90 90) u100 100),Z1058,Z1058⟩,⟨Z2095,(R Z5775 u100 100),Z2095,Z2095⟩,⟨Z2885,Z6578,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z441 65),(R Z4214 u100 100),(R (R Z7544 u88 88) u118 118),(R u65 Z441 65)⟩,⟨(R u28 Z1290 28),Z5243,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2317,Z5978,Z2317,Z2317⟩,⟨(R u127 Z3062 127),(R Z6734 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4586 u100 100),(R Z7801 u118 118),(R u70 Z708 70)⟩,⟨Z1493,(R Z5378 u100 100),Z1493,Z1493⟩,⟨(R Z2479 u44 44),Z6184,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R Z6861 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z926,(R (R Z4977 u76 76) u90 90),Z926,Z926⟩,⟨Z1828,(R Z5529 u90 90),Z1828,Z1828⟩,⟨Z2666,(R Z6344 u118 118),Z2666,Z2666⟩,⟨Z3543,Z7162,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3829,(R Z7400 u88 88),(R u1 Z206 1)⟩,⟨Z1087,(R Z5156 u100 100),Z1087,Z1087⟩,⟨Z2133,Z5827,Z2133,Z2133⟩,⟨(R u49 Z2932 49),Z6607,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z484,Z4294,(R Z7586 u118 118),Z484⟩,⟨Z1306,Z5291,Z1306,Z1306⟩,⟨Z2348,Z6015,Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z6761,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4917 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 Z1514 32),Z5408,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2527 113),Z6222,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z7044,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z965,(R (R Z5019 u76 76) u100 100),Z965,Z965⟩,⟨(R Z1922 u102 102),(R Z5570 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2696 u100 100),(R Z6387 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3618,Z7198,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R Z7207 u88 88),(R u1 Z9 1)⟩,⟨Z971,(R Z5033 u76 76),Z971,Z971⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z5577 u90 90),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u49 Z2706 49),(R (R Z6396 u88 88) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3847,(R Z7408 u88 88),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1107,Z5179,Z1107,Z1107⟩,⟨Z2143,Z5839,Z2143,Z2143⟩,⟨(R u113 Z2952 113),Z6620,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4308,Z7612,(R Z507 u76 76)⟩,⟨Z1355,Z5296,Z1355,Z1355⟩,⟨Z2354,(R Z6024 u118 118),Z2354,Z2354⟩,⟨(R u127 Z3154 127),Z6768,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4922 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1520,Z5417,Z1520,Z1520⟩,⟨(R u113 Z2532 113),Z6230,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),Z7052,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,Z7247,(R u65 Z32 65)⟩,⟨(R u28 Z987 28),Z5058,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2013,Z5625,Z2013,Z2013⟩,⟨(R u38 Z2773 38),(R Z6442 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4056 u76 76),Z7465,(R u15 Z315 15)⟩,⟨(R Z1180 u88 88),Z5204,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2178 108),Z5866,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2990,Z6652,Z2990,Z2990⟩⟩,⟨⟨Z618,(R Z4376 u90 90),Z7714,Z618⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5321,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2380,Z6134,Z2380,Z2380⟩,⟨Z3209,(R Z6795 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4942 u76 76) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u32 (R u28 Z1624 28) 32),(R Z5466 u100 100),(R u32 (R u28 Z1624 28) 32),(R u32 (R u28 Z1624 28) 32)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6270,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3359,(R (R Z7093 u88 88) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,Z7289,(R u1 Z90 1)⟩,⟨Z1031,Z5086,Z1031,Z1031⟩,⟨(R u38 Z2041 38),(R Z5761 u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2859,(R Z6526 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(R Z4112 u76 76),(R (R Z7520 u88 88) u118 118),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1260,(R (R Z5225 u90 90) u100 100),Z1260,Z1260⟩,⟨(R u108 Z2271 108),Z5960,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3024 63),Z6699,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z677,Z4450,Z7779,Z677⟩,⟨(R Z1468 u31 31),(R Z5342 u100 100),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6162 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),Z6836,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z902,(R Z4964 u76 76),Z902,Z902⟩,⟨Z1809,(R (R Z5511 u90 90) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2624 113),Z6315,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,Z7142,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z161,Z3794,Z7350,Z161⟩,⟨Z1071,(R Z5113 u90 90),Z1071,Z1071⟩,⟨(R Z2109 u33 33),(R Z5783 u100 100),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6588,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4258 u90 90),(R (R Z7550 u88 88) u118 118),(R u65 Z452 65)⟩,⟨Z1295,Z5250,Z1295,Z1295⟩,⟨Z2329,Z5996,Z2329,Z2329⟩,⟨(R u28 Z3086 28),Z6742,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z716,Z4680,Z7816,Z716⟩,⟨Z1499,Z5393,Z1499,Z1499⟩,⟨(R u108 Z2498 108),Z6200,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3259 127),(R Z6867 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z940,(R Z4987 u76 76),Z940,Z940⟩,⟨Z1871,(R (R Z5546 u90 90) u100 100),Z1871,Z1871⟩,⟨Z2672,(R Z6366 u88 88),Z2672,Z2672⟩,⟨Z3560,(R Z7172 u118 118),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R (R Z7213 u88 88) u118 118),(R u65 Z20 65)⟩,⟨(R u28 Z975 28),(R Z5040 u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z5581 u90 90),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u113 Z2739 113),Z6406,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3855,Z7436,(R u65 Z238 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5187,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u34 Z2153 34),Z5847,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u113 Z2958 113),Z6626,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4316 u90 90),Z7622,(R (R Z511 u76 76) u90 90)⟩,⟨Z1387,Z5307,Z1387,Z1387⟩,⟨(R u38 Z2359 38),Z6102,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3165 127),Z6775,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4927 u76 76) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1546,(R Z5423 u90 90),Z1546,Z1546⟩,⟨(R u113 Z2536 113),(R Z6238 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3316 u96 96),Z7065,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3699,Z7264,(R u1 Z38 1)⟩,⟨Z999,(R Z5063 u100 100),Z999,Z999⟩,⟨Z2024,Z5634,Z2024,Z2024⟩,⟨(R u63 Z2815 63),Z6498,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4064 u76 76),Z7471,(R u79 (R u72 Z331 72) 79)⟩,⟨(R u32 Z1187 32),(R Z5208 u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2211 u44 44),Z5870,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2997,Z6663,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z634 15),(R Z4394 u90 90),(R Z7721 u118 118),(R u15 Z634 15)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5326,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2387,Z6139,Z2387,Z2387⟩,⟨Z3216,(R Z6800 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4947 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5484,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2571 113),Z6282,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3418,Z7100,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,Z7299,(R u1 Z104 1)⟩,⟨Z1045,(R Z5092 u100 100),Z1045,Z1045⟩,⟨Z2064,(R Z5768 u100 100),Z2064,Z2064⟩,⟨Z2875,Z6532,Z2875,Z2875⟩⟩,⟨⟨Z406,(R Z4136 u90 90),(R Z7535 u88 88),Z406⟩,⟨Z1280,(R Z5231 u90 90),Z1280,Z1280⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5967,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3045 127),(R Z6704 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4498,(R Z7792 u118 118),(R Z695 u6 6)⟩,⟨Z1479,Z5350,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6168,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6853,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R Z912 u90 90),(R (R (R Z4969 u76 76) u90 90) u100 100),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z1815 u100 100),(R Z5517 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),Z6323,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,Z7149,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z165,Z3813,(R Z7375 u118 118),Z165⟩,⟨Z1076,Z5131,Z1076,Z1076⟩,⟨Z2115,Z5819,Z2115,Z2115⟩,⟨Z2912,(R Z6595 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z472,(R Z4274 u100 100),(R Z7556 u88 88),Z472⟩,⟨(R u28 Z1299 28),(R Z5273 u100 100),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2339,Z6002,Z2339,Z2339⟩,⟨Z3108,Z6748,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z730 15),(R Z4904 u76 76),Z7829,(R u15 Z730 15)⟩,⟨(R u32 Z1503 32),Z5398,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2514 49),Z6207,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z6879 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z950,(R Z5001 u76 76),Z950,Z950⟩,⟨Z1885,(R (R Z5550 u90 90) u100 100),Z1885,Z1885⟩,⟨Z2682,(R Z6374 u88 88),Z2682,Z2682⟩,⟨Z3589,Z7185,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,Z7220,(R u65 Z24 65)⟩,⟨(R u28 Z979 28),(R Z5047 u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1998,(R Z5585 u90 90),Z1998,Z1998⟩,⟨(R Z2750 u118 118),Z6418,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u70 Z281 70),Z3874,(R Z7442 u118 118),(R u70 Z281 70)⟩,⟨(R Z1153 u31 31),(R Z5194 u90 90),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2163 108),Z5853,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2977,Z6632,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),Z4344,Z7698,(R u79 Z550 79)⟩,⟨(R Z1392 u92 92),Z5311,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2364,Z6108,Z2364,Z2364⟩,⟨Z3182,(R Z6779 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z758,(R Z4933 u76 76),Z758,Z758⟩,⟨(R Z1550 u96 96),(R Z5429 u90 90),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2541,Z6250,Z2541,Z2541⟩,⟨Z3324,Z7074,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3706,(R Z7270 u118 118),(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5069,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2029,Z5647,Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6503,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4072 u76 76),(R Z7490 u88 88),(R u79 Z341 79)⟩,⟨(R u32 Z1200 32),Z5215,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2218 108),Z5903,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3008,Z6670,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z648 79),(R Z4406 u90 90),Z7769,(R u79 Z648 79)⟩,⟨(R u28 Z1410 28),(R Z5332 u90 90),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2396 u102 102),Z6146,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3225 u118 118),(R Z6805 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4951 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1770,Z5499,Z1770,Z1770⟩,⟨(R u49 Z2597 49),(R Z6287 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,Z7120,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R Z7313 u88 88),(R u65 Z118 65)⟩,⟨Z1052,Z5101,Z1052,Z1052⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5772 u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2882,Z6574,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z434 65),(R Z4198 u90 90),(R Z7539 u88 88),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),(R Z5237 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5974 u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3056 127),(R Z6712 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z704,(R Z4574 u100 100),Z7797,Z704⟩,⟨Z1490,Z5362,Z1490,Z1490⟩,⟨(R Z2476 u44 44),(R Z6178 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3251 127),Z6857,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z917,(R (R Z4974 u76 76) u90 90),Z917,Z917⟩,⟨(R u34 Z1822 34),(R (R Z5522 u90 90) u100 100),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2656,Z6338,Z2656,Z2656⟩,⟨Z3528,(R Z7156 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3826,Z7392,(R u72 Z179 72)⟩,⟨Z1081,(R Z5151 u100 100),Z1081,Z1081⟩,⟨Z2125,Z5824,Z2125,Z2125⟩,⟨(R u49 Z2921 49),Z6600,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z481,Z4286,(R Z7565 u88 88),Z481⟩,⟨(R u28 Z1303 28),Z5285,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2344,Z6007,Z2344,Z2344⟩,⟨(R Z3119 u92 92),Z6753,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4909 u76 76),(R Z7849 u118 118),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1511 32),Z5402,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6212,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3269 63),(R Z7039 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z961,(R (R Z5016 u76 76) u100 100),Z961,Z961⟩,⟨(R Z1918 u102 102),(R Z5567 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2691,(R Z6379 u88 88),Z2691,Z2691⟩,⟨Z3614,Z7193,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,Z7240,(R u65 Z28 65)⟩,⟨Z983,(R Z5053 u76 76),Z983,Z983⟩,⟨Z2006,(R Z5610 u100 100),Z2006,Z2006⟩,⟨(R u38 Z2767 38),Z6434,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u70 Z290 70),Z3880,(R Z7459 u118 118),(R u70 Z290 70)⟩,⟨Z1174,Z5200,Z1174,Z1174⟩,⟨Z2169,Z5859,Z2169,Z2169⟩,⟨Z2986,Z6643,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z557 79),Z4360,Z7708,(R u79 Z557 79)⟩,⟨(R u28 Z1397 28),Z5315,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u38 Z2368 38),Z6118,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3197,Z6786,Z3197,Z3197⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4937 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5441,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),Z6263,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,(R Z7088 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3722,Z7277,(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5076,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u38 Z2033 38),(R Z5669 u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2849 127),Z6518,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(R Z4098 u76 76),(R Z7514 u88 88),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1248,Z5220,Z1248,Z1248⟩,⟨(R u108 Z2225 108),(R Z5947 u118 118),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3015 u90 90),(R Z6694 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4413 u90 90),(R Z7774 u118 118),(R u79 Z659 79)⟩,⟨(R u28 Z1414 28),(R Z5336 u90 90),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2400 u102 102),Z6155,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3229 u118 118),Z6830,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z886,(R Z4959 u76 76),Z886,Z886⟩,⟨(R Z1788 u33 33),Z5504,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2619,(R Z6294 u88 88),Z2619,Z2619⟩,⟨Z3467,Z7125,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,Z7329,(R u65 Z129 65)⟩,⟨Z1063,(R Z5108 u90 90),Z1063,Z1063⟩,⟨(R Z2104 u33 33),(R Z5778 u100 100),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2891,Z6579,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z446 65),Z4242,(R Z7545 u88 88),(R u65 Z446 65)⟩,⟨(R u28 Z1291 28),Z5244,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2318,Z5979,Z2318,Z2318⟩,⟨(R u127 Z3063 127),Z6735,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4636,Z7804,(R u70 Z711 70)⟩,⟨Z1494,(R Z5379 u100 100),Z1494,Z1494⟩,⟨(R u108 Z2491 108),Z6190,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3255 127),Z6862,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z934,(R (R Z4978 u76 76) u90 90),Z934,Z934⟩,⟨(R u34 Z1830 34),(R Z5530 u90 90),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2667,Z6346,Z2667,Z2667⟩,⟨Z3545,(R Z7168 u118 118),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3830,(R Z7402 u88 88),(R u1 Z213 1)⟩,⟨Z1089,Z5173,Z1089,Z1089⟩,⟨Z2134,Z5830,Z2134,Z2134⟩,⟨(R u113 Z2940 113),Z6615,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z485,Z4298,Z7587,Z485⟩,⟨Z1307,Z5292,Z1307,Z1307⟩,⟨(R u38 Z2350 38),Z6018,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3140 63),(R Z6762 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4918 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1515 32),Z5410,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2528 113),Z6223,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7046,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z966,(R (R Z5020 u76 76) u100 100),Z966,Z966⟩,⟨Z1923,(R Z5571 u90 90),Z1923,Z1923⟩,⟨(R Z2697 u100 100),(R Z6388 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3619,Z7199,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37233 ok37233)
