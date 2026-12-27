import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s27789 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473761) (lf 134148204101688) (lf 90117)) (node (lf 127005875298439) (lf 7084306414808068325404) (lf 127005875298439) (lf 127005875298439)) (node (lf 16175079631) (lf 9298167939321234718810) (lf 16175079631) (lf 16175079631)) (node (lf 7986896979) (lf 7453331357280361742344) (lf 7986896979) (lf 7986896979))) (node (node (lf 2885804043) (lf 136352529055760) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943849737030778894) (lf 7084369471799921393704) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 47834326425623) (lf 909808494965243924) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283625) (lf 9002857861673805905932) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537312403) (lf 927848738507571264) (lf 10537312403) (lf 10537312403)) (node (lf 33539064487979) (lf 1008922876307046484) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 990896933328093234) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 7453376399873705295892) (lf 8658067577) (lf 8658067577))) (node (node (lf 6936696433977169445004) (lf 116559775957008) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6778691653) (lf 7822284280641524072506) (lf 6778691653) (lf 6778691653)) (node (lf 15503777959) (lf 1004423677276291154) (lf 15503777959) (lf 15503777959)) (node (lf 3195179) (lf 990883183661088806) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3457393) (lf 8560181070686570725444) (lf 1204363)) (node (lf 3825541157) (lf 8043564128240474112028) (lf 3825541157) (lf 3825541157)) (node (lf 120410953375891) (lf 1004410478170505224) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 8560280116893024223240) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1206980094170578948) (lf 1080956277062172707) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7583834153) (lf 9298023796645367906344) (lf 7583834153) (lf 7583834153)) (node (lf 991317) (lf 105015977410596) (lf 991317) (lf 991317)) (node (lf 16846315739) (lf 747678904554389524) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237127) (lf 1008919577168183374) (lf 1237127) (lf 1237127)) (node (lf 9224227823600260169882) (lf 6863008546213539004462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 990895278490615868) (lf 942181) (lf 942181)) (node (lf 17249018049) (lf 91263223513124) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269911) (lf 1135002771930857488) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 7896134310629814681664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461608) (lf 134153237332076) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391803) (lf 8560172049193664806954) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 1098993765584830546) (lf 9463472261)) (node (lf 1400875) (lf 9150449837458353291292) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 105012756152332) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 882782497342259212) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745222791) (lf 117660831809622) (lf 11745222791) (lf 11745222791)) (node (lf 12685041813) (lf 9298167911833444024360) (lf 12685041813) (lf 12685041813)) (node (lf 1810525) (lf 7248535588) (lf 1810525) (lf 1810525)) (node (lf 139105067245757) (lf 8117315071340380995604) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959660571) (lf 1008926176385433690) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472877) (lf 9298023799943902789678) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990851) (lf 1044942878508122180) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 115454224302116) (lf 3260685) (lf 3260685))) (node (node (lf 10625756967207516209168) (lf 963875879145439248) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12175328519691862294538) (lf 9298167925027583557696) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930661) (lf 8559955857719852957704) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162439) (lf 9002920932959310135346) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 107214061027344) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695816810658) (lf 864785697729937448) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134704470319253) (lf 1044912086343999500) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130775) (lf 9002812825677532119052) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 1008913530592428078) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 1135007173199233078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 105014501408806) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 1044916484390191124) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 783718697226534928) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543137) (lf 7084387493895012302902) (lf 4362543137) (lf 4362543137)) (node (lf 16443547845) (lf 108864469827654) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 1098986069003108388) (lf 3359007) (lf 3359007))) (node (node (lf 1315106069458231330) (lf 1135023662652096528) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1613965) (lf 8265105231896812109908) (lf 1613965) (lf 1613965)) (node (lf 16040911055) (lf 6936741458422261956616) (lf 16040911055) (lf 16040911055)) (node (lf 3293523) (lf 1044943972181000248) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 155659) (lf 3162467) (lf 8560172059089269456956) (lf 155659)) (node (lf 8486322021408760414342) (lf 8855193845887406506012) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618231379) (lf 127556167467103) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 9002857859474782650376) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476770955) (lf 783715955829489692) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 7084387486198430908456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999917328870719638) (lf 990873288258060308) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200477928) (lf 8560172032700990390284) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1286293) (lf 1008911880586788928) (lf 1286293) (lf 1286293)) (node (lf 94905178124558541550600218) (lf 1080981569856733270) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 107764957872184) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 9002902902068126203924) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414155484147122316) (lf 131952938975248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369543813) (lf 8855301948771138011194) (lf 15369543813) (lf 15369543813)) (node (lf 8121098345) (lf 1099000918718709842) (lf 8121098345) (lf 8121098345)) (node (lf 3408175) (lf 8560172046994641551398) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3228021) (lf 8117513256112264724548) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 6863008536317934354460) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929206032956583854226) (lf 945830694914506760) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936103172250566740) (lf 666609714423037964) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11610988683) (lf 1116985074618228776) (lf 11610988683) (lf 11610988683)) (node (lf 1369155862459121680) (lf 8265096200508301541416) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 51133398278219) (lf 108864469516324) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 846758097832935444) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 1008922877850550356) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 8855256906177794457646) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 891820491177246788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9482761497348356702400) (lf 990883183660941348) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1237135) (lf 1008906378532012048) (lf 1237135) (lf 1237135)) (node (lf 4765294601) (lf 7896161332227578953792) (lf 4765294601) (lf 4765294601)) (node (lf 1925227) (lf 630578718380752904) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 1044928579286925354) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 1099005860212736104) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 8265096193911231774748) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852433477) (lf 1004410478438940684) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040563618513108) (lf 1044912086343516172) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1140973581) (lf 131952938975267) (lf 1140973581) (lf 1140973581)) (node (lf 12617924756) (lf 819750801236213806) (lf 12617924756) (lf 12617924756)) (node (lf 68725718605909) (lf 860285396503117862) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224522429) (lf 6936741465019331723284) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550643867) (lf 756690501989793808) (lf 12550643867) (lf 12550643867)) (node (lf 9298023808194401632412) (lf 8855392014166615818286) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315726437) (lf 122608700719172) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 134148203675684) (lf 3457297) (lf 3457297))) (node (node (lf 1581217) (lf 1116998268757737488) (lf 1581217) (lf 1581217)) (node (lf 13893197963) (lf 7896161339924160348238) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441600868452) (lf 846751500763168776) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3195211) (lf 1098976173398786098) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 107214866432016) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059277) (lf 1008900885806055464) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704470204565) (lf 1098955282677751820) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 909804095509299212) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 1080971124630487086) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 1135009372222488634) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353243) (lf 882810541734133802) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 7305757411287486660628) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280076) (lf 954855485616750608) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151776) (lf 8265006136212335362102) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 945866985240674378) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 1044946171204288548) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 1008926169741606928) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 8855419056655101018196) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 9002812823478508863496) (lf 1974385) (lf 1974385)) (node (lf 3391835) (lf 990902974870536248) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 8560199080687033729084) (lf 1138821)) (node (lf 31338833174565) (lf 954857689472204828) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020455122562727954) (lf 105012487553032) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 8117450172732132589576) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 963877533110681628) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9297996775047603634216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510272597) (lf 81371108728852) (lf 6510272597) (lf 6510272597)) (node (lf 8389615707) (lf 891789699281633292) (lf 8389615707) (lf 8389615707))) (node (node (lf 1745045) (lf 1080969471201927232) (lf 1745045) (lf 1745045)) (node (lf 138001394393259) (lf 1117012565899018330) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 115461539381304) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 9002920916466635718676) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 837765192095219728) (lf 221199) (lf 221199)) (node (lf 6912860231) (lf 8265096210403906191418) (lf 6912860231) (lf 6912860231)) (node (lf 136905372803303) (lf 122610311331932) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195187) (lf 8560280133385698639910) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 990899677409542212) (lf 2483101701)) (node (lf 7046766601) (lf 7084387479601361141788) (lf 7046766601) (lf 7046766601)) (node (lf 5704933445) (lf 74774039224328) (lf 5704933445) (lf 5704933445)) (node (lf 139104664576213) (lf 7453151215494289850380) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11611119757) (lf 102266125443130) (lf 11611119757) (lf 11611119757)) (node (lf 12550856883) (lf 8265105207707556298792) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139091) (lf 111057050353700) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558109) (lf 945837291111481364) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10134659209) (lf 1117009268907638868) (lf 10134659209) (lf 10134659209)) (node (lf 12685107373) (lf 8264979110216524578862) (lf 12685107373) (lf 12685107373)) (node (lf 1876163) (lf 909834883244310596) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 1044928579017981988) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627507527822) (lf 864793387331960848) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 860229) (lf 9150539929242110165056) (lf 860229) (lf 860229)) (node (lf 7181262891) (lf 8559919828922833928200) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 7231970451485188653106) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 102815948431499) (lf 8265123215508996046876) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995510293) (lf 909832137485139980) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 6936723446222775697420) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 136350985551907) (lf 1204243) (lf 1204243)) (node (lf 134153036513428) (lf 1008901985586118702) (lf 134153036513428) (lf 134153036513428)) (node (lf 53332555767837) (lf 882796792805621798) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345000124) (lf 7748434233061047418900) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627467) (lf 864776894657298448) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 9150548926545760272430) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 909835989198389318) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 990895278289027108) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 981897974504865808) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 8043744299713359953998) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 1044909887320260616) (lf 7449927727) (lf 7449927727)) (node (lf 3359055) (lf 909834881834975288) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740061023700435124228) (lf 113262784528400) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103365704237196) (lf 6862972514117985091624) (lf 103365704237196) (lf 103365704237196)) (node (lf 1098995421161226388) (lf 747678908379611156) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 76973062160396) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 1008911881190768704) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890928797) (lf 990896932791222314) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056383) (lf 8560136008302017871892) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230805) (lf 1080956277062172688) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 8265096208204882935862) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1004423676739420234) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 1098999263142838308) (lf 3227941) (lf 3227941))) (node (node (lf 100617059377319) (lf 1135030259721961488) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322920488879339913230) (lf 9298167936022699835476) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 909801896486043656) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195229) (lf 990907372917112888) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 9003002003250161090620) (lf 1138823)) (node (lf 2751782921) (lf 1116987276057837596) (lf 2751782921) (lf 2751782921)) (node (lf 118211795902611) (lf 74773166489608) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 8560181037701221892104) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 94569275613224) (lf 1155085) (lf 1155085)) (node (lf 4362461201) (lf 8043645199630836695080) (lf 4362461201) (lf 4362461201)) (node (lf 8120967255) (lf 105014500835364) (lf 8120967255) (lf 8120967255)) (node (lf 16980599027) (lf 9002956940865608237068) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175943) (lf 1116999922857476160) (lf 3691175943) (lf 3691175943)) (node (lf 7010609527555859234970) (lf 1135030262943416416) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304993) (lf 134153237332024) (lf 15101304993) (lf 15101304993)) (node (lf 17249050849) (lf 990873289130475540) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 981880382318559248) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 9298167921729048674362) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789388457) (lf 127556167499880) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522871) (lf 891806189405798442) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 8560280150977884684358) (lf 4630618117)) (node (lf 15570641062) (lf 9150422815860589019164) (lf 15570641062) (lf 15570641062)) (node (lf 64327672045651) (lf 105012755988492) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980582645) (lf 9002677717688710758412) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301739535) (lf 113262785298510) (lf 5301739535) (lf 5301739535)) (node (lf 16308986035) (lf 8855419032465845207080) (lf 16308986035) (lf 16308986035)) (node (lf 8191345281055680184474) (lf 122610311200804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 1098959680723779604) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10738647188) (lf 1080981571400237142) (lf 10738647188) (lf 10738647188)) (node (lf 139100906021037) (lf 7896071250339426730030) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892547) (lf 1004418178778546244) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 103358120001572) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 1116994970222805008) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 9150548936441364922432) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250155) (lf 6936642379230459625480) (lf 16846250155) (lf 16846250155)) (node (lf 3227973) (lf 7748515314347014651954) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 107212852920336) (lf 9597689991) (lf 9597689991)) (node (lf 129205167055019) (lf 9298275991627431346204) (lf 129205167055019) (lf 129205167055019)) (node (lf 134705007206611) (lf 990896930777956364) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986667575) (lf 765688906225369100) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 864786796906020910) (lf 5570224147) (lf 5570224147)) (node (lf 31339772796951) (lf 864791195556511798) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839366271999406669852) (lf 945860936248999974) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056863) (lf 891794094777892884) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 1080949679992307728) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 9298167915131978907694) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 990900776048754758) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 891820483057057828) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 981901273039798288) (lf 1368227) (lf 1368227)) (node (lf 14832722117) (lf 8265123242996786741326) (lf 14832722117) (lf 14832722117)) (node (lf 16175194319) (lf 7305658325498614562824) (lf 16175194319) (lf 16175194319)) (node (lf 3539279) (lf 107759387836472) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1138699) (lf 123156241842192) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 8855220874082240544808) (lf 3154468903) (lf 3154468903)) (node (lf 5839151175) (lf 882786897200971796) (lf 5839151175) (lf 5839151175)) (node (lf 66528306077753) (lf 7748479264659274694668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243039678521843730) (lf 878307492936286266) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 11511308769138242404392) (lf 981897980007891022) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16980353237) (lf 105015306289202) (lf 16980353237) (lf 16980353237)) (node (lf 1958111) (lf 8117450179329202356244) (lf 1958111) (lf 1958111))) (node (node (lf 121508719763613) (lf 100067101294608) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630403) (lf 8265105215404137693238) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1098989372571549770) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 9002812839971183280166) (lf 3162407) (lf 3162407))) (node (node (lf 127005875314855) (lf 774711505353768988) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165199) (lf 8265123247394833252438) (lf 13893165199) (lf 13893165199)) (node (lf 1990771) (lf 74774038904840) (lf 1990771) (lf 1990771)) (node (lf 3342685) (lf 120953527566392) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 7305793462074738245692) (lf 155653)) (node (lf 6715398561535624495238) (lf 7822176177757792567324) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1974497) (lf 9150666047623862812768) (lf 1974497) (lf 1974497)) (node (lf 7718199347) (lf 8117414143935113560072) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033517067) (lf 138549404860432) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 7822239234749645635624) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 945860935041040404) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284712) (lf 7305793435686459179020) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220755) (lf 954870336271843392) (lf 1220755) (lf 1220755)) (node (lf 94902964506261946789871642) (lf 1080980470345105492) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 1004423675128807474) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 8117459186528457113620) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117288054694580748428) (lf 117659287601168) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940565910645915652) (lf 7896071256936496496698) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 1044950575089516626) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 1044926379994841126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3482023) (lf 891820485607211076) (lf 1597579)) (node (lf 2751766537) (lf 8264925057125391384604) (lf 2751766537) (lf 2751766537)) (node (lf 8929206034056162730178) (lf 891787499385962504) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936103172250681428) (lf 1044909887589253128) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1206980094371930116) (lf 1080956277062393896) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7583637521) (lf 8265069178910537269288) (lf 7583637521) (lf 7583637521)) (node (lf 991329) (lf 107764957872164) (lf 991329) (lf 991329)) (node (lf 16846315707) (lf 765693303332306964) (lf 16846315707) (lf 16846315707))) (node (node (lf 1499287) (lf 1008919579315667022) (lf 1499287) (lf 1499287)) (node (lf 1548349) (lf 7084369475098456277038) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1044940129527726140) (lf 876647) (lf 876647)) (node (lf 17248952545) (lf 846767993437601828) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 837769590141796368) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 8043708263219759530048) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425576) (lf 134148204101727) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3473723) (lf 882798992701292586) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 1044956067077619804) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 7896134290838605381660) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6241820741) (lf 76972189745164) (lf 6241820741) (lf 6241820741)) (node (lf 16980549861) (lf 909804095509135372) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706439) (lf 119859855065178) (lf 13892706439) (lf 13892706439)) (node (lf 16443220147) (lf 9150666016837537234984) (lf 16443220147) (lf 16443220147)) (node (lf 53332555817045) (lf 134153237332004) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067049149) (lf 747678909252026388) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107144219) (lf 1080987068958376032) (lf 6107144219) (lf 6107144219)) (node (lf 12684992669) (lf 8265069182209072152622) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 1044942872669577284) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 120952453529636) (lf 3293453) (lf 3293453))) (node (node (lf 1319069) (lf 981890277923356688) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385788735498) (lf 9150666030031676768320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639371844329750628) (lf 9002677715489687502856) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3211591) (lf 9002956961756329164850) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 100066497314832) (lf 13355835527) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 954857690277511208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007206597) (lf 105012756578316) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130743) (lf 846753699786588172) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1080959575597105187) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 864793394579767354) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709890977949) (lf 91266713640998) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 81371108671508) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 819747494782369808) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 7822257256844736544822) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134155989721284) (lf 108858899685446) (lf 134155989721284) (lf 134155989721284)) (node (lf 3408159) (lf 1044943972181000228) (lf 3408159) (lf 3408159))) (node (node (lf 10773348921001831055364) (lf 1008923970718318608) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1810573) (lf 8855401042256591503444) (lf 1810573) (lf 1810573)) (node (lf 16040911023) (lf 7231889363602151653384) (lf 16040911023) (lf 16040911023)) (node (lf 3277145) (lf 108858899480632) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548875) (lf 3228003) (lf 9002893916859104002108) (lf 548875)) (node (lf 8486322024707295297670) (lf 9150341751067296202780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 860264503768612872) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 7305793433487435923464) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 864780749122306076) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 8264979106917989695528) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951382) (lf 1004423673115541524) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200461544) (lf 882782500026875916) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14295474325) (lf 1008913531800387648) (lf 14295474325) (lf 14295474325)) (node (lf 103916399648939) (lf 1117010366875762774) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 107758515421240) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 7748542319452104507412) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615890572) (lf 136350985551888) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 9150449853951027707962) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584161833) (lf 1044956072647655516) (lf 7584161833) (lf 7584161833)) (node (lf 3457327) (lf 882796793678037030) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3277173) (lf 945863681135755332) (lf 1089541)) (node (lf 57727112224777) (lf 7084369465202851627036) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 1004423672310235144) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 6936642381429482881036) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95118293049477) (lf 95669055676462) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 8855392010868080934952) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 108858027065380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 882786895388770324) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 1080980466318344227) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 7084387489496965791790) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 891820484734795844) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1044926379994693668) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 1080963973643681808) (lf 1564823) (lf 1564823)) (node (lf 860231) (lf 8043735284817523802176) (lf 860231) (lf 860231)) (node (lf 8255283307) (lf 6936606350433440595976) (lf 8255283307) (lf 8255283307)) (node (lf 3375425) (lf 1098971775352274986) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 8855392004271011168284) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704818709) (lf 891817738975625228) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 76973061996556) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 131952939393136) (lf 1140957193) (lf 1140957193)) (node (lf 16376103090) (lf 837765199745728558) (lf 16376103090) (lf 16376103090)) (node (lf 51133398294557) (lf 105014500982822) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 9002776801278559600660) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698127515) (lf 94568469200912) (lf 14698127515) (lf 14698127515)) (node (lf 1564735) (lf 9150539919346505515054) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1098986074036666436) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 882808885621522468) (lf 3490065) (lf 3490065))) (node (node (lf 1843361) (lf 1135012667535654928) (lf 1843361) (lf 1843361)) (node (lf 15772377291) (lf 8265096221399022469198) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 882780298319003656) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 1044938474622779448) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 105564055535632) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103365704237196) (lf 1080958479844114472) (lf 103365704237196) (lf 103365704237196)) (node (lf 1098999269653364932) (lf 105013292859412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 945832893065134092) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 1116988373152940067) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161190) (lf 927847087897952320) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853149) (lf 882798991828877354) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 7453331363877431509012) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663780156267462668) (lf 963862685005709328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922720) (lf 8855301946572114755638) (lf 140750441922720) (lf 140750441922720)) (node (lf 7986798663) (lf 945866978798223434) (lf 7986798663) (lf 7986798663)) (node (lf 3277089) (lf 1098993765584617508) (lf 3277089) (lf 3277089))) (node (node (lf 30239724216359) (lf 1135026961187029008) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556295) (lf 9298140914424935563348) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211053) (lf 846751500763332616) (lf 7584211053) (lf 7584211053)) (node (lf 3490139) (lf 1044946171204288568) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 9002956967253887303740) (lf 1204357)) (node (lf 22542605918217) (lf 981879287236476956) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020456222074355730) (lf 74773166325768) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 8560172030501967134728) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 1008913529384468508) (lf 13624369291) (lf 13624369291)) (node (lf 4362461225) (lf 7600923341861002149928) (lf 4362461225) (lf 4362461225)) (node (lf 712789) (lf 81371108990996) (lf 712789) (lf 712789)) (node (lf 8389615675) (lf 9002902897670079692812) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295474325) (lf 1080971125838446656) (lf 14295474325) (lf 14295474325)) (node (lf 102816351084699) (lf 1135026964408533082) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321697) (lf 120959097602104) (lf 6510321697) (lf 6510321697)) (node (lf 8657838145) (lf 8117513229723985657876) (lf 8657838145) (lf 8657838145))) (node (node (lf 778267) (lf 864786790262095888) (lf 778267) (lf 778267)) (node (lf 5302181895) (lf 8855392020763685584954) (lf 5302181895) (lf 5302181895)) (node (lf 132506789404841) (lf 1098999268176199772) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227955) (lf 1044926380263669798) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630585349) (lf 3309943) (lf 9003002007648207601732) (lf 4630585349)) (node (lf 57728185999369) (lf 7822257242551085383708) (lf 57728185999369) (lf 57728185999369)) (node (lf 7852433491) (lf 1098953083654496264) (lf 7852433491) (lf 7852433491)) (node (lf 16980549875) (lf 7748299120674179547148) (lf 16980549875) (lf 16980549875))) (node (node (lf 774704907278172292) (lf 107214867365946) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 8855401018067335692328) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439131) (lf 115461539381284) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 990873288056274964) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805747849) (lf 1135023667417153620) (lf 10805747849) (lf 10805747849)) (node (lf 12685107357) (lf 8855274920576303972398) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 1004413780731969604) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 882803388063301668) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 927843783054671888) (lf 1318945) (lf 1318945)) (node (lf 565257) (lf 9298113881832055013440) (lf 565257) (lf 565257)) (node (lf 16040943819) (lf 630578721870413832) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 7748479285549995622450) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 107215269134371) (lf 4764803079) (lf 4764803079)) (node (lf 129205167038635) (lf 9298140883638609985564) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045589) (lf 909804096918732812) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 8560036924712169029644) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 138550009159804) (lf 1543675923) (lf 1543675923)) (node (lf 16376103060) (lf 1080959579624177710) (lf 16376103060) (lf 16376103060)) (node (lf 68725987057693) (lf 1004410480183771174) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606779068) (lf 9002812830075578630164) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698111115) (lf 954848888546885648) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 8265123225404600696878) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 909835982755938374) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 1044938474622779428) (lf 3293461) (lf 3293461))) (node (node (lf 319523) (lf 1008919572671741968) (lf 319523) (lf 319523)) (node (lf 1663173) (lf 8265105228598277226574) (lf 1663173) (lf 1663173)) (node (lf 7449731119) (lf 74774038741000) (lf 7449731119) (lf 7449731119)) (node (lf 3408207) (lf 945863679390810168) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11342520455) (lf 116561319460880) (lf 11342520455) (lf 11342520455)) (node (lf 103365704237196) (lf 7084333443002902364200) (lf 103365704237196) (lf 103365704237196)) (node (lf 9003002017000365523092) (lf 105013293023252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147509) (lf 1098955282677432332) (lf 8121147509) (lf 8121147509))) (node (node (lf 7748434236364146507923) (lf 954870335600754742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 1080969475228827712) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980386013) (lf 1004423674591936554) (lf 16980386013) (lf 16980386013)) (node (lf 2023663) (lf 846758101054357524) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730843) (lf 1116985074618007568) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 8855392018564662329398) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1044946177043005514) (lf 16577798375) (lf 16577798375)) (node (lf 3260709) (lf 127550597431332) (lf 3260709) (lf 3260709))) (node (node (lf 96218610196615) (lf 1117024657037197328) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893198023) (lf 9150666041026793046100) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 945830694041878536) (lf 16175194345) (lf 16175194345)) (node (lf 3244381) (lf 115455969345592) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1044938474891575356) (lf 1204359)) (node (lf 7046766631) (lf 1135001674567352348) (lf 7046766631) (lf 7046766631)) (node (lf 120410819158163) (lf 846751503112175624) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867123) (lf 891787500258377736) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559941) (lf 94569274826792) (lf 15944059559941) (lf 15944059559941)) (node (lf 7583834159) (lf 8265006128515753967656) (lf 7583834159) (lf 7583834159)) (node (lf 991319) (lf 105014769303588) (lf 991319) (lf 991319)) (node (lf 16980599019) (lf 1044912086612508684) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 1135012670153392192) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 1117024660526923888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 882810542942093372) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050817) (lf 9003001981259928535060) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319055) (lf 1008901980485435408) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 9298239979323086733370) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835899561) (lf 127550597431391) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211577) (lf 1044928579018096682) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 1098987168515063878) (lf 2483200005)) (node (lf 127554691580040) (lf 7822284264148849655836) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132995624981) (lf 76972189581324) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641205973) (lf 747674506507878412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5301985295) (lf 116559776604244) (lf 5301985295) (lf 5301985295)) (node (lf 16308920467) (lf 9298140890235679752232) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029675162) (lf 127556167467044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 747678905762365460) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10067542152) (lf 1117010368419266646) (lf 10067542152) (lf 10067542152)) (node (lf 12953559213) (lf 8265006131814288850990) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 990899682979577924) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 107756703383588) (lf 3293449) (lf 3293449))) (node (node (lf 4362346513) (lf 1135009369000722448) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694914) (lf 8855419045659984740416) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15772246187) (lf 7231790284410349322248) (lf 15772246187) (lf 15772246187)) (node (lf 3260741) (lf 9002893911361545863218) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 11544059920) (lf 10134560903) (lf 10134560903)) (node (lf 129204361715851) (lf 783720904437121064) (lf 129204361715851) (lf 129204361715851)) (node (lf 121510330785941) (lf 990868890211549196) (lf 121510330785941) (lf 121510330785941)) (node (lf 113038991888536552793096246) (lf 8560054939110678544396) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5570256915) (lf 878307492130979886) (lf 5570256915) (lf 5570256915)) (node (lf 31339772698647) (lf 954863188104085558) (lf 31339772698647) (lf 31339772698647)) (node (lf 12839492374438441861148) (lf 990896932522786854) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007711) (lf 909808493555810324) (lf 1007711) (lf 1007711))) (node (node (lf 51129237069837) (lf 1116978477548142608) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564847) (lf 9150666020136072118318) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 1004423676470984774) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 945863679390810148) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 1008922871206674448) (lf 1400995) (lf 1400995)) (node (lf 13624713357) (lf 8855419053356566134862) (lf 13624713357) (lf 13624713357)) (node (lf 16175194287) (lf 8117315064743311228936) (lf 16175194287) (lf 16175194287)) (node (lf 3162451) (lf 1098986069003108408) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1812045835) (lf 123158389325840) (lf 1812045835) (lf 1812045835)) (node (lf 7449468971) (lf 9150368779262130241576) (lf 7449468971) (lf 7449468971)) (node (lf 7986667603) (lf 1004410478975811604) (lf 7986667603) (lf 7986667603)) (node (lf 8121131065) (lf 8117414146134136815628) (lf 8121131065) (lf 8121131065))) (node (node (lf 1243039678052057092) (lf 954870335869190202) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1405189058262908968) (lf 1008919577772163150) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 14832803997) (lf 882810542271004722) (lf 14832803997) (lf 14832803997)) (node (lf 1958079) (lf 8560172037099036901396) (lf 1958079) (lf 1958079))) (node (node (lf 103914386137229) (lf 102266124582928) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 9150548930943806783542) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1098989367538212938) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 846767993437749286) (lf 3211559) (lf 3211559))) (node (node (lf 100617059360903) (lf 6420223628153316507676) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 9150593984532266614870) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986913395) (lf 1098953083654176776) (lf 7986913395) (lf 7986913395)) (node (lf 3318163) (lf 1098999263142838328) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 7748515319844572790844) (lf 286725)) (node (lf 8486322024707362447522) (lf 8043537106642709839900) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16107962574) (lf 9298240000213807661152) (lf 16107962574) (lf 16107962574)) (node (lf 16577896691) (lf 8560136001704948105224) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 138551552344080) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 8264961092519480180776) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 945837291984273428) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200477940) (lf 7453367388276404027404) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14295408787) (lf 963877535526600768) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550665770) (lf 1117009267364134996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778327) (lf 1044940128856637490) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 8560181044298291658772) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615939732) (lf 119858310889488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15369674949) (lf 8043645209526441345082) (lf 15369674949) (lf 15369674949)) (node (lf 1908841) (lf 115455969452114) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 1098969576328593446) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3506545) (lf 9002902928456405270596) (lf 1335443)) (node (lf 7046766629) (lf 8855220867485170778140) (lf 7046766629) (lf 7046766629)) (node (lf 8043744303020015894674) (lf 1004411577682149384) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724918087124272316500) (lf 1098953083654602760) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 95118293049483) (lf 1116985074618007587) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583834129) (lf 8855364989270316662824) (lf 7583834129) (lf 7583834129)) (node (lf 1549304248956272724) (lf 107758515421220) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846250203) (lf 801722100888141844) (lf 16846250203) (lf 16846250203))) (node (node (lf 1761431) (lf 963886881576763476) (lf 1761431) (lf 1761431)) (node (lf 35738222026781) (lf 7822239238048180518958) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 103361341546556) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 882796790993436708) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564827) (lf 864791188308672528) (lf 1564827) (lf 1564827)) (node (lf 581701) (lf 8265069192104676802624) (lf 581701) (lf 581701)) (node (lf 1117024664621465768) (lf 5460866824533992112136) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3506491) (lf 8560181056392919564330) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 9003056064037875679324) (lf 13221568645)) (node (lf 10994736881380318601250) (lf 8265069172313467502620) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7852499029) (lf 882810539720867852) (lf 7852499029) (lf 7852499029)) (node (lf 16980549845) (lf 945832893064970252) (lf 16980549845) (lf 16980549845))) (node (node (lf 13892968591) (lf 123156846370912) (lf 13892968591) (lf 13892968591)) (node (lf 16443138197) (lf 9298239969427482083368) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057755) (lf 134148203995172) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 9002758786880050085908) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 1117015865977405536) (lf 10537361555) (lf 10537361555)) (node (lf 16980091053) (lf 9150512897748741242926) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 107764958199876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 127550328602660) (lf 3326221) (lf 3326221))) (node (node (lf 12953329821) (lf 1008911876090232848) (lf 12953329821) (lf 12953329821)) (node (lf 14698537163) (lf 9298239982621621616704) (lf 14698537163) (lf 14698537163)) (node (lf 1639378441600868458) (lf 747672307484622856) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3342663) (lf 9003001997752602951730) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 107214597963792) (lf 11208417415) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 963864889532268584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510330671253) (lf 76973062479884) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 882782497342423052) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 1080959579020197934) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1008908582655885370) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 1098983323579875366) (lf 14832853205) (lf 14832853205)) (node (lf 2105583) (lf 1098959680723943444) (lf 2105583) (lf 2105583))) (node (node (lf 85837127537679366701088780) (lf 837761893560287248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115624304800) (lf 9297996782744185028662) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892455) (lf 122608834936902) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 108858899480612) (lf 3473695) (lf 3473695))) (node (node (lf 10773348921001831055364) (lf 1080981565829988368) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832672909) (lf 9150548947436481200212) (lf 14832672909) (lf 14832672909)) (node (lf 16040714415) (lf 765686710691774472) (lf 16040714415) (lf 16040714415)) (node (lf 3293529) (lf 1098987168514752568) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 8560181066288524214332) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 9297915703657241051164) (lf 1384489) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 630578720997998600) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 7453367386077380771848) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 878307490923020316) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 8855274917277769089064) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553853078) (lf 1044940126843371540) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 9002893890470824935436) (lf 2056315) (lf 2056315))) (node (node (lf 1220741) (lf 1080969471201902627) (lf 1220741) (lf 1220741)) (node (lf 103916399648923) (lf 1008926174841929818) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 122608700391480) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 8117477200926966628372) (lf 8658034753) (lf 8658034753))) (node (node (lf 270363) (lf 138550008840208) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 7896134307331279798330) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 120959097733212) (lf 8121032745) (lf 8121032745)) (node (lf 3244337) (lf 9002893904764476096550) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3309941) (lf 9002956971651933814852) (lf 872488965)) (node (lf 3825541129) (lf 7822239228152575868956) (lf 3825541129) (lf 3825541129)) (node (lf 1744981) (lf 1044940126038065160) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 7231790286609372577804) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537246853) (lf 107214062059566) (lf 10537246853) (lf 10537246853)) (node (lf 11289920813158002606098) (lf 9150539916047970631720) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357895706) (lf 122608834625572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 891794094777729044) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 1080980466318344259) (lf 14429642887) (lf 14429642887)) (node (lf 12953559227) (lf 7600896323561772761134) (lf 12953559227) (lf 12953559227)) (node (lf 1925349) (lf 1004411581708681284) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 91266713174052) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 1116992771199516688) (lf 1826967) (lf 1826967)) (node (lf 581641) (lf 8265096213702441074752) (lf 581641) (lf 581641)) (node (lf 7315742795) (lf 7231754255613330292744) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 882803388063350834) (lf 3408193) (lf 3408193)))) (node (node (node (lf 882786900221427845) (lf 3473791) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 96218878664843) (lf 9150539909450900865052) (lf 96218878664843) (lf 96218878664843)) (node (lf 7852433429) (lf 891789698409218060) (lf 7852433429) (lf 7852433429)) (node (lf 8121147507) (lf 1098955282677268492) (lf 8121147507) (lf 8121147507))) (node (node (lf 2214731789) (lf 131952938975299) (lf 2214731789) (lf 2214731789)) (node (lf 134153036513428) (lf 864786797510000686) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725718605853) (lf 860290894061338662) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975708) (lf 7231925398996240449556) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627475) (lf 783712100156669968) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 8265105211006091182126) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 1098986069003329604) (lf 7047258181) (lf 7047258181)) (node (lf 3391763) (lf 891816085010481188) (lf 3391763) (lf 3391763))) (node (node (lf 15101075617) (lf 954876376337989648) (lf 15101075617) (lf 15101075617)) (node (lf 14698504331) (lf 8855392031758801862734) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 891787497707962376) (lf 7584211023) (lf 7584211023)) (node (lf 3260747) (lf 1098981670956531768) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 107215269134352) (lf 1122313) (lf 1122313)) (node (lf 12617883818) (lf 1116987276863143976) (lf 12617883818) (lf 12617883818)) (node (lf 990909030104334484) (lf 81370236092436) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 990868890009927692) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 1116988373153112110) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161174) (lf 954868685662224448) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305045) (lf 891817740988891178) (lf 15101305045) (lf 15101305045)) (node (lf 2056431) (lf 7748479269057321205780) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736230924) (lf 981877083783626768) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1597507) (lf 9298023804341949300790) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 990902981514461258) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 1044956066809085988) (lf 3178789) (lf 3178789))) (node (node (lf 88859811084653856798556166) (lf 1080987063388209168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435743043599) (lf 8855446078252865290324) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194665) (lf 882780298319167496) (lf 7584194665) (lf 7584194665)) (node (lf 3539291) (lf 111057922768952) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 8560280145480326545468) (lf 1335429)) (node (lf 57727112241189) (lf 1008900885000749084) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410953392339) (lf 860278797419986952) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 882780301003620360) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 1116999920441557020) (lf 13624500363) (lf 13624500363)) (node (lf 3154452497) (lf 7822284270745919422504) (lf 3154452497) (lf 3154452497)) (node (lf 8120885333) (lf 1098983322371915796) (lf 8120885333) (lf 8120885333)) (node (lf 8255332443) (lf 7748542315054057996300) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237015) (lf 1116998268757737507) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 1080987067414872160) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 127556167467064) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 945837292856688660) (lf 17249050873) (lf 17249050873))) (node (node (lf 86441664369572614215221262) (lf 954858784151683088) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 9150539925943575281722) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915945) (lf 1098999263142862940) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309875) (lf 1098969576329019430) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1044942872938086468) (lf 1409392645)) (node (lf 128104447402121) (lf 8264979100320919928860) (lf 128104447402121) (lf 128104447402121)) (node (lf 5704933397) (lf 860268902083624972) (lf 5704933397) (lf 5704933397)) (node (lf 16443662549) (lf 8117234002149041668108) (lf 16443662549) (lf 16443662549))) (node (node (lf 1171471) (lf 105564660326464) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 9150548923247225389096) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139035) (lf 120959097602084) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366077) (lf 1044916484390027284) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87970997764232) (lf 981902379597906006) (lf 87970997764232) (lf 87970997764232)) (node (lf 16980091067) (lf 9150422825756193669166) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 945863686705791044) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 891810587452260388) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 1008908577555300368) (lf 2214830097) (lf 2214830097)) (node (lf 7046995977) (lf 8265105220901695832128) (lf 7046995977) (lf 7046995977)) (node (lf 16040943787) (lf 666607514057605128) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 9002857882564526833714) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 105564055560256) (lf 2617434119) (lf 2617434119)) (node (lf 129204227498123) (lf 9298167905236374257692) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327135043605) (lf 945860934504169484) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798679) (lf 747674511205515276) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422724115) (lf 138551552737404) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 1116988376643207214) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 891803992060379174) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054572732) (lf 846758097833099284) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698373275) (lf 981870486713761808) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 8855446057362144362542) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 945864779774967878) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 103361341259812) (lf 3326229) (lf 3326229))) (node (node (lf 352291) (lf 1117005965339246608) (lf 352291) (lf 352291)) (node (lf 1810635) (lf 8855401038958056620110) (lf 1810635) (lf 1810635)) (node (lf 16175194347) (lf 1098953083654012936) (lf 16175194347) (lf 16175194347)) (node (lf 3457359) (lf 990899676335603768) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11342520453) (lf 117660831105040) (lf 11342520453) (lf 11342520453)) (node (lf 12617883788) (lf 7822203205952626606120) (lf 12617883788) (lf 12617883788)) (node (lf 1098999269653250196) (lf 846758100181942292) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440393785) (lf 7231970430594467725324) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 1116998272247857216) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101304989) (lf 1044940128319766570) (lf 15101304989) (lf 15101304989)) (node (lf 2023647) (lf 7305793440084505690132) (lf 2023647) (lf 2023647))) (node (node (lf 88521223348365) (lf 1134999473395925008) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 9150539923744552026166) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1044946171204460618) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 1099005860212703268) (lf 3309861) (lf 3309861))) (node (node (lf 127005338443943) (lf 1135039055815114768) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197967) (lf 9298239993616737894484) (lf 13893197967) (lf 13893197967)) (node (lf 17248952553) (lf 990866690986672136) (lf 17248952553) (lf 17248952553)) (node (lf 3277149) (lf 1098993765584617528) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 9003056046445689634876) (lf 1335431)) (node (lf 57728185999399) (lf 6862972507520915324956) (lf 57728185999399) (lf 57728185999399)) (node (lf 133604958691475) (lf 882810539452432392) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727329415253) (lf 909801898767892488) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1206973497100812292) (lf 107213927809064) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7583686673) (lf 8855301938875533361192) (lf 7583686673) (lf 7583686673)) (node (lf 794709) (lf 105015306240036) (lf 794709) (lf 794709)) (node (lf 16980599003) (lf 9003056020057410568204) (lf 16980599003) (lf 16980599003))) (node (node (lf 10256777044238822162438) (lf 1135014321366990912) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150620029082) (lf 1135039059036438640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 882808887433527356) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 9003056024455457079316) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564833) (lf 1080959575597105168) (lf 1564833) (lf 1564833)) (node (lf 963883583311200390) (lf 9298276008120105762874) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803241) (lf 1099005865245966440) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277113) (lf 93465736577066) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 1098989367538319434) (lf 4630683653)) (node (lf 127554691580040) (lf 8265006121918684200988) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327135158341) (lf 860278797688422412) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114405) (lf 76969572335628) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745222795) (lf 116561320181844) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 8855446054063609479208) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029609626) (lf 127550328922148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 6936723450620822208532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10738647176) (lf 1135024766928781398) (lf 10738647176) (lf 10738647176)) (node (lf 12953559197) (lf 8855301942174068244526) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 990899676537126980) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 108856349229092) (lf 3178765) (lf 3178765))) (node (node (lf 6509830161) (lf 927847081589604368) (lf 6509830161) (lf 6509830161)) (node (lf 12175256455500754599946) (lf 8855446067257749012544) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1126030764498567338) (lf 7305577260705321746440) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293509) (lf 7748524321546269409330) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 13087637520) (lf 11208302727) (lf 11208302727)) (node (lf 129205167022219) (lf 819749701456150568) (lf 129205167022219) (lf 129205167022219)) (node (lf 134704470319301) (lf 1004423672578670604) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130803) (lf 7231925394598193938444) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 963877534318641198) (lf 5570453523) (lf 5570453523)) (node (lf 30239992635415) (lf 1080963977670688822) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890978005) (lf 1004423674323501094) (lf 123709890978005) (lf 123709890978005)) (node (lf 909407) (lf 945837291111645204) (lf 909407) (lf 909407))) (node (node (lf 51129505521677) (lf 1134992876326060048) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581121) (lf 9298239972726016966702) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1044943978019749958) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 1044942872669356068) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 1080980466318344208) (lf 1466531) (lf 1466531)) (node (lf 14832722061) (lf 9150593980134220103758) (lf 14832722061) (lf 14832722061)) (node (lf 16040943823) (lf 747672312182259720) (lf 16040943823) (lf 16040943823)) (node (lf 3227987) (lf 909835981346619448) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2885787659) (lf 131952334995472) (lf 2885787659) (lf 2885787659)) (node (lf 3154436111) (lf 9297942731852075089960) (lf 3154436111) (lf 3154436111)) (node (lf 7986667543) (lf 891794096455729172) (lf 7986667543) (lf 7986667543)) (node (lf 8121032761) (lf 8560136003903971360780) (lf 8121032761) (lf 8121032761))) (node (node (lf 10182981046450943836164) (lf 963877535123947578) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405189058732695592) (lf 1080977171810222158) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 16980353181) (lf 882803389875388466) (lf 16980353181) (lf 16980353181)) (node (lf 9445859000902036996286) (lf 882786898073387028) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 105564659515408) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 9150593966940080570422) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 990907379560972370) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 882796790993584166) (lf 3326247) (lf 3326247))) (node (node (lf 127005875364007) (lf 6715371533333206204444) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843407) (lf 8855446081551400173658) (lf 1843407) (lf 1843407)) (node (lf 7852679251) (lf 7231970428395444469768) (lf 7852679251) (lf 7852679251)) (node (lf 3375457) (lf 127550597431352) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 8117450201319434911804) (lf 548869)) (node (lf 8486285992611741450374) (lf 8264898035527627112476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728595) (lf 9298276037806919712880) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 846751503984590856) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403029131) (lf 107213927710748) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 9297978760649094119464) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 990896931314827284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905708437736) (lf 7748515293456293724172) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10537312389) (lf 981891934036115520) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 1008923975818674262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1098983324385181746) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 891794097328144404) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615939724) (lf 123156845821968) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295801989) (lf 8265006138411358617658) (lf 14295801989) (lf 14295801989)) (node (lf 7584161895) (lf 1098993770618060882) (lf 7584161895) (lf 7584161895)) (node (lf 3359023) (lf 8560136018197622521894) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3178869) (lf 909834884116725828) (lf 1597587)) (node (lf 31338833158153) (lf 9150368772665060474908) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929188018558074372242) (lf 909801897895477256) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798484) (lf 666609713080860684) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537246859) (lf 1116985077504344104) (lf 10537246859) (lf 10537246859)) (node (lf 1369155863667130408) (lf 7896161319033439420456) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1794139) (lf 122608700391460) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 81367618846740) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 981901280086278228) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 8264961095818015064110) (lf 68723839311931) (lf 68723839311931)) (node (lf 876611) (lf 1098983325056270396) (lf 876611) (lf 876611)) (node (lf 17248821441) (lf 909818389160312868) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826971) (lf 954863182198259728) (lf 1826971) (lf 1826971)) (node (lf 7047012421) (lf 9150512907644345892928) (lf 7047012421) (lf 7047012421)) (node (lf 1117024664621449384) (lf 630578717038575624) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3522875) (lf 891806191956049962) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 1098999263142969436) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 8043735265026314502172) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241820693) (lf 882782499154460684) (lf 6241820693) (lf 6241820693)) (node (lf 16443547861) (lf 990868890009763852) (lf 16443547861) (lf 16443547861))) (node (node (lf 927837190347636870) (lf 123158389948512) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16443220117) (lf 9298275998224501112872) (lf 16443220117) (lf 16443220117)) (node (lf 53332555816989) (lf 860280998456541222) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719037) (lf 765693304271880212) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 1135030264486920288) (lf 10537361547) (lf 10537361547)) (node (lf 16980091037) (lf 8265096203806836424750) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 107759388057668) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 7248216100) (lf 3375377) (lf 3375377))) (node (node (lf 15100813469) (lf 1080969471201902608) (lf 15100813469) (lf 15100813469)) (node (lf 15772278987) (lf 9298276011418640646208) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517284) (lf 74770549080072) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162443) (lf 9003056040948131495986) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 102265520603152) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 981879288041783336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206549) (lf 1098983321835044876) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 891789696731381772) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 1080959575597277230) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 1080966176693944378) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766869) (lf 1098969576328912934) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105567) (lf 7231970434992514236436) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280084) (lf 864783491727163408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151776) (lf 7822284278442500816950) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274567) (lf 1098987168514957382) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 1098987168514752548) (lf 3490079) (lf 3490079))) (node (node (lf 1315106069256880132) (lf 1117010363385823248) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120959836651660) (lf 8265123246295321624660) (lf 120959836651660) (lf 120959836651660)) (node (lf 8855513644349823500462) (lf 9002776794681489833992) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359067) (lf 945866977925742648) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 8117477222917199183932) (lf 1106053)) (node (lf 2751782949) (lf 864785696924631068) (lf 2751782949) (lf 2751782949)) (node (lf 102158438002440724053245970) (lf 666607518017028104) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 7748515291257270468616) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 954870333855924252) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 9150422822457658785832) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 1044916484390510612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 8560181039900245147660) (lf 8389615731) (lf 8389615731))) (node (node (lf 14295408773) (lf 1080969474624847936) (lf 14295408773) (lf 14295408773)) (node (lf 103916399583387) (lf 1080983768879988826) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 108858027065400) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 909808495837659156) (lf 8657969249) (lf 8657969249))) (node (node (lf 778273) (lf 819750793317302288) (lf 778273) (lf 778273)) (node (lf 5839118407) (lf 8265069188806141919290) (lf 5839118407) (lf 5839118407)) (node (lf 108807751488355205487820840) (lf 120953527591004) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162419) (lf 8560199068592405823526) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409359877) (lf 3342709) (lf 8560280149878373056580) (lf 1409359877)) (node (lf 7046897705) (lf 9150404801462079504412) (lf 7046897705) (lf 7046897705)) (node (lf 6241820755) (lf 1044909887320743944) (lf 6241820755) (lf 6241820755)) (node (lf 16712114419) (lf 7305577262904345001996) (lf 16712114419) (lf 16712114419))) (node (node (lf 11610988677) (lf 107214598930486) (lf 11610988677) (lf 11610988677)) (node (lf 11289920815357025861650) (lf 9298113868637915480104) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439179) (lf 111063492804644) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084829) (lf 909808493555646484) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14429905047) (lf 1080980471888609364) (lf 14429905047) (lf 14429905047)) (node (lf 106115557187757) (lf 7896044228741662457902) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990885) (lf 909834889686761540) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 990885382684229668) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 1135007169977434128) (lf 1564815) (lf 1564815)) (node (lf 7047012361) (lf 8855392024062220468288) (lf 7047012361) (lf 7047012361)) (node (lf 7315742763) (lf 7305541231908302716936) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 1098976173398360114) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 9298113862040845713436) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045637) (lf 1004411577950584844) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 747674507715854348) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035172900632860393480) (lf 131954482970736) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16376021140) (lf 954858790057574446) (lf 16376021140) (lf 16376021140)) (node (lf 68725987057749) (lf 882810541465698342) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975676) (lf 7305712375291212873748) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698111123) (lf 837755296490422288) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 8855401021365870575662) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 1099000917779185732) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 909830483788398628) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 963883575726948368) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 9298113889528636407886) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927759) (lf 990866690986508296) (lf 7449927759) (lf 7449927759)) (node (lf 3342667) (lf 891820483057057848) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2751602697) (lf 113260637044752) (lf 2751602697) (lf 2751602697)) (node (lf 11611226252) (lf 1135001675372658728) (lf 11611226252) (lf 11611226252)) (node (lf 1098999269653364884) (lf 860278798225293332) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9150697582724241866934) (lf 1044912086343680012) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 1116999921649516590) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220062870) (lf 963875884916981824) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 139103322218709) (lf 891806191083634730) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056415) (lf 8117414150532183326740) (lf 2056415) (lf 2056415))) (node (node (lf 86322065875085) (lf 1008898681950502928) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 8265069186607118663734) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 990902975072010314) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 120953527566372) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120682653817520134) (lf 1117015860944044048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339945998) (lf 9150593983432754987092) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8657969261) (lf 891787497708126216) (lf 8657969261) (lf 8657969261)) (node (lf 3178845) (lf 1098989367538040888) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597573) (lf 3260781) (lf 990895279363031100) (lf 1597573)) (node (lf 3825541159) (lf 1080958479038808092) (lf 3825541159) (lf 3825541159)) (node (lf 133605092925651) (lf 801715506838388744) (lf 133605092925651) (lf 133605092925651)) (node (lf 9224480056519836713138) (lf 8117459179931387346952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7453250302387237781643) (lf 94569274605603) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583686697) (lf 7896071247040891846696) (lf 7583686697) (lf 7583686697)) (node (lf 794711) (lf 1099000914557960212) (lf 794711) (lf 794711)) (node (lf 8255135803) (lf 909804097791148044) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 1116998268757762112) (lf 3691175955) (lf 3691175955)) (node (lf 138001260044443) (lf 1117015864433901664) (lf 138001260044443) (lf 138001260044443)) (node (lf 17248821469) (lf 7248535608) (lf 17248821469) (lf 17248821469)) (node (lf 17249050865) (lf 9002956945263654748180) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 963865983540641808) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 9298113878533520130106) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 1099000919389798492) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424567) (lf 9002812842170206535722) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 1098986069003436100) (lf 2483134469)) (node (lf 11342758024) (lf 8855274910680699322396) (lf 11342758024) (lf 11342758024)) (node (lf 51132995625029) (lf 666609717040283660) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 666609717912698892) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154255887) (lf 107215270019136) (lf 3154255887) (lf 3154255887)) (node (lf 12550824083) (lf 8265123222106065813544) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 120952655151140) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 81371108507668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 87970997764232) (lf 1008923977362178134) (lf 87970997764232) (lf 87970997764232)) (node (lf 103916399599773) (lf 7822284274044454305838) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990887) (lf 945863680263340100) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 1098976173398310948) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 1080966172666970128) (lf 4362346525) (lf 4362346525)) (node (lf 860169) (lf 8855401031261475225664) (lf 860169) (lf 860169)) (node (lf 16846250187) (lf 666607515399782408) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 7305793456577180106802) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 89620666875920) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 9298239962830412316700) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785989) (lf 945832893937762316) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798647) (lf 9002758782482003574796) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 837765199141748782) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 1135002775152721966) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441861204) (lf 909832139229970470) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609204125884) (lf 882786895388934164) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8043618171440365453450) (lf 1008892084880637968) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 9150593962542034059310) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 1004418178912763974) (lf 7852564549) (lf 7852564549)) (node (lf 3293463) (lf 1098981670956531748) (lf 3293463) (lf 3293463))) (node (node (lf 417827) (lf 1135020364117164048) (lf 417827) (lf 417827)) (node (lf 1663117) (lf 9298122896727891165262) (lf 1663117) (lf 1663117)) (node (lf 16175194343) (lf 747672308692598792) (lf 16175194343) (lf 16175194343)) (node (lf 3490127) (lf 1044942872669356088) (lf 3490127) (lf 3490127)))) (node (node (node (lf 92368171745412) (lf 119859854393360) (lf 92368171745412) (lf 92368171745412)) (node (lf 1433647) (lf 8264925063722461151272) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 882810540257738772) (lf 1761367) (lf 1761367)) (node (lf 8121131113) (lf 7305757406889440149516) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182981046450943836164) (lf 864793393975787578) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023593) (lf 1135012670757371968) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218653) (lf 1098983323848310826) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023615) (lf 7748515297854340235284) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682645) (lf 95669054717968) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 9298113876334496874550) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 111057922941002) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 134148204101668) (lf 3326245) (lf 3326245))) (node (node (lf 100616656707719) (lf 1135043453861691408) (lf 100616656707719) (lf 100616656707719)) (node (lf 16040714439) (lf 9298276022413756923988) (lf 16040714439) (lf 16040714439)) (node (lf 140753663541480) (lf 1044909887320424456) (lf 140753663541480) (lf 140753663541480)) (node (lf 3293533) (lf 1044956066809086008) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 8117459212916736180292) (lf 1597575)) (node (lf 57727112241161) (lf 7084333436405832597532) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361377491) (lf 882780300131205128) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 9002956938666584981512) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1206980094371930122) (lf 1008913530189774888) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 4362412049) (lf 9150449844055423057960) (lf 4362412049) (lf 4362412049)) (node (lf 8120967253) (lf 12818251812) (lf 8120967253) (lf 8120967253)) (node (lf 16980598971) (lf 1098955282677858316) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237139) (lf 954876383787122766) (lf 1237139) (lf 1237139)) (node (lf 9224227824150619963546) (lf 1135043457082949752) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 909830485197799484) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 1098959680724369428) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826977) (lf 1116988373152940048) (lf 1826977) (lf 1826977)) (node (lf 1035941177349128326) (lf 7822347334334842257472) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465828) (lf 1099005860212703327) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359035) (lf 8560136020396645777450) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 9003002015344788996178) (lf 4630814725)) (node (lf 15570641032) (lf 8855301932278463594524) (lf 15570641032) (lf 15570641032)) (node (lf 46734814781461) (lf 860280996711710732) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114389) (lf 846753699786424332) (lf 16712114389) (lf 16712114389))) (node (node (lf 13892706443) (lf 117659288232022) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 9150593959243499175976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 12818677796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 7453232284685629177876) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10738630792) (lf 1008926174237950042) (lf 10738630792) (lf 10738630792)) (node (lf 16980123837) (lf 9150449847353957941294) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 1004423676336767044) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 111055640920100) (lf 3244301) (lf 3244301))) (node (node (lf 6510092321) (lf 954868679756480528) (lf 6510092321) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 9150593972437638709312) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930667) (lf 7748299118475156291592) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342661) (lf 9002902918560800620594) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 95668450738192) (lf 13355786375) (lf 13355786375)) (node (lf 6862972516324592599178) (lf 837764099965665320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 117112149942421) (lf 1044940126306500620) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 7305712370893166362636) (lf 16712130791) (lf 16712130791))) (node (node (lf 82814444134824463330082835) (lf 1008901984982138926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 1116992774689718326) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305051) (lf 1044940128051331110) (lf 15101305051) (lf 15101305051)) (node (lf 115457138689183988937637950) (lf 990873288056438804) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 94569274605584) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575929) (lf 9298276001523035996206) (lf 4362575929) (lf 4362575929)) (node (lf 15638241477) (lf 1044943972181205062) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 107759387836452) (lf 3522845) (lf 3522845))) (node (node (lf 1315073083908046852) (lf 1117009263874179088) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1810629) (lf 9298167932724164952142) (lf 1810629) (lf 1810629)) (node (lf 16040943791) (lf 765686707202113544) (lf 16040943791) (lf 16040943791)) (node (lf 3277139) (lf 990900775847247928) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5033271307) (lf 131954482479120) (lf 5033271307) (lf 5033271307)) (node (lf 7449468967) (lf 6863008542915004121128) (lf 7449468967) (lf 7449468967)) (node (lf 65426781003847) (lf 909808493555867668) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554793) (lf 846753703007846412) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1243039678521843716) (lf 1008913531397734458) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1531963) (lf 963886880033259604) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 1004410480989077554) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105473) (lf 9002893894868871446548) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730829) (lf 113261241024528) (lf 121508719730829) (lf 121508719730829)) (node (lf 1613893) (lf 7600923351756606799930) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 990907373118521426) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 909818389160460326) (lf 3162411) (lf 3162411))) (node (node (lf 127005338427527) (lf 6862945485923151052828) (lf 127005338427527) (lf 127005338427527)) (node (lf 1974479) (lf 9150593986731289870426) (lf 1974479) (lf 1974479)) (node (lf 7852679219) (lf 7305757404690416893960) (lf 7852679219) (lf 7852679219)) (node (lf 3408225) (lf 1099005860212703288) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p27789 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cd23f3c8490fcd1f4642487d08f3f21243cf41c1903a0702406c81d10551fd640e87f48fc720743f1479d903a1e723f9c8310fe51f2e41887ca8f1b20c43c6473f90621cfa3cdc8390f351d9641b87648e5720dc39547db906e1f6a36fc84d0dbd202e42886de9013212c36f476b909e1b7a3b4c8470dbd196e419865a8a5320342944767901614a23b2c8090a511d86407852883831dac0e041958ece06523abc76503291d363b481948e6b1d840ca411d8eae047206fc74d01bd003639a800c8e571cac006512187e60f420f3c1d10aa2079a181c34f06050c1e1a7830686130d3c18444ab8a0612aa1f8c50707e10ef61b983bc87830dcc1e043bb86e60eea208c3750821369e2258da687170ddc1c5436b839a0daa876c1d921d9432e28690caa1ef076c87b50e186ae4382878c37d21e1447e0de90b883ff03040ff50af8c2a42ba83cc36f20f1420e2aa90828317071c0c5509980be4262833c35b20cd038e1ab80e285170d6c145429186b60a421fdc50f07f5097e0ed825e84c7076c131426183b6098225bc50b096d0f461bd83d085d70d6417542ef86b20bba211c37d08450c861ab832086370d5c18d431986ae0c62104c1d9041108160ec820484170764105426583b60992215c37d085510961be84248407076410143a186f20e82247c50d091d1236286848c8917143424542e986b20ba2176c35905d923a605e88e8857f077415f426783b6099a1cfc379073d0e6e1bc839a873b0de41ce442986fa10a2243c50d090d1226286848886cb0d541b2451b8a12146a25fc50b097d12ee28584ba8973142c25c44bd8a1612f21d1c379074543ae1be90eaa1af076c86b50738a1a41ca843c359210d43e641f883d0d751d8e3b18194906b049487c81368f2f20d43cb5119a232189288ec5db0bed446e0a48180a2331ef441641c5838a0da288bc1c906d10a1e37e828703610e8e034858107451a660ee869f0d320afa88ac0c1017a00a2889c3590cc6048c1765111886611342248ef6884f0df4213510f8282059a886c4412051442e0dc880702ce1d7e3da875e871701141c551098aee168a883c5d70baa1512882c35902460ba2881ceff086a40b2880cf1b206610fc81f50ff8dc61bac36644278c2a109a87ec37d06ee11c287dc7170d9d43e6286905321da19a4246442781e2109a87bc37b0b76151218ec35706391e163d48784a1eb439c879c1c303420612878c0e7085143be87490ed80ba0822875c50b0a1a108a874c57f0af61bf2156c1d70559439e0e18134a1cb0a7459f50e386fa039c21350e18d3e0c72278c71709e1437e1be84268e771fec39d50dd82460bba86dc3790aea0e7a86cc1d90aee08121b3c35503920cfc1b3431f86ae0c7a86bc5bb012a0992147c35b051d43561aa81c506c9090e0ea807d0485434e14590d18bc6177c2a2424983aa01f4124436b8e4e0daa867c6eb0dc21a22866c7030d75432e092848aa19300e486250c7832e068409b50c58aa60e0a3dec7fb0f79430e0cb81a10279430683780fa8ea71fec3a950bf8f7e1d563d48754a0a7160482941ff8de21bb40ff8290a17b1c9c0e68368a1771c1c1b150b98a021c3c28a50638aa2418a85bc77f0ed942d685487150df942ce04182468f1f20dc3c750b1852e0a844c9413f827e15642aa9036827f3d7c2a88f60827704ec0cc813ea15f03c4215478790921e1a856c7ff0eb720fc3ad50ab824a04f2854c69b0d321512103c1d9040d414e0ec9052a14f0d541b550a58f62200e4028802a147011c070802889e3175437e418b8a1213c428d41898312065c0c541e58a9e079239cc76f10721ce2345c69f0df91a1e34586e30d0d428638b86cca13f171484ec8150ee1426e35985c6a13314c4295839ea12f14a4409883710111cc6398877083c307440f0508383a2420a84ac5ad0b85424e2d785c2a123072409c508f838604e2846c0b302de05d40d8508b8ef2204a844c7b9102b20c440a47338e6620ac31350878cda04bc176507d810e41f2842c1d103cd1f1e3e388370f6d1cc639888152101420e01b81e6a10317b42e1507f8f8e20dc3b6507d810a41ee0998131036141e62ab803d08aa0e0a83bc44101ae03f283ac55903cd41ce336812f091541c607e906f8ee61d4640e8750a0db1f1c41b873ca0d719fc34086fca0d3066c0cc828f0de60bba833c5db051d172604480b28b8b172428f85c4a0cb16b42e340e38d4e0c6a070c0e301c206c2830c55f1ee50a361ad828c8daf143c2f283fa8dab1b5437086d6800f001c00090608efb048c09a47378e6e1df23e0c8370f8d1cb639687c08eff20dc3bf4005800a00042d78246a0c71ad42e34811824a06c23efc7330fbd1cbe39788108f871cbc3e150618b5a0efa82fc7cb10621f7282ec5c70f8e20dc40947818aba157c7b0428986b60a223bdc77b10721e023bcc8370ef1416e1bb838a8e9320044118748a0b304a40968028a0af04ac0938028a0ab048408f802886d30d541b4505380d20822828c79f109220ea474c6e90dca093414641e383a2078a430c861122621b446dc29d11b5218643088e9053221fa827c29b054a2642430c29b054a2182826c06100ca06c26dac29b054a267a6d3c43108863c4a6d2cda71b4a00b40188e269b4b369c6da80371b49369e01780350076369a825c1bf06c5) (q (ReplayFast.packedGroup 6 0x33942ac8b6d03c1331e2d79205198d092664c8ce10aaa3334665822103c21db43b8877f102a09248f7826d240a171c35c920d87c6336a124cce1199a32641ab835b06aa30f413a803704922b345718cc7241e481414e920ca4231cfc04e520f9932155484192050eea1dc43a1881501460ca42e3520d9932420c3b888150aaa170a8f7c35706aa2b8c8ff91eea4170d7c66651ff86ae0d6c8ff4b6d999a332c67286f10dd20d6437b835519c21b3c35a8b6d05ea1a145e352098a924202903c07d014148161ab835b0b5216b4133809519ad092618085af0491480e8f28cce8e7f1cfc3b8516d809645b2900c55f20b547fe044825ea3f71dbc3978771102a153c2f691faa3fb17b40f087710ede205439791fb8b86148c2c751f9807647de07d906f03c547d609c84690d0947962af81ab033a47928f9c575074147c630180dd081d45b62b0916ca3df0c0466351ed88d247ae025905aa3d315841c551e78bfe18928f2d05b23c6012c09a51e38abe0e2a8f0c60921e1477e0888138a3bb0d641ad91db80ba080a8ecc34f0d261da28ccc19b034646628ebc1db03b20a2a8eac725109d474e38e859d0bed183e309860ea3a30aec0798609059d460601491152301473e01d81dea39b0a34147824f03ea15128e5c1cb024a146c371848ca3930f8c13a4137824a04da8e3c6e30de617da8e2c1c906c9470e0aa86a90975470638f8684a37f1c7c8dc51bd82821a4c18351bb89e61c6419c86d2a373071c28d51b78e3e46d6276851a85c3196408d82e0a3670ca457351b18f422022557c4d3155d46be39090a6a2670ca48994231a35e08c41118f44a35f37dc1128dc6a35b415c01482b305d9428e04481db214546ae82a8134962713342658bf09437286c7fe867b2091286e33b867d2001169e0a083290d26169a509ca131626131c50d4a13898a134c50951a9825e123a075c0ef01d606c28d3d13702460b0409c50d5867a43528d2c4cd078105260a483330301468e0a4831ea343042c09b5103817e440a8cfc7a10f59169e3cf83088b4b169429585a6821f03040fd828e820b04140878028a33b0104059519b882a122a20dc41b08d9463e2f2918e8d7b1a4435e5189a312059a400c7d5100146660588180a32f04bc2465195824a12328c9c2a314d9464688a828ea31f0314147518d82920612825c3cd02a612f23ecc7d9027a04ec08790548fb301cc03a9055209600a23a6c74d0fb145fe85386e30dca45fa8c5c84502d146263ae87a48f131e843c4513382821a4c8998168a30f137c28d5185808e17228c1c04701654606126828ca2fb07c414582890de645f28bfc1f1051e45f60d482eea2f7105483951798b0201a41d05147865e451a859c0c5216545de3a287bea2eb00343c151738086214401451278d3a449a8b8c75b02d145be0918138a2db11a482d44e38296138c0c3516b82aa0c728a5c7e90ffd451e8a5824b06d2065c0cd9146a28705048a15169828a051c01451438652450a3e9c7e90fa5459e37186eb0da545963a2881aa2c7199437e460f8c1e1bf28b0c72506d1457e397876ea2bb44841f3515b8b72099a8acc6eb0915455e34e84e10da54556395876d2109454e0da91510ba30ca42e8515189a6453e38283bea29b1c6c88b514b84961b84372831f034644d28a4c4f30da5451e89a91458dda0c7a8a1c693061145062b0905a90231434408513f820e0404014513d85120a3c2ef8264a27706a409a5139a0ae0bba424c0bb07e1195e35484be8ba31a4c0a0834f09a61c140dc85010ffa1ffc3cf875b101e0c24183816702d21af435d884900fa16bc2ff80d50b86204c3bf878f0eca091c15686570ba21da289bc12305d944d6125828ca2671af4422c75f108944c6133826ea25f0904137512d80ba081a895c577040d44a62e683ee895b050c26686910959449e1e284bca24b15548419123a13a171a86ec1b921b9440e1e48096a1df055435484bca1bb447c8568168a14b42941df50d38d3a12f2862c85100ed10260a18691081212aa85dc5db051942ce2f2828ca163072c28d509b8aee43b2846c691095541d60d4813c86d70d541b550698f0a1d82825c1050271214602c805b0361213e0e490a6909b06543b5484b8bb60a2a3d3c7a7100d212635d85510d790a1e1ad8286908f011c846483583b220d241fc35921b920f61ad90d2907307648774837a222440a419c551213513c634d84f090630a8c858482b869a42ea411c36f218920862d890b2900b067483447fb807641d23f5c559210907960e881e48a2b010403b41df83a2077a122c1d50489091e0ea824687870dcc1e143bf8a021452170c35105c107be0e981ee83db074c0f6430586e60efa171c35105c50abe1a7830485030d4c14041d783ae0aba3dac34d20950d8e1a6836287070dbc1c1440f86ea103a1cac3710729102e1ba840a88270dd4209440d86ea1032256c50309590fbe28383ee8e9b1ed43a647b38f6a1eca3d3c7b50f4d1e663da8798832b20140ca475d900a1d723ebc8050fad1ea640287ea8e9720143a547778f521dda3a2c7a90e8904763fd811c801b1fec00647f78ff61fda3f2c7fb0fc91d0e3fd87428fc31fec3f0481d904620823eac8230fa91e2e411878a81bf20fc06f480f907e20f23f4c83f0fd11e8641f87a08ed321243b447359092) (ReplayFast.packedGroup 6 0x17e42b48d41188a202c63b4c5f842247da605c05100e1202e01d8249041e202c0f18771102a302c6748269187e346c6a285a9187b171c35c83e31a75302e124820f007647bc69a880b03c61dcc40687750ea61db43ed877f01ae074c1208279104234bc60584410bfa41dc3138411099a0f7469d4c0b9a9620be161826c90170924107835906b60d548ff8ce904f225dc52d8acd15920a94569859d15aa0bcc68445f98ad2484c29e82c10bf231146848c3f19d2346c4058c3f04d9202e124835b06aa09e41af8acc8bf3092401f85f9105e1ddc3f5c20f03c517e601f82c523de09242fc8c5518ce310421e8c3c8bf30b04909852f0a7a14dc16291ef0556302c2fc8671187e317c01f880b0fd5317e01f82491b3a33e46938cf70422078c3b8878d0b3e17a41af8279054d30fe1ab835b19b517e68f782c5181600fc12485f9187b08443124c0b889210c46c346259016078a2fcd2130bf20aac67c8c0b0c4930b612481e9046d302e8f782ab19f210f46884569876215a2604c43f0705202e90787748ad3092410a81e10ede1cbc6a285ed049215a410a858503d21bec37483550b1e202c6a582c31a3634242fb823906be2a72405c6791a111e662d788328e6301fc25483c08d1f14dc10545eb80420afa1a5c77703c10b8e84e85c28493092461e82e3244a1bec0d786e9033a17dc1e983df07f6146c20242e38bd632a4171854f210a32a4171854f049230f43b8881506960e9c6b092090e62335a1a5c771102a0d2a300c22503c517ae12482e31952153c30091dd041a17ac0f04601995200c401b803f05c648a460545eb995200dc01f82e30ee220541a583e1187e318a1a5cca905c6153c6a290810b5e16b491042e3995248941718c8d007e00dc6a083e118bd0b8e124835906b630b402e820b0aca32a49128d990aaa07449158c3d1aba0dc48ee820d03c21db43b28771102a171c34785c30bd617bc29b85351a2a30240d5835706961bdc1aa8d0523de0afc2478d83004217f430082671b3a202c161879904da348c1af8aef15b2046c1714c8da44a36649158ca90aaa092461691dd041a07843b888150b8e1ab43ba875306b20d6c02e820b0aca074461e8d5d06e21db43b285370a5606ac37486f70bfe180c6ce8d83091a1a246708649191a10b406a80fa985b4894616923307c2489467a8d989ae7032c90881e299eb489462f8ca9185a00c42aa922b19ea35cc03f922f0eda1dd43b887c10e8620541e080a10b8e13346c583df24670ecc6a0522fa10632a267ad2251952317c2aa8c2d0062333467a922f2463088c0f1522f80fa1dd43a1922d81960272915c5af0b5a33d46668d72987f48242d785ad187d48a61248c3d07c248a2628c3dd195d30fe61f8ccd18a132ee2f6858e9953489465d8249187a0eac6545229983a0ebc694521d8b5a4872913c6b320c948961ac824906b643640d5819d046a04f267ccd19058a33e2911c0d501ae32748f78cb2a44333a46668d2ea43f19c42cf4da19b42113c6c6521d8bd2170a1edc35706b20d6c13083db04bd486e52d829914c14866397858ea4270d5c1ac920b81ca0afa6a8c2a5053a2cda5bac2f116e933b63048ce181ce118486f4cd799ae16bc6668cec99b702241334cd980fa027266bcc3d074e3542398c5ad007e1cc48424ccf8a6a082a666c35706b6332e2dd809504cd33263b681e0998f16c41824c998a0e02ec0ca4c6f8fc21dd261ec35906b630562c0806904150f6e29a80190415092664c8ce10aaa331c665905d0492333c64c8ccd006e30f46708cc7034a482c37883db097a335c0188c150002336c6648c6f078212a466c845f21e214bc1c54ccd99c209246678c99199a30f41ed8cd7199648362aa9085213a4192665d20b19b6332463786b3199533366638c990aaa482c66d8cc918de420c3b888150b8e20cc665c6b9199909269058cdb199231bc124920d089e332a906cc9919cb00fc2ad83830f7e1ddc8424ccd999a0b1c672520b849232641ef83e307aa333c6708c3d19ae156c01f8cc7210601fc3ba87710e86205404e82a50b85332e67282c72416332a66fc07f19bd3326664921319ca114c22a920d19b5484e664842d01ea06ac0ce921319b611446678561071604d290bc05f0741485604185b10781484e664844b2419481603f80a09993332464c803b2182326401d92052109483e3de838299bf1dd43a180a08493332c64c824919be08a437d86e906aa483c90985f71539484e2f68ce0a41f08e4124cc99049248162aa8ce0849309249028c99007642143b8881519c2331c2e352059932092401d90850eea1d4c66486ad01f609249028ce5193200ec84287730f3a10b42ae82491932332c21a844b19b2333c30486490ce20bf411391e31829481664c8249007642143ba87531992483c66d84532409483e64c8249007642143ba87bd20f248361ef8cce9993035c06a8cd923de3322902cc99240700ec07d51ef86ae0d64897c0f10c2a0afa124cc9918de09241638ccb19ca15646708cc7044207843b888150b8e31bc12482c719ca44bc61e8ce10d664832897cc6f0492338464c82c719ca332c84187730f3a088433d82fc96db02648974249849233241ab835901ca0afc30a8cd90bf232641628ce50ab2333467086b516da1dcc4068627085a10f49014b6d9932))) (q (q (ReplayFast.packedGroup 6 0x8b414b82171ede374c5668f2d10720ac41728ae30652283c0bb8171050d36762ae8f72838b36742f686e5222e16145798f6524aa3ce492b823f0472017429586ed0dca190c9218b1d038a082c19582852346285a92bc6e5222e2bcc92a8f390b0a1bb437c8a6b043608c47908839248714b43728643038a0ac492152558b0a08bc53582390c7a2c6c929c2f315ba07c4928c989249f0a645694f658bda1b9488b8af30b0a1bb437986cf0d062c7458d8f6506be1ad47a44f659eae19e479c4d9d8dca445c2c28f551e8e08bc1af8a61047e42647b28d9d0ac20e9c7af4d9d9e8e161437286f31eee1a0c6ce524d850a179a925c05f073d49261fb9222a1330fdc84c52458a5a14ac92240fd81fa002405051b3853e2bca0e2cb1d15ce46cc19381c515e5491e35a8b1ca48b0a14103801904c5490e376831b063a0a140488262a3f71bb43728c50a367285c8d98b1c991b00dc6464c5f806e317a8c0d1d72301473686891cc981300f460451dd844a47ea41cd1dd1071490601b81e2a47f00ec0f1468b86ae1a2a91ec039070548ee2a9906499330d4c64c4b13898e2c4a204c4cb081107de09581f6a35310b48d44ccd8ac2333261ac03f186946f619491bca3771a7c8dd44e3838e138a91cc1b922a1449e2749126a193072c855436f86de4322410c1d510411fee0e887fa8f6b1c4c3da51e188c247821b3c71b06cd226645a8293113148de1188221045e374291ac07d0b5e091a89ed13d04bd41de2a6803f20ed465e3369196a46715c42b986fc8f2708443c9522f8112021414646738ce61aea400c3bf10020fc28d0c1c3234148ae033839ca45306840cc8182a44b13ec2758428a44715e41cf52218df61bcc286812d091a484e03181b083ef07dc177521180da08b41185025a0464094359901ea41f1fcc3ee45dd8bba1512901c0b90b9a0fc28fbc1cd0e4e146a8f8c60b0c91361e63585ad07d2361c2e151ef8e42213a8dcc63f0d0d46a621a844d0896353c6918d38a2ef06e40b35175837205a28afc5ff055943ae23c91f0a1c305ec0448269230542be06b91f899f333e45244c9b8952326c398506fa0de480a844c17b2305420606b843501f541e6146820aa0ef08a40f1507188b2348a831c7770c0300dc2a78600a0bb2e2414e8b2a9b3b19e457a4d99870645dc0504d8b85ae334a68ac45b1a29361e2f484048e9b1d341f74d8399ba0e8c6ad4d618f8e208a426c5ad09520eea3a0c50d0a1e3412399c7330f751b2e05087410ea203fa240c5090a16293c5f584c717e111fe285850f07a302542dd83d087db1b2c27f43eb890211fc1f683eb1099357600c80b29a7714342858d108c4b00fc31241f985da0bbc15a81f90a8934d669a85090a1e101269ac6f90dce17da693c27903d93456286850b1a29348e30490ea9a2b039c2124d1186fa42ba682c05f073913de38c84f7237133e65278a47898a291a67bc6a902aa0c7a67ac5ad1907154c6414ce183b208e266bc33521c1333622e838a99531c74344468b8e2e1a2a650c05703d9326e2928410991b41c484140f78eaa03da643c777210531de34e84b698e7457c0f1437584de09d4198826681b701fc04e407b86ea036c03d872a98d701fc2d6830498bf43048414c518c861b3a61fc66d235130e603f85ad20ba0c1261ac037006236b2608c25102a20c62257c4af21e12c9601f855b07052ba62ac85ff03c60ab43c7876c86030c046744a818e6a1eaa514d12303c520a613491fe904f156c01f90848f270b5c17d4791901a205a2b4c21918210c0613c824885f30cac574417d82fe328c64f8c390ad20c040be8c9d04920b5c1ab835906aa328416482f919660df40738791104e326a3c8c047049207a41ac835503b60224014821706be2a04039823685f3092416b860301ba0ab43c8879b042e0d7c17c430186020b1c41443018892330a0bec6711052327412482d702fa330c22783e3196905f665f842d164a32cc30180dd086e0ab465a879302fa205461a82c7194228a41808c9b187e2d96296853d0c9128a61ab835906aa2d845b2832b145130d62a986ad186a326c2d785c6986b154c61f85a90b8d2c9665f842d0de21ba40d280e70c1210a41f18cb5097a333464d8b25058e1b4a592c35706b20b1c65086b906022d92414c44b18d5209e180835f16c115a664e856918d6092416b835906b60d540888b25134e0a645b3456981ea17e20bfc56902fe330c16285f98356067409c417f8ad2328c2fc8c3902fe484c635803d06ae0d6415f80d123de32cc21e8c3482ff32fc29e8c3f193647bc659843d0bfa09242d7817f0012488c63582c119421ad431388270efe09e4123417f8a7a30fc64d85af23de32cc21e85fd02fe31ac1608ca10d6a189c414881520c505fe8f78cb3087a17f463b882d0c4e1ab407a853d057615040ee81ab06ae06741aa86b50d66328465a817f069202a46288041026931461248c3f193609e401e836f03a600a40278c51010645d44104c418ef207b261ac0fb0ea21eec83c45f98ad2328c2a98cbe8ad315a42ad85551a8915a68f782490bf215a401f8c7318aa30d406b843f18be3102639cc73007e112c1c187bf0eee00fc40581e299070e0c84485c298e731cc1248211007e078c3ba87bd23de320c1c1843707c6321a63bc7bd20f1202e10782488ad3) (ReplayFast.packedGroup 6 0x17944bf8277048600dc0f187750f7a07b4293464d9fc619ec81d452785ca17947c58405038a374a121ce5503da3a4208cc1190ac2090a122cc410ed9090e37286f30d06286c92241198016151c08c823883db0e4c1c881ec81034264040411985ca17944bf8277041a172c02e81f1050a488c9308081006e078c08c81170ed904667d48fa3074e3e9a08bc77f006e078c3ba874306a2141c0e8882100fa090c9038cd9048e05040da80b90a4e1d3408b81190e55020674d90ad1d15002e3eb8547041a08fc2af8c3503c61dd43de873b0eda166c92287090aba0b942f2897f04ee074429585cb080a07146e985bf0016020411b897d05ca08340f8828507ee498412282f300e2014c7cc40818b36020492242459bce20946f14081854a432424d8aee80171dfc2838821048e09140058081069e1a4c1f787d50dbe19343278764904b187c41147d7847e161417285e50b96166c92287090be220943eb8547041a157c61a81e30eea1ef439d876d0ef21dfc2ae897f0a5610140e28dd31c3a377483f8f8b1816385485b8e249f173e2c7ca90b78c3e0e0a6eec27724060e341c9839103da408c6ee4e1d8b0a1c242f888250fae25fc17282770482208470e83ef016a0a22575d241216e48d24bfcaeb054a25fa70ec2e5041a07c493090c91c3a25f466c82f31ce138761528aeb24ce2bba70dc03703c61db43bf8cd90196388c70d83a7104238541e98e1ca4d33a6c6d983af1d21232653588c89bbb37941428ddca4cf0e3c90140058b5e170c409881b0efe1ddc00281e2a4c7187c6e9507f850a41fa464c0990b961bcc931806d11922bcc4c4829903762b4c2f28afd0172033c3a387d107e20e341c7919516111d263a480ce994315bc65052658aba0b4a931cf65119208fc2cd8b1b09462c54864849b1611232637282e50bca10140e588c8a4c32b641528978a4b706dc195882aa4b31fa43d652538c3a1d9291bc1ed19931de46644cd9806e336439fc73f03c51af60a1918b0d7948468118e1b074a3852811c3b3075a408a83fc3f71bca3e8c1d48fa6831b47bc50c416da0fe0f020b5c16b031a05b28d9c4f3163942b61d38e90a0c313041f34f6789a648e4856816c9ecb3cac535c6e5109d0a5e14b8a6b13120a545694f2b9eca29ac8d989889bab0e7c06082889b8b2fcc5d782f316e5357618582ce845f08bc10b8f2a94b70194104422d845a085c6e248cd870a158a464c4050e970f8c28d423180d2081a0e2c6ed0dca496a051c1c501461b9411892568d2b0b0c2b1423194b608c429586f324be2c6c34a855f046a01cc41f898915ba0a641798ad31e7617941cf92608d2b0c8c1188a5b24be2c6c386834d00da232446685470b9608e44c4829903762b4c2f281f115fa2b7428382f30ca63d1c7a283630f621eac3a587d70d2a1da252dca6b0dca296c58d9259163629ac2d2858d1e89296e37286f314b61b94379863d0d0508c62958231047e08dc2cd855f163635749298af306d636762518b149abb0fdc3c0423194d61b946ae8b1b24b216941184d5d8dca1bcc3d78a5b8aba1a123d7d211246d1e5e0078d5c8f033cec6ce8dc6852f1e0414b82a312ed1dee3bd81ec8f03257c14e8a5a8cf319e46e583a51b9919e61d683b31eb10fde1fb8069073d0b863d7879705c1028e372884f0de63d9492f86790aba41840518235248a0b942f2878100e6436c5758dd5071e46545774dd58cf63d9a3c0c2a505e620fc4bc40a39eca19e483082e5046e15742f281f321b6498c33d878101463752931d25f248941862af8f3b20c24264930c3a51e7941862af8f3b046e371c830852d0a56179c1fb8d9ca0c317940f990db1b3b0ea479e4679847e497c33c8561248a16246ce8f5c8cf349842b192450cf217b47bac67b1ee919e683086791eed49867a385ed1e89497e37286f30c7a166c341430f861e099292ec4ed23ed464e8c9898aa4b713cc36646958b5602e406783ef07e201fc2b385c310261f043b286950781496617b9257909e2bca92ac981054a2bb2923cdf9019639c2922caf51ee30a944c54f31853a2b5256bc02101650b96172829d053625f2172cacd050f0a944bb41c58dca071414391170dda0b945798ad706be3d142ae86cf248e3d2256bc6e50dda3d4c2ae86cf1eae2c7456b8a6b0b362c6c30f8b0318a304441694ad79e721b9488b8af30de60bdc3428b1a85cb1b9488b86ed05ca2b5c2ae86cf18a2374e57b82a5131931462ae86b90d6a3dc47a4878106be0f8c726897d0196375484c83a51ecd2b5e17286e5222e1bb47a2835f15ae314457b4ad79e8a0d7c37291170d723db41ef83e307aa3d747248f6900722b5c11f8d9da1322b861d28f6295af374c53080db042e0a5c39e8f2b0efe491491a8f3085cb1b9488b86ed0de63d4c79c855d0d9e0b946ce8af70b360a6c58f8ad705e62b847b7c1f1107d0b962ae8f571e721b9488b92550b360b943598f5105360a947b752558dca1bcc34285a4a4871d0c06d40a387523d9a04fc0a30002027a8d1c05f21b53dbe4c589770c3e17944c084ed08093d966e9897d0542257a6e9c2a3054a29826ceca6f05462632143c1c50dca3d546ce91171ee63d1c1af82870b363d1c7bb82e58cf62bd2143c1c51eaa36747a38f7706be1b9488b86ed0d9e1be43798af315ee298435b82d30596)) (q (ReplayFast.packedGroup 6 0x1bb437c86e51ca93ea681c83a9205d3e9e043808503613e96031839e9f472afc24b8ab49f43124c5d84ba9977212845d44e55a1d2082a456c41f091d1e26039820b047105160e1810921ea061403a8073028a051c01481dd0591177627284b6831707a415582810f120c0a040c6ed0dca1b3a002c5dd0102062c2ce8ddd0bba47bc04085d70baa00144568e548317062c2ee91ef0ec13e76925813c87ef15e41fb4b078ae216822eec18b0bba29ac74d45dd8bba1b945838f9b839646d2583c0810bae00142ee86f30baa2c1a7ccc11102752c1e2518b07082e23122eeca6b0bba062c74d45dd94d612842ee497995920a644bc45dd83162b3a040c5dd031602027c6c5370a7a179a620c33d217922b62eb85d50316001462088ad053222aa456c5d70baa062c0028c41220e0a6445647658eca298a567caed159e0a644c04f8b857245aa7b2c2ed05d604ac10347658eca2bb274dcad515e90da60cb8368908b13544224de389f6062257ec1d903ba0baa540c50508121a443f48808905746f41948141231117862b8859e8bbb062c372884f05c90fc62f085dc839b0a74565418b8bca176c0e68afd0a0e001446588cf21a2378c37286f3131202e41f8884f1ede2bcc56e834d0376105c584811b1cb22c6c1798499162a072c28d82430316137458e8a17161e0cac41581431501396637286f30c5a1a121f8c5db039a26245818e59039a176c1f886f3000a232c4678e9121a10fc62f285db039a2bf405c80051196233c8688de30dca172c3798b1b109e3dbc5798add0e1a194c1f8849516111b7e15c831c87e3072c1a6851b0a0e432c8ca841f071a2c3c1f887d50dbe1a448d94e93942e0cac58e4e598bb60734581849d1629395e70d85448a4f3c542188efc839b396429381cd0bbe178c00286f31cae3a4631791c0839b07348d745279d22396437281cb248a146c25085269d230dac72c4e5b89fe0f9a72cc5e50bb610126eec6e50de6377272bcc41054a395645a88b70a8938762458487025a0e7a70dc37d06f2121a6f3c1dd06fa18542a248c7a2fe07c440248c5918a231c2a24de5856a0bb26f1c5db1ec9377631786829ba70ad489b4b0b960e2c5c24b8b0a960f128c24d8b0695ff2bfc24d849316092bfe57f84a11615335e2aa81e2999341642464417882e432a620c85d10b61512605d19316351d961498ace800b1d9453580050bb6100c4644ad593160a6456a48c99192261a3ebc40315e11d9653580050bb6302c3b2829f0fad1d9660584a314d600142ed86e50de61d942cc8c4105321a244c54c418dca1bcc3448ad49817128c535800515ea165c577c6e50de61a22575c14b03052b4e30f86ba95a306e44a8497f824a466a4bec6910286211635d884502cd23361958a1491932bc414c8ad0904b0c2c13047618ec21d943ebc97d052625da3b2c95f0ec3486c14f829515991d1e15890868c9f1b9437986828c9b442c1df461b865a16fe15f82ce8b57261c14e8ad08acf065c25d452789da4952277c4df23950fbe0f8823887270ac466b4391897a12dc0a790de854f1c4c85287b4848713bc28d423b85ca26249278af283db191c2b141c58c8e2332067c5330a6246aa051c56f0729002e0aa814d085100160518f65119200142f2800b01031b944c48ad30532495a002c52d0a56179c13b80a31eca2324005820d0a8e172c379898915fa141c05c80810aba157c2cd8b1b080a071458e8701000a08d4925836b15e60d340dd81ed019e49043b888150b8616b42d583ef0faa1b7c329865115ba2c24097c12f05dd033e03680b90c9e033c3a387d107de0fc42d68ca12116170a0f6c20d03da00dc0f1876d0eea1de43de8f8b194219320f6ce8b1d3e187c6724005846e09dc10685470abe30d40f187710f1a0a9c2cd8b1b0a560a141fb81f115ba0bcc92390c9000a2c241c78f98822f3324650408181463d94464800b13122bf405c852d0a56179c2a38081080a08e41068277000a141c37285cb0de60a140f88add06d60d44579811724821dc440a85c50b861c1c2d685ab07de1f5436f86530d122c6a08bc20d1cb2396c17991fc8103002c4c48afd0a5a14ac2f3840503da492c11c8277041a151c2e5828503e22b741b58af3010200dc0f1876d0ede045c3978f9d1f523e9c17985670b1d020637286f3010239c42b082f30d062c6a0f6c277041a151c295823b050a0fdc93480cb1c363792005c6e5109e002a08cc03f03c5002e17285e512fe09dc005820d03a2151c295924b0232090c2ae855f0b3608d4922839324821db43ba87770ef21ef4293839103da16fc6e982e50bca071420245bf86e216fc3b0861b074a3e32293c2e50bca10140e28dd3094249541b784ed20490e4e17285e512fe09dc2938393072248dc327ce570cf6393a293c2e50bca3a0c7498405038a498c6724243823214ac00582e50bca492c2a382430ac208e42f682e50bca25fc13b820d0dca1bcc0f882850d064984922864f15d63a3c2938e6e8c9f3e6c7d2852785e610141ef838f23962bba121c119001608e42a3820d0bda149c3b6852b05ca179492582428a4f078c920803f1d11090e2f6852705ca09dc3bf92350485149e17282851f4a0e947d042438bda3a241d28e8e823314ac00582e50bca492c1068547023215742af859b046a49143268cc905ca) (ReplayFast.packedGroup 6 0x1e8e21884491c3d1e863d09037086640aa3d0c431089241023c5c61525011e1e2a9813e8df33c4c21e8ef88ceb050c26391768ce70ea4747465b8c721a0a0fccafd03f117ee160804c8bcf179c193832b1469179e5cc832514a91746125833904d916fe3488143099a12aa2b6c24b066209b223ec47d064e0cac51c447d94b20c945ce43038b7e0b4a16fc29917610b7603a823e8503105c72b4097834206a404b9054823b4a2c152927481a7139c366405590c2001437d86f904ea09bc19885b504ce481c010808d00aa072c0d88123235e49ac11b907b0be6442c2f082cf0a5e0afa02ac861000a09bc2da82750662099c01192071996090419189f724364264372884f0b961bcc02a80d3023a0b7c2f485d905ba1c04181834f0d26128c51e8b5716762e948a185070f461e843c588090502194c0f4883f164d0c0e38085d90bae1b9442785cb0de62dfc5188b871656141c05c81b509a60d4c1df88010ffa0e343c3828103d220fc11c8b610b32194c4778545170a049445642dfa4ae49e482e82afa2861e944019238823b1b9442786ed0b960d3414c81bb054a1c1c15785d905ba04745118b311686450c34985070f3e1e843d5883b10120d8c33a86bb098213345a9411d83761bb42e582df023a130426984c52096288208ec6930a021c1c08e42df8bb21c1c0dd85cb0de6287459684d301720efc9388807071a1ecc3da82f31642048c246838f165d0b764f78a2711d648e2157c2a50532495c47388e3144a2ccc0c5c5d12471034e372884f122e128c476405590c20014137824104ea0cc419189f724361b9442785cb055e17640c5805512a227144c989c91362450c26985010e0a0d4c349879f0f4220ec339880880ab0014430921b13ee09d4191833104de090415785d9031616d413386e5109e172c379834d0e0e0154069869305ba255c4cd89d32286141c05d87a30f421e2c40482810ca607a441f89a885bb486c37682dd0982134c262904b12a90b76372884f243609d419185cb0d261c1c2809263023b0efc3fe87ff100e476440787b30d7619d43da40d38b961bcc4a789b51366264491c80bb0ffa201c3c387b305021ed40f482f3107e268a02ac707069a27bc4ad89d5133e491c4dc850124c6450c0a080bb0d261e943d1879f0f421d7464c878b107620248bb80d305021aec2b682df08fa01542fd811d0cb5062e372884f0b961bcc4ae891713e2272c4d089d7137606e40a08501069a02ec16e87ab0f6a0bcc4d7883f031644da16ec5cb0de61e1c3cf873505020c0c0f482dd107e26ba157c861000a09bc2da82750662099c0118ccb04820c8c4fb921b21321b944278db524ae49bc9349263166a1a4c24f9287055e21842f38004855f04443d383f1070a418415747a78dca213c37984170932499a157c647059e0aac1df87a7055d2cd65c189b693ef0d1413a49d593aa2d1414c8ba6922f2d7c4fb491580ae07ba476cbc105322d62475c915053223b447585d11669245648a89170ba22e2a089c1130311378e0898de29707413c4d84b23a51e254419489b09357066428d498f9646263a477c49b17052186430840320fe1b9442788ef000a26ac43d88e10532242a922c70d24892d5e05c80b716852c9e5b48299164d27be5ab89ee96a712f45a9528f864e0cac4a7528d853a2d1a944cd5125122eba945d27505322d72944c29916914a1e4df89dd05362652942c331063d23be25188ee970b1da48ec86911709218683f80050dca213c4305269a4d2272a430c6f310c249ae11f823900ba3952591cb23054a49aa939c3230da523be002907f0dca213c47789aa8f131e2411f49ab847e08e403989ab1ca923be477888093571bcc4d54a2794820a6451347498e920efa5afcb5f05322f1a852c6ed214a49cc883528385362532940c0f108512dae27086cc96472c8c5b5507f800a1b9483f927f8676445a93ec10921cd41fe2f9907ea1cb03d416745bf866216fa83fd07f07fa439293dc34302120b4a93cca3f24ef0a7450f5275978a0a745a051498dda1b941a29148a4e70d148fd40a380ae028a430c86113572bf405480af2325263e4d2898f13552c8e14e8b22a4e31c1440048ef92320a64477526f8e1a1c244e3526d90fa0a6c435526b85322ca24c7c29b131d49a64d0829b13e9499e9359269132d495e9339256a4d749b414e8299176d499e93582a524cd49b659c82a5169d495e92b89eca4d3270414d89e496af2d5c14c8bbea1cb36d48729269094649ae5de829916a949a6152829d24ab128c59d50e5a1ca128c4f650e58946495a6dad2551b6a2f0c14c8b5a9b6b36d48725255a4aa27ca933c29d1675498e0df8ad0a4c313942158470a4af266c14d89c4a4ab36d44e4524f81ce11aa923c9ef13ee134c4ad52458e022f0291bc03719ad304619882b11821486e1a182748bcf09bc2da85e6a40f02448b545e7a0fe179c2bd823886c71c341b151b3947a2e1c1948bc0a35f019472a51ab8832122a8c9c1f7235945fe8bf83b1076e37f28bfd009076638128b5c5b504cd442e2ae85e0a16f15e41cd50ad978a28fc1948b88a14b0d1431990fa9993386c664509983b609ba845cfa1213225127d0c4a321152ea65d4849b1f41426624b893aa117126c49b4f6783723d9a83fc6fb0dda1be437292330bc214b42f34e558df6)))) (q (q (q (ReplayFast.packedGroup 6 0xa74651872b8aaa0b8c91b45eb88fe31141ad8357199634bc6a28ca3246e00dc293d2430ee911fe1248ca3041e20a468d8d450aaa07843b8881506b60d5c6658d2f0b5a30f2130c47f1a12098437d835b06aa0b9429391d324a10986124835706b20d6c1aa8acd15b20c0416b826104be33ec29e85ea8a4f0d641ad8ad505e625e223fc35b06aa1d8203ec527089610d481540519972014403e83e11a7d0e8e286850f251d0dc602e851481ab1ddc413405180a234fc03ec07d19c901460288c2b01aa08340228077041e017466e40d581aa34fc1b883d31ae10dc61d18c5d006e078c3b888150a12143c202921d1b21035662e80370ab6078c3ba87bd070601f621684491b2e348c2188d8080a301446b883d31a7501460288d970ab23174111807f006e35ca028cc5d006e074411180cb00fa356c1b88d350aba11fc6b8807f0ef634fc04e80510e7a1cac06a91ed191511fe23f8cf319b20e8e2aa8d9080fb088c02880370a1a143c1d18cdd1a0635c423f8cf304f201f269dc77b1a7d340e03f80cb006e02743a1877516a63642028c50d0a1e01440298d828ef7143428783a91a6a4a3c6ad40d581ae03546818d3b1b0110462fe84108a3b00fc01e8ea4887b1474769843d1da1147622a843f1f8501f603e851c829f053c079451da546147c28e877b048d4a8e0f182450eda148c3bf8246848b09140f152a1839604e231dc7250bed18b631d862d0a894a7e1ad85e30df94a761638138a5370b0c843528f8aea0e6a0a9c153251d49ae020926a9a4304948734c759a4234742288c74a317462c35d5299846a16921e7d2870a8a0f3c25e50c1a39e00ec06a90c0a52f0554354831ca52b15d490b45338a66150c32452938ac2416c00a8544a5231574324528f829e00a2945d287251615141e584b6a517107c3328e1c8bbb0f2c2ee465782aa195a943c6a10d4a1512940c777246d49e62b986650a8916c6025845f20b50126024905a8107141c28180830b620f0a93ac277182949c69039063a0c61f3a8e0d24723824932903c5070a06481a937c45b21e112be22d84aea49b140c280924ca41f140c28285fd0815135e28185050bfa10e426b920f0815135e28185010d6610e426b526b811600a2931c0890051493635984d6a48f141c28185ad077549163008c68a40f01fc1de51fb82c213628ecc5030a0a035c20651d1877a47063e087eea367039c01442ad8c060ab2212c4b3085210943329194943b16b41e047eb8ab61faa0eac1d514390a9e0df82a6a35f0d6433186fca2ef01a48bb51898b2e16442a2504da09a082a8bbc581073d44fe334848ca0d3176c8339069051542de29a852d0b4542be0a09189228541fe308860d0df941a605e8264a0c315dc104505d8e024146349914320a21aea7d2c6070c0a1bf233ac32b0ce93e8e32f865d0a893e2e09181cb0cc6444c09c82c523813e163369195046204ba7c1c0db20da31aa794c6631edd3c4e242806707413a3e330848c94f30124900496192c229e44b882991539395e94492869c3f15f437e4c99a466167a539cc990b49258653982a505362582539ca73053a259a6f2d179051e179485b41478e3e146a080c10702020d6c88a81b1028e44fa0b7c10902dd376e8eb8029222a01741474dd3953e25cc1528ac2838f083c1108f8282df05bc0e384f5245204e26e7c1d9052136c61bd837707cd36be0398cc78a82150c8e88028993308dc2bb859e988314dc2cf4b9d8aea167a27bc98115da0a94581416f973a13d420181c70a3613dc38f83e10dca029c056810902de04e40c281a9023e048c1998c4120aa076c29d81d90a660a442cf878898830df4298854108da0afc32482ce9783124c498416f834205bc09c4ba78a6e3e925d2c47508da18d42154b9d880602c46208f2a970f017c03b4b85868245325c1c6ed0dc217da5bfc64516fb13e436a4b698c722d861a286d496bf165c2c890a896b3164c2cc90a88e73156c21f90ae81ff032c39c807081f303fc00180f896af15d42d04b53844648da5a2c5ad24112d0e06b80d51f7127fe19389fe966b0cec85e4b2f94022a841948a8894af0c9c52b45e78bce46ca51cc28514712cb656084cd140d28c61288a3093af16d44eb49178ab6245a593c70b24892c863338de490931aa47c542438396090a2e9c5d310912a163338dd2882f199420b412f8cda04ba118c58104610fae28383ea8e9b141c3a648ad8dda1b942b886cf0c8622b2541c11108e9298610e82291e5129767c08ff7042a3d0a52cc5710abe168241bc8372222112c2188f16947301744764a35834212ea3dcc7f30f7128c60a89284944f0bcc5414a238942126c5f149d393a6288617882f716f926a65da849b177d087e4d4821f0456084c7c8457b8af6081250ec5b120d220824f8d1950f65275e2bd924c93ab298453682f314b9274e5df82f516d126ee54d8a8505e62afa4dccdaf074e36c24dac083198d26ce21a8447207d26be226844508663c4a4d4cddb1b9e085471049a3844e084c7c2421f9eda087c794499183b609b239cc73903bd256e2188f6a929f0bdc17a8ad8922f154c2a68f7291df153c2aa855b206923b62bd820691d717f431348ad8c72168a430c49b094224923dac6430f69202637686e50d9e47ec3dac633220d1ece7d1849b09462ac23d3d0550279) (ReplayFast.packedGroup 6 0x20043ff875b1b6202643a48053001a45d4939891c801b244c38784c7036a467c48080b90e92050c1df87ff0eb6059401787fd0fa244a41dc88b710a609dc1b686911a4634a447c80d7049600343ba8783239e2084797440986f6075445b8377203d075643685170bb61bcc9578913116e467c480827706da489427a84f309da223448e8903081202640ea92ac8813137c48384f3123a1a4427a888d028613b448192250982244c95587ed081224123f6c37706fa1fb43f3875f1076059c86680f52221386e092848896d30ddc1be810b08d9145e28b84031233246448549059c36241248cc37d0946125c48c8d97120918760e591b68a2f4abc2848913116e467c48085cd0a0e0d6c2a0853f06ee0dec30e83e709be13d42798517120e223448e81430d224aac381856d04de23e43558241069e1bf4184864b2361187645b837706fa0f8c30e891d16d219142354b6992062da425089188c3b21b445b80b1255e0f8c04c92250b83467c4808277255a2234489886d06da0ddc1be81d5120615ae088846c83ab0ca40a08693069e1c0c2e680b90a0e1354694913323161d642e0879f0fa21da430e91432252480c2b581d4a55f467c20252ad8ada23e2955c8b706460ca447c824b04d54aa60e58146a4c3244c151886ca44b06d40b7888ca33f17941bc837b018a0fea84dc37d093a128424989451b2e24da80fc0b107cd3a661d7901e8daf031436b42618a5614dc2c882609abb35741694dcf941e0a7c4a5466d87e60f9a14bc66d12220a5a575c1c315d52ef65458abf09422aa2545c4a3093a2ab2488c3ff22ed0a5e14b805f1e4e066c0d48077121b010c09c4747894612745d84183a44a060a3a0ca8b15362b045038695a286467c92d466d8d2a19b42ba9217052e468c8c7909b21662d5c3a0852d0e8e09923a0c011170d1a5614b866d234642cc8c7909b0aea485c2d2908705663cb43a3824104ea486c4fb833b1f161a543a08d09121a25944a482af12dd24361528a8914020abc54d4741914622845468abd1412062c5624695a166090434a921d177a42cc1208741053e256415789b68e8324344888b89031628fa34ac2a1054634244d88951055e2712336c29700be1d048c790b30b02414c6c0866d226e01dc02080451b9e3cac1278e990d2a09d26e7c2970e82463c829866d1b9d1d0614b874100be34148bb8f270346066c1ad90c5008649460928138a4470a9454d4f27a31e488c1474d1b8c7a1a1a14bd2511a360a5c8d988309a374754118805f00ee010492892a90ec209d42f492ab008a010459e821b11de09bc68d8ccb0b5214d479385c3249601fc9308812a5570cc43b052a987fe468a928d251052e4a9e8ea8760a54b41fc214525180be01dc02092512366017c03b89611a3614d41ff924aa54729dc14c8a9a94e30a64538511b866e446a336c57d0cda485a931d07b0305458e2be8661242d08be2dc831104cd071e0e3822f22c549863e08e5387d20c1271dc52508152cf671d820f167938ee72982251c7549461988274a48725ac54b82a5176e2acc14f89e4a43b27d414f8bc49973092c65c50a79b9e072437190a6a15b0a844df4bbd93da2e6e14f8bbc94af18f42b14a37a15a295c51b832b1735295e1928a56a357256414c8a249ebf182421449178cc246aa477c8ef122e3d7c2a48f5ca3e318ac31b854493e727cc6e951ed8386040409c49f393e60a8c15089c893e727cc14f8bc29ee32bd47b88b1a9f272774555829f175d3e3e15182a515293e267e984331fb53dce77f84451df13da622584491e3d3cb60ed805f06f20104931421b9ed2086c1128f2c9ed33dcc1078f92966f2cdc14a8293137d2cde59b829f13293c967b48f2504363d727b4c225041e3e22793cf27044a083c7c74f279ed2086c7934d718a7a35c259ec21b1c9120c64188b3d052a0a4c4e34b3d933a0a7c59e51b3867647128d3d1f105913a661bc81d90b023a648295163838e3c8410d8f44a2bf498423a41c7844a071a8a5cf450cee3d22898c5db00a940ae4b382f312c53a9613a808904d93a6659085449b9f07248d391c49b2f04946c8c6610915360e38b911c9b03048c52d4d73800a17da6b8c24f1079356e1f991769a97165c7d14d458a6e14bc2cf4d4184124364030828c9a7f0fcc1cf4d3b83e20a3a697c663107d34a60a0832902d11af626686bc9a4706e426390b9229612aa68dc011008244c2684cd0912ea0a945504d0985420a8c4e54d0384f248d267dc50d22c533ce29b852f0b4533a6058921a99bb183c15f4cb9866209aa651c043236515a62b4824899171c8488b4c5d8e4a445a36fc6a30dbd0d961968364988b198c34442ad81ba0ab261ec5950b361512615c5330595307621884491d312b660ed8dce95ab0d6c39185db0df925e62ce8ca8904f198c176477b85660ba2180d1690301098688385f683d71dec6a28ca30aaa09840f5826d104e17e40bf8cfb19d216bc18082491a120b5c0f0876d058e1dfc3c78d4b048e00248af482783d609842f5c09904dd11fe1f991a283d7328c23f8c450bd6032c60e877b03d60d6c1ab8ccb1a5e35142d68249246e1cac3b685ed0ef21f046a08ca118d634a41f491a28bd717ac3bdc249041e328a0f5c24906b20d543bd8295052607ac4d2477b86b60d5c6658d2f1a8a11fc62285ad0bd6)) (q (ReplayFast.packedGroup 6 0x6dc0da89c48c4b20c44b045d39f263e3c85689688ad715ac6fe83af201115ae1d483a71c0915061d78fce8a7f39bc1d38e668a731c7488e45319bde0e9c6fb451787520ed47f044e7846a16821dfc1cb09e6051a1c7c71d0b3a44721bec7150cb50dee3cd876e86f3198c1774377856244da1a7c4f306831c6485843339c22385c1d38e2084871c64121402786620ac416440238666463200bc329221d00361a08023077e0d3c0068023255224a424980168047008c0138016869f14448458017092214441df8782802f00341bb837d002e15ac492402386fa003428b4017802e224400685410a620dec1be842d093a24dc8fb81cb0a36008c0a386ff0dc21c640db893b096e24f432489350656135430f89b312f9065621a9028802f005c0ca800d237e1f44249800d237e06543c14017832a009c00b4195801a2da200bc01702de24da08dc42f1ded009e24d8bc0801b0f8c006401f9f1211242188ff4802f249424f893a801b0d3c24b84e7032a0d3c23b80270556422c84d871d1252444c27d84e511ea224c4a0811b0286005c006850507fe248c43d838f036a02e43ab87d50ba64474470401788ee422c00f83770a72005c1bc859d113e08241ff887b00ee248c0378679071e083c6ec44e789ce14fa006c34d06a60034470453f832a0d3c24b894289cf0654273853f11c20a7443d453f832a4aba273c497069d06561a7802709e60aac276849309361304498893309ea137c88988010c4a23cc20183fd02861a441a8811b10e624bc48f81b50e0602e42e68194869f0d041a78937080624e443a82a5053a1daa1a7c34f093a24921a7c3bf069d125608882c8869f13b4845402786820d3c013889109f6249427a909a804f0d3c0138821092a139c44983bf09322252273c027069e208427d84958a7e1fa424a84e70f0514fe29f849109fa223a29fc4fd1125125629f87ed092212544a247ed8a7e223c42c89308fd3251c24889328a7f322c01183270a7e12443f6888e8a7f1504298853f0a72224c47f88c503861fa23f6c1c30fd9216624c8de31251214e0d08138904313b427a88018926223a3f6cc8b00460c9c45e88fb0fd3042488d46258926249a1dfc37706fa18fc312434f869e0d041df8fa08ed7003446e43bf89da21821a7c341004e0d3c1df876b09da24923b5c4e70fd242f401144e786ee0df4273876b200a3ec47738433058a402a3f4c32b09e624f21dfc34f004e0efc3f490bd00460cac192849311f622f48dd89328fd313b41a743bf804e0efc3b583a506f233947a6476b86fa1fa21a7c341004e0df41a787d10ed60efc3c187e989ce10c42248fb31dda0b14809476b8fd224c46458023064a0cac47d876b12651fa624889451916008c192832b11fe1dac4a347d1a13624923b5c69f0c9b1c5431c86ce89cf0ddc1be8435089640121a7c34109820dec1be834f0c9a24dc49a81b90cae139c47e893d0d2646f4382832910561e7c07a883b21fa186435d464d869e125c32643bf86ee0de41be83be8c9b13944a043bfa00a11e4801434f8682009c26084f9069e0efc0118497191624ea1dfc497127a0cac38981b9028619341df80f50ffe43f440786190a390d3e2a085310a7e14e413a88c4832b140c0ca87630ed61fa41a74697836e050c0b3451d8d221c1c35d4027804e1a5c28e811105820d0449287d106f20df424d83a51e6a3ef472f8fbf0ab617f488c923c8fa30ddc1bc837d1f7211e47db40278a3a0b3c87e86970a82009c3e882bf066222f23e8c37906fa30fc09189250272072c3c1c4971251147634b82c705860ddc1be87830a3a11e43e88f331cba3b347d68037168642043a787db081e148411091f88fa31e0c1d2851d86ee0de47db8f351d9e14742ad8c09217e42023c1c37706f20df47dc83a51f791a5e1be86970862112c3c182c705863b423c1c697089210c41bb837d106e0b047e1469786ee0df434b883705820ddc1be8fb908663eea34bc37706fa0b1c1618ecd086a3ee20d3c1a70df904662ad81188d1b198c1754625822211c2209c5050a06104a2e5c1d1006e01fc8aa45c18ab6189228bc3770ad512ae018855505c6078a247c66312f111ee23383e688131bac3708684877315bc48a43698dd61b3a1a7c47b09550d06092836880472464201891310da236c006c00d004643548d9888680470034011834f06810db604c8d28868346cc1a0436986f20df42444341868206d48cf85410a6214fc29c837906fa22e446a850701720da446388af06a20dac46292390ffa0db439a81150236213c46086e3091d0db61bd837d02860504461865711650da61a0889d05464754467434f86ce00321a0c85d06822cd443d4341a1aa21641a0887f10ba0d3c5c28884869f451c43482af048242ec19d819b22c10d061a0888100a621721a0c70f0982435442c81b9233e21c41df88030b9a141c1bc837d06da21a41a7885d06821dac329865110ca30fc43a434186f60df434686930d2e221443b871b06820da425f436da28e2172011c00d21aa008a0eac33b18b9008e011800c82cb1b8425b40238046005c6d891b30165014e390927e801b0ddc1bd81d507ce145c37681d50812223443685db24c222dc2e586e5001a242c8a4891d013206d42e0400d86fa0dec25b8907028606d4489919f120202e438784c7077e) (ReplayFast.packedGroup 6 0x41e2028c1ad074a34d40d683a30a1e468c028885d189e3594432836e80a306b41bf819f00a21b9c218886290cb0e8c28791a30f7e1ddc8418cac90b3017411a912a8fc30bdc5da479586560a9a284c5e90bfd06b642c8ca710ba31240d68d4f033e0144284850f0ab210141ea85e91a66352484186f5a13a4252286c5370a5e1682156c49717c906b643281ad10ba31220d6c19f00a241c44328d39074606b4284850d0dea143c4338c7b1a6a468c6968479058a0ab41768cff1a1a1e543e887e119a643ac16b849d16f1219e4328d4910ca46a40cf805120e234e406b8c5f194d21960cf80510dde0e8a431d0711aad21760cf83e300a10e8e42c83a28dcf067c02891a90dce353c64b84311a2a3622373d1a9033e0144224843318f6345469c43a38dce0e8a42cc19f07be01421d1cd35074630941d98d2c8ddf118c8f444818f821f6c64d42ad9a1a06b437a82ed19fe1f446c582ac833f06b4240819f23bd12ae11184aa8dcf0eb41d28c208bff15dc2d044c5898a2812208ca1d001210420e7c5ff039d142e17b8b748903142c24084c10dde06b4373819f253a1b4a285c6e70dde1304366848190b2142c42e84808a171424285875710c6130c2648a5490c7142c284875714a6133c528485d90b21424285885d148e292242ec5090a16134c2668be690b7126c5f04859833e04240d6813890af006403b48558de6474a27ac4f5237d202e39a8684900f224446c47358c7a18bc2a2473385320a7c53b433f817e030c08241cf8aae113c3598733104502ee29980bb039e220c1a2885a867b1c8c7cd41cf81760c1c14c81cf0a660cec1a2891a839f14cc19f88b481770c1c05d829d0532073c48188ca839f0c1c05d8299067a0a7429981cf06760cc44328855111623dc201915312110cf62998343067a14ca05dc0bb0a66216c19d83ff10c90b6633086848373369c77c4115899a23d205dc0bb0bd2045442d880b10c90456183829d017702ec08a81b90a66216419d8533066223da0dcc11503720c1c14c88b4837302ec299832d1161045605d886710b60cc429940bb91fe201c48083070a6602ec14c81b9022a0cec48441b98a660cec445411591fe14cc19d830701760a6447f81cf10aa21740c5891a817723fc40389010a660c1c43788790a0e02ec4058115068a220a08ac86b10ae05040dc853306460c1c1a981dd03b248e416c87fd10c6045439a480b86ba202a47fc8ff10b60c1c14c8903a3aa22d2403c533060e201c4818299068622d2481c5330686216a47fc8ff0a652406299840311ff219419d88ca80cf019c90948fd812a16ec13148fb8386431c0c048f9818600a247ac143211a496492d48f380be1e6a293c0cb0062149c5a948f18a7615dc2ba806b005123962cb87831182055a327c64f0bed238622d90e291bf137428d8199233523762bb81d90aba1a048358fa50b721512273c57709cd15e62bc8e1e801b00348f648db801a47c2130c00d04c12366006919091af00346a548d5801a35c2469c00d1945233e0068c3c8c5b003431648c7801a4a4a462c00d24d5230e006928a879f00341e748c1801a4a1a45fc00d24f1054e00681528603003418048bd801a376a45dc00d22d122e60068b58916f00345af48b3801a3e8a080c00d020122be00691388f4f00343d347b5801a1ed2404c00d1011025e006809683f300340fc48ab801a429244fc00d23250516006814487e300341f8489d801a460244cc00d2399225600691ac820b00340824893801a428a448c00d21a1223e00691728fb300343ec488d801a441a41ec00d1079222600690b4910f00348544885801a415a440c00d20a921fe0069058805300340144545801a151243ec611096210aa43dc6b30b89189e31388778a4a20ca405c533067621aa19fc33f11a51a360ee81d90d19069e0d281a68a3b0cac28e476b888a1daa069c69d01a51fae01f87ea8ad3202c2b448758bb634ea3bdc50915a9049e093877a90e7003413b830722291d260de874890e313344be486d889a26ca434c65d1d210cf619e88b490cb0c1c4328299053a243a432d26d060d216614c830690431c648ab45338a6645341838991116a0a6442d453390ca2084670830705360a640ee887d05920b2c2ce85329043219442c8307104233842ce890f053a21aa410c1dd104114ce088853290cb21640ed826d11320c1a42ccc8b10b1045608a82e890b307741b38821892a30aa3afc1251d1d0c1e3af88591042219420242d98d2606fc1a88501028248e426987fd054e1e7c39a82d9060d21960ec81db1095216606285e515b120863af91d703b2076c144819b0dca146c3af91d703b2463c0ed828903361bcc41083e30a86009429d84df213210a470e88bb092622fa410c6e523691d7e3af88aa8fdb0424575475f83b609b43af834511e11d7e191885911120cc446b81410fda237c269909901321d7c8ba47ed880620823afc75f0fd9217e1a282ca90b30d0c42c48219042236447282a510bd21860ee81d922091476266851c90bb0d144c8485983b602c41394821a36622aa403c1dd02120cf4164480182220b3a3f6c1b909a6201c8a747e98bbe0a423eac34305a51f462bb823521d91e6e02280768f07003435186a723111dae2248433205110be2228443085e40b23abc4cb09aa1344600465b8372))) (q (q (ReplayFast.packedGroup 6 0x17d41e9807b01f608bc2c991a30176478c2af841088cb41bc8e7441181ea2c2c70d8417232a333420c85450dd61bdc47285bc81270fac11780fb080a024c11d43eb86d610121ecc15309750de68ca8b0a86c314a489740fb87c203ea16dc221239d09f613482d283df047c07940fd806a1d4c3a180fc82b71cac14e824481f70f7c1e981ef019201ec8d1822f0bea17cc2c98073041a09d4198909904de03d48f1842d0abe0b6c01082550a8a18d454288e504fa056c07d80d71ad21b2c6be42db81ea478c02280291102049c13e82db032e1f6216dc0f523c603cc161846e82b7056c16d40fb806a03ec3a787510f821f6c3b981df195e32cc64d8cb482b709246338c6318aa31640ad8c4a85b73a547218e9701ae15548fc427f8eea077a0f7c27506760cc4064807b01ea157c0e8827d00f603d406480bb23c609fc8d182db08c607ba16dc3df08dd09fe2af804504de09344408139032e066c4918daf113109f6666912f059d074609181d083df03d48f1846f23c6157c31f859f0ae6121c0e941e183361f620e9cdb50936499a0e8c37905de15cc2cf41c193360a4c4e2415d8de212f206fcff102c239aa066c0d71919032602e82350f3501ee8f191a3045e083411a807b01920f841ef83d3019a3b6c75380df1c510336216846908be3f947a490011ce63fd47f78ffb08f248dc25489410ed9032603d822f046a08348f191a307a6033421683e107be03247908f3d1d4e3d0c7a381d30ade117c2088f4081930324714815d1dc503262ac842d08be03247f98e711ff23f8c2fe84a908f200dc2058c6f03c503260e8815d1c9e399c73580c91cd905762d68037246e1cac3b687750ee21de43a1881501b620cc14e8fdf19423e02066c42d02ba07047ee8f3f1efe3b6c1f0855900ae15bc22f8e691fda3f9c01b923708f217f4122876d0eea1dc43ed8743102a03320e0c3d31fd1057623283d91db501ee8f1811100f5033620780cd10f5056e0e980c98ade104203dc22f046a08348f1842d23460f841ef83d300f63acc7568ea11d5e389c75b85ad01923ae422e8eb108f212a439889410a3e1f3c3e6873d10261cdc3ef909519421034066c29d035903262d6842d0d6620cc2a88817101a19ec314407b885a07440648f011d7e3c347878e3100ae15bc2aa9237006e1db43b98771048a1de4406881504fe09f40f782db00f63c44359862680f71cb463f845d1e1611e403d83950e9a03340ae851306c20702064c42d0192037c71c8e2f1c6a38dc22e85551c6611e44a140df885a037c2aa89471e323c1c22e8f1508f2147a06fc07f006e078c3b687750ee21de43e08743102a24ec05080df0b5a425450e85c7053a13344c840df8fb61f042168f1f1e323c1c22e8f1508f212a44a240c986e615640f0876d0eea1dcc3b887790f821f6c3a1880d102a25f401b807f240e24ec05080c9019a26a478c8f071d8632440ad80570772172c16d82d70ec6037c25485fd11d6102c1de86b10d5e0faa4d4c5ad212a20cc14e89919e063284760497d9c6a489c71b49478aaa156478f49459c761cc228fc4a90a3e1484398905f0815250e25489410eda078c0008003143a417c20649418f821f6c50e800908191cfe01b873f127524f643f8488927700dc06d49398dee1ba434249378cc2387249ac5ad0e5524ce31683a282db16b40b64093817608d48f180451f36072c37287d900422362047c093011e220a494c5a523de1892491d06714b20a3a186c30d062609ca472c80105a6183c18582be803b006c00e80190b222392427cd2f0b4615cc41f422f87a60f7c1f0879b00ba016c02c801b0032468c8f1855f0f0610142fa90670be6213c49489230b4608bc43c49238ebe248a117c26f045e09d2365c07f02c200d436549238222248a498c8c1097924be18b82669253478c02d819d23bd249e2d683730aa217f484b9094909f0f7c3c184050bea213c3cd805d00b2249683387609247477c31f819708de102425e88b108551e0e20192a90b491d9e1ab87830df914a68778d10882315442d68373095217f43b385290f961f7c208491f81ae317a48ece3d1e86058475345d9944226a220ec41d08dd030e2af85d9008a0f4c1fd80c300ed17662ec8b06923700b49164919833644ea48ac359024606c2489c0bf0809243e081810d10e5242e088863f05a5242645f8cc88bbb10542ee415184ae05448a2828c89c31c64270851a920f120c25884b30dfa014492449058e3213cc28d46e789aa1b9a37cc1cb24a110e60328061036110de37c84371e2e113c77b4437886e10e477f46f98df23c6a481c0910361181e142916a8c0b192448186050c0e17cc2fa86fc9207310432440678aaa0782028c05100cd237602888dc8af301442bc490180a2498a47fc05125490036028800c91ef014466e48f580a24a7a465c051193104060288100916b01447d348b180a241fa449c0511f49223e028904c91170144862488980a246ba441c05120f521e602892328d170144345460f80a2183a437c051112503ae02880ea90d70144447485180a22142423c051108d13c602884f090cf0144874483980a220e2432c0511111218e028906a90bb014483e40e180a2038237ec0510df906c602881b08dcf1c04569450f85260a544e043a391661a120d6c009000602720cfc30b0562) (ReplayFast.packedGroup 6 0x6c2492c8c10975175e31f847481db00a4074c0e901d911562eb858288772494795443788aa10dc229843a988b1c7c6224a919522376a19cc26f04ea0ce466545b78b6616da20dc4e508352f964448be49bc7378c7eb83a51fc1378e1d583b11f9d35c601f8d70952316345488bc29bb72a4454e4dd998aa2f026ebd0df106d073e01c81ce922f093c48b4dc1a166435c36b4dbd868a0df26d8c663112936be29a852d0b41362e39a8c629b130cec13a49c585462712602c039180935c601b803b1c592b866728ae09467017c92446ed8de61bb430b83f0863313b423a42b98572002c18c49c585422712193ca33149e0c9c51d4d0d94162afc56382af151d32b6448828e965f043c44e4a918b16162454f491783fa1512313c42d19b90f6e1ed86268ecf1c743b343018a660c02080c1c3020103fe11180fe91b308d465648d5a3ae236244cc52d11a9219e05d8898907b02ec41e42b98d460ae2385cb2f15211c26384870a8bbb1a942ee4151817a0542094c129122d10960f4886681ff00c407f40ef81de109257ec32920b9298e19490ae912b2bf444a48098a6620224c0caed14c60a7c4c042bd9a1a2bd20a6c14d057932462218c9096872d0c7b94c979ae23b5c21a8fd296cf02ec64b450b8a162d9c17a8bb09afb02340488882992311246484d718862112c76e4a75966e2a544b4829914e9215e0088856964f2c9c3828bc6910b0bb457e888497c31c742f9801d0df910ee21d8be1205935a6137830b04e935960fe9066915f2bf44574d35875a3f3a68acd351fbd289e5568a27152919361a2864c84ab095413742bd8a660af418f40ed81da06c22ecc5d90f65036e06d91652129202e2c8871d11ae202a597c2170491216e42d8bee952334541244a2b94820bd451549ff820604e218dc9ff063529fe5448a7f05e62a3a4ffcb2f06560c94548431b941a27fc50042b985720c6a6abd16b0032395215ec253057a0c726a7c87f0915325e4468c969a9722dc87d4455a2021154886843681d711b40758ba4855b127425182ac90fb21f423a4d498ebe04948d1813c917322e437e4d399182223437e4d35874e3fda5e0cbc10df9098638e82609a67348c6e382191e411b4e38b86d2919b23345784d2d8bb615ea691c20f044608846eb4d15841e327a58bcf3b041e3df2103c439040d2b8e1948ae296032c0424e84a1162d343650c832b163d0be619282f899ff1a7c87d4cfb8dda1b4a466c8cd163108ce67d82331ea6089c7024233845208cc6e44cfb9f963ce41158dea99c3338479c8f23043a3d4a670cce1045208447c34adf821a040c014494f929e2bd41788ade90cf09244334b01960a128c5804ce19ef608547e54aaf82a612e20aec1a502b9280e5578a0299bb109c41b44d189a2133c50645d98bb2128c24b8b7b05e22ee2669c03f1c79301601e8e2694a704a460249fd941627f41798a008987130c5294cc78a5614dc3244b6996d21e9a659c6f3107d0386440802901c204e2341c71d04c2471c2fb86830bab175439a435786ae0c2c43182ce950f2a1c55082f3158d21f643e84708c27184c165430f81220c3a656c297232e1f42653d067194706a40cd890f02712bae2758aea833f0b3c0cf834884bf008412f4c9b89061bf264cc3ff00f5325e2de8544980b10642444b69808e04ea385c70b0e0230123c3c5570ab61e1c7bb48cb8aba1b04465432186421a8c5b44c9196863c6a63fc23718f715dc4474c6f912622c42384c67850a08da631c6f30dca1a1262fc6a30d4e233a62cc575227d315637b81ab0919313e351832098973f646fc83a91fc511ce897847298931c5c2fb4c418cbe082a61ed08722f130ae45890de8c9f1c7432746c980a20e82361c6c30d910e461c884228efb066c487877c93730d6c145828d00c22f923a6c061041119ce00c874c875f0ebc4dc83b50ce53096020888a984309dc183835b0dfa0a3c333857f041130262ed8277060e0d6c38e88b30df92f964338208875f3a0c74483af1b592f86228843688ab10dc22a91008e9b003c3a64bc199f619a42a24b799102331a5bacae11eb20eac7ae4ae187622b824d3c9bf13be0bcc4d34b698d4e1512364c6c90df92d7e27c83e696b319dc7374b4388961134223903295b32b6477d8dc107523c1256ccad9076a0e9c6de4ad99b760ebc77a46678cd6199c2a24ad591822b4e0a984bc8717158431f838a94b314f415f45b78b6e1bf2523c735059d281679d8f45074e3cf2480c1c3120126ce45c86d293530a3c4c8c19b0352243c09a497d9b5239941d48e66928b0234063487b90f619f433d901c9287070c0c049239cce0ebc73748fb8dd21bec2fb48eb91d640241d5900291d70e941d8900c91cb0e9c7f145cb821223ea2b5c56b0b96400a43dcfcd0cee3f2a1bec64d0dd60df23a8c08701651d3e2998717101217da3a6c01b11791cde85b8264830b068c0cd81848c4f022431391828e63017c8bb8f268d63224c30782d08d5f01ec064918e818701ec14b80c28c4f0224423817500ca21ba2e5d00d076a37fa2e3c1c310210af615e85448a530ae4165451f98ba445c390859e8a2722ec0d8441181ca00a2117c1430d22462a03dc22f00f616741ef92a9080903ee1ab82b7116a00a2049c881211d01ee0498403019203ec03d812f161501ee04985f30806)) (q (ReplayFast.packedGroup 6 0x7ec37988ae949b0a744d84a3b8dc62eaa516c1bd15a1199e5168a4d05e628ea0fcc1230cce07e24d5c6e31355054615f815104153a767fd86771fed12c622d84b085eb0bdc17a89a4886710cc7b584351d71397e15292769c6b01743cd457ba0a61b5c2bd4d099a12487456242038506080a5d3c1f3174d387e0f9889c9bcb22741054dd581ce24f269cd0070b823d42308c611090d33de2f384a302f1326e126828897f720f460a446b88d62fec215411d823a49a241ed0b310790e766f280c1018a0e7241ec83d22ee14ac6ea48bf917e46525fdd24f08e901ae035802897df495c6da849f1cad13462688a02851321cc1444ba7850a2272591cac7157e134c5054aa9907a08c2258c8b1096103b60f4824903b60a0c0f9824d01d928de8bc9073182923e651b831b1a120a8c591483da16645dc41e8ba7051106060d1819b03011c3e439828c8af708c4101857b00c20fea382c7090e0a1c3c60340bf817e23e22c1c0e911ed0ab6372858282ef0ab4250849317f505c60bb8171036112c693784b1193622c4871476b9c06401c1da9014885f10bc3b54a0394062aa25e0c6e317810ae667b878b05711dae3b59033086240fa52aca55099229425e0c6eb0de62f022b4c4231f1a15a25d5c6eb0de61bdc5e0485b855a216a517cf511d52058471f432d865a322a515c5ad05c512fe46084be944f1c746b949fd945627f2285c50b144d281e26a8a06945728ac17b82f1145d2dc633d867d1d392bb65d68b7105e62fba56dc0cb1f05172e7438972814b02942e54207846e081a56bc299129129c653889649593221c36749b38e2e26ca4f0cacd05e62b222e5c3430b9501ae440806a814b042405240ab95b62c141798aec814b02ac052888121cd240e046890293b3171484e8066815b004c56b40a7815a029c44049538cc21a222a0ca3b175613345d9453192a6276426689e08a2f150428b8530936702ec4d94c8381761a0a5bdc65f1c3d288632f8e348c27184c748477b8b5e0b8a391c96712920cac4ba45419fae15046f644c58072320a23ec4d30989081e23e8b83238e28840f482492186081c23e91c71952288455a87af0f65081e39181cb0ef6081a55ac9112329288623e91c7195204ec5f291d5107e419c510811114ea188c250849321922ad45bd8bb8944311f451046318c6219042a242a792ce0a9c4b74b7b8a160bc417b849316f528865108fd7076e37b2510c3b1076637da23ec40308f90b8e2aa82e3210915a6458842288fb096409d8be51b2234e42bb847d0ad208142f990bb1562397a261c55f221111f609d81110fc204ec0888103021a34e48ea82591d7e157426186231d8211f2311ca211779130e29782590986188c760c5db165d188e096862314e9130e5de9053098619e41118dec9d7f442469c4e9782221f8269cc13b022202ec74b82610b2e34e41168aa69d5b094c9424c4f989e09a418e48f1910223c274bc13b022208b45de4e95820604345f280bb04b215741638ea5110223c42d14e918596482c1694e5f8e3a02ec20486851112235c72f82049a6b130c69a8dec9d130ffc1cd4e87953e0a6453d4e83815e013272fc24f1a8118a68cb862893ab176c46a447d82222ef45108f85055a2ea423e82f709262fba3f0c55f23d511f63f08bfa82f311f40bc437b9fd619dc7f7425986f609641b58f2a929f253c4ea437b8806096217ec2fd06f6078a2eac5910baa318a71dc5b90d55081e2128206873745dc1cd4d33821204ea12ccd3323de0962705c3b71c15096679583ff1c76471c6548be504b227c48ea91770875393e0e487a688f711a423d4e3b9a6647bc71d8f2a9b4f15d41fd4ab183b6369a553caa71562124c5544aa7892e12745534e3b9a66165c2c88d3904b238ea2b4c71d0ad136460ce81ab027934e605d871d0276049485586611b220b640ce86091a72478271dca69092e299271ac6eb0cba2d9a699c259189729a42518a6c908f076c023808923fe22044234be5833641d23cbd02b12e509663d7879723de3cac09d822d0aee360409e819b0f2e1c7412c90bb040a15a6889866307b70b143424259800a1e5c699813b045a15dc6c0813d0386066c1ed85970e3a15a40ec91ef17ca2374007806908121a1444488d721b216a412c834902221ab482d86790442312c892897c9a6704ec11685690f2e001438e81d917ca237400d84090d0a222446b90d904b223dc1654be58e3a41845f29113058a1022691cc630aba2c1a510c50b093a12845108bbe8f2f04ec0888b0087b71e5c1ed90bb225508b66998d23045938ce5e38ed7089a3f6a717c8790a8938b633382ee873704bc1cd922b0afa0bba70fc661074135062bb8d409a2311c423a84e51a2137be33382ea9b4f2e5c39a4c919eca43625e3c44908963b925cbc5b50b72218a5c5c0e9057d18a652d848c8c47438c00f45218c5214843114b5996b239ca4d1c9a31e91130e1d983a51bdd04b67c2820304620814096913e837337d43598df8832b1d5c26784c282f305e45c58329178d046e6d38195088e046a0cacda7032a06e25a1cc9116850c9e5cb832717660ca45c04e1d82c203f25cbc32706560c945cb4433886611347584b7f868a2dfa3f4c53521da1fa26edcddb1ec138462198e869bb710cc7ad4a41889610c4776417988fa29020b9c17902e6) (ReplayFast.packedGroup 6 0x9240f48047040e24e45c38c55080604440bb45c5841a17a40ae809907c207ac0be813f02321dc440a83e307ae17046d090950b8a35e43598d6c8a3717dc312415d9b22011c0ae8b8718aa1c2c28d8111154d146e374819d0e950576106809922da07ac0be8dcf049207a411c8c2d07c60674374851b07ae057468391e1080a468c70d885a9a0f1bec0d786f702ba0fec8f090cb2529333e6678266985700e46cc4429817621ac3d340c797ca023406341498212070c21483e3029110a60e18022826f10a421190f1183a04da4f6c9c513d92f0629986391a950df6717837c921b066c0d4890c9483290421a9004926b2f0424346f5833606a409c45599d36128c464443d8b4a4424103427f8ab200c411381e282f7155437a87ea81933f2479b80c91ef224d47dd820f0b8205ec1ea84431f8905ee79b80c91ef224d47dd87eb0ee220543b687c1041e170413f8fc71f8248ec21e83e31f8a114435c84d509923b4c7da921502f63e5c134818c887b3cdc0648f790fd61dc440a855b1f8242543ba87430eda1f043bc820f1cc210f42938c6b053a37a41f48ca123463efa49ac0c91ef23cdc10783e107a60f7c7308fc91f823f141d4d2370aaa16b403f8a610eda31fc3e091a484ff03247bc8f37041e09fc7dd83e107a63f247308fc10bda24d213fc58501920ed41d38de91f7e08e414b40c981923f1c13f85ed1f9109fe7e483a907a63f042d68f3701923f1c112872b04fd0ea679b80c91f8e08942a78fbb02321dc440a9095074e3f046ad8fbe84ff0f8473040c99e6e3c047308037019237a4111827f0e860ea47dd8f011cc203246f480cb1e6e0f4c77b43a99e0239840648de901963cdc11181190eea1d0c21e83a91f7e01a4503443d9cc23bdc79b40c99e02398479b8d07046a032442c805d0fa23be47dd855b1e1649043ba87bd00ee307494c80430bb617d47e4836f210e10b4615843c9e173cdc1108fae9e033c2c7808fbf00d215dc1d082cb210e2fec044826921ca42247694f0187523c02785cde91e0f08d41b84f0380ba01da780c3e11f753be688987d09def24ec7e049e193c23a6a776c16114c11dbe91b872b0ede148c90c471b8e361c5c7954edd850609b2717c5330e2a16542cd8ac88d8b09b42fc8b968c5718ac46743698dc60da235fc6c50d7e224c7174ebf916e2e0a67ccc050705337e1fe83d08f731ee41c14a61806e337c92047258e4a447247fc48d09121b8c37584bd11fd29765308a5c942f10b450b4a19a29619f47ba4a17a1be10ba50ac23f04b12846508844b19f128467ad84351d55283e00291d3047527e64128e1a831b0634508849d142a27e42018a1693f30634508849d142a3afc1b58a0e929708d48c7418d9296063450789f9054a285a4fcc9f91432100c76e49f9831a27e42ce91b8831b0634251925d14293b762518a1490eb07c443a81270efa21ce03a8872980b35c46024d3f8ab2156c7ed4cfb83d617040be4a0384d23a423a7c6e519f508f68f9823c89a3134450142a7854e320c4b942a79dda3b744b48d3f12d604948e3919b12da432c2039195080625bc8ea8967052e46844a484c7022a0a9c3a789749ddb471c69f896b232a0494338840312de02ec8ea8797226e20fc7c282b100d244746568965001a1c5c1208949055e25d276ec403093e25ba69fc403092e25ba3a7c3230e9d281e2ba8d3e91bf41cc2458a07182912c62fa85f30961159e26e841511be146c37585669c3301cc8614e11849234643c98d0690b71674201817782ee216a6e8c4fd0311373e21685c0983b004c00d8076818f01640634bf787660e9470c49f99b9e27e23c8cc1d17ee3a3233bc6771c223742290c6b30a421e448324e9389fa1b522dcc5b904c538461d68f6295c73a4c579446f88de0f7c238460d95c62bda241c4830afa18343374ddb84422dd24ffc11f13fd31fe2aa9123246d09ae163827484a30cc4128826a97ef3074708495b92b6376a077d1cb01de386a497c3b3076237420d3d02f0bda40c2048c091034e16e44974b7798fe08fa3c3cbb316ee0bcc5fb461b8c360b4a09fc787027d3b4616183209b9b03a418988f69b9713941e683e6961b372c1db8f5c94b329fc54389fd055e26ea412cd05249619a4865423da2f208f2310c30b14b220922a5c54b0c4119de1db83ab1b99188633b862094c329847b682111f21284e5098b0c95cb285458c832915c93b3e01084191a9d34ee0028d3b04753b36756898a9d87001411d835b0df93ab67988b1a9bb342ec3a6828a8c3f395c08e861f1b69184651d86111bb12f4e28085050a0e2f4a560c4e52095281e379828c89a313445038ac09afb0a5459f48ed8bb623b247ac8db116623d2079c0f3032e04e20a6c021029a099a67cc4311d610ab637182ac92ab13244aa420184022252656cca32175313e6be8104928b0a0c4a24be19b723bc41158ea896f3469c169428194760a0252ac6a3189d274e05d8cac8407018410147058a221c124a9c71f12a522663538eac84c314ec1304411817622620eec1dd0821150e2a18b78834b06945f048cb8d8e232a117c4cd045d03ee0ee80fa8c0b157430249bb93a626ea0caccf9032a2952586cb19161a133450a48bba31e08ea0c3c8bb030d3afe152894a92b711244ad4bab930e2c541528af095a307c409748af821e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37fa17fc53d101633ca13cc50d13a618920a6c14d1dce0f8413c8ef11d5205347738ef31c560d6c6dc807b01860fa413a820d046a1abc91b8ebd0eda1dfc3e08d0318d60bfa1adcea9044605347738945029a3b9c7798ea907520f4c77542799de617b42c2835b17c23aa477984c91dd616b413c872b1c5513260a683d31dcd0d6e754814d1dce3bcc1f083d307be38ac7758eef0752083410a8e351d7909e60a683e11dcd053675482791de205341d98db91de617b411283a702323ba43b8858101b620544308eea84f30ecc6dc814d046a0a5c13c414d829a0ec4778414d829a09e61d28ee8829b0ecc6dc8ebd1daa085c75487eb0eda1de41ad8ef3252a15d48d1812f07d2132413c8ec924ca147c0a682e511fa05ec77544c9a4ca0ecc6dc91a307d215d476a851f076636e414b814d141e27820a6cea90fd61dc440a87750f7a1db43e0803f076636e4779826d04ea3a94796814d0b5216ec775923b10460eec2648946829b14cc2a282670d4605321adcebd04ee463c65091a31dd10d66103862486ab33fc39b42ff9d9223f4775413580e604d2124cd4912a506be0f982888357058407c419d80f605f61e983fa82bb05740d586e9033a1bdc124813d02fa030c8fa81ae84930d6c1aa82490c4a23ec8f2815c8493057437886e906b20d6c8f28424835f057412481e9035e0bfc11b417d849207a437d86e906b60d5411c851a82bb05f42fc815d04e917e61ad83550ec208ec507870a82fb05f42fc470b880615620f5c07300ea00a20e7c55b0072078c3b888150eda1dfc62a8cd882fb07ac64882c705821c2c0be8cc3193a073c65f4c91858e0b040f5824906b20d6c1aa870b02fa330c64e8cb5193e00e416b898f0bd2112465f8cf507aa32ba385c2c70e160b040f582490fd617043b9879d089212847084c7f998e036a0aec15d0bf13156849829d246931062bb8c90985b21e43444c059476353a138c24104e12dae153897095d3204c9044aa7a02a411435a90428a4315442904a2d87ce0ffc1e849eb93d64a8c2518e8693d70a5492a8b3e93672d045508295139525e62e989d514e925765c388ea928f0f8c777494587be3bba265c53112ba132c4f549119366166435f89108f1b328c14742098a6e2a14104474d8c721e32346c68d0e9921862a9909483f321840fc486f80263b3a42ec15d10dd1e3e0ae885c8e331c643c7493986fe301248bc2851aad0186030894486af06fc516415180320542188c31106ad24462998ac890ab076c48b482989e61b523c7c69d16d51e361a2837c8e9b198c44f474b8e3e1a246228c408da319ec35d457d89a60db691c82af0ffe09043ad836d04dd12ae04c87488917072c8c343c190aa25e217fc55f193201ec1e984ce830f14cc0e181868553122c244857d073d098e68d91b920b506b60d68c6a848b10b46eb421395be0b4a0ebd0cf15de16f20b6c2cf1aba44ba04ec09d1dfe0ecc1d886d081b70fcc925409d9d720f4c78883df1e363c7c1f08e39013a251c0b6409d81b609146e1855f013a083410985ff1d89036e49c88291d723c7c06d92370eda1f0478e854f078105b603f923703ae05b206dc0db1b863ae478e820d042a38d476241d78b5a29842668c7e835b153c3e787c10eee204c0f2858b2129036e49c8f1d1e3e17b42a480cb005a036c414409d8e96370c3a68e39019600b478f85e91d72088c4a38b530eda1dd43b8878f0e861e341548277095633640d6809d0a4a16a4765807904ce098c17f8d6903ae03223a6ceb90e96370c11189470062078c3b888151e3e17a484a83d71e211d2e75c82451e3a1d3402e8ec5042a017c784874b0bd2244478f474d8e9a3c243a58f1f008a01dc1068eb90bd22446488872b12730f8471c49119e3e16b4414c3d31e21001e409881b0f821ddc00381e48e9b0a5c488824504711d2e77f8245074e3c72376c277146d1b466e182451e3917863398076848b091477f83e100f6030c1e98e391e3e0fa41068f1118d63ae494087ce848b178475c8235041a091403983a51e12468c94a83f91e4e049437c909124ae12742e043b987aa1b5a122cc99048a08d42f08efe848b3c7c64c8eff0bd23b141228f1102f63ae2122c5f50be63c7c64c8eff0da23c2476283b90aa63ae442b856f00ae083c01f824504ee09e476585bb1aba099a1dcc56f00ae17a464a820d0b26166475c8ee5023205ec3b68f110ef20ee469382d71d96032430790f68da33c7c2f4829708fe3ae411a8f1102f63b122f0c297074a3c221e0c5ad00fe298463f83c107be133478d4425847210943c445c583120632176c1a905da1d322d7c6ed07f5133e2f08da70b3d0146014805110fe488447f412b82560ba222dd28d17d9091e38e868482ff28fc72f895082bb0674374874b02ba24e40bf85c503561bdc1ad8355048e122c22d8bee848f495c93384991b6905fe04c83e102fa05fc0f585c502ba09241ac835b06aa133c12385af089e032468c82d7131d16be04c83e102fa2a9c2e081ea848f20a412483e103d61fac3b6877f007e2a9c04c817f02ba364c6808cf104f236342d78d13048e0b5c0048ae8899f05742678d9301320f8455381eb089233ea267c35506b617141f081eb154e02640be86e902ba1bc43689257023a133c2e04aa7841a17141ad83550c4917162e283e102ba) (ReplayFast.packedGroup 6 0x1fc283850323a227aa3efca551a8e0f4c6bb87df0abe366c9388cc08fbf01fc52a8d4701aa141c28183bd0f9a1f7c3fa920f1b0a16c464989eb07be363a52ac0d50aae11241d887331b3635dc1d28d6308fe0ecc6184a4187a635ba51ac3d51a7928a667580831a6127ae281850123f51f1e03f920720da246a399d2070f8e48f21ddc71f05b10e563998a9b052a2cea06ac0d51b4506b60168ada81ab331406a81ad076635320d6c1ad07c231a20d6c0d507a6149c6bd40d598660e546348507035a367c1dd8d4d13d60f546bd8c6b01aa1f3a4f5c3bb1a9a0e541f3847f074a359a1ddc39518d20f4c1ef80c31af6365410683a8835b0e5463481ad1a9a0f7c1e98d951af60ea410682151c6a339a0d6c39518d200dc28383bb1b2a0f540d68d7a87770e5463483bb0eea1ef4221836e877749141cac39507c235321cac39507ae35ea1cac0410a0e140c28285ad07761f3c3e487770f8604641068b870a2a359c027805d072a15bc67348ada16e33cc29992910aba22b435f4865a19646540e5871f10ca4aa20b8cef507563bea049c0bb001e006409081710125144e05d807500e6144a4f0c9e107622fda4f0c9e1075a0eac70949e19c164082117c1b5045d251e53a859d1cad0f064a391ef078229d24d7c50d0cba091a4cac04116d1263646790ce8783251c4c683c1169126364a391ef1aa22652278c4d309e1251e5a5894709462d1a4a3c36b0806395a4a2c33b05a524d6321863310cd24462aa8a28920f1a641644903800a0a3411d486d90da26bc04e49019e7e3d042548f4291ff15542a88f4882bb057461648fd82ba2e2a028c15d00a110a60ae8428811f057404748f782ba240a35fc15d0d7d23c60ae8c2491bb057447f48cb82ba24d2258c15d096122d60ae8dcc8ad305742b4489382ba2dda447c15d189d05c60ae81708b0705742c1488b82ba2ac2441c15d172d05ce0ae81728b6f05742db40eb82ba03aa358c15d0d6103860ae80e08d870574361487982ba232a439c15d18dd1b260ae86c890d7057463d45c782ba171a432c15d120d10e60ae84388c0b0574302486382ba23722bcc15d0af121760ae890090a3057447b481182ba22d23b5c15d11251d5e0ae888e8dfb057444546c582ba2042341c15d1105183e0ae88788ae30574307456b82ba21aa247c15d10a10d660ae88648637057443142ad82ba1bf20d8c15d0361080e8cd8415146903a602f8514814f057414288dc804f029c13488fd004e011c0ed8089019e2b7c10182ad0496123c8e2916d06b21ebc18d80e921920e742b5448fa38a01748b68359038e0c6c4ae42ad8406009c0ed8089019e2b7c0538269238a0ab402f805d22da0d640e383590c4a23ac6f182a708060d7c4f5435999e64a42156c047058a331c44091c522da0d641028b211eca4a448e386248407009c0ed8089019e2b7c5b282c5014e01cc11f8237252207cc66d90c314a9033e01380cf040608fc03982ac840705740ed8b970c5e233a067c15d004e011c04481db019e2e5c340855d0cfe040c40587350bfe15c43c68091085221cc0cd88f0819f029c1018269238a076c06742ad8112076c56f420391fa009c053826904960b1488982ad038e1ebc101805d02662172156d1c506360f8c33892a909a240547a890170a9e47f2013c0270275033e3418624804f029c13482c903b6022402088810272009c053819b019e094c18a82b702ba010404481db00523cb402e863d0e6a22cc61686810559033e3058041004e02240ed80cf00520afc02e8d2e819f009c0538c1d0036182c13480890c7a0acc4338cdb199e1b1411c402791fa029c13491c50112076c6638b6516f20b242b0855d019e072c0578027091e0834039802901a20adc15980f102ee432c8e38cf7029a29042328f391eaa3d4c2f68dc4891f033c05388fd198e2d941348b790ac215740e58089015e009c1648bbd038e43b402e82e71129009e13491c5047e1ebc0748cdb004e08141ac40e989a209a4125831b07c61daa067c0a704d22de42ae8b65015e057429782c90112076c44080cf01f6123c488802901d203143ab4911803619cc02e8cb3057d03ee0ae80fa91fb02c4053475782ba068c0308239111506560ca8b130eae2fac2698be6814f076c47e81c3014e042409c48fd811246148ce813a91f70aac30c80f505a122c686f815d1f1a22c2247c15d1206099a1edd1ef02ba0f6c33188fd0e3a23ec4858a851f16048c69780bb05a618e431e888d111232a409d848f1016423c02e8e350a2a16dc3528e5a87b7198c47e871d07b6444a180c15d038622d418048fb91f623f67958f29047523ee88982c30cc6091a45cc3c50dad183614f898c85f3063417c860c8c9b1a7c326457f8bbe362a100c57f0401163e639858e90e70574099886a90c3004401086f08df7004437d414f8842053a278c7ff0eb61ff43cf84f11a511e5631986430a891cde0ae890301c1144e0ae81c30a251bee0108c9a8def057409d807501c11bce0e587d88de3387c46a46e99ede07c43798237051e049c43946af89a61e522fcd1c70bf11a8e0138c1115bd17e60ae8717117217da278cb6d22850c4e0ae859301761c5c278891081f70c4c42880fa8a3f221c2de451b8892112c04e430183860c02264ced106910d6e1ad83ad074a37f21add0030766)) (q (ReplayFast.packedGroup 6 0x138c94b8445095e4aa463f90c8895f03d4101827f00660b1c200882109c6033494b844507aa472a222c0330c321b6c2838193031e1b642828bc914862f5c06d8b8c8803141c2818cdf04e62be213fc4011ab6140c280850704fe2f641e68921005a0dfc2028adf00be081a200c21904fe140410185071796141c280875f09422f7213fc03304fe0f148f0427f87e6386c10c420387aa00cc230820304fe10041f98e1a88030f540198461040609fc2028f9b0dc6432a10ec5670dc6087216bc4871356122213fc219045347dc283850507fa2f544e782a51741086628185050a022f4c1e28bf88407080c10c8403078a2f4a101c403017600cc23083d50a0e140c28083ff17b21774101855d118615d446542038a02141c1ff83d50a062f642ee80bb038a28ec5c182028433141c28185050a022fe42008bd081b70ca442240cd858a00ca04fc7c115d101c66408c93150a31b2016c02d07a600b406a80711aee00cc8b68c8107be35bc0b080cd184e032c04f87430eea2d4c65840cd806645b464083df1ade05848f48ccd085a35ac0668cb080e300cc8b680db07be01c464940db8066141c1ef80db085a11744f58d7f23b21f743e58c6b1b1d036e01983df22da47a403887c7186101c65428c6d196e111c4f5402d81b6350c06a8071095e33446a38219183e32946a38b530eda1dd4396873b0059086623f8d2b01461f143bb8ca5041e48da038c44501b6350c1f38577006615746ad80710bfe168c1ff84030cfe18a45e940719ab634ac11a83ad183d00b666880a31a56281c23f804f183e00b4065821900e1036e06d8d46843b1b8410140db81b610b42228d3d01aa00cc2818501043a1fd413f84d91a3a05841638c78843b03543b98ca5246e08a468540db875634ac1db8c1f01aa141c685867d05ae1fbc3f887c10e5e351c2a48c6b1a62356c06d8cd10aca087465d42d7876e307c1d58d2b0b0a111469e80d50066351c13f8d1d095e036c16b86c10d8e15e2257c44507cd0b5e68580330a0e14041f98d5b01b634141cd8cd1198e254c5b782c305ae33f2222c4451a8d113e2ae85f50636183c2d1444595620352209d20720da481213fc5030a02058c35c84da835745b401940d5806609fc61b80d522da311a06ac413187600fc06a81ab18b503561d280d51899104e2218c5b0862315c1d28c4d04fe30dc01984130f9e1ddc6218c3b20ee0464630820d0aba15d425885a081ab110c1d883b318c230343f980d4882709fc61b80330c1212bc22240dd8c060374209427f889e311c1d88c61089e311c01e827f085a0ecc1d28c0d01aa3132227c27f085a00cc22e8c5723b21f743e583d3088b314c9238c6484ff111462387df088a311c01e827f18b6111c22780d5074a3132227c445188e0ecc60640d588fe0352222c27f18b6111c01985050a0247a42b08c0d075a31341e9905b18a6003c63283b7248e31843e6857521b61f8c1ff921f094909fe13f83df188d09fe22583df188e00f40d5c3d501ab314c2a58c648067111401981ab04fe319406a83df07a6316c8e08c52888b00cc0d5827f01aa0f7c2228c5a84ff0f84019c1ab01aa113c0198c471a8e329426b876d04fe342a26bc7c107ae10569238d308067105426b87bb089e00cc3dc87f701aa155c1eb83830f7e1ddc13f87991b1e152c6b7479981aa1e6468b47f781aa32dc3cc8cc08f77135c0d580d5188e351c3fb8d3c889f135c0d580d5089e311c6a38d3d0f761fde8e083d71a611eee22784d714aa34f2227c0d50892113c26b87f71b1e32dc01f854b0f751fde22787f7186233041d88d9b1e0e338c68b82110b811fde06a924d0f320ec43f7803f0f82491c1d28cbd182632c423f8caa889f035426b81ab18b6113c3dc87f3807e30ea3efc3b118c11eee1eb8d6e8f33155c3cc47b981aa155c0d58c6518b61e663dc924c8e33022c0448a288a97358492344d783560f8c1ea8c65188e314c92387c10f6e10545928c3a882b112406a41ab948206ac06a87df0aa21ccc20a84d707aa320401c855107061efc3bb873307660e946138d5300862e1c658820d0231135e01c855107061eec3fa924d0f7e1ddc8418cb6882b03543ef8a41035600e42a883830f7e1ddc3fd87bb0fea493420a83d5196d105601c855107061efc3bb87fb0e6632c20d5ca410fbe0354590841507a60f7c6b7924d0ff21d540d580d50fbe2904590841507be0f4c6b7924d0fee20b43fa88170d66135c640845f0fc235d443b854a89af10545908a410fbe035426b8d6b241e1f743f9924d07be35ba26bc3d3082b2c8406a87df1a62135c5908d3114821f7c06a85070a0a28d469e86b3249a1fd440b879919d62b6c66f8719078a2f5c20a8bce95b72b6c1e28b478a0e14045e9841517952b6e04a85bb0a061414280912117f2300487f9194946b2c8456d44d79a6e135c51a4b21948203543ef850718d61f3c3bb8b212106329222dd0b308b52c861ef850718d61f343fa924d150a32da589c67b23cd2a162838a8494831f7c06a850714aa2c4c2248a411a792c4e3ef80d508920f7c558cab115b70f546984ab18a0e3294542cc6b190e1f3a051c5070a0a028a520ccb721061db43e08c6b1481295622280d48fbf0354283850314aa351c3ef842d19820f7c6c7845319260f4c3f08d771b3601fc83183bc93d7) (ReplayFast.packedGroup 6 0x351a028c02d008e00cc09981cb0176014401480e722da022a028c03322da059c03480330116081c304846121c60e64202400b80c602ec0168047010e059c01980d50356329404583d701b6182423090e323c2039c0a98d310f82351c02880291026155483283990015022e0ba8032810f00b401980850116021c36282c519da063c1f287191a6e037467e418f8a0e140c282850109722f441fe8bf882eb34dc1628cfd01ba036a0b3c0a3005a041e1f08d2a80c700b401981070c12059c23090e300c6072c0a981251021054e0168047006611840e5860921c602ec0738029215610a402f80ee80c700b401991e100c60b140a9819702ea04cc0e482c7252e00b428080d507ae434c2f383b31835018e01680330176039c8f080470146021405f8029168e018c22183e31ab1054e016803308c2182487180bb23c2011c051818f02a612cc855805f195635642218ce4831f00cc23086090d8a438a0b3c18f014631f4083802d0a020ec4647857508fe468c94a8f071e2631b4640918f0df231c484892570bd205ec6494107820e3214218819302ce0ec46474167814631f423f8c6d190200fc0b34193820e063e1d98c0e82b315745ce410782b20ecc083818f032600fc01683d7184e152c6184193817600b4023878f014600b428385030a0a0f5c59287b70f821f6c206800901a20ef4014805f1aa5063e01680a31aaa30a402f81658f1e058e05d8ade82b30ec465e815902bf0ecc6094159814632ac016804700be468c3c780bb02660fe40704107805a10c422183e31afd028e1d280a3019a0eac6a140a3819a00b41d280db0f921f0c0518cd1075a3c1c60f40db805a0f5c20a8d4681ab0f8c01640cd87c200b2038c3e118f100b606a83d500e247dc016850707fa100c06680db043a2e7c4e682a51799036e038840304510336038840307fa47dc283850317462f6c15289d0805b0334016844b0886322206ac15900e2137c03880cd0a0e140c28283fd0df22f42038c0cd005a035401985070a06140406d807114a2041c1c0842d02c605941f684ff0d5a063c0af8c811872324a0c7c5071a4a30e468f416582b2058e01681070896041c03885030a0200b41ea80cd06fe036c528816318ea141c5ec83c707e627a41ff8bfd05462adc216893f006631f464483a7032a323c3158878820f140c280807101b629442838bd9019a00b406a83ff13d22ff415185c1020e05940b08c6c820f041c0c741658a061404283807117b20fcc01683d5074a3562083c5030a02036c0388a5101aa057c0b08be7005a0dfc01986190db61b640838b5f02ca300487c881e82cb140c28080710a0e2f6406a802d00721b7436c83ff13d22ff415185f10b82052e2a58cb0820f0ec4016407181aa00cc30c86db0a0e064c36c850102ca13041ea84e509d2052c32b810700e22f2c5f8818f17220ffc0af89db0d7620ec3cf83090482116a083c14b02ca13941ea80db01aa00b401c85011492041c209843f1ad5052e0b284e507aa036c01685010432052c52442198066059427484e507aa130406a802d0072186436e86db0db214040388b4717e20ffc4ed8bed054617040c7815f0d76210440e8cb10a961ccc2a685f0831f033406a802d007232040b3c54b192501c60b283d5019a0354038844b005905960b385e901b6033401680d50a0e140c282850107fe29140b28219031e0dbc26287b70a4a1f6c2058c8502c235fa0c7c2190a0e140406d816707fe29140b180cd005a0dfc01986190db6064c0c786d918ea09fc5ef884509aa10fc6bf427f8a0e14041a28afa843300b41bf81670a0e0ffc28080db148a2bec0b180cd168e31d410c834517bd0866283850101b629140b1802d0066186436d8193031e1b64225884482c7033406a815f02c632220b2c0cd02ca03520b3c159078a10120b2cc9302c2363a0acc02d06fe0f9a06dc159005a140c28080db07aa13ac27d8be70297112c083c0cd01aa00b401c84131901036e06d80bb07fe0334016837f0066140c280922907ce0fd41f983c504320f1c5fe89e905462adc2468a3b0aba144c4f040db8a0614042838bd915d6033601982c7019a00b41bf83e70066100423d8609088a438c06d80bb020e0b1494b816704ea0632083c0e70296041a06dc48b02ca0334016837f0a0e14045ef83e70a0211140b285071796100407a80330c321b6c0c9818f0db213ac5228167108a0c8c13f400b8a02141c5e580330c12186436d8193031e1b640a5800b148a036c5c7448b88020334016837f09d20f9a083c5c7020e02fa23dc0cd005a0dfc1f38401019a195c222816501aa00b401c850109d6059c5248413005a03342188d6a82cf100427484c102ca03d401986190db6064c0c786d90a0211ec0b387590eba1e7c42186bb17320c24120826f163111ee0b2840109d6140427485e71b122b92222c0cd08f600ca200c11102ca140c2808be702ca1404281850517f200cc8f08d9709422ffa06ed05f01b9059601985070a0614140e583fd02ca47845e881251c36432c3348f9c84ff0b1494b4165806603340b283fd039609fc30490e3024a080c2708cc7027a492c277427f806603340b283fd01ea137c32b816f18ee12dc22286eb21950596233846102ca122a101c66110c9033613f83fd04fe080c1ea80cd01ea00cc16384011042))) (q (q (ReplayFast.packedGroup 6 0x41a2069c10b011642dc0698f2b001a1d8415890610876212c83480bd03050ac6085808b216e3cac0068761000a003c00c801b0e1e09940c1c33506a9034e002800d0e361d840c181fd0176042c04590b700a233cc2618259183a178446c8043048a260406984f908d5060e085808b216e10ec0d18f2b0ec200341c9906882170034795871b1ae5022e006871b1e561d8405d80050bee22dc043825910721e32006cf2b0ec202ec002800d0e3a022c4c0810b030616441ed82591bb20a5c3398c1d111e222c3af887322bd060e7958a270019042e002876104b219cc3cd408b9e56022c24e83948117060c24e8af0801b3cac04587d701162bd424f800c811700340858a6d0116060e2018f2a82170c7c250800c8117127c045400d873e060c00682f7063d00361cf89810216048c08892a1011600143b0810f017629bc158800d03190ac644b889b12be04440028f2b0bd2454c52f82b106ee1b8c37583690bed060e085839f13023cac1c08a6d14de060c1cc818c830729bc1dc818314c90ee6091917b20e6465c1dc8a668703042c091839f13020c7c1c0829f0936260c8bd9073232e26141dcc407052e04548d0818c82170e7c08583b9063e0a7c24d89828773042c536849b14c9060e0b784990115042e4a7839f13023cac085818d03060e6453741839e56060c1ca410b8216070c9284183882e1d8400283810d5e063408581c31a4220d414b86730876386c52985150346060a1cfcf2b0fae128c57a43998d5e0e56201808a8703183457b431f93160a7c57a425d8a7a06840d4887f11fa097418f4373817618d4323888c86d3019422782ce801745c4005434798be433a189c11110f90c260cb8852850302ec1408575117d07061ca81c112dd0c1e18384350896383a183cdbb086236fa177c5ad06e6078c48892530ed90b361dc840484c302ec09290ab219604e402f885711a5094e4eb826e8237094c08d8a2684a7046c1f0806504a6098483381a3033623c4103426180ca0dc412c425382360194953411b87c60f84166871d017602bc0548261190601942f9825300a2222c33f844f0ed61a9466482ef0c7e014c211806504da0b1c1618c41040e307408d897885df098420882df1bb1094e64183d70e3a1a142cb80bb0cba235c3318a2104a6280a16fc1fb1b610b361ff917707c2081c8d18ca922c6081a12ac25507660ec47114255a06a0edc70a4227925e2c3210cc8631551078602c83fa80cb100c032807500e608d40f091d50b32164c2ce80bb22620ffc1cf88bf044e294c46a8029043208a60548254844f2c0420882290782089c2518bad0532276a032c13b00ca08da114c4a1093a27ba0f0c59d02ee3e642ce817723aa02ec11a8b0b020e1bec0f09066820f08a424b84a3020e279c14c8b5084ff010c4848c0500be234a13cc1330e6d08a6114849b13dd08a608389e305322d32113c2df13bd08668ea8558842f120439e9204836335a442841ab81e20c0a0c9c8c10976107c1e7418f8e1e224a0c2c1cb12290196088806482eb10e443f81dd005206c484380e70eae0314154406590b60ffc8bb859d046a44c42c980bb02ea0f8c1eb81850036019486188dc830b011c8cb820b245e375401441758fc208d42cc8593041a02ec2f485f50be60ffc8bb92110cf2155461a81e30ee220542e185a90c2215120b3c02704d9057e72f928282a7057c09d81530aba14cc404816722ce1afc2b986eb0c8a1c5c3588367178222b4039807505921e340148ea507aa2d9c12e885122de072c56788c9093e3a6a0b3c15f0276202438b883f055a0c4c60e890682a720241b48153062630720afc15f06d243ec67f883f0c25057e0818111021a04245e088090a66157431982c5220a057c37591670ae619bc092816720b6081c039813315be023c47b8b6682cf0444456415f8e2e1a2c15683130d3a416c103813310ae055c2144153859a0da487d883f0d31052e743829f1af9041e5da84a3177103762ae860f0b41020e289927c80e309dc18388908047020c0388633068e042416484fd0212070c1a3916721e6061401190f5102223f4020889500ba0bba041c3470105036e87a90f3030a144a005c00b0ec503560058768819b1b1c36082ac81470774442408b930e0a7c53440879d7e2222041c1091ba101c61a38e9280c745641ec40518aba1dac2a240338aea24dc947402d987a2fea005c00b005a057c031400b801601440168c1900e2020c617857500661574031844b06fe141c28185050a02088486091cf0e72119460b876d0eea30a40048de70f821f942d484a5078619c461381591ab6081a041c3b100c500b601683d70106002c031844b007a0ec46ba854b1b35020e016804100e2017c0058b87041a018c22585c100e2002c031844b007a3304503814a80e3028c6878051184600b403183b11abe3c1c66a80bb0082002c2258217010601cc655855b0fd647e43b680d10f8200a4462808900e1020e0518d0f00a2308c01680630762357c7838cd5042e00cc2ae800b01ea141c28085150242016409c81cb03922a8c1ff827880e333bc0418d5280c7028c0168107001600b40668051183e01045c380db0f9e1ddc652820d239d0146036800b01ea04ea005c02d00c601c4031802d0016014409981ab0e32329460f8d0b0f9e00c4113877719ae) (ReplayFast.packedGroup 6 0x405c80790191ea21dbc04d858705dd08468f4804523c604241f0887b0d0e0b2c1ef86d5055604cc07a86fd1c6a33845058973155a2b1c0da84d5105629b41868a8e80cf084413a8005046a01940338c8b0f1a08ea033c275042208d47288e3f00ca083420984151cfe15cc2ba80671cee0de43b690bd0ef208ec13b8ca0882700147318e8105a60b2c33d804301ca262c46a8eac8423030c73a8211029a010c5c383a51ced084604580f505a6157410883d9109d084607a82c905a6182c2ae80c31cea307471f8e630a661f4415f8e5104221ce473c8309074a104c44c8e77090a31642a244158aba0c4a209c3a507620ecc73b8e7d252a36aa15ec2bd094623320f0c05f03c110460088994881b10141e483fa82fb02fc0be440b96022c2c088925084c30494130848c88030cfc37a43ed846a0f621f2c55d14e50a262ba831283b3023c082417586ae196c51e40c7983a0a22050c1d900ba1e6c11a80a10a5600bc8b6868707be01141f08385026204cc063826f16022bfc1fe91772395031e0ec88f70e6e068c14180c707fa05d40bb40a1805e45b43cd820d07be01141f0905b0b620f4c2168aaf01420f94447826e87cb1a1c1f683e514363fb47fc8ff309522c421f2d23707ca0dec8ee8fea87db28644808b1087cb16b41d4872b0bda3fda1ecc05d0bfe043c89543cf8aaa3f621e1c57706250ef645c8404877301c4146439f9b8a2ebc5f982f715561ba41ccd28913b90e562df87d32405087626e821c872714d429683128703109c1bbc12f225d0da63868707180d0d5613a808a862b30540538bfa85eb14c426584d512a9037e3cb82f501bd0c4e2d180650b3d0bc61f0827485670acc16742b1841a022a132c04104e9043e2fa80650bb6099408780430bc1043e10b806504ca3a545f290670aee360409e81cb098609648ea810f07fe45dc4008103021a3b043118d3484cb043c1678065042e176c2ae91090dea0a3a087c0650bb615c4087826504b22f9409d9135241509963e88ca6821f176c2b88065042e02ec08782b110ae030c2f08515024642dc60e80430272066c0e58805217635941738051055a0c5413289f70d560bc44bf831285e32ad40bb42b180ca085c2ed80bb216e0ac414782070352157c71642b180ca096410b85db2212130c2ae82b3165e32b41588275008e0b4a158c2690bf5085e29c8591042e198c123888b1959085e29c85970b2201942ed8dd911161024604824f04b21f442f0890d051d0796112854f0b1d03f68af90de81bf25cc4e482f1135902867368e691ce239ac73785ad0952482440987c11282213423b847907d23414733402f814200bc1e991e9085a0f8466683df001a079401d82170aaa03f4479820d247e1db43b887c1102a037c7368e691cd621345a283e900f639ba06fc00d014200bc1ef8ccd07c247a421683d303ca00ec06f82179ce23fb47f98ff901ae085a07ec0a1005e0f7c66683e123d210b41e981e5001a155407e8e6d1cd239ac73384a908f225043b68813247e2d1410680c31cdd03f6050802f07be33341f091e9085a0f4c0f280df801a00d42aa90850eea03f448f80de83cb07947a040a18c320f4c1f0802f001a02847388fed006a0f7c7fc8161240a1d0c3ba87fb1e8d02861ef802f07c200342a880a11cda3fa401a85ad1e864214171876d0bda1f047fb8c6b07d201ea050c2b11cd202843a187750ff63cfa050c161006a114c0508009191a3cfa158c6b30aa2419440c881b0e861ddc3fd8e3d02c200d4902422b806a085e0b0821683cb003406b8f431c7a247479f8035042d00be0178dfb200200341ef8ffb11fe3d240f2820d044a030c7ff402f9e92003401783df1ff608ac7ff83e10abe39cc0b083d31fde48143a2881b200223fc1d49095041a14244d1422b87be3fec006854f045607961e98fef07c23bb4739417b9c6a071a006c2b1001a0f7c76b400d9dc60ac400683e31c510036006817b06aa07946db4355801a0da20bdc00d1dc20ed41aa8db6801b00341d98db6801b0034191855305620ddc10682351d763a9c3f585c107aa1db43ba87711db61f043a1881500fe29840bd8a1d127648ec0da85ef089221c2006c3b31b6e00341068377852e0e9476c400d81320ddc0068ea70a660dfc2e081cf1d8e325c1d28bc70c123b642ae815916ae220c467400d80ca317413a800c86ef0ec47704369876a3b821aac297074e3b62158cedf1d4e0ac4770822506aa0e4c76b43559d4e0ac4770822506aa38a476f8ee307520dda158cee306d236dc75383551c52149c158837787a63b6a1b4c3691db20e0406183768727110c2e0438186d23b641aa8e291dbe3b8c753820d07523b6c1e98377874a3b5a1b4cee31d4e0d547148edf052e11fc10683a91db50d561f08ed71dbe110c1aa8ee11d4e0ac42e08db7041e3c1c75d435587c20ec476b433580ca022a0f2c20d066a3b5c01c8ee31dc23a9c0f283a70ee23b6440a82391ab62d1476d43359dc60f4c1ef8edb1dbe0d54106833486ab3b8c1ef8edf07a63b6c71a81c7066b0ea4753431f9e06071a158c3b31dad034e032844e811700348f7808b1896034c2f48c0b01160a8c2518986830747bc085c4a31635034e00691d5001a47bc6058d9d01170dac006c00501761d84795800d0e36042c04590b701a6014422785770d3e)) (q (ReplayFast.packedGroup 6 0x42c18283db092e0c2c5848661219618fc088816c8617001441e828d0352125c7478b08860b127458142d98e2a18e416c42ff82de2c52177c2ef15322ae4152896c85df08749214185a1862f940c242e38bfa154449390950b9e204c06a87db0caa103a154c78b059106061618472816b02d4255818085230b2430588fc84e300742d2425d8eae386410542458e262c9a03ec71500f9019e04c8066826b003c4574121824204d20d7c00f035d057632f815c813f14ec04f42118e220da20ffc03124610096012886e83cf0dfc67c41e191be12220a8c02102a1076e05d8806834b076c4474199a366022a080c08b02022afc59a8dd30202100c55f410194da06945058199158e14445918101151e07840f38ac312e6050419490dd01320abc19d827083cf06945058101151e066456388a9114a17a40c541e183322b1c0808a8f034a282c45488a51ba617a48a98972820304042e5810114f625cc14e91d5158504060cc8ac7228e092c6e98101217506660cc836713e506668ea8a9f03322a2a0d2cce9011506661ae897302960cf43d983ff021e471c65391772329040608080c101161ab4201890f123214540cc824104963432080c0c10352022c4538101068646620ccc26f0115055e220851c822718bc31e886681fb0d0c08940dd88960032069c96515120a94546409f8a5614d40fe8dee8127281c1f3409180ca08fa03ec63711e9005600a8011001e2b7a02cc71f0b360c6c1d1401d8002007438f86810e421b8c2868c1d018601640998111033209841ea8a170ba50166000801d0d021c84061805908e220dc2e94059803a0004340850d183a030c07e82970ebd00ae7b48efd089a40da00ec0010a1a3074061801d022218fc23882d901f90076000801d0c7a2c1c2ff802b01ba1bd46d7885700b21e341ba85b880b30a44494402b8002143460e801d0c7a2d5c58380bb1b5e1cd431c80dd0cfe215c099856b15be00ac04883170d5612d495483bc805707fc494401d800214346d78857183a030c05d840918c60b6444487d1003a04cc2b5810900b200ac50b84df02ae069410882ca80b3016416591ef03460a3c04f8375061d01660d182c1116a322c02c401d98c6102444487d10002143460e80c3003a1bd416782d30c3621441858059851e027a015c0010a1a3074061801d03320b641ea8a16803b0b64122400180ca01641ed87d1003a000401583090dea215c60e80c30e3a17a405d91ef042e175440582ff0b52024c0f08851059e034c31f86a50eca3d7c03e82e3142107862cb80650b2202ec3b383210cc219fc313915f013d024e188913c80b309bc2cb806507b2213c00e8c1d0b22222c4d78302805700ac00e859111160b4a015c06504e6022a00ec065183a215c02180770266123c015840300ba34bc02c8b8702623a3c061871d0176477c084880b05fe00742dd85b307961fa418d8157065a024c0d2c3310115024e60e86cf04e613fc50b876480570194021807700ba01645c381311d1e04cc2478c1d0186165c05d83e70be6024c00e81a501a6197445988e10b5247bc2f481330086477c4bc802b12b60b8c3d04199808601dc2028d2303c1061e507808a813f09bc3b2402b8f2200dc4ad4003878e0fea000c2a91272061c6d2800100561a1c0cc8ccd23d2118c0f38003006a391c12e83d31c8616b4254809f1439000e154825d055200ac0cc8939030e369434391e908c63acc713842d199a079c00183d31d5e16b42408ae880570aa449c81871b4a00040159201018601ec05d8595046a0fa41e983df04ba0bbc7138ea11d5e3acc2d683050f9e1f043c288131a0620cc751809d110618b2177c939030e00ac900842d0ce200d47218e470a4218fc72642a99272061c6d28001007600dc154807b07d2030c10683d31c6e38c42aa85ad060a0d2c3e742a99272061c015826282fb02ec0be840484bb392c01a8eb683cf3ac401a8e4483333ad401a8e48830f35c472080351d55026e1038577066a026c6d48df9030e09a46f58dc7033237b401f85e91bf61ad484f81e6830f061c6ef4199823610520c3cded0bd2371c01f877a813717ac04c82751bda371c01c8df90bd20cc417185ad1be2043c665406781ea13040b085c480b7026c033807b2372026c08880670136016c169845d1049016e1f0804500ce01ec1698561013611740c3819900ee016c02e8ce125421eca0ccc09b008a019c03d82d30ac211742318187041a00bc1e981990619061e299893d0032061a0ccc67d238a09d458584031ee1061e2998c3f0552121c46581990dd60974164406781360e141ef83e107fe104c033901509ce471413a88ba80cf104c02283e107be0bbc1e981e1030e0ff40228077041a026c186842300cd104e02283e107be0bbc1e981e1030e0ff41f4809b0826107c211c53304ea06340b0814d22da117c5be8aaf1425107e04d83d307be0ffc1fe82ef03c201141f083e908260e1473f81870a6617b413a91c5162a063411d84c70dae463c587858115a9104e80b8e7b201e16b404f8c6a85df0f84177430da03639f4808901507523d4a177c2750009076603981d884230c34045409b813647a4169409b808a416c2a391e923c614cc08483e1026604c443d868707a60f7c36a8211041a01cc56f88f704e606344c588d1160a2c7c26a8aa71cf6) (ReplayFast.packedGroup 6 0xf8c8ce8087082a2d820a9c14507c2043c03285e90d5a0dc411886791a6a484411089d8828b27dc19a4115887a30740a940878be602ec38b806502363afc0438217003a0c6c36690d907be081a07ec0fd23662c0a07ec5d3021603f45d7811506ce2fd208ac0fd175e0514525892b125a0dac8e28bed065e062c5c940fd828a292c4ee811501fa05a45f1875f05b22fd40c687a505320f0441e82410496450c5c9418d85b22fd46cb8407028a292c40187a90b7e2fa41018145149648e45f6416982d2125c5f64169822a03f40b4818302ff166c68d416986ba0e6208ac16917e60454511416986ba277494480bb02d2166c2ca818317da05fc38a83450c722b220c1c8691946219a0b4c6e916e604545f18145149636f411c8bf503d20b8492d4115828a292c0b48d97080e0b645fa817f022a2fb41018be882ff2fd40a286af149505a65f981690396128c5f64169a4a2049405d8103027a07ac408815f91ee09ba0a2c145024a0424847414582de2fb424b8be281fb0d741cf40f9a4be01c2063c3e301f20cec13480c710b201041f08c1d01f9050e2168381086d03f65418b4312f103e619d8269018e18940888403038212740f840c78176010406380a901f1031e02080c681f3017456f87d100ba225417382ce81df157c14440d990c21bc40f5810d0822013204ac0510d021052046c08d012a0fea060d21721861b2205ec755089603e205cc2751286063205bc36108d902d61eb83fa804b0d14414400b804a2acc00584931555009601281cb016a198413040b58202002c2508aaa804b2af4005849d1555002e0058abd004a02ae2518100804b009454e8053011500960458025141213ec05a402586ba0094562800b157a228c45086250156062c54640ab811602ec055913501821bd405e81048157177c63185e30c5900965bf808a8017090c005925d1539002e0058ac509820d740b78a09099a02ac177400b804a05bc5048243001502d605880fc804b0dac312400b86d62a74562832b0e0e10b41a68971036a228405a8ab902861a44012822f0d7a05a43ac87e7095a16fc1fe8aa501720b8c06c800a804b13b404c80ab15660ff427690b123961b8c3729177107a009446a83d1070e0f9a05ac4ed043a2acc055d2a909360402052c5e90106029405589df05ee25a43748e568157020c15280a5937e0a8c54a8d5115a22ea2041c08315da02940bf83c107fa2ea437c90c9121e1a0c39880ee814b269c0418aed054a060a041c0ab014a142c4d380bb010602d46e282a509462ec205ac065115617e2041c9a70a1601d4039806d0a2202ec122815f016e176c430888102c606ac1a18083028a130405a41ab816e1e1c3339239134e06f42b684f1170206ac5ca40b78a16057c0328511048a1e1c4d3806d037a0f043c480b7198e49ec333923909a61d2404c829904ea13c41988b8082bf37144d382a50e8d029628589a70176029404886671b8a078c3c384d3251215b40af41e3934e142c0489289068a02444c8823f0ba224d46a28e9083570bcc5b1417f82fe060e2018dc482ff0a744d3415f836a447c1528bb309e22e0209fc3310a5104be32e8616819305fc0af91aa813b413c5998299136d00ee35086a5131900ae7bb803b1d3e00dc04e80bb019204bc09f903703c60e943b6877520761f043de805f23460fe450383e9207a48f44da802b1f560596021813104f104be04e803b1d3e011490083d307be40f4182904681933ddc1109000813b412406485890bd20eac81d83b1206e0f4c81e88f30d0e017c02280bb1eee00ec74f86010eea1d4c3b687c1006e08e48bc9177024a0fa41fc809d02661cdc4da8faa813b02748488db5210220f4374816d2081032601d8e9f20920eac81d83b1206e0f4c81e807f11e63ddc300876d0f8200dc50d823903ca45dc2918e5280773ddc01d829706e240ec7ca820f0306030c17f403b80e608347bb900101923c1c8248a1b02ca027401d82db0eea1dcc3a9879d21020bec1d5904105aa40ec0b68bfa819301cc05d8f7704720324099878f0fb2234c53c87a119ca40da064c23900ca1bd40648005051e08ec1b591ef0392102a064c09d1eee00ec80082db0eea1d4c84090410ee61e747ca812f0ce234bc3c980c90c2a06aa097c09d1eee00ec80082db0eea1d4c8409041047201946a282d3059e46cc198826901e20afc8be812f03a50c1621681110d96027217fc3a5206d07c653a810f0ba5060e50d816b8d0e0402085c10b162a05ac1b5808b000a34ec11d80bd0efa07c403a8127117905ae56e810b162a022c00280bb06d62bcc0c1818d036e072c11d816b05e62c6c954878d194613040f981f512060efc58e82ff02761bdc3e8825b0e6a1a1a17fc241017603d456f8a6304ae2b9a0b5c10b162a0dac11d89890306063417f8b03061605ac279810b162a060c1b589890476063417f8b0306160d040b5c0f5031a042c58a836b15e6001405d8b1d15c6135492d87b10f561eb43ae879f101e0c1434b816b161e032c26f86a91bea470c825867311a50c2e0c1818d02162c541b5823b05fe2c0c37c849316110c160c68b1d09aa2bcc3838ae3036e2b9c1a48693002e46f447d86ba85ff042c58a836b15e6022c00280bb0de6090c0088021163a1c3c92d824104ae1eac2d38ae683070bfc085c1830476)))) (q (q (q (ReplayFast.packedGroup 6 0x18c11c857501360252031c063199a45dc33691770b02018c077811900b61d3c29983f30172106432086311e5a147a05cd17701de0464031830900b6449c154406381de046402d91672195016e08a80b901de046408a8d970df2036c8e28533047245dc0318417080211b451b805b0ac2219c15e406381de08e408c81151b2e01d402f914116f20b242978d9716ca160409285330dea41cc03181e102a2009c8ae4119a52a45e411c4115999a03bc18285330df20c241648405072e045431e85d703261e2a08ac5330df203bc18282c901e210141cb81eb1d4a1bd430491c5082a08e469d815081df017c28a835481734a542ba8d970829012694a85751b2e07a201fce07007e073c2a480b91bfa01246d585ed1b9218043b88815212a0f4c70040b986fe00fc8bf404980920f846fe40499b9200fc0e782251c0e04643b8881507ae2d14700403f9b9200fc6fe804907c208341aa403f86fe02e40778c8b007e09b408582e5107a0d6a01fc11506fe02e4299803f1c121574340888306b615d446d8933004d00fe7038dc91bd600fc11081190eea1ef42248822822b36ac13a8dc90116083408c876d0efe02e464580ef02160b9413b85951c0e170491a8de11116112470440ef80ca046c1aa40b99b9202e42f480651c0e022c13a83e11bfa00fc1eb8a2b1c0102e66e485a5041a01246fe855b007e0f9470481190eea1ef42248382814f02e42bb80a681730514620404987c20f7c1e98dab1c0e07fc701402387c601248508023170501263228643009202ec3da8639017203bc1a286d322ce221c08a83ff0252081c8bb89e0825303a41b88454822b190c31c8129022903be077843d189103be0438857233902e60328c49023644c2033c11b048e09ac09d404b8d361a9c1a440339eaa016c6e4804b075a0edc1f08f4d039e38fc07783d300663d3c1f481ac8097016c6e48067029a012c22f9201076e073a033c05b01ea019c22b83e1145e431c05c406784e6019c7ab844d01ea0f7c1f08f51031228bc119406788ba182403383df1ea1019e2b0804901ea016c6e484c100ce231c1db8575039d09ce02d8dc9075a3d32119c6190d661b545274067829a38fc7a8823304e6019a119c14d1ea2111c71f85bb0d963d3a0ffc3a91c01073e0ff9009039e05342258ce51ea507fe80d83e107be405402d8e7d07a640447a982330751073e0ff81cf047d07fe1aa83e103fd073e02d804312ba083402d90090a663d4c17f8e7d2036073c11c88eb1f3e0174098917707f209e217fc05b03ff07fc804416b90f605aa0ffcf532036154c1f1837f11d640540ff87750f7a110c59241ff83fe0464702820d01d102de03980bb00ea076405483e307ae01948e3830523aa100c8ca8de315be225437a82ff061609b416480b7004d0c2e13490bb020d076603283ff00e608e4137806103b2059605d816483b3019418291c7232a4754043840301760c2c18683e703b205da186c4e502ed0c2e032823907fe09bc0308275145a13fc0e2830b05863442185c2cf0c6a219c083430587fe01948bb8238810f33a404382f30115021e0e1810919d2100c09c8125010e45e48e382e085ff11d45a1808284f3010c13c42fb80ca2e0c21242f380ca08e2121c24305a5038603a81cb00e60382177cc1d0222105c18142e3821e2162170cca906f10b6e34986e685b3044495042bf89a61b42156c0bb0d450a260328d8283b30f340ec841b03d507c61998fa9076a3a62094c0652211006e00d8129074106768b681f082fb05f41ef92a9080a0f4c0ce916d009602ec343855f240216c419f8d97051216ba0bec19d02fa3a5c68d91ea82fb0674072804b07be4aa4234845f0d0e318c6cb817d051315d4060419d8dea0a2409c813b0d0e318c092929503390a261c5813a84c3414c8e3919484bf0d1476e8934848b02ec37988e91f3506be00d80730de2319c0d741918e9206448ba41738d8605cc27f4243859e357412f86208463129c596847d098e2832117c5950d0d08ae8c78374843316242c58100841f039c45842038abe0f0a0f8ce970d0d07a62af831283cb08e408040a78cfe18bc05382ed0771078e8ad82ac83bb04340ee41db9296468a0dec25715be04ea0dac51b1d5611347b0409d813a2cac526809d171101ae05d800f0032006c0398be500d506ae1d4837a811f04cc02180bb011e0fd4070408180860d9c0d58857183a022c1a28625010222f20d5c367008601dc02e8c1d0c66190c31c85a5038e076c4b040d7880a0f8c954409b87261a6c18d407f94020a544a8403581762da2009c013006a34d404d807f046e15742ba831307ee218c137409b8aba15d418985a10be60864103407f80fe004e1ef83d31bea004c6f8407f9b8e37b42ae808b041a08dc2e085770626222c69a80dd058a00b201acded07c637d401a855d0136110c6e381ab0b8100d66f6820d006a37b422183e31be900d62e08dc6802745b41f0800d1b5237e4223803502c201fc90280d70e7a37cc3e0845d143a480425380131ebd06ae2ff822c81af035c115418d8ab60f3a0c5ca17085e039c5a14153868a054a0b4c8891a81054e8e486d4828b198c86c40878aee01946c04023828a0f840438393004617cc38b8065021e054c1038857233a05a42b9860f0d16336c13686c1018d05a6011806510ae) (ReplayFast.packedGroup 6 0x5940d081890367328c0b781cb01c2095c1a48290834304f404580f7000a1e340fa8ca3051a05d414483671ee20684185864504b613dc070849f175506860ba808b06ce03dc1448f71005204f4002878d03e6328c146816507de05b423784a109ed05d6045800523a603dc8f7802902ea2eac8dc849d09ed05d611c81f523a6072c4a9817d0d0e328c06081ad051a278412d80e081ef022c07b81cb0392283c2ac413d8052285207bc029011608fc045800513fe07ac07b91d523a61c2a07bc029011608e4002823b06d6429c60a808d92261032014c08b00ca042c014836b23de023476684a30b55023601481c9000a022c046813d046a1e32046c08b00520dac0e48065000a06840d4811f024a0a34147823502760054214839d011a101202cc1cd12f500a601486f501160194487823a8053022c03289030476001414782350276211c00a81f303ea34ec0ba81b300b208f40498d9701ce00a412b80f680b3022c00280650476240c1478235027600540d981f51116102402c81f3081a058a0d9c08b00ca08ec002828f046a04ec481810903e634ec1f28d450366058c0de8e91081a0d3c1a441b3811601947b8823d219206262518baa81ef04ec08480150116019411d80050b36222c2048059059a0e845bd8d9701ee44bc1a482ca80b3072c02c825b02a105d60ce81e8809b043402641698cb60d5c189817482bb06541938d3882972dc45ac41459d3a19f433d9044826b07fc27f41158bca395205dc5e3017500ce0198f4a81ab3a940ee40ab8cc20512047c6df1132036a03fc0010b4901f6000839280cf01f403f8295053a002c0338c5d011d01fe03391c500fd023e000808e80ff1894000807f011f0454080407f80fa0a4c000807f1392035403f8403106101fe03f8067000231742d2407f80fe019c04791c512cd023e0e3806701163a943d78265225a08048ed407f80fa0d7414982a70c4901f6000807d00fe267c20184a3133501f603f91d500fa0004251814a80fb01f403f91d5038101fe0cc862480fb019c85e815c80cf022c03f80670676189403e840314ed01f603f80010155019e03f8067053a002c000810123aa035403f8067053a100c0054067800201fc080832301160cec1a18331068a023c4b3806700fa1c34349816912de04d40db870d0f5620ec15f836282d3022c19d815d8806189209ac00102021e7c06791bd0c96194c155913712c501fe045833b000220c403f814b022b128c20181c080ff01fc0458345068620c4000894d132626844cf82f724b606dc3d88803080645440e0407f81160d141988343064600041498295136601fc4d889c90e0204542878651019e20ec16d8b37026a12640e04135867a20c208ac29300020a544e4808b068a26cc380833113620d0c03f8323022a29d416d883b019e194c7c289a4822b049400089c905b2035625181c0819f1a4c1a9879f01aa09ec8a1408f93f62b5c500407d954229f414c897480cf29c454440018116000403380530c4901ee54b82a512d50126024800a80cf019c867808b019e42cc8c7807b00fa093c0fe81ac80fb019c03d80cf231e42cc045824f0bca045437f807d07fa092c12080c523de1864000857b20a61d7c09a8673011e43b429b83090f36145460e82cd077a378c42e842b08da376c0614135827606744f0411582ba06b2067c07b00ce022c57790cf022a1c7c622815d1372093c0d640c391f2342400580d309a24144024407b8d0e019e045806700f60b04136806700f60b04162808b0002093412581dd026a1434748407b811601ec061826905a618e431f80ce8187019c045882f2166030c08ac0010809030e38f840918c605a414540a7a44625ba03dc01d0275019e033807b059d019e033807b8aba18bc05380710f19019e045807b00ce000416590e12166035a03dc63910bd019e00e808b04ea0b1c0338c631351019e045826f049a090490d8cb9002a014c000857705be414c52d875f1f3204f42e980f50366072c0338311092201ec4e082a113c901ee14f82a3176d019e684800b01a61344531804992920a945004001842e046c64180010116019c09d866321b23a5c103401b87a6006c03d80c300ca157c8f182ff099d006e061807300ca011411a855f03a201ec8f183df0b2a067418482ff022a062429e800307c2012400d8ccd005205b488141898502064c94a8e5907f504562ca83c70792064c0c4841d03d5000e06d81150005028e086889d0042028a18bc28310cd0c4e0dd8956862327b44e28b9a817702ec2bf40e181760382187c0bb124906f605d81bc83d702ec0f540958176025206cc0bb01b10c3605d8e4e807702ec01d430b81761e5202cc0bb00b10bfe05d840085cb02ec1a342bd8176362a13fc0bb04fd014605d8050855302ec26442798176291a139c0bb0ded09ae05d86f2842702ec109407d817601f2123c0bb15a508ce05d8aae846302ec45f40bf817602fa0ffc0bb097d078605d8930835b02ec39a41938176233a0c4c0bb0c5905c605d88b282a302ec3d3414d81761ed204bc0bb012d051605d8cc8825302ec44f411581760fc2082c0bb020903de05d835881df02ec4404029817600a206dc0bb0a8902e61188abb08fa2ada04dd16d005d018e0b883a507623c12004c7bf001203da02dc2d301de0464299805b0e9e)) (q (ReplayFast.packedGroup 6 0xf68ea8037010e019441f8009012a253a004c06d006e0ffc01e83d5001102560328403006e188c17785d8810f01942018023006e021c1c984150aea15cc087809510ae46541ba8b0a812b019404384150aee081c8b6813a810f021c1ea8095013e0dcc22c84670c7604ec1ff91c700ca100c01b806d13f200f489b85d8813f025404383d507be03448e38065006e331c05e809f23aa100c032803707fe471c011802504de0cc490d8241017201b401e913714b102e601b840300ca081c8bb913714b2145a04ac023006e025204fc03700460d52043c023006e021c04ac2c306a9021e01180b907ce021c31a81c5004a09bc87b84950662332c04f8a2d058e0dcc31d91c712fe025206bca87055e29fa04ac065080600dc09d85d90129021e0118037010e0b1c1aa408780ca034466380b9238e008c01b83550586021c05ec7af017a071a043c023006e0d541ff91c700ca021c8bb82ed017a44dc69682050c7642ec516851715b20ebc0f887ed02c227f205ed13721d9021e8e38065080600dc10382eb010e02548ea802502d213444fe89bb150e0cc41b68a7e817345b405c80bc81a3053462440bda3d204ea05cc037070e0dcc7cc85e100cd02de01b840300ca1ecc096810f238e09841ff839b13e10256036803707fe0022012c03701150036012800d207102460118922807715d41c980948047008c01b804106e2307401d4065806e0002028c3dd0269008e08d800500ca008c01b83e1040e0cf405883d707fe0f8c8bb8051170607c408890c7097a1ebc05c405180ca04441f08207006e17cc2bb83930bea0144048409b806e23b2032c03700ce043c032409180ce246413e90ba80cb00dc201808b004602c41ff83e107c6081c8bb81f10f5e134201bc091006e046c011800507c202da01ccba710ce0aec31a82d0806f024401b8039071e01946c181d9000900e601b838f00ca176c39291c7170621d418283df07a608e4048800506fe01b4003804503ea07cc430826f049e058c1849195027a036c1c28561072221b40414037800a019401b863b238e474c18291950806041a01bc03704ea01948e391370586193c89840378dca0bea012c3b70756385a006c3ad1c410026012800706fe004c0688025006e0024003837f11de003406e81e70f7e00e448e809b0b8100e600680bd000d0026003837f11de004c01c805d22ee01dc021800d1a2a14fc0b0845103ce0024615403d87fe00dc0128007007a45dc1bf85e90072281406b8a2b020900f60098007004a0dfc01e800d01a3010c5c38de2807300e4669403d804a001c07a803d01a2045e06e800681a317a40688f4719ea3cfa082c8e51ff9035e7f583a71fb903462f485c1043633d40d04037802601045c38025000e0dfc6f14025802600dc012403b93aa019a01bcf0700823074033800113aa1692012c013007609c2003c013005e001c012803700ff00ec03f4037806e10b479d818d1fb20014106823505e601cc20283e901a239941379241034a1db43ba800d0f8238746358fd507aa3f42068c073041a10b40028f3b015207ac08280d123f2003201bc03700af019401dc10f00cd00de002807f006e02a40f5823500e601d4058840507ae0f8c8c78fd5007606541b3874d17dd00ee1198247084200ec0bb403780fe08d41068f3b031a3f640028e6504ea09bc920876d0ee21f0440a84051b0e463c7e8833919960f541e2833702950096003802f0026100c02b801f04e20f8c3c1401f806e3f6c20183fd000a0dac08b8e57004a38cc00f83bb0e3e083a02bc02f0026001c01b84ed150500de20183fd23463f3c0028f3b0aba0dac1f681cb120a3df458b80570ade00dc2d28605048a044492881d2806f0ff40e5814701ae0f547328fd9031a3f4401b85ad02b61cfa012c0250c3d045e79d8d3f046a3df4106827703b6045c7e74007805e004c79d8fd71fb2378c14b82391ab645dc7e883e90b5a08940039208829706547ea40a1841a006c0bd409b967a058452e402f802600bc050801b0472006c04d868707be0f841e981b3020228640a581ab028906ce00d80a1038d06867bf8f3f042a3faa017c013005e45b400d80a10d0e286c10d81e4802737e46e381a1036637ec0db8da9006e004c6f683df07a606e49068df0836f004c1f08dec8343004c6f681a107c236a20d0c0131bda06dc6f883a9034106de00983d31bd906861ef8df4802737e46e38ce50026110c6fa4013836e004c0d041b787c636a41b787bf0eee420c6e3401380260ec46fb41b380261eba0d0c4491bf5067e2ca865f0d11062608f83450009047e000863906f903ce08f80f282431bd4090408f8662023a053c9c5014d0046084801082eb00044f9402b8056389202ac05500cd04f60b1854281f7010407d4121824209ca060c9af19e5004600883008053486c0454005800a022c07b8ca30f1a0a340fa81f3027a0594184802923aa0dac0e48365080a1b140608dc08053068404580f7000a1e340f98ca3051a04f40b281f502ea00a41f78189059e0b4c6ae819f010e070c0b787290b0506260d0817501ee00a4045813d000a1e340f98ca3051a05941f781b3031206dc7b84189811603dc01483ef000a328c146813d0f1a07cc0b281a1036606240dbd1c7060a0b820c4c08b01ee00a41f7800519460a3409e878d03e6) (ReplayFast.packedGroup 6 0xae46cb8090812b014c0748c8b009a09d4566409189222ce2047c2e5218605fc18e808f058a08ba040c053009a020456680591681020664580e900a7013406b8b3a809b014c02680e906ba04f2029c0810122044437c80530936265a048c4a107810206026835d02590136026809f010101360408091009a193404a80531342134c4a6409581220134033809500a6266404cc1550d520cc45188899252e21240c9823f056e07aa026c2870099025604081bf009a42e43ff880f0eb61ff43f380910c9a0cc448583c100a626844a6809502ae16fa04ac9a10cea2532048c0810312005a040c04d054a019c4bb899b0e3e072c7c5808080a70a94026c10b00a601341a7809b00b3019c3a680e880a70164048809901d2026c0c2806700e61ab404c80e9013605bc04a832b0172016404881230e0e028c0dd835d02160ab416c805307820764349814109aa462c5b68afc8133019c02c80910d5a042c7c58663013607dc156801680b3016407480b9013612841e082d9024a126c082405985aa042c03380590e3e072c040c19f001e082c4ff886902fe036c032c237045207aa02cc6ad00b2025419587070216028c04d84d3002e48e43ff875b066209b413a80991ece064407a806d04fa3e640134059829205bc04d801781ae047402c8053013e005c05180650102454c04a401781ae0d5c029869301f20a9450f832909a648e43fe87ff0f3e1d6c40780170c32433207cc0d706ae014c2be894c813f33a402cc0e901ae061a029c09d00a603a4598872724fe2b2a029c09f013a014c02c40e981ae0376251812c81af46cc00240b781ba043c05b869501fd006e74b801b0275000e2bb83c700061b5c0d1819b0352209c43540d182c604ea05fc0bf07f502f60bd81d5034a2efa050c29f054a002a037c2f501fa0a942a0405789ca0792027c19b13fe02fa006c00d02c100768c78024801b003407c84a30379003607c801d00da01bc00689c921920282006c04f069e007407c806f13961c0c0b78951001a26fc03692a91f1626941fe84df137a270c2e681f121922702006c00d09824aa40b7801d069e03e4037805713920874050c49b1381003630e801d01f2012403684ed001a0ff48bb821e803b0004050801d017a1be45d4842d00920ff46828ae0817b028402480f900860c7a050c0490f5e03e202bc9cb138613344a8401d81f2072c02b871f02fa3e2c00e90cf10723c9200ed2a907c6007202bc0f9014206cc0248f5d01f20884003404f809e02f426f92a901a2128407e821d0936015a027c1c903660124068834f009e05bc06b84cd031e03f425380ff01f201bc2768e2107fa126c42b8057026e23cc92580e90a6a45720e4c18f0c3a03f20c7c0010942034207cc16101f22a841a784a3153503e607c816112ce002c250849b152a2a5c0b781371f360874500838d0dc62a641fe90cb1526101c1ca41378396049424691cb1c36199426f84ed026d03e654d84a302c1030e6ee80f8816719c406140ad8cda0092042c76b0c5e046a023c109008e172405980850ea21a0c12c81c9122a02b4535818e818b179406280b483e30d4432c8a8083d3003c0b141e79d160ecc6d940c38b1a030a0e2c0a501f9022604480a9010a0712015c6b90d6e00aa06cc13b0dea090c3e8828e802f46f400b82ab21c900660be80bb01b1003e007801900e605420f2c3e7078a0092061c2190015002600480c283bb00241f2417d801205f204ec009013903f600480fc80170024005410b8012042a0ecc0090c3d034e00480d2811b002404641d5801208420e9c0090779074600483ea839b00241294159801205620e2c0091205032600480c88387002468441c18012133a0dec009062106e60048d44836f00242b441b380122a420d5c0091d850476004811c834b002438241a1801214320c6c0090ba505ee004870882ef00240e9417580124a620b0c00902e9056e00489d6829b00244c7414b8012395a09ec00924ad04d6004910a825b00246da411b80121ca2087c009136d04160048b4e81ff00244e340dd8012256206bc009147d03460048bc2817b00245dd40b980122d6a05bc00913e9028e004899c813f0024599409b80122d5204ac009144902460048b28810f002460140818012239a032c00911c5015e0048bb6809f00245e2404d80122d72024c0090b4900de0048080804b00242024023804600240128a3f053e2562012c2a305422542011c04900130094011883f00460024012820700ca471c33581e8804700dc04580571706021c0048025040e0f7c8508065006e08b408084030046075413a826f0662486c1208a5909461d02012c04f006e00940fd8066804b013400491c7004a013c011826f010e00dc04d8067049a028c44a82cf1d060e2415a8854809b0094032804f004609d4198826f0012021c01b839304060244895824d004601340b182b31d81024600c81fb04cd013e011802504de090413a921b066227dc0ea800900ca100c01b804f13fa26ec06b87af021e4362027c03720a600242f48013009e1ebc04880cb16d5013e0048013006e414c011806504064184027897d01fe1e02004c025001201948e380370726215c011810f06e900f63c68374801300f401b805d0412215c0b180871c6a475460e80650012025405b82e31d12376a04ac303129d))) (q (q (ReplayFast.packedGroup 6 0xde1e48ccb03e6058a018c039001208dc2bb802305920b3c2ae84150d0219fc31782791106000c13781d1004a13d402581aa805300c4004823f003608dc01580290046408c01b802d21c20b2a018c03d001208fc00d8029046e01a40498031041a077c3ba874307aa079c065893b0766409a01ec009047e006c9088029800a00a40048023059608dc01c857703ba09b44318883057900a6004803d046e00a40f980a901a100a6004803d046e008c134802d00560d1419d82c7023a00a41f183b3075a409201ec009046e09bc01e81f3050a2184068403d805600a4137803d066200c41068cd70eea1d0c66583e709820d1419883430676246c04c80790a3207a201ec10d001208dc19882c70062083466b8773101a1dd43de8555004600f414286f101ce1e441c18e8d1cca2c4c72e403d99960ecc00b8031041a335c3b888150aaa3a347328e850cf6425414d82fc806f002412a9211005f008c8bc908700120c540ee402380460f840178355004600a600d80388047004c01b8023005200bc004899104b204ec08680e5058a01240608c63165e44d47484037801200dc01782d3000a00bc0148009046e07cc06a4023807200a40178009142a04ec8e28d33058a00340b5802301420c9402687228073002411f402980520424015402980ce00240148037858a04ea014c0f7005e0b4c004823f046e15dc014825d039630545f291c504ea00dc0128055016900a6169810d001208dc0148ea501ed00de162802f18a20024861820d01ca05fc08f859518c6023c428912f0e3e09d4028842f061e0572017c2c10057002409d402985ce04a2013c0b302c1004e00482230442004a00fc19d022204cc0818131000a46cc00e81eb020212840c64009800a002408881330262010c014801f10ae00dc03b804900fa068402e8d2f005609d41368027059603ec748402b858e318c063803c805300a400f8009236600040808037022201b4017827504da0f8c013814510f600ac0e1402f80520404004804300ee01748d9811100da0b0409584a1012d007e0048133026207a400ec78f02bd0026002801d0012007c0e5804506121bf200fc0090df2072c00f801d00fe2cd4022807307fa0f84017827504de08e4198806100720b3c8f4824502ed00e647e80ed0d1d00be0048123254100660e589ff00321d2a00ec0050012072c59a802900da007401c802f00e2002c006916f022e0a9406f4071803e002400e8039166a00bc03880a903960482038c239069e1be40388cc703960ff4039807504de056c4ff916f1bc901c666e82ce8073002437c81cb166a00a4036842d09da3e6c2e089ff174a45bc3708007209609ac00680a101bd007600481cb003e1c7c68d8689003a05c4114824f0242019a017c02900da17040e2800680431be413584ed0042372c5d2401d8e3e295c954868907aa075c0b84009800a00241f0801f001200bc038801d0472097c01c401d86e2007201cc071005e007c00480410472018c1348027050607b401c407180e246cc02b4071805e46cc31f808d029500be004827d005e018e8598024805f46cc05b80568013007c014826f1b1209d44fb921b0662027c004804500c6093401791e90ac23334161863501e601c445e402f80da00bc167808507de02e40b6838501060f7c436408582d2002c053802301a615f40e140639b12015e06e813c801327dc6c4809f017a046c13a833104de090490d801f0052028c127824d014a1864031801d00ba28e41418209001207b402b8e3b1841018e161801f00da08e403a807307de07d40f58285050603bc04280db0c8e025c0798095015a074c03181950942127422581a7010d025627f809503a50296137824d1b1227dc08d82750662158c16780b9183a029400e40b9849a08e40f582bb062d027e6c4921b04ea0cc44fb826f003e01fc52b80b70c5e027c038878d062e000204fc09f04dd02de00f8686814b09bc3038563059e06c42b8885505ce078a051cd89243609d4198826f13ee027e66583e70137130404cc169027a0474064836d0139025e6728083000d025651980ad0742120c0a78172810334441bb847080ff0114131401f80fe01d411a801f0b36016404080918c7e18bc37a89d323de251c046c49d0279020603f801f00cb01d411a805923de318c3c6808080b334bc0e5814710d204e44ff83e307aa064c04b8065110616d406c401f80fe006c0dc8059069e072c37c801f25221bd407084ed216203ac3708ac080b301fc1c98235004a016409a803b0dea023405a822b0009016606b805901030b4c002813d0faa0cc41a28357019202742be811c80b301fc11a918f004a01fc11a801f00a704d43c6401f8df20dac00d8319059e006c213883719ca03f4052801e80530204120805900a60834006808b04420a7c150802904ea0cc44fb80b68103014c13782b080b308340cc4053841a0dc403f81c6809b17440694017802e0dac02683c10222014a026c017009a12842498b3f1672072c1fe824880a7013400b80530c3a2cfa029c04d002e126c37c8b38802f014c02680d7159a020402c8331002d0166029804d01ae0164566408180a603a46458095009a2b34058808100a6013403380e9012a2b34356801712160f04048802701320b4c09f82cb0f1613fc0ce8d9703150246026890b0782) (ReplayFast.packedGroup 5 0x8c009810d0206025c6f240138032003c2cd8085008a04ea007c01905ba08e411f801701160054007807f00f2295c03181630136004c13c40198032027c2cd801b00b208dc09d8037021a027493a40599216047c03982751d4a028a00cc059046e027c2cd801b003249d401b4019a226027400c85fa80b3027c0398075046a007402c8073013e007411a859b0122019200ec133026200740b140a382ce084a04fc239047e01fc52b82dd013a49d4028409d83f208a43464045846a01140124019815202bc346400780560ec4003400f8396003c00c40178186005a04ac095002d014e029801680c7018c00b405784ee015a04dc0b9002d026606280168007000c33b40978176005a049c0030369023e0018432811b097c00b408b835e005a044c1db002d021e13b809c810b060c00b407d84ee041a03cc861002d01de0018a1880e31bec00b406784ee0322030c27702390156001822680a3000c5ba404d84ee05da025c3ef002d011e7948016808b463c00b404384ee053201fc2770f1100f613b814a807309dc0964037800619e201ac867002d00ce85980168063000c79e402f80063cea015c0031e8900a60018f42804707cc00b401583ea005a009c24f002d002601980038006004c015801500160004080808b0012008c0548035061a072c0538111093e0632011c0090056000c0098015001600040808067011609bc126830d02a2072c053849f1f320632001c009047e08dc2bb80310052008c01b803905920b2c01f80470aba00bc20a862f035a18e4441800301c6009427a82f88073002411b823f004600f4167802f007100f60189089008e022201cc009047e08dc2bb803100460b3c2ae84150c5e06b431c888300060f8c0e8802509ea051c0cb82a8806f002411f82370aee008c01b82cb04da222c20a4037806202bc0548009047e08dc2bb8023067609a40168037058e0f5c01c859b18c610242de80db10d204bc01280e7017d00e60048237006200d40b181cb03e6015a01bc009046e008c0188269005a0cec05780a9047e15dc00d8029059e157420a86810cfe18fc31781ad015616dc00183e3004a051c0cb819b03c2044c0db8307029500c60048237006201a401c801b186a08340ef876d0f8200a4011802f22ee45e41f490870126305408a80371c2a36b463583d51c1900de01182cf002a00a410680090b821e8c07386f1000900c601b8031000a00e400a83fd001208dc2bb81cd020606140e5800f1bc900de01c8009046e15dc0118025006e157420a862f000606b201bc0050072006c01182cb0012009401882371b1227dc1378ce9066200dc1f386d70135)) (q (ReplayFast.packedGroup 4 0x402f8077042600443c791b304a205e2007c013001e000c00080148007001c1068003003e014200ac01b02ea00da009c007001e08e400d80370262000419182c106860cc419d82e9002601c403581628027021c01c806100ce010c34987010ca6033c41d86e7022200f2007c00f0b0245e40348007021a0b04198802d210e245c0818de4801f001c11b805f0039001e0038001001e004c0ee855d01520f5c00086f501c2070401240138276003c1f183d7000e0b4c05480b1059e01040008175003625141988345028601cc0f5812701e20604119808300de00a2007c13b0002001c1c981b9003605d40078135082a05642ae857304ea03343248d8900a608c4010807c801f001c00d8093059e0b4c00081751b120cc4040800f038a00bc1d28030801f00040038175059e006c169833101023624049803d0111001e11f800707c201441f1800e800f08e400380011b12004c66685610dde47a431a86f5006a1bb402b82d70099004e11c800700a245dc1fc8d5b1466160408c805d000209d44fb921b07ce0b0c94d927507fa01e403a830901de07ac0f784190129003e11c8007023216048bb805b253600fc1348032800f25140368001000e0b4c1678077066200e4025912f011e11bc041400180020064023800f0b2a166c0428045046e) (ReplayFast.packedGroup 3 0x14000800300920024003802b236600340b0835f01420bdc0e780df00164a6c24d807a8013000c8d98026800f000c0008049236601dc0b04003801e002400081350076000c0038b85058e15741c9834f03ba09d4752802504fe013404c400f800e00248b680510006001c004823922f20b148439275011900260a980038006001c000800902221812004c0030036003c00480371d4a08dc03482128013003c00382cb01ca3a940f54003801e001c0868009000645b411c82c500a201a48bb802d009e0592004c2f100a9000e0078007001200440014009839e0ec400440118262))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27789 : (runProg 6 (evenMask 217) (s27789,get4 s27789 0) p27789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h44 h72 h76 h82 h88 h90 h92 h100 h102 h104 h108 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27789 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R (R Z7687 u92 92) u118 118),(R u1 Z4 1)⟩,⟨Z963,Z5062,Z963,Z963⟩,⟨(R u104 Z2064 104),Z5865,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2926 49),Z6831,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4044 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1155,Z5236,Z1155,Z1155⟩,⟨Z2204,Z6139,Z2204,Z2204⟩,⟨Z3108,Z6991,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z486 76),Z4524,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1452,(R Z5399 u22 22),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6434,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),Z7137,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z718,(R (R Z4792 u22 22) u72 72),Z718,Z718⟩,⟨(R u36 Z1726 36),Z5656,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2636 113),Z6660,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3519,(R Z7339 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,Z7738,(R u65 Z28 65)⟩,⟨(R u24 Z981 24),Z5097,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2122,Z5992,Z2122,Z2122⟩,⟨Z2986,Z6878,Z2986,Z2986⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4241,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u24 Z1200 24),Z5267,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6190 u82 82),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3162 127),(R Z7037 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4634,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1499,Z5431,Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z6519,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3297 127),(R (R Z7176 u82 82) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4812 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),Z5726,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2696 u100 100),(R Z6710 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3591,Z7450,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R Z7842 u118 118),(R u65 Z62 65)⟩,⟨Z1023,Z5146,Z1023,Z1023⟩,⟨Z2146,(R Z6054 u92 92),Z2146,Z2146⟩,⟨Z3008,(R Z6907 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z343 79),(R Z4292 u22 22),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1320 90),Z5309,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2348,(R (R Z6227 u82 82) u118 118),Z2348,Z2348⟩,⟨Z3210,Z7064,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z621 15),Z4696,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1541,Z5463,Z1541,Z1541⟩,⟨(R u113 Z2537 113),Z6558,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,(R (R Z7232 u82 82) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R Z784 u12 12),(R Z4853 u72 72),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1896 u38 38),Z5749,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2764,Z6745,Z2764,Z2764⟩,⟨Z3642,Z7611,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3992 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1071,(R Z5197 u22 22),Z1071,Z1071⟩,⟨Z2172,Z6091,Z2172,Z2172⟩,⟨(R u127 Z3050 127),Z6970,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R Z5351 u22 22),Z1366,Z1366⟩,⟨Z2377,(R Z6286 u118 118),Z2377,Z2377⟩,⟨(R u127 Z3248 127),(R Z7115 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R Z4769 u72 72),Z689,Z689⟩,⟨(R u24 Z1623 24),Z5587,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2575 113),(R Z6594 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,(R Z7256 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z4888 u72 72),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5839,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2849 127),Z6782,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3704,(R Z7657 u92 92),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,Z7694,(R u1 Z12 1)⟩,⟨Z967,Z5070,Z967,Z967⟩,⟨Z2084,Z5943,Z2084,Z2084⟩,⟨(R u113 Z2946 113),Z6838,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4130,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),Z5247,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2237 u108 108),Z6155,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3122 u92 92) u108 108),Z6998,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4538,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1471,(R Z5405 u22 22),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6454 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),Z7144,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z722,(R (R Z4796 u22 22) u72 72),Z722,Z722⟩,⟨(R u102 Z1757 102),Z5660,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u36 Z2664 36),Z6672,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3538,Z7359,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3845,Z7755,(R u65 Z34 65)⟩,⟨Z985,Z5115,Z985,Z985⟩,⟨Z2134,Z6007,Z2134,Z2134⟩,⟨(R Z2991 u26 26),(R Z6889 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u102 Z283 102),Z4247,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z5294,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2300,(R Z6198 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R Z7042 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4660,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z5440,Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6534,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3316,(R Z7184 u82 82),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z751 79),(R Z4834 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1822 36),Z5732,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2700,(R Z6719 u92 92),Z2700,Z2700⟩,⟨Z3613,(R Z7486 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7852 u118 118),(R u65 Z68 65)⟩,⟨(R Z1048 u22 22),Z5174,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2150 44),Z6064,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3012,(R Z6914 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u24 Z356 24),(R Z4301 u22 22),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5314 u22 22),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2354,Z6242,Z2354,Z2354⟩,⟨Z3219,Z7071,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z647 79),(R Z4751 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1550,Z5491,Z1550,Z1550⟩,⟨(R u49 Z2542 49),(R Z6564 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R (R Z7237 u82 82) u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4857 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1901 102),Z5817,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6753 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3663,(R Z7632 u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4004 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1110,(R Z5204 u22 22),Z1110,Z1110⟩,⟨Z2182,Z6099,Z2182,Z2182⟩,⟨(R u127 Z3061 127),(R Z6974 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4360,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1388 u92 92),(R Z5362 u22 22),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2382 102),Z6310,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3252 127),Z7119,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z695,(R Z4777 u72 72),Z695,Z695⟩,⟨(R Z1656 u88 88),Z5604,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2598 49),Z6606,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z7269 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z917,(R Z4894 u72 72),Z917,Z917⟩,⟨Z1977,Z5844,Z1977,Z1977⟩,⟨Z2859,Z6817,Z2859,Z2859⟩,⟨Z3735,(R Z7663 u92 92),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,Z7709,(R u65 Z20 65)⟩,⟨Z972,(R Z5081 u22 22),Z972,Z972⟩,⟨Z2108,(R Z5962 u82 82),Z2108,Z2108⟩,⟨(R u113 Z2955 113),Z6844,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4168,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,Z5257,Z1181,Z1181⟩,⟨(R u44 Z2243 44),(R Z6161 u118 118),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3127 63),(R Z7007 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4543,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1482,(R Z5410 u22 22),Z1482,Z1482⟩,⟨Z2454,(R Z6470 u92 92),Z2454,Z2454⟩,⟨(R u63 Z3273 63),Z7151,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4801 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1771 36),Z5689,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2678,(R Z6696 u118 118),Z2678,Z2678⟩,⟨Z3555,Z7392,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7764 u118 118),(R u1 Z38 1)⟩,⟨(R u24 Z989 24),Z5127,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u44 Z2138 44),(R Z6023 u118 118),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2997,Z6893,Z2997,Z2997⟩⟩,⟨⟨(R u102 Z293 102),(R Z4266 u22 22),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 Z1262 90),Z5299,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2327,(R Z6203 u82 82),Z2327,Z2327⟩,⟨Z3189,(R Z7047 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u76 Z593 76),Z4668,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u90 Z1531 90),Z5450,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2528 113),Z6539,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3322,(R Z7199 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z757 79),(R Z4838 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5736,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2719 49),Z6728,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7578,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1057,Z5183,Z1057,Z1057⟩,⟨Z2154,Z6070,Z2154,Z2154⟩,⟨(R u63 Z3024 63),Z6921,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,(R Z4305 u22 22),Z406,Z406⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5323 u22 22),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2361,Z6255,Z2361,Z2361⟩,⟨Z3226,Z7101,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z658 79),(R Z4757 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5497,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6570,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R Z7244 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4878 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z5823,Z1923,Z1923⟩,⟨(R u63 Z2824 63),(R Z6761 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3680,(R Z7644 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4020 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5210,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2186 u108 108),Z6107,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3071,(R (R Z6980 u92 92) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,(R Z5369 u22 22),Z1399,Z1399⟩,⟨Z2387,Z6334,Z2387,Z2387⟩,⟨(R u127 Z3256 127),Z7125,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z704,(R Z4781 u72 72),Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5634,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z6616,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3491,(R Z7289 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z948,(R Z4900 u72 72),Z948,Z948⟩,⟨(R Z2002 u40 40),Z5849,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2880 u40 40),(R Z6821 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3743,(R Z7674 u92 92),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,Z7729,(R u65 Z24 65)⟩,⟨(R u24 Z976 24),(R Z5086 u22 22),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2113,(R Z5983 u92 92),Z2113,Z2113⟩,⟨Z2965,Z6853,Z2965,Z2965⟩⟩,⟨⟨Z247,(R Z4190 u22 22),Z247,Z247⟩,⟨(R u24 Z1190 24),Z5263,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u44 Z2248 44),(R Z6170 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3151 127),Z7026,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4548,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1494,(R Z5414 u22 22),Z1494,Z1494⟩,⟨(R u104 Z2495 104),(R Z6490 u92 92),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3293 127),(R Z7168 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4808 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,Z5704,Z1809,Z1809⟩,⟨Z2686,(R Z6702 u118 118),Z2686,Z2686⟩,⟨Z3579,(R Z7425 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z7791,(R u1 Z42 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5136,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2142,(R Z6034 u82 82),Z2142,Z2142⟩,⟨(R u90 Z3004 90),Z6900,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4284 u22 22),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1268 90),Z5304,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2343,(R Z6220 u82 82),Z2343,Z2343⟩,⟨Z3197,(R Z7052 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4684,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1535,Z5458,Z1535,Z1535⟩,⟨(R u113 Z2532 113),Z6548,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R (R Z7227 u82 82) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z762 15),(R Z4847 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,Z5741,Z1886,Z1886⟩,⟨(R u113 Z2744 113),Z6737,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3635,Z7591,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3980 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1064,Z5192,Z1064,Z1064⟩,⟨Z2168,Z6086,Z2168,Z2168⟩,⟨(R u63 Z3037 63),(R Z6934 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4326,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1344,(R Z5341 u22 22),Z1344,Z1344⟩,⟨(R Z2370 u38 38),Z6270,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3235 63),(R Z7109 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,(R Z4765 u72 72),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5505,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z6587,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3451,(R Z7248 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4884 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1955 102),Z5828,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2840 127),Z6770,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3688,(R (R Z7650 u92 92) u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z194,(R Z4034 u72 72),Z194,Z194⟩,⟨(R u24 Z1130 24),Z5219,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u44 Z2191 44),Z6131,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3086,Z6986,Z3086,Z3086⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4472,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1416 u26 26),(R Z5392 u22 22),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u102 Z2391 102),(R Z6402 u92 92),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3260 127),Z7133,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z713,(R (R Z4786 u22 22) u72 72),Z713,Z713⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5639,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6626,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,Z7331,Z3498,Z3498⟩⟩,⟨⟨Z952,(R Z5057 u22 22),Z952,Z952⟩,⟨(R u104 Z2010 104),Z5853,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2912,(R (R Z6827 u92 92) u118 118),Z2912,Z2912⟩,⟨Z3749,(R (R Z7683 u92 92) u118 118),Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,Z7688,(R u1 Z5 1)⟩,⟨Z964,Z5066,Z964,Z964⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5869,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2932 49),Z6835,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4046 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,Z5240,Z1167,Z1167⟩,⟨Z2229,Z6146,Z2229,Z2229⟩,⟨(R Z3119 u92 92),Z6992,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4528,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1468,(R Z5400 u22 22),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6436,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),Z7141,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z719,(R (R Z4793 u22 22) u72 72),Z719,Z719⟩,⟨(R Z1737 u38 38),Z5657,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2645,Z6662,Z2645,Z2645⟩,⟨Z3524,(R Z7340 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7739 u118 118),(R u65 Z30 65)⟩,⟨(R u24 Z982 24),Z5098,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2130,Z5995,Z2130,Z2130⟩,⟨(R Z2988 u26 26),(R Z6881 u118 118),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4243,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u24 Z1201 24),Z5288,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6194 u82 82),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3163 127),(R Z7038 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4636,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1500,Z5432,Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6522,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3298 127),(R Z7177 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4826 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z5727,Z1817,Z1817⟩,⟨(R Z2697 u100 100),(R Z6711 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3594,(R Z7451 u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R Z7849 u118 118),(R u65 Z63 65)⟩,⟨(R Z1044 u22 22),Z5166,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 Z2147 44),(R Z6055 u92 92),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z3009 90),(R Z6909 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4296 u22 22),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1321 90),Z5310,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2349,(R Z6230 u82 82),Z2349,Z2349⟩,⟨Z3213,(R Z7066 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z622 15),Z4712,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1543 90),Z5484,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2538 113),Z6559,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R (R Z7234 u82 82) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4854 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1897,Z5750,Z1897,Z1897⟩,⟨(R (R Z2776 u22 22) u38 38),Z6747,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3644,Z7622,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3998 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1072,(R Z5201 u22 22),Z1072,Z1072⟩,⟨Z2179,(R Z6094 u118 118),Z2179,Z2179⟩,⟨(R u127 Z3051 127),(R Z6971 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4357,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1367,(R Z5352 u22 22),Z1367,Z1367⟩,⟨Z2378,(R Z6287 u118 118),Z2378,Z2378⟩,⟨(R u127 Z3249 127),(R (R Z7116 u92 92) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,(R Z4771 u72 72),Z691,Z691⟩,⟨Z1629,Z5591,Z1629,Z1629⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6595 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3462,(R Z7262 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R Z887 u22 22),(R Z4890 u72 72),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5840,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2850 127),Z6783,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3729,(R (R Z7658 u92 92) u118 118),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3769,Z7696,(R u1 Z14 1)⟩,⟨Z969,Z5071,Z969,Z969⟩,⟨Z2104,Z5954,Z2104,Z2104⟩,⟨(R u113 Z2947 113),Z6839,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4146,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),Z5254,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2238 u108 108),Z6156,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z6999 u118 118),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z498 76),Z4540,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1478,(R Z5406 u22 22),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6455 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z7146,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z723,(R (R Z4797 u22 22) u72 72),Z723,Z723⟩,⟨(R Z1762 u100 100),Z5661,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2666 36),Z6690,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3540,(R Z7360 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3847,(R Z7757 u118 118),Z35⟩,⟨Z986,Z5116,Z986,Z986⟩,⟨Z2135,Z6016,Z2135,Z2135⟩,⟨Z2992,Z6890,Z2992,Z2992⟩⟩,⟨⟨Z290,(R Z4254 u22 22),Z290,Z290⟩,⟨Z1235,Z5295,Z1235,Z1235⟩,⟨Z2318,(R Z6199 u82 82),Z2318,Z2318⟩,⟨Z3175,(R Z7043 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),Z4661,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,Z5443,Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z6535,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R Z7185 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),(R Z4835 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5733,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2705 49),Z6720,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3614,(R Z7488 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,Z5175,Z1051,Z1051⟩,⟨(R u44 Z2151 44),Z6066,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,(R (R Z6915 u82 82) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u24 Z365 24),(R Z4302 u22 22),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5315 u22 22),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2355,(R Z6246 u92 92),Z2355,Z2355⟩,⟨Z3222,Z7081,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4752 u22 22) u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1553,Z5492,Z1553,Z1553⟩,⟨(R u49 Z2543 49),Z6566,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R Z7238 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4858 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1905 102),Z5819,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2806,(R Z6754 u82 82),Z2806,Z2806⟩,⟨Z3665,(R Z7640 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,(R Z4006 u72 72),Z139,Z139⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5205 u22 22),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2183 u108 108),(R Z6102 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6976 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4361,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1389 u92 92),(R Z5365 u22 22),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2383 102),Z6311,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3253 127),Z7120,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z696,(R Z4778 u72 72),Z696,Z696⟩,⟨(R (R Z1657 u88 88) u92 92),Z5605,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2608 49),Z6607,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3472,(R Z7282 u82 82),Z3472,Z3472⟩⟩,⟨⟨Z922,(R Z4897 u72 72),Z922,Z922⟩,⟨Z1989,Z5846,Z1989,Z1989⟩,⟨(R u24 Z2863 24),(R Z6818 u92 92),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3739,(R Z7664 u92 92),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,Z7722,(R u65 Z21 65)⟩,⟨Z973,(R Z5083 u22 22),Z973,Z973⟩,⟨Z2109,(R Z5963 u82 82),Z2109,Z2109⟩,⟨(R u113 Z2956 113),Z6845,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4176,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1187 24),Z5260,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6163 u118 118),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3128 63),Z7008,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4544,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1490,(R Z5411 u22 22),Z1490,Z1490⟩,⟨(R u44 Z2467 44),(R Z6478 u92 92),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3274 63),Z7159,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4802 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1772 36),Z5690,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2680,Z6698,Z2680,Z2680⟩,⟨Z3557,(R Z7395 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3856,Z7765,(R u1 Z39 1)⟩,⟨Z990,Z5131,Z990,Z990⟩,⟨(R u44 Z2139 44),Z6027,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u90 Z2998 90),Z6895,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4268 u22 22),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u90 Z1264 90),Z5300,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2328,(R Z6210 u82 82),Z2328,Z2328⟩,⟨Z3194,(R Z7049 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z602 76),Z4672,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u90 Z1532 90),Z5451,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2529 113),Z6540,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z7217 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z758,(R Z4841 u72 72),Z758,Z758⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5737,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2738 113),(R Z6729 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,Z7582,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3930,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1058,Z5186,Z1058,Z1058⟩,⟨Z2155,Z6071,Z2155,Z2155⟩,⟨(R u63 Z3025 63),Z6929,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4310 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5324 u22 22),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2364,Z6256,Z2364,Z2364⟩,⟨(R Z3227 u118 118),Z7106,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4761 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5499,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6571,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z7245 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4879 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5824,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2826 63),(R (R Z6762 u82 82) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3682,(R Z7646 u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4024 u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5211,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2187,(R Z6122 u92 92),Z2187,Z2187⟩,⟨(R u44 Z3074 44),(R Z6981 u92 92),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z455,Z4444,Z455,Z455⟩,⟨Z1401,(R Z5370 u22 22),Z1401,Z1401⟩,⟨(R u102 Z2388 102),Z6336,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3257 127),(R Z7126 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z707,(R Z4782 u72 72),Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5635,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6618,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3493,(R (R Z7290 u82 82) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z949,(R Z4901 u72 72),Z949,Z949⟩,⟨(R u104 Z2004 104),Z5850,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2891 104),(R Z6823 u92 92),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3745,(R (R Z7676 u92 92) u118 118),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R Z7730 u118 118),(R u65 Z25 65)⟩,⟨(R u24 Z977 24),(R Z5087 u22 22),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2116,Z5987,Z2116,Z2116⟩,⟨Z2966,(R Z6854 u118 118),Z2966,Z2966⟩⟩,⟨⟨Z258,(R Z4191 u22 22),Z258,Z258⟩,⟨(R u24 Z1191 24),Z5264,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6174 u82 82),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3152 127),(R Z7034 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4550,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,(R Z5415 u22 22),Z1495,Z1495⟩,⟨(R Z2503 u108 108),Z6494,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3294 127),Z7169,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4809 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),Z5706,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2688,(R Z6703 u118 118),Z2688,Z2688⟩,⟨Z3582,(R Z7431 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R Z7796 u118 118),(R u1 Z43 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5141,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2143,(R Z6035 u82 82),Z2143,Z2143⟩,⟨Z3005,(R Z6901 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z320 15),(R Z4286 u22 22),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1271 90),Z5306,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2344,(R Z6222 u82 82),Z2344,Z2344⟩,⟨Z3200,(R Z7056 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4688,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u90 Z1537 90),Z5460,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2533 113),Z6554,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,(R (R Z7228 u82 82) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z766 15),(R Z4848 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1892 u38 38),Z5744,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2745 113),Z6738,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3637,Z7596,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3986 u22 22) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1065,(R Z5193 u22 22),Z1065,Z1065⟩,⟨Z2169,Z6087,Z2169,Z2169⟩,⟨Z3042,Z6943,Z3042,Z3042⟩⟩,⟨⟨(R u1 Z424 1),Z4328,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1349,(R Z5345 u22 22),Z1349,Z1349⟩,⟨(R Z2372 u38 38),Z6278,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3239 63),(R Z7110 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z680,(R Z4766 u72 72),Z680,Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5506,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z6588,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,(R Z7251 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4885 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1957 102),Z5829,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2841 127),Z6775,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3697,(R Z7651 u92 92),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4036 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1133 24),Z5220,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u44 Z2192 44),Z6132,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u44 Z3087 44),Z6988,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4488,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5393 u22 22),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u102 Z2392 102),Z6410,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3261 127),Z7134,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z714,(R (R Z4787 u22 22) u72 72),Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5641,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6627,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,(R Z7332 u92 92),Z3500,Z3500⟩⟩,⟨⟨Z960,Z5058,Z960,Z960⟩,⟨Z2029,Z5858,Z2029,Z2029⟩,⟨(R u49 Z2914 49),(R Z6828 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3756,(R Z7684 u92 92),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,Z7691,(R u1 Z6 1)⟩,⟨Z965,Z5068,Z965,Z965⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),Z5870,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R u113 Z2940 113),Z6836,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4048 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,Z5243,Z1168,Z1168⟩,⟨Z2230,Z6147,Z2230,Z2230⟩,⟨(R (R Z3120 u92 92) u108 108),Z6993,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z489 76),Z4532,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1469,(R Z5401 u22 22),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6438,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),Z7142,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z720,(R (R Z4794 u22 22) u72 72),Z720,Z720⟩,⟨(R u102 Z1755 102),Z5658,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2647,(R Z6667 u118 118),Z2647,Z2647⟩,⟨Z3525,(R Z7342 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,Z7740,(R u65 Z31 65)⟩,⟨(R u24 Z983 24),Z5099,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2131,Z5996,Z2131,Z2131⟩,⟨(R Z2989 u26 26),(R Z6883 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z281,Z4245,Z281,Z281⟩,⟨(R u24 Z1202 24),Z5289,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6195 u82 82),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u127 Z3164 127),(R Z7040 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4652,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1503,Z5436,Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R Z6527 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R Z7178 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4827 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5728,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R Z2698 u100 100),Z6713,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3595,Z7458,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,Z7850,(R u65 Z65 65)⟩,⟨(R Z1045 u22 22),Z5168,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 Z2148 44),Z6062,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z3010 90),(R Z6911 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4298 u22 22),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),Z5311,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2351,(R Z6231 u82 82),Z2351,Z2351⟩,⟨Z3215,Z7067,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),Z4716,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1544 90),Z5486,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2540 113),(R Z6562 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R (R Z7235 u82 82) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z787 79),(R Z4855 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1899 102),Z5751,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6748 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3651,Z7629,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4000 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1074,(R Z5202 u22 22),Z1074,Z1074⟩,⟨Z2180,(R Z6095 u118 118),Z2180,Z2180⟩,⟨(R u127 Z3056 127),(R Z6972 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4358,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R Z5359 u22 22),Z1381,Z1381⟩,⟨(R u102 Z2379 102),Z6290,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3250 127),(R Z7117 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z693,(R Z4772 u72 72),Z693,Z693⟩,⟨(R (R Z1653 u88 88) u92 92),Z5597,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2594,(R Z6596 u118 118),Z2594,Z2594⟩,⟨Z3464,(R (R Z7263 u82 82) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R Z888 u26 26),(R Z4891 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1968 102),Z5841,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2852 127),(R Z6791 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3730,(R Z7659 u92 92),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,Z7702,(R u1 Z18 1)⟩,⟨Z970,Z5072,Z970,Z970⟩,⟨Z2105,Z5955,Z2105,Z2105⟩,⟨(R u113 Z2952 113),Z6840,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4148,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),Z5255,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2240 u108 108),Z6158,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,Z7000,Z3124,Z3124⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4541,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1479,(R Z5408 u22 22),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6456 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),Z7148,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4798 u22 22) u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z5681,Z1765,Z1765⟩,⟨(R u36 Z2667 36),(R Z6694 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3547,Z7361,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,Z7758,(R u1 Z36 1)⟩,⟨(R u24 Z987 24),Z5120,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2136,Z6018,Z2136,Z2136⟩,⟨Z2994,Z6891,Z2994,Z2994⟩⟩,⟨⟨(R u102 Z291 102),(R Z4256 u22 22),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1259 u26 26),Z5296,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2319,(R Z6200 u82 82),Z2319,Z2319⟩,⟨Z3177,(R Z7044 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),Z4663,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1527 90),Z5446,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2526 113),Z6536,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R (R Z7186 u82 82) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),(R Z4836 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5734,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2706 49),Z6721,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3615,(R Z7568 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3884,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1052,Z5176,Z1052,Z1052⟩,⟨(R u44 Z2152 44),Z6067,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3019 63),(R Z6916 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u24 Z367 24),(R Z4303 u22 22),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5316 u22 22),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2358,Z6250,Z2358,Z2358⟩,⟨(R Z3224 u118 118),Z7097,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4753 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5495,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z6567,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3403,(R Z7239 u82 82),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z794 79),(R Z4876 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1906 102),Z5820,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2814 63),(R Z6755 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3666,(R Z7642 u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,(R Z4008 u72 72),Z141,Z141⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5206 u22 22),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R Z2184 u108 108),(R Z6103 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6978 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4363,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1390 u92 92),(R Z5366 u22 22),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2385 102),Z6314,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3254 127),Z7122,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z697,(R Z4779 u72 72),Z697,Z697⟩,⟨Z1659,Z5607,Z1659,Z1659⟩,⟨(R u49 Z2609 49),Z6614,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3488,(R Z7287 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z940,(R Z4898 u72 72),Z940,Z940⟩,⟨Z1990,Z5847,Z1990,Z1990⟩,⟨(R u24 Z2872 24),(R Z6819 u92 92),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3741,(R (R Z7665 u92 92) u118 118),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,Z7727,(R u65 Z22 65)⟩,⟨Z974,(R Z5084 u22 22),Z974,Z974⟩,⟨Z2110,Z5966,Z2110,Z2110⟩,⟨(R u113 Z2958 113),(R Z6846 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4184,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1188 24),Z5261,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u44 Z2245 44),Z6166,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3136 63),Z7010,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z512,Z4545,Z512,Z512⟩,⟨Z1491,(R Z5412 u22 22),Z1491,Z1491⟩,⟨(R Z2478 u40 40),(R Z6482 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3291 127),(R Z7161 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4806 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,Z5691,Z1791,Z1791⟩,⟨Z2682,Z6699,Z2682,Z2682⟩,⟨Z3560,(R Z7397 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7766 u118 118),(R u1 Z40 1)⟩,⟨Z1006,Z5134,Z1006,Z1006⟩,⟨(R u44 Z2140 44),Z6030,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u90 Z3001 90),Z6897,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z300,(R Z4270 u22 22),Z300,Z300⟩,⟨(R u90 Z1265 90),Z5301,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2331,(R Z6218 u82 82),Z2331,Z2331⟩,⟨Z3195,(R Z7050 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4676,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R u90 Z1533 90),Z5452,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2530 113),Z6546,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R Z7218 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),(R Z4845 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1834 36),Z5739,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2739 113),(R Z6731 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,Z7587,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3931,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1059,Z5189,Z1059,Z1059⟩,⟨Z2156,Z6078,Z2156,Z2156⟩,⟨(R u63 Z3035 63),(R Z6930 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4312 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R Z5325 u22 22),Z1341,Z1341⟩,⟨Z2367,Z6259,Z2367,Z2367⟩,⟨(R Z3228 u118 118),(R Z7107 u92 92),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4763 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5503,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z6579,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R (R Z7246 u82 82) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4881 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5825,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2834 127),(R Z6763 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3684,(R Z7648 u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4028 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z5215,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R Z2188 u108 108),Z6127,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3075,Z6982,Z3075,Z3075⟩⟩,⟨⟨Z459,Z4456,Z459,Z459⟩,⟨Z1403,(R Z5371 u22 22),Z1403,Z1403⟩,⟨(R u102 Z2389 102),Z6338,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3258 127),Z7128,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z708,(R Z4783 u72 72),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5636,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z6619,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3495,(R Z7291 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z950,(R Z4902 u72 72),Z950,Z950⟩,⟨(R u104 Z2007 104),Z5851,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2902 104),(R Z6825 u92 92),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3746,(R Z7677 u92 92),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,Z7731,(R u65 Z26 65)⟩,⟨Z979,Z5090,Z979,Z979⟩,⟨Z2119,Z5990,Z2119,Z2119⟩,⟨Z2971,(R Z6861 u118 118),Z2971,Z2971⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4192 u22 22),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u24 Z1192 24),Z5265,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6182 u82 82),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3153 127),Z7035,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4552,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1496,(R Z5416 u22 22),Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6495,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),Z7171,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4810 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),Z5707,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2691,Z6706,Z2691,Z2691⟩,⟨Z3585,(R (R Z7432 u92 92) u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R Z7817 u118 118),(R u1 Z44 1)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5144,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2144,Z6038,Z2144,Z2144⟩,⟨(R u90 Z3006 90),(R (R Z6905 u82 82) u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4288 u22 22),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,Z5307,Z1280,Z1280⟩,⟨Z2345,(R Z6223 u82 82),Z2345,Z2345⟩,⟨Z3201,Z7057,Z3201,Z3201⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4692,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R u90 Z1538 90),Z5461,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2534 113),Z6555,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3372,(R (R Z7229 u82 82) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z767 15),(R Z4851 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1893 u38 38),Z5747,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2750 u118 118),Z6739,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3639,Z7599,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3988 u22 22) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1069,(R Z5195 u22 22),Z1069,Z1069⟩,⟨Z2170,Z6088,Z2170,Z2170⟩,⟨(R u127 Z3045 127),Z6961,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4348,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1355,(R Z5349 u22 22),Z1355,Z1355⟩,⟨Z2375,Z6280,Z2375,Z2375⟩,⟨(R u63 Z3244 63),(R Z7112 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z686,(R Z4767 u72 72),Z686,Z686⟩,⟨Z1606,Z5507,Z1606,Z1606⟩,⟨(R u113 Z2569 113),Z6590,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3456,(R Z7254 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4886 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1959 102),Z5833,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2846 127),(R Z6777 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3701,(R Z7652 u92 92),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4038 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1135 24),Z5221,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u44 Z2199 44),Z6135,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u44 Z3091 44),Z6989,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z484 u26 26),Z4492,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5394 u22 22),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u102 Z2394 102),Z6411,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3263 127),(R Z7135 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,(R (R Z4788 u22 22) u72 72),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5648,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6658,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3506,(R Z7333 u92 92),Z3506,Z3506⟩⟩,⟨⟨Z961,Z5060,Z961,Z961⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5863,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2920 49),Z6829,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3758,(R (R Z7685 u92 92) u118 118),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,Z7693,(R u1 Z7 1)⟩,⟨Z966,Z5069,Z966,Z966⟩,⟨Z2083,Z5872,Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R Z6837 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4128 u22 22),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1174,Z5246,Z1174,Z1174⟩,⟨(R Z2236 u108 108),Z6154,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3121 u92 92) u108 108),Z6995,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z496 76),Z4536,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1470,(R Z5404 u22 22),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6446,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7143 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z721,(R (R Z4795 u22 22) u72 72),Z721,Z721⟩,⟨(R u102 Z1756 102),Z5659,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u36 Z2653 36),Z6670,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3536,Z7350,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R Z7746 u118 118),(R u65 Z32 65)⟩,⟨Z984,Z5100,Z984,Z984⟩,⟨Z2133,Z5999,Z2133,Z2133⟩,⟨(R Z2990 u26 26),(R Z6884 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u102 Z282 102),Z4246,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5292,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2295,(R Z6196 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4656,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,Z5439,Z1504,Z1504⟩,⟨(R u49 Z2519 49),Z6530,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3300 127),(R Z7180 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4831 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1821 36),Z5730,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2699 u100 100),(R Z6714 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3596,(R Z7459 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7851 u118 118),(R u65 Z66 65)⟩,⟨(R Z1046 u22 22),Z5173,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2149 44),Z6063,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z3011 90),(R Z6913 u82 82),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4300 u22 22),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1333 90),Z5312,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2352,Z6234,Z2352,Z2352⟩,⟨Z3216,(R Z7070 u92 92),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),Z4720,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1545 90),Z5490,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2541,(R Z6563 u118 118),Z2541,Z2541⟩,⟨Z3392,(R (R (R Z7236 u82 82) u92 92) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z788 79),(R Z4856 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1900 102),Z5752,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6752 u82 82) u92 92),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3661,Z7631,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4002 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1075,(R Z5203 u22 22),Z1075,Z1075⟩,⟨Z2181,Z6098,Z2181,Z2181⟩,⟨(R u127 Z3057 127),(R Z6973 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4359,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R Z5360 u22 22),Z1382,Z1382⟩,⟨Z2380,Z6291,Z2380,Z2380⟩,⟨(R u127 Z3251 127),Z7118,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z694,(R Z4773 u72 72),Z694,Z694⟩,⟨(R Z1655 u92 92),Z5601,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2597 49),Z6599,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R Z7264 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4892 u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5843,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2855,Z6792,Z2855,Z2855⟩,⟨Z3733,(R Z7661 u92 92),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,Z7708,(R u65 Z19 65)⟩,⟨(R u24 Z971 24),(R Z5077 u22 22),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2107,Z5959,Z2107,Z2107⟩,⟨(R u113 Z2953 113),Z6842,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4164,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),Z5256,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,Z6159,Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z7006,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z500 76),Z4542,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1481,(R Z5409 u22 22),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6459 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),(R Z7150 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4800 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1770 36),Z5683,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2669,(R Z6695 u118 118),Z2669,Z2669⟩,⟨Z3553,Z7374,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3849,Z7763,(R u1 Z37 1)⟩,⟨(R u24 Z988 24),Z5125,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u44 Z2137 44),Z6019,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u90 Z2995 90),Z6892,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4264 u22 22),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1260 u26 26),Z5297,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2326,(R Z6202 u82 82),Z2326,Z2326⟩,⟨Z3183,(R Z7045 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z557 79),Z4664,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1528,Z5448,Z1528,Z1528⟩,⟨(R u113 Z2527 113),Z6538,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R Z7198 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R Z4837 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1828 36),Z5735,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2707 49),Z6722,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3616,(R Z7577 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨Z1053,Z5177,Z1053,Z1053⟩,⟨Z2153,Z6068,Z2153,Z2153⟩,⟨(R u63 Z3023 63),(R Z6920 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4304 u22 22),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5320 u22 22),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2360,Z6254,Z2360,Z2360⟩,⟨(R Z3225 u118 118),Z7098,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4756 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5496,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z6568,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,(R Z7240 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z811,(R Z4877 u72 72),Z811,Z811⟩,⟨Z1911,Z5822,Z1911,Z1911⟩,⟨(R u63 Z2823 63),(R Z6760 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3670,(R Z7643 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4018 u72 72),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z5207 u22 22),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R Z2185 u108 108),Z6106,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3068,(R Z6979 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),Z4364,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1392 u92 92),(R Z5367 u22 22),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2386,Z6315,Z2386,Z2386⟩,⟨(R u127 Z3255 127),Z7124,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z702,(R Z4780 u72 72),Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5628,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6615,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,(R (R Z7288 u82 82) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z941,(R Z4899 u72 72),Z941,Z941⟩,⟨(R Z2001 u40 40),Z5848,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u24 Z2874 24),(R Z6820 u92 92),(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3742,(R Z7666 u92 92),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3814,(R Z7728 u118 118),(R u65 Z23 65)⟩,⟨(R u24 Z975 24),(R Z5085 u22 22),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2112,Z5979,Z2112,Z2112⟩,⟨Z2961,Z6852,Z2961,Z2961⟩⟩,⟨⟨Z244,(R Z4189 u22 22),Z244,Z244⟩,⟨(R u24 Z1189 24),Z5262,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6168,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3140 63),(R Z7014 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4547,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1493,(R Z5413 u22 22),Z1493,Z1493⟩,⟨(R u104 Z2494 104),(R (R Z6487 u92 92) u118 118),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3292 127),Z7162,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4807 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z5692,Z1808,Z1808⟩,⟨Z2684,Z6700,Z2684,Z2684⟩,⟨Z3575,Z7422,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R Z7768 u118 118),(R u1 Z41 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5135,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2141,Z6031,Z2141,Z2141⟩,⟨Z3002,(R Z6899 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z308 15),(R Z4272 u22 22),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1267 90),Z5303,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2342,(R Z6219 u82 82),Z2342,Z2342⟩,⟨Z3196,(R (R Z7051 u82 82) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4680,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1534,Z5457,Z1534,Z1534⟩,⟨(R u113 Z2531 113),Z6547,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R Z7226 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z761 15),(R Z4846 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5740,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2743 113),(R Z6736 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,Z7588,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3978 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,Z5191,Z1063,Z1063⟩,⟨Z2167,Z6079,Z2167,Z2167⟩,⟨(R u63 Z3036 63),Z6931,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4322,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R Z5326 u22 22),Z1343,Z1343⟩,⟨(R Z2369 u38 38),Z6262,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3229 u118 118),(R Z7108 u92 92),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z669,(R Z4764 u72 72),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5504,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6580,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3428,(R Z7247 u82 82),Z3428,Z3428⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4882 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5827,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2837 127),(R Z6767 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3686,(R Z7649 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4032 u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1129,Z5218,Z1129,Z1129⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨(R u44 Z3085 44),Z6983,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z481 u12 12),Z4470,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1412,(R Z5372 u22 22),Z1412,Z1412⟩,⟨Z2390,Z6346,Z2390,Z2390⟩,⟨(R u127 Z3259 127),Z7131,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z710,(R (R Z4784 u22 22) u72 72),Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5637,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6623 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3496,(R (R Z7292 u82 82) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z951,(R Z4903 u72 72),Z951,Z951⟩,⟨(R u104 Z2009 104),Z5852,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6826 u92 92),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3747,(R Z7682 u92 92),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,Z7737,(R u65 Z27 65)⟩,⟨Z980,Z5091,Z980,Z980⟩,⟨Z2121,Z5991,Z2121,Z2121⟩,⟨Z2977,Z6873,Z2977,Z2977⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4240,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u24 Z1199 24),Z5266,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u44 Z2254 44),(R (R Z6186 u82 82) u92 92),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3154 127),(R Z7036 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4624,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1497,(R Z5417 u22 22),Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6503,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),(R Z7172 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4811 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1814 u100 100),Z5725,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2694 u100 100),Z6707,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3589,Z7441,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,Z7839,(R u1 Z45 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5145,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2145,Z6042,Z2145,Z2145⟩,⟨(R u90 Z3007 90),(R Z6906 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4290 u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,Z5308,Z1287,Z1287⟩,⟨Z2347,(R (R Z6226 u82 82) u118 118),Z2347,Z2347⟩,⟨Z3209,Z7060,Z3209,Z3209⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4694,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R u90 Z1539 90),Z5462,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2535 113),Z6556,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,(R (R Z7230 u82 82) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z768 15),(R Z4852 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),Z5748,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2755,Z6742,Z2755,Z2755⟩,⟨Z3641,Z7604,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3990 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1070,(R Z5196 u22 22),Z1070,Z1070⟩,⟨Z2171,Z6090,Z2171,Z2171⟩,⟨(R u127 Z3049 127),Z6962,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z429,Z4354,Z429,Z429⟩,⟨Z1361,(R Z5350 u22 22),Z1361,Z1361⟩,⟨(R u102 Z2376 102),Z6282,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3247 63),(R Z7114 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,(R (R Z4768 u22 22) u72 72),Z688,Z688⟩,⟨(R u24 Z1617 24),Z5508,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2570 113),Z6591,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3458,(R (R Z7255 u82 82) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4887 u72 72),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5834,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2847 127),(R Z6781 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3703,(R Z7656 u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4040 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1136 24),Z5235,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2203,Z6137,Z2203,Z2203⟩,⟨Z3099,(R Z6990 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4500,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1447,(R Z5397 u22 22),Z1447,Z1447⟩,⟨Z2397,Z6412,Z2397,Z2397⟩,⟨Z3264,Z7136,Z3264,Z3264⟩⟩,⟨⟨Z717,(R (R Z4791 u22 22) u72 72),Z717,Z717⟩,⟨Z1712,Z5655,Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6659,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R Z7335 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z962,Z5061,Z962,Z962⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5864,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2921 49),Z6830,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3759,(R Z7686 u92 92),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27789 ok27789)
