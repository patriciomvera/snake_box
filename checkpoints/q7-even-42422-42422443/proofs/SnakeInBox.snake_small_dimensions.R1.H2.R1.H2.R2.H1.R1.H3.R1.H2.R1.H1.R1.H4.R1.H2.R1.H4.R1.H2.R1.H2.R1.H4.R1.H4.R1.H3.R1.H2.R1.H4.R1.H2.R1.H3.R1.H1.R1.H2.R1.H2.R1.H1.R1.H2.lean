import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s41484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 111060607123476) (lf 57349)) (node (lf 8191210140627507527822) (lf 1135043456478969976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 97926681079912863791333380) (lf 9298059832039456702516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196226605860028488) (lf 846770194809847850) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9731907719) (lf 3359067) (lf 107763280150566) (lf 9731907719)) (node (lf 1053944578863022218) (lf 8265069165716397735952) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1053955576127045770) (lf 981894675969966152) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16309182643) (lf 1004413780866187334) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784712) (lf 89619861962768) (lf 134152767569976) (lf 1224996691971784712)) (node (lf 33538661720085) (lf 1116994970222805016) (lf 33538661720085) (lf 33538661720085)) (node (lf 7986667591) (lf 9298276025712291807322) (lf 7986667591) (lf 7986667591)) (node (lf 1153058410180968632) (lf 882780298319003656) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 84626873552489231146975240) (lf 963865988708352046) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11585104750433446281242) (lf 963856087936237596) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 17248821409) (lf 747678908379611156) (lf 17248821409) (lf 17248821409)) (node (lf 1056881) (lf 6936804511016068513804) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1204363) (lf 3350935) (lf 846774590507466788) (lf 1204363)) (node (lf 1335331) (lf 6420169578360718196752) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 9150548929844295155764) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 945860937054306354) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3228003) (lf 107763548586026) (lf 11476885643)) (node (lf 11745452199) (lf 9298275985030361579536) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 9150566955237920948296) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028069) (lf 1044946171204460618) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422773267) (lf 100059182293016) (lf 9003056046445689634876) (lf 3422773267)) (node (lf 1098981675520925874) (lf 138546787221528) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5839069209) (lf 860288693024784392) (lf 5839069209) (lf 5839069209)) (node (lf 16846119099) (lf 6936804508817045258248) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 1008913531129298998) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 9150593952646429409308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 81370236551188) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 107761535320076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 1044938474622779428) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 810727102864588816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528713) (lf 8855337975369133785142) (lf 4899528713) (lf 4899528713)) (node (lf 16175194287) (lf 945860937456959544) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 3178869) (lf 107764085456946) (lf 86321394720901)) (node (lf 63225878437907) (lf 900815587817930776) (lf 63225878437907) (lf 63225878437907)) (node (lf 123159128375440) (lf 1080981565829988428) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712130803) (lf 778332) (lf 16712130803) (lf 16712130803))) (node (node (lf 83417800140907063963435012) (lf 113260637044760) (lf 134153975529546) (lf 83417800140907063963435012)) (node (lf 135802102669479) (lf 1117015860944044056) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 105012488011784) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468896956) (lf 115457848393736) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 103914386186389) (lf 1135017068199903304) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094074909) (lf 927837185985052718) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 108864469516324) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 882786895388770324) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 16375513124) (lf 13355786375)) (node (lf 1908921) (lf 900799095412162576) (lf 1908921) (lf 1908921)) (node (lf 1044945627757707400) (lf 8265042167208377647162) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974505) (lf 1098983325056270396) (lf 1974505) (lf 1974505))) (node (node (lf 5301985295) (lf 3539325) (lf 846777891189915704) (lf 5301985295)) (node (lf 33538930286643) (lf 1116991671687872536) (lf 33538930286643) (lf 33538930286643)) (node (lf 16309248211) (lf 8265123242996786741326) (lf 16309248211) (lf 16309248211)) (node (lf 8121131065) (lf 6936606350433440595976) (lf 8121131065) (lf 8121131065))) (node (node (lf 5838675991) (lf 837759151358033948) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 819740899189112860) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861196) (lf 1004400582834143244) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056383) (lf 945832893064970252) (lf 2056383) (lf 2056383))) (node (node (lf 221199) (lf 1008923975214694486) (lf 221199) (lf 221199)) (node (lf 175925887434784) (lf 7896026217641687826484) (lf 175925887434784) (lf 175925887434784)) (node (lf 15638257831) (lf 1826852) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 97866467393556) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155655) (lf 3391797) (lf 9003056024455457079316) (lf 155655)) (node (lf 270365) (lf 810727101253746704) (lf 270365) (lf 270365)) (node (lf 13490495621) (lf 1008905279020564532) (lf 13490495621) (lf 13490495621)) (node (lf 15638257865) (lf 909832139498405930) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490069641) (lf 3244381) (lf 11140825126) (lf 13490069641)) (node (lf 4093992973) (lf 8265105194513416765456) (lf 4093992973) (lf 4093992973)) (node (lf 42336231399437) (lf 1135017065582264392) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867061) (lf 122608834805830) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187983) (lf 1008895936393117712) (lf 9002893916859104002108) (lf 1187983)) (node (lf 93091568025198314593337364) (lf 963880277192015896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 9298276037806919712880) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 1098953083654012936) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 837768497676632116) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 1116978477548535836) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 860288693830090772) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 828739303424589836) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3473729) (lf 1044932977064558628) (lf 1597587)) (node (lf 417827) (lf 7600761199080276983824) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 9150566944242804670516) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 1044932977064927282) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3211625) (lf 127554758180906) (lf 1155085)) (node (lf 16040452263) (lf 837755296490422296) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092016033906830) (lf 9298167929425630068808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641205941) (lf 1099000918181838922) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10403094675) (lf 102265520603160) (lf 115461874925636) (lf 10403094675)) (node (lf 1499191) (lf 1117005965339246616) (lf 1499191) (lf 1499191)) (node (lf 8120967193) (lf 1004406080123928584) (lf 8120967193) (lf 8120967193)) (node (lf 14020102025499227619388) (lf 8560117987306438590472) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 15944730714125) (lf 1008908582051905594) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 9298275991627431346204) (lf 4094124061) (lf 4094124061)) (node (lf 1892515) (lf 12819005460) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 111060070252556) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 13153894436) (lf 10000375941)) (node (lf 15503581351) (lf 9150395787665754980368) (lf 15503581351) (lf 15503581351)) (node (lf 57729259970569) (lf 963870381587398710) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 1044936275599810616) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771571798154) (lf 3342709) (lf 9002902918560800620594) (lf 85771571798154)) (node (lf 100617462112403) (lf 981880382318559256) (lf 100617462112403) (lf 100617462112403)) (node (lf 131956429357200) (lf 1080983764853276748) (lf 131956429357200) (lf 131956429357200)) (node (lf 16577880279) (lf 15570821224) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836931262867980292) (lf 117660831105048) (lf 15570108508) (lf 10182836931262867980292)) (node (lf 135801968418967) (lf 1135043453861691416) (lf 135801968418967) (lf 135801968418967)) (node (lf 1126021967331803290) (lf 1044909887320743944) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007727) (lf 134149546344456) (lf 1007727) (lf 1007727))) (node (node (lf 103914654638221) (lf 123156241842252) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399665309) (lf 1116988373153185838) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443547845) (lf 111057050353700) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 1098959680723779604) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 93469628776486) (lf 13355901063)) (node (lf 1400875) (lf 8855337954478412857360) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 963872580610654266) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679219) (lf 1004413780731969604) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 3506559) (lf 7305793459875714990136) (lf 11745222795)) (node (lf 33538661834789) (lf 927841584031383576) (lf 33538661834789) (lf 33538661834789)) (node (lf 14161584277) (lf 9298167932724164952142) (lf 14161584277) (lf 14161584277)) (node (lf 136905775554793) (lf 76974940848136) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 981891931620196380) (lf 12282159239) (lf 12282159239)) (node (lf 8120639513) (lf 8264979100320919928860) (lf 8120639513) (lf 8120639513)) (node (lf 794719) (lf 1004410478438940684) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 1098955282677268492) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 1135024766928781398) (lf 1319067) (lf 1319067)) (node (lf 175930450837536) (lf 9297978767246163886132) (lf 175930450837536) (lf 175930450837536)) (node (lf 16577781927) (lf 882796792805621798) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 101165002326036) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 891803990382395428) (lf 1138821)) (node (lf 6509830169) (lf 79169937670160) (lf 6509830169) (lf 6509830169)) (node (lf 47834057990151) (lf 7896134304032744914996) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803273) (lf 860288695843356722) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5033271307) (lf 3408225) (lf 6936777505910978658346) (lf 5033271307)) (node (lf 164930770993164) (lf 8855419019271705673744) (lf 164930770993164) (lf 164930770993164)) (node (lf 1495245658989871116) (lf 9298086864632337252424) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 13724936101522781798452) (lf 13288333382) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10805715085) (lf 1134986279256350736) (lf 8560199080687033729084) (lf 10805715085)) (node (lf 103915996995733) (lf 1117002666804314136) (lf 103915996995733) (lf 103915996995733)) (node (lf 999917328870719638) (lf 105012487553032) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 7231889363602151653384) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 1008913530995081268) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 8043744272225569259548) (lf 102816351084699) (lf 102816351084699)) (node (lf 843811) (lf 882786897200971796) (lf 843811) (lf 843811)) (node (lf 1157563659344281824) (lf 7231970430594467725324) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 882806686598234148) (lf 1409359877)) (node (lf 3557072901) (lf 7379481334988652527632) (lf 3557072901) (lf 3557072901)) (node (lf 8486430125394151096454) (lf 9298167918430513791028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211051) (lf 1099000916571226162) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140957189) (lf 3285391) (lf 101167015591986) (lf 1140957189)) (node (lf 1433745) (lf 963856087935844376) (lf 1433745) (lf 1433745)) (node (lf 16175079631) (lf 963883575726948428) (lf 16175079631) (lf 16175079631)) (node (lf 16980549813) (lf 1044950575089516626) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 109962102112280) (lf 8560199086184591867974) (lf 14161207443)) (node (lf 30239992635415) (lf 1080981565829988376) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248956272664) (lf 891817738707189768) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 14020102025498824769596) (lf 846751502910849032) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 51131384569877) (lf 1116999922454822970) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107771) (lf 9297969756748374245422) (lf 8389107771) (lf 8389107771)) (node (lf 1990851) (lf 1099000914557960212) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 1098955282677727244) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3293515) (lf 1098987168514752548) (lf 1105927)) (node (lf 127005338427527) (lf 8264961079325340647440) (lf 127005338427527) (lf 127005338427527)) (node (lf 110514274869385) (lf 1116992771199696950) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657395039200723048) (lf 1098983324787834936) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973579) (lf 3539321) (lf 1098976173398655026) (lf 1140973579)) (node (lf 102816619585683) (lf 819754091852234776) (lf 102816619585683) (lf 102816619585683)) (node (lf 63228026183699) (lf 1117015860944044108) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577650871) (lf 16376127604) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 123151745310744) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 9297942725255005323292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 1098983321566609416) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 6936642381429482881036) (lf 2105595) (lf 2105595))) (node (node (lf 846764701413228692) (lf 136352529055820) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 103916332548252) (lf 8265105211006091182126) (lf 103916332548252) (lf 103916332548252)) (node (lf 7986815079) (lf 122609640030244) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 6567806583544469602324) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271621) (lf 3408215) (lf 7231952430489609371686) (lf 13745036271621)) (node (lf 90068884532267569981440010) (lf 963849490866470928) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233316286277107722) (lf 1116994970222952506) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577896691) (lf 122608700588100) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 89619861536784) (lf 8560181064089500958776) (lf 13892968591)) (node (lf 64324987412517) (lf 1080963973643681816) (lf 64324987412517) (lf 64324987412517)) (node (lf 14094467220) (lf 8855446079352376918102) (lf 14094467220) (lf 14094467220)) (node (lf 141303956283577) (lf 7231790284410349322248) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13745439023113) (lf 1116982328255512604) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 7600959364060951412764) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 1004418175020449804) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 91268860657676) (lf 2105473) (lf 2105473))) (node (node (lf 1826977) (lf 1135026963804553306) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 9297996781644673400884) (lf 680003) (lf 680003)) (node (lf 66528037642343) (lf 12819152934) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391789) (lf 103364025614356) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 846770192460890148) (lf 1138823)) (node (lf 10805813393) (lf 1008885487810838544) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821732469624815622) (lf 9150512901047276126260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 882803389875388466) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476770955) (lf 3514795) (lf 101166478721066) (lf 11476770955)) (node (lf 1360112928808026126) (lf 9150593946049359642640) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12322848423038629232654) (lf 9150548940839411433544) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 136905641320629) (lf 945866985240674378) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1319057) (lf 107212852920344) (lf 1044938474623041596) (lf 1319057)) (node (lf 134702859493557) (lf 119852807847960) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510272585) (lf 765686709819359240) (lf 6510272585) (lf 6510272585)) (node (lf 16846315739) (lf 7231925392399170682888) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 1135006073083625524) (lf 14698127515) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 8855419025868775440412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 1004413777510744084) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 103363488743436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 12348489764) (lf 2483134469)) (node (lf 30239724199943) (lf 9150368766067990708240) (lf 30239724199943) (lf 30239724199943)) (node (lf 4899528773) (lf 837769591349788726) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 891817741928415288) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946263557) (lf 3482023) (lf 8560136024794692288562) (lf 1946263557)) (node (lf 16107552912) (lf 1116978477548142616) (lf 16107552912) (lf 16107552912)) (node (lf 15101141137) (lf 1117005965339246668) (lf 15101141137) (lf 15101141137)) (node (lf 8121147479) (lf 1098993770618060882) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 10939367448) (lf 127556637229126) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 1080983764853276696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398212635) (lf 1004413776705437704) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975676) (lf 882780299929878536) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663781805736280076) (lf 1008916278633300040) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 7600959373956556062766) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 105015708942372) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 765693303332306964) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 753700) (lf 4765048839)) (node (lf 1908903) (lf 8043618164838932889616) (lf 1908903) (lf 1908903)) (node (lf 15638012101) (lf 9150666024534118629430) (lf 15638012101) (lf 15638012101)) (node (lf 1657395039200723048) (lf 1044940129527726140) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154239499) (lf 3391869) (lf 7231970454783723536440) (lf 3154239499)) (node (lf 8929043885775664726162) (lf 963869282075574296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512453668770955282) (lf 1135043453861691468) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147497) (lf 630578717038575624) (lf 8121147497) (lf 8121147497))) (node (node (lf 810733704834072708) (lf 136352529055768) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655861) (lf 8264952078723155656732) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057741) (lf 105012755988492) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105535) (lf 801717702841630732) (lf 2105535) (lf 2105535))) (node (node (lf 270363) (lf 1008919577168183374) (lf 270363) (lf 270363)) (node (lf 138551150149788) (lf 9298167915131978907694) (lf 138551150149788) (lf 138551150149788)) (node (lf 6912794663) (lf 127556167467044) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 6936777493816350752788) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205138888510980100) (lf 3178841) (lf 846767995585265702) (lf 9740205138888510980100)) (node (lf 129205167022219) (lf 1116971880478769168) (lf 129205167022219) (lf 129205167022219)) (node (lf 129206509461643) (lf 9298167921729048674362) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880275) (lf 13154115652) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 810737552788455440) (lf 115461069619256) (lf 18143082815497)) (node (lf 64325524332597) (lf 102259682131992) (lf 64325524332597) (lf 64325524332597)) (node (lf 16376168596) (lf 9298276023513268551766) (lf 16376168596) (lf 16376168596)) (node (lf 9445854497302812360888) (lf 747672307484622856) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3825410069) (lf 810743601377476654) (lf 3825410069) (lf 3825410069)) (node (lf 33539064487979) (lf 8855337961075482624028) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 14966423564) (lf 1843297) (lf 1843297)) (node (lf 1056893) (lf 6936777489418304241676) (lf 1056893) (lf 1056893))) (node (node (lf 1826971) (lf 1135030262339436640) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 8043681235024925491252) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 860285396771553322) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408175) (lf 107762072190996) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 115458653700116) (lf 155653)) (node (lf 1318945) (lf 1135043458626453624) (lf 1318945) (lf 1318945)) (node (lf 11953940559313576148996) (lf 927840484519936052) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 882810541734133802) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13490004103) (lf 3391835) (lf 891803991859052582) (lf 13490004103)) (node (lf 8633913991695749628042) (lf 9150512881256066826256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053962173196812426) (lf 1008916274136842312) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 945864786217418822) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971768328) (lf 927831143100301328) (lf 7305793462074738245692) (lf 1224996691971768328)) (node (lf 64325524299813) (lf 1135009369000722456) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839052823) (lf 9150666047623862812768) (lf 5839052823) (lf 5839052823)) (node (lf 2056315) (lf 74772964999176) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 981880387217866798) (lf 1269787) (lf 1269787)) (node (lf 11585104750433446215706) (lf 981870486714155036) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140752589668512) (lf 860280997248581652) (lf 140752589668512) (lf 140752589668512)) (node (lf 1056865) (lf 7231952416195958210572) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1335435) (lf 3375425) (lf 882803388063301668) (lf 1335435)) (node (lf 303139) (lf 6641530507245635469328) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 9298122882434240004148) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 1004418177570586674) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3309923) (lf 108863060230186) (lf 13624369291)) (node (lf 11745452175) (lf 783712100156669976) (lf 11745452175) (lf 11745452175)) (node (lf 13893197967) (lf 9298140907827865796680) (lf 13893197967) (lf 13893197967)) (node (lf 16980582645) (lf 13557555274) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570453523) (lf 100066497314840) (lf 134153036005436) (lf 5570453523)) (node (lf 1098979476296319124) (lf 963883575726948376) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120885273) (lf 828737104602660872) (lf 8120885273) (lf 8120885273)) (node (lf 9298289549712696230074) (lf 7231952413996934955016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 1116999922186387510) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 9298167905236374257692) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 122605479362580) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 9002893890470824935436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 12616957988) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 7600869285471334072336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 9150485880549023481910) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 1004418177973239864) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 3195253) (lf 9002893911361545863218) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 95662612267032) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131955221397648) (lf 1117010363385823308) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712130791) (lf 1826908) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 113254932701208) (lf 14093615186) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 1135030259721961496) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126021967331868874) (lf 74773166784520) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056891) (lf 9127559176) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186381) (lf 113260637044812) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107765) (lf 963865983540887598) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 108858027065380) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 891794094777729044) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 6567806593440074252326) (lf 11208351879)) (node (lf 1908873) (lf 7600959357463881646096) (lf 1908873) (lf 1908873)) (node (lf 1663051) (lf 9150485882748046737466) (lf 1663051) (lf 1663051)) (node (lf 2105585) (lf 891820484734795844) (lf 2105585) (lf 2105585))) (node (node (lf 9731956875) (lf 3359103) (lf 8560136028093227171896) (lf 9731956875)) (node (lf 31339638579237) (lf 1135006070465789976) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569875) (lf 9298140911126400680014) (lf 14698569875) (lf 14698569875)) (node (lf 8658034793) (lf 7231754255613330292744) (lf 8658034793) (lf 8658034793))) (node (node (lf 5838921751) (lf 89620667269148) (lf 5838921751) (lf 5838921751)) (node (lf 3825639449) (lf 9150404801462079504412) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406604316) (lf 860288693293219852) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2023663) (lf 76971988254732) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 1008923977362178134) (lf 188431) (lf 188431)) (node (lf 175930450870328) (lf 8264961099116549947444) (lf 175930450870328) (lf 175930450870328)) (node (lf 16040911047) (lf 134153237332004) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 9002812830075578630164) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 134150351650836) (lf 155659)) (node (lf 6509830173) (lf 819734300642705424) (lf 6509830173) (lf 6509830173)) (node (lf 1026930679425286276) (lf 1080962874132234292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 1044940128319766570) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 900799099506311300) (lf 3277149) (lf 127554489745446) (lf 900799099506311300)) (node (lf 4093943821) (lf 9150548910053085855760) (lf 4093943821) (lf 4093943821)) (node (lf 51132458688525) (lf 8043708267617806041160) (lf 51132458688525) (lf 51132458688525)) (node (lf 13724936103172250681444) (lf 1044943978019749958) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88520417976457) (lf 1080953530431176720) (lf 891816086486958140) (lf 88520417976457)) (node (lf 103916265447603) (lf 981894675969933336) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804116164759) (lf 860264503768612872) (lf 135804116164759) (lf 135804116164759)) (node (lf 8255332411) (lf 7231871349203642138632) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959644179) (lf 98966985867316) (lf 3959644179) (lf 3959644179)) (node (lf 103916399583387) (lf 1134992876326453276) (lf 103916399583387) (lf 103916399583387)) (node (lf 827459) (lf 828743701672427540) (lf 827459) (lf 827459)) (node (lf 17249018097) (lf 8560117989505461846028) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 11945787428) (lf 7158066364012550996100)) (node (lf 1368227) (lf 8264843985735028801552) (lf 1368227) (lf 1368227)) (node (lf 127007486173319) (lf 9298140896832749518900) (lf 127007486173319) (lf 127007486173319)) (node (lf 15772246187) (lf 12819251250) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 3260777) (lf 134151828045866) (lf 15944059559947)) (node (lf 16040452239) (lf 900805692213133336) (lf 16040452239) (lf 16040452239)) (node (lf 15101190345) (lf 9150666034429723279432) (lf 15101190345) (lf 15101190345)) (node (lf 16712114357) (lf 115461539463250) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013707411) (lf 102259078152216) (lf 13154091076) (lf 12013707411)) (node (lf 31339772796967) (lf 1135020364117164056) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120770585) (lf 882810539452432392) (lf 8120770585) (lf 8120770585)) (node (lf 114852675792889672658288700) (lf 101164197019656) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143888187405) (lf 1008913531397734458) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107771) (lf 7379508373079091216430) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 9932890132) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 115458116829196) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 1098986069003108388) (lf 13221601413)) (node (lf 12282290311) (lf 9297969740255699828752) (lf 12282290311) (lf 12282290311)) (node (lf 7047028745) (lf 981884780365316150) (lf 7047028745) (lf 7047028745)) (node (lf 16040714415) (lf 12819300408) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771370446980) (lf 3252619) (lf 111062620389426) (lf 85771370446980)) (node (lf 133602945179827) (lf 1008901980485435416) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728595) (lf 1117012562409111628) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 15570108511) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836931263069331460) (lf 119859854393368) (lf 1099005860212703324) (lf 10182836931263069331460)) (node (lf 135801968320663) (lf 783712102170083356) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 12818907144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 666609713080860684) (lf 974959) (lf 974959))) (node (node (lf 103914386137229) (lf 123158389325900) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021045) (lf 8265069182209072152622) (lf 139100906021045) (lf 139100906021045)) (node (lf 134155989721284) (lf 122609103093796) (lf 134155989721284) (lf 134155989721284)) (node (lf 3473693) (lf 6567788569145960087572) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 6936777503711955402790) (lf 13356032135)) (node (lf 3959808043) (lf 9150485859658302554128) (lf 3959808043) (lf 3959808043)) (node (lf 50033081278475) (lf 981886979388571706) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332403) (lf 945863686705791044) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706443) (lf 3539327) (lf 8560172056890246201400) (lf 13892706443)) (node (lf 33538661834773) (lf 963870381587218456) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443400341) (lf 8265123247394833252438) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554745) (lf 666607514057605128) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642887) (lf 1008895937198424092) (lf 14429642887) (lf 14429642887)) (node (lf 11511308765289750364184) (lf 9150422815860589019164) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 778331) (lf 891817738975625228) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 6789149493632830849036) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 1008926174237950042) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 7379535397975390371892) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1004410480183771174) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 9002839851673342902292) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 91265639432228) (lf 1204357)) (node (lf 270353) (lf 927820693310210064) (lf 270353) (lf 270353)) (node (lf 98531217821735768226848834) (lf 8043708256622689763380) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712081641) (lf 1004403883919212594) (lf 16712081641) (lf 16712081641))) (node (node (lf 5033517067) (lf 3440993) (lf 97867943788586) (lf 5033517067)) (node (lf 1433647) (lf 9150566924451595370512) (lf 1433647) (lf 1433647)) (node (lf 1495245658989821964) (lf 8043744296414825070664) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 13724936103172250566708) (lf 14966898758) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1187981) (lf 1134996725959720976) (lf 111063291478076) (lf 1187981)) (node (lf 134702859460787) (lf 1135017065582231576) (lf 134702859460787) (lf 134702859460787)) (node (lf 1108007568553951382) (lf 74773166325768) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 7453250292487068925960) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 1080962877555081268) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 8265105201110486532124) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 891817739512496148) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 7305757406889440149516) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 891813885987192868) (lf 2483101701)) (node (lf 6778429477) (lf 783705505100316688) (lf 6778429477) (lf 6778429477)) (node (lf 8486466154191170060422) (lf 9150666023434607001652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 860290895269298232) (lf 7584211047) (lf 7584211047))) (node (node (lf 1946296333) (lf 3375473) (lf 9002839868166017318962) (lf 1946296333)) (node (lf 1974447) (lf 981870486713761816) (lf 1974447) (lf 1974447)) (node (lf 15101190289) (lf 981897974504865868) (lf 15101190289) (lf 15101190289)) (node (lf 16443547829) (lf 1044950569250971730) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 109955995164696) (lf 111063962566726) (lf 12013756563)) (node (lf 65424633159703) (lf 1117010363385823256) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248285069336) (lf 891787499385962504) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 139105067245757) (lf 8560136001704948105224) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569869) (lf 1135009371618508858) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 9150404811357684154414) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 122606686879780) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 127552744914956) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543577607) (lf 3342667) (lf 13556596772) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 9150404794865009737744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 9150512902146787754038) (lf 15638012103) (lf 15638012103)) (node (lf 1657395039200723048) (lf 1099000916973879352) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973575) (lf 3187075) (lf 127555295051826) (lf 1140973575)) (node (lf 133603213631667) (lf 900818886352863256) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512453668972421186) (lf 1135030259721961548) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9150697582724241866934) (lf 16375513183) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312389) (lf 123158389325848) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 6862999529118679597084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605901) (lf 1099000913752653832) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 7231790286609372577804) (lf 2105591) (lf 2105591))) (node (node (lf 846764701413228684) (lf 138549404860492) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 138551150198964) (lf 9150548926545760272430) (lf 138551150198964) (lf 138551150198964)) (node (lf 7047274567) (lf 12818546724) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 93468420816916) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3424599) (lf 7305739406784581795878) (lf 40133852274697)) (node (lf 102816082649227) (lf 981863889644388368) (lf 102816082649227) (lf 102816082649227)) (node (lf 99740291233317385788735498) (lf 1135009369000869946) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846332147) (lf 1044942878508122180) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 107212047581200) (lf 108863999754296) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 1116992771199516696) (lf 64324987412501) (lf 64324987412501)) (node (lf 16376283284) (lf 9150593984532266614870) (lf 16376283284) (lf 16376283284)) (node (lf 136905641238713) (lf 666607517815701512) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1677910025) (lf 1116999920441557020) (lf 1677910025) (lf 1677910025)) (node (lf 16711622837) (lf 7896107269240841109532) (lf 16711622837) (lf 16711622837)) (node (lf 1827035) (lf 1044940126306500620) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 9002758782482003574796) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 1135026965952036954) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 900818886621462580) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 11140849702) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457325) (lf 9002857866071852417044) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 11408850980) (lf 1204359)) (node (lf 15100813469) (lf 1080943082922508304) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 9298086853637220974644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 1004410480989077554) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3539297) (lf 8560136020396645777450) (lf 13624254603)) (node (lf 1360147563759878158) (lf 9298167898639304491024) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 12322920488879339945998) (lf 9298122893429356281928) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980549875) (lf 1004418179181199434) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 95660598911000) (lf 12617220156) (lf 1204243)) (node (lf 134702591025301) (lf 123151745384472) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120967255) (lf 860285394489851912) (lf 8120967255) (lf 8120967255)) (node (lf 16846315707) (lf 801715506637062152) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 100066497495094) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 9150566931048665137180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 945860935041040404) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 9002857861673805905932) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 1098979471933243428) (lf 4630618117)) (node (lf 56628540203047) (lf 9297942718657935556624) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 900819986133090358) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194347) (lf 891813887665029176) (lf 16175194347) (lf 16175194347))) (node (node (lf 5167489029) (lf 3506545) (lf 103366038880306) (lf 5167489029)) (node (lf 1466419) (lf 1134992876326060056) (lf 1466419) (lf 1466419)) (node (lf 16174882961) (lf 1135020364117164108) (lf 16174882961) (lf 16174882961)) (node (lf 8121147447) (lf 1099000918718709842) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 5100822552) (lf 134153707094086) (lf 1220629)) (node (lf 101717107957927) (lf 1117012562409111576) (lf 101717107957927) (lf 101717107957927)) (node (lf 104575551798932480008470554) (lf 945860934235734024) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606975676) (lf 107761266884616) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663780156267462668) (lf 1080973872671359048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499741) (lf 8265042160611307880494) (lf 499741) (lf 499741)) (node (lf 7047258181) (lf 105015977410596) (lf 7047258181) (lf 7047258181)) (node (lf 3522835) (lf 801722100888141844) (lf 3522835) (lf 3522835)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 134148203970596) (lf 9597689991)) (node (lf 12416508041) (lf 8264979093723850162192) (lf 12416508041) (lf 12416508041)) (node (lf 13490495625) (lf 9298276005921082507318) (lf 13490495625) (lf 13490495625)) (node (lf 202318730371176) (lf 12819333180) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 5301723147) (lf 3416479) (lf 7305757431078695960632) (lf 5301723147)) (node (lf 8929061900174174208146) (lf 981883680853491736) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14698602707) (lf 8043744299713359953998) (lf 14698602707) (lf 14698602707)) (node (lf 8121147449) (lf 6124949611188743929864) (lf 8121147449) (lf 8121147449))) (node (node (lf 1237015) (lf 138549404860440) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 8855247889082935050268) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555702301) (lf 122604942032908) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056439) (lf 828739301008506892) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 1080977171206242382) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 6863008549512073887796) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 127550328922148) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 7231925398996240449556) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205143286557491204) (lf 3211609) (lf 103365233573926) (lf 9740205143286557491204)) (node (lf 837765199679471754) (lf 1134986279256686608) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129207314768011) (lf 9298276008120105762874) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880243) (lf 14966882372) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035172900632860393480) (lf 819744752043212816) (lf 12348784696) (lf 10035172900632860393480)) (node (lf 31339638464533) (lf 927843783054671896) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 8855446081551400173658) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 801715503818375176) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214797321) (lf 837765199141748782) (lf 2214797321) (lf 2214797321)) (node (lf 67624059232299) (lf 9150485866255372320796) (lf 67624059232299) (lf 67624059232299)) (node (lf 8657838173) (lf 1098983321835044876) (lf 8657838173) (lf 8657838173)) (node (lf 8658034801) (lf 7231925394598193938444) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237135) (lf 1135030264486920288) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 8265042163909842763828) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 801734198536060970) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440943) (lf 9002893894868871446548) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 286725) (lf 3309875) (lf 9932865556) (lf 286725)) (node (lf 2214830105) (lf 702640708586242064) (lf 2214830105) (lf 2214830105)) (node (lf 11953940561512599404548) (lf 963869282075770932) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136904835915977) (lf 882798991828877354) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731907717) (lf 3490139) (lf 108862791794726) (lf 9731907717)) (node (lf 4093992997) (lf 9298086833846011674640) (lf 4093992997) (lf 4093992997)) (node (lf 8634058124478159274122) (lf 1080973869248512072) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 945864779774967878) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956877) (lf 963859940119330832) (lf 8560172059089269456956) (lf 9731956877)) (node (lf 64325524299797) (lf 109956263641112) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038389123694614) (lf 9298240000213807661152) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389615723) (lf 1044909887320260616) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378251) (lf 1008901984982138926) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648939) (lf 1008892084881031196) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 860285395295158292) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 7305739392490930634764) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597579) (lf 3408193) (lf 891810587452260388) (lf 1597579)) (node (lf 319523) (lf 7379400270195359711248) (lf 319523) (lf 319523)) (node (lf 127007083520135) (lf 8265123228703135580212) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943787) (lf 105015306584114) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3342691) (lf 111062083518506) (lf 13624500363)) (node (lf 16040452267) (lf 810733698323546136) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 8855446071655795523656) (lf 16040714439) (lf 16040714439)) (node (lf 139104933028021) (lf 13556768842) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82814444134824463330082835) (lf 100060054863896) (lf 108864805060676) (lf 82814444134824463330082835)) (node (lf 1098981675319574676) (lf 1008919572671741976) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120967241) (lf 1004403881100640264) (lf 8120967241) (lf 8120967241)) (node (lf 2072701) (lf 7305739390291907379208) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 1135007172595253302) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124085) (lf 9150666010240467468316) (lf 4094124085) (lf 4094124085)) (node (lf 1990887) (lf 1044940126843371540) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 891789698207891468) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 1098981670956531748) (lf 10000343173)) (node (lf 12282355879) (lf 8264952072126085890064) (lf 12282355879) (lf 12282355879)) (node (lf 7047028805) (lf 9298059833138968330294) (lf 7047028805) (lf 7047028805)) (node (lf 16040943791) (lf 122607895281720) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 3277173) (lf 891810588928819250) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 927837185984806936) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131956429406352) (lf 1135024762163740748) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130775) (lf 134153237332060) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836931263069331474) (lf 117653515821080) (lf 127557442535506) (lf 10182836931263069331474)) (node (lf 100617327796375) (lf 1117024657037197336) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 122604674056200) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1056879) (lf 1098953083654471688) (lf 1056879) (lf 1056879))) (node (node (lf 88521223348365) (lf 117658683621452) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810909) (lf 1008901980485681198) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443580645) (lf 122608834625572) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 1044916484390027284) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3195219) (lf 6789167522324991524902) (lf 13355835527)) (node (lf 15637880969) (lf 8043681215233716191248) (lf 15637880969) (lf 15637880969)) (node (lf 50033081294923) (lf 9298059835337991585850) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990771) (lf 1004411581708681284) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 3383707) (lf 103366441533496) (lf 9731956871)) (node (lf 31339638579221) (lf 900819985864507416) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929206034056095482002) (lf 8855446074954330406990) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121032761) (lf 630578720796672008) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159251) (lf 927831143905607708) (lf 12282159251) (lf 12282159251)) (node (lf 8120639541) (lf 7379535384781250838556) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 1004403881369075724) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023647) (lf 1044912086343516172) (lf 2023647) (lf 2023647))) (node (node (lf 778255) (lf 1117010366271782998) (lf 778255) (lf 778255)) (node (lf 1441222253529727008) (lf 8855256909476329340980) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040911015) (lf 765703202493775910) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 6936804515414115024916) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 828753594659684388) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 837748699420622864) (lf 2214797329) (lf 2214797329)) (node (lf 1630279) (lf 1116991671688069172) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 12819185706) (lf 16712016101) (lf 16712016101))) (node (node (lf 1138699) (lf 3318163) (lf 134151559610406) (lf 1138699)) (node (lf 164929563033612) (lf 9298122862643030704144) (lf 164929563033612) (lf 164929563033612)) (node (lf 51132458639373) (lf 8265069196502723313736) (lf 51132458639373) (lf 51132458639373)) (node (lf 13724936103172250681396) (lf 1044943972181205062) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9731940489) (lf 1116982327450206224) (lf 8560181066288524214332) (lf 9731940489)) (node (lf 101716973740181) (lf 1008916274136809496) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 860268901815189512) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255266907) (lf 91268592222216) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107127827) (lf 963877534721294388) (lf 6107127827) (lf 6107127827)) (node (lf 138001394393259) (lf 7896134290838605381660) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 860290892853379092) (lf 876647) (lf 876647)) (node (lf 17249018081) (lf 101164465455116) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3522881) (lf 1098976173398310948) (lf 1089541)) (node (lf 1400995) (lf 9150287701274697891856) (lf 1400995) (lf 1400995)) (node (lf 8486466157489772093634) (lf 8855446060660679245876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1126030764498567338) (lf 14966734898) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1140957195) (lf 3309929) (lf 6936804531906789441586) (lf 1140957195)) (node (lf 96218744414351) (lf 85767007469592) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174932169) (lf 9298239987019668127816) (lf 16174932169) (lf 16174932169)) (node (lf 16980549861) (lf 115455097012306) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 107214866432024) (lf 127556503011396) (lf 14161191059)) (node (lf 31339772796951) (lf 981902372551442456) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549304248956272712) (lf 882780300131205128) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 14020102025499227422780) (lf 7231970428395444469768) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 33537050976269) (lf 1080966176089964602) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124085) (lf 8264952088618760306734) (lf 4094124085) (lf 4094124085)) (node (lf 1925315) (lf 14966489108) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 1044912086343974924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 108857825738788) (lf 13221666949)) (node (lf 15503646887) (lf 7379517363785671557136) (lf 15503646887) (lf 15503646887)) (node (lf 13490512069) (lf 1008906378532192310) (lf 13490512069) (lf 13490512069)) (node (lf 8855513644349823500462) (lf 12348809272) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771571798148) (lf 3424633) (lf 1044932977064902706) (lf 85771571798148)) (node (lf 102816485367955) (lf 1116988373152940056) (lf 102816485367955) (lf 102816485367955)) (node (lf 63228026216531) (lf 1135026961187029068) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781975) (lf 15571083368) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312403) (lf 123151745048600) (lf 16375513180) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 7600842270470639566876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817037) (lf 9127583752) (lf 53332555817037) (lf 53332555817037)) (node (lf 909407) (lf 6124985642184786214924) (lf 909407) (lf 909407))) (node (node (lf 6936696433977169445004) (lf 131952334995532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021021) (lf 9150512897748741242926) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 115461539381284) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 6936723450620822208532) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3342675) (lf 97867675353126) (lf 7305658333200028598407)) (node (lf 7181033515) (lf 9298059812248247402512) (lf 7181033515) (lf 7181033515)) (node (lf 99739700883462732043010058) (lf 1008908577555447866) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7718199347) (lf 945863680263340100) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 89619861889040) (lf 107764488110136) (lf 11745222791)) (node (lf 64325524299827) (lf 981884780365135896) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443285653) (lf 9150566962934502342742) (lf 16443285653) (lf 16443285653)) (node (lf 136905775456441) (lf 6567707497755597504520) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429905047) (lf 1008913529384468508) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 9297996768450533867548) (lf 12416639157) (lf 12416639157)) (node (lf 778327) (lf 909832137485139980) (lf 778327) (lf 778327)) (node (lf 1827007) (lf 6936723446222775697420) (lf 1827007) (lf 1827007))) (node (node (lf 1319055) (lf 1008926176385433690) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 8264979113515059462196) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 122606687322150) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 7231970434992514236436) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 11140382756) (lf 1335429)) (node (lf 6509830161) (lf 963849490866044944) (lf 6509830161) (lf 6509830161)) (node (lf 98530627489893313900199942) (lf 8265069185507607035956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145161) (lf 860290894866645042) (lf 16175145161) (lf 16175145161))) (node (node (lf 9597722763) (lf 3473761) (lf 9002812842170206535722) (lf 9597722763)) (node (lf 25841409253391) (lf 9298140877041540218896) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 8265105225299742343240) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 1098987173548294214) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805715081) (lf 1134986279256612880) (lf 945859282015502396) (lf 10805715081)) (node (lf 134702322573461) (lf 113254932774936) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553853078) (lf 122604673597448) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 765686709618032648) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 1116991671687872547) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109979) (lf 9150548916650155622428) (lf 138001260109979) (lf 138001260109979)) (node (lf 942115) (lf 891794096455729172) (lf 942115) (lf 942115)) (node (lf 3187075) (lf 7748479264659274694668) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 101161244229668) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 8043564121643404345360) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466157489704943750) (lf 9298239976024551850036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 882810542673657912) (lf 7584211023) (lf 7584211023))) (node (node (lf 42333143965709) (lf 3408241) (lf 7231970451485188653106) (lf 42333143965709)) (node (lf 16174669969) (lf 1008892084880637976) (lf 16174669969) (lf 16174669969)) (node (lf 16174932113) (lf 1008919572671742028) (lf 16174932113) (lf 16174932113)) (node (lf 9298276040563618513076) (lf 14093639762) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161240211) (lf 109964249595928) (lf 13288308806) (lf 14161240211)) (node (lf 11437512781245968695318) (lf 1135024762163740696) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 51133398278219) (lf 909832137216704520) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 103363220307976) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85835946946058649289785356) (lf 109962102145096) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 499765) (lf 7379535394676855488558) (lf 499765) (lf 499765)) (node (lf 8929278100447367282850) (lf 105015306240036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 134149814779916) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 14093533220) (lf 2617319431)) (node (lf 1515687) (lf 9297978747454954586128) (lf 1515687) (lf 1515687)) (node (lf 13490512009) (lf 8855401025763917086774) (lf 13490512009) (lf 13490512009)) (node (lf 202317723713640) (lf 882810542942093372) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 3154255887) (lf 3219847) (lf 9003056040948131495986) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 98961147199512) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470404365078690807826) (lf 1117024657037197388) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2039929) (lf 16376389748) (lf 2039929) (lf 2039929))) (node (node (lf 12147990677) (lf 131954482479128) (lf 12147990677) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 7379508363183486566428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 860268902083624972) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 81373255860236) (lf 2105583) (lf 2105583))) (node (node (lf 846763051944411276) (lf 963883580894396494) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1135011022429913244) (lf 8855446057362144362542) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047274535) (lf 6376095780) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 9002776801278559600660) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9739988966106397196292) (lf 3473751) (lf 101166210285606) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 1008885487811264528) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 8855446063959214129210) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662547) (lf 1044942872669577284) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 734172510832263184) (lf 111063023042616) (lf 1187857)) (node (lf 33538930286629) (lf 1135007169977434136) (lf 33538930286629) (lf 33538930286629)) (node (lf 134154513055892) (lf 9298167937122211463254) (lf 134154513055892) (lf 134154513055892)) (node (lf 141303956185273) (lf 81372987424776) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31337759285257) (lf 1134996726765027356) (lf 31337759285257) (lf 31337759285257)) (node (lf 136351858475188) (lf 8043681221830785957916) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827031) (lf 12818939916) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 93467883945996) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 1117015863829921888) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 7600959377255090946100) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 14966636582) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506477) (lf 882786896999645204) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 1098971775351734308) (lf 1335431)) (node (lf 15100813457) (lf 1116971880478343184) (lf 15100813457) (lf 15100813457)) (node (lf 118211393167559) (lf 8265105214304626065460) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960523) (lf 891817741525762098) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3162467) (lf 103365502009386) (lf 11476787339)) (node (lf 1360147563759845390) (lf 9150666003643397701648) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12322920488879339913230) (lf 8265123239698251857992) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664576181) (lf 111057050501194) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422724115) (lf 95668450738200) (lf 1098981670956793916) (lf 3422724115)) (node (lf 134702859460757) (lf 131948912148504) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510272537) (lf 801715506838388744) (lf 6510272537) (lf 6510272537)) (node (lf 16846250203) (lf 97865662087176) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 927841589735833654) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 9298140883638609985564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 945837291984273428) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 882782498953134092) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 882808885621522468) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 6715425569931664982032) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 7600959378354602573878) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 909828286174543928) (lf 16175194343) (lf 16175194343))) (node (node (lf 5167620109) (lf 3539313) (lf 9002857882564526833714) (lf 5167620109)) (node (lf 32439284441139) (lf 810743593928343576) (lf 32439284441139) (lf 32439284441139)) (node (lf 16175079569) (lf 981902372551442508) (lf 16175079569) (lf 16175079569)) (node (lf 7986896951) (lf 127556167467100) (lf 7986896951) (lf 7986896951))) (node (node (lf 29139004465171) (lf 13086851096) (lf 13556744266) (lf 29139004465171)) (node (lf 101717107957911) (lf 1135026961187029016) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 945830694914506760) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468946108) (lf 108860778528776) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 85837127663781805736230924) (lf 1117002669690388552) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1024061) (lf 9150485876150976970798) (lf 1024061) (lf 1024061)) (node (lf 7047258149) (lf 107764957872164) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 828743699055018004) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 15570108452) (lf 10134560903)) (node (lf 15637733513) (lf 9150422809263519252496) (lf 15637733513) (lf 15637733513)) (node (lf 128106595131529) (lf 900822185156345914) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194345) (lf 12617244732) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154239495) (lf 3473789) (lf 7453331383668640809016) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 1008905279020367896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16309215443) (lf 8265105228598277226574) (lf 16309215443) (lf 16309215443)) (node (lf 8121131113) (lf 6567671468958578475016) (lf 8121131113) (lf 8121131113))) (node (node (lf 1677910035) (lf 138551552344088) (lf 1677910035) (lf 1677910035)) (node (lf 3825655833) (lf 9150395794262824747036) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057693) (lf 860280996711710732) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 846753699786424332) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 1135020366734786638) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 7379517383576880857140) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 1564708) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 7305712375291212873748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143287027277830) (lf 3277145) (lf 9002857875967457067046) (lf 9740205143287027277830)) (node (lf 1053944579064422562) (lf 7896134284241535614992) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173398212802) (lf 927851479636213832) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315731) (lf 1098986074036666436) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224988445433233416) (lf 837759150552727568) (lf 1098979471933538360) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 1008908577555300376) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839151175) (lf 9150593986731289870426) (lf 5839151175) (lf 5839151175)) (node (lf 1121531563521933496) (lf 828737101985251336) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825475609) (lf 900815593925050414) (lf 3825475609) (lf 3825475609)) (node (lf 11584825526706189451290) (lf 9298059818845317169180) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321697) (lf 105013292859412) (lf 6510321697) (lf 6510321697)) (node (lf 1056889) (lf 801717705660317708) (lf 1056889) (lf 1056889))) (node (node (lf 1564823) (lf 1117024662070427760) (lf 1564823) (lf 1564823)) (node (lf 11953940561512800755778) (lf 8855337974269622157364) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13282196222757368004680) (lf 860288695306485802) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457327) (lf 108861583835156) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90119) (lf 3326259) (lf 127553281785876) (lf 90119)) (node (lf 2214830097) (lf 783705503086870544) (lf 2214830097) (lf 2214830097)) (node (lf 15369576645) (lf 981883680853688372) (lf 15369576645) (lf 15369576645)) (node (lf 16712016103) (lf 891817740988891178) (lf 16712016103) (lf 16712016103))) (node (node (lf 13490004101) (lf 3178845) (lf 111061815083046) (lf 13490004101)) (node (lf 2885984269) (lf 8043744265628499492880) (lf 2885984269) (lf 2885984269)) (node (lf 51132458688581) (lf 1117002666804346952) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727329415221) (lf 108864469696582) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956873) (lf 981874338628845584) (lf 107764756545596) (lf 9731956873)) (node (lf 64324987297813) (lf 927851479636181016) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 9298276029010826690656) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 9127100424) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 1135002774548742190) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 1080949679992700956) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 801722103908155412) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 7748461250260765179916) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3440961) (lf 97862709297188) (lf 1335443)) (node (lf 352291) (lf 702640711807500304) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 8855419039062914973748) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 1044940128856637490) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 11409260586) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 819740897712504856) (lf 11745419407) (lf 11745419407)) (node (lf 13893165199) (lf 9150593976835685220424) (lf 13893165199) (lf 13893165199)) (node (lf 16712114405) (lf 14966931530) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 107214597963800) (lf 111063828348996) (lf 10134659219)) (node (lf 1098981675520925844) (lf 1080977167783411736) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6510157849) (lf 860290892048072712) (lf 6510157849) (lf 6510157849)) (node (lf 68727329235005) (lf 828737104401334280) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 102265520750650) (lf 1286173) (lf 1286173)) (node (lf 499771) (lf 9298239962830412316700) (lf 499771) (lf 499771)) (node (lf 1892547) (lf 1044916484390510612) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 108861046964236) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 107758314094628) (lf 13221568645)) (node (lf 11745419399) (lf 8855247882485865283600) (lf 11745419399) (lf 11745419399)) (node (lf 4899512329) (lf 927841584031563830) (lf 4899512329) (lf 4899512329)) (node (lf 16040911055) (lf 1044940129259290680) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174300680324) (lf 3309941) (lf 108863597101106) (lf 79174300680324)) (node (lf 102816619602099) (lf 963865983540641816) (lf 102816619602099) (lf 102816619602099)) (node (lf 1080987069697294480) (lf 1008926169741606988) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16712130743) (lf 134155384815708) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836929063844724740) (lf 117658683621400) (lf 134154512400466) (lf 10182836929063844724740)) (node (lf 135801968418983) (lf 1135039055815114776) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967331868826) (lf 1044940126038065160) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1056863) (lf 127552476479496) (lf 1056863) (lf 1056863))) (node (node (lf 103914654638229) (lf 119857706909772) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107741) (lf 1080959575597350958) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 111063492804644) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 9932406804) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 6936741474914936373286) (lf 11208417415)) (node (lf 127555698213000) (lf 8265042144118633463824) (lf 127555698213000) (lf 127555698213000)) (node (lf 58829174317131) (lf 927843783054819386) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852679251) (lf 909834883244310596) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 3473791) (lf 9002857885863061717048) (lf 13892722831)) (node (lf 64325255864371) (lf 100060658843672) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443400389) (lf 9150593980134220103758) (lf 16443400389) (lf 16443400389)) (node (lf 113643749955258445950943288) (lf 8559919828922833928200) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 837755297698627612) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826911) (lf 882810539720867852) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 9395535884) (lf 2023615) (lf 2023615))) (node (node (lf 10551960966120767406094) (lf 1117010368419266646) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 175930450870304) (lf 9150404814656219037748) (lf 175930450870304) (lf 175930450870304)) (node (lf 16577781959) (lf 1004400584578973734) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 828743701471100948) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 846767993437601828) (lf 1106053)) (node (lf 270361) (lf 900799095143333904) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 1135006070465986612) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241481) (lf 14966669354) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885787659) (lf 3375457) (lf 6789203553321033809962) (lf 2885787659)) (node (lf 164930771042316) (lf 8265123208911926280208) (lf 164930771042316) (lf 164930771042316)) (node (lf 1495237412451287052) (lf 9150512912042392404040) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13724918087124272316468) (lf 13289119814) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731940489) (lf 1116999919636250640) (lf 108864268189756) (lf 9731940489)) (node (lf 134702591025331) (lf 1080973869248479256) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553951430) (lf 666607518017028104) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 6936741458422261956616) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644171) (lf 1008905283517022260) (lf 3959644171) (lf 3959644171)) (node (lf 138001394393243) (lf 9150512887853136592924) (lf 138001394393243) (lf 138001394393243)) (node (lf 942183) (lf 882810540257738772) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 9002839847275296391180) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 872488965) (lf 3547567) (lf 846777889042399268) (lf 872488965)) (node (lf 1466531) (lf 9297861653864642740240) (lf 1466531) (lf 1466531)) (node (lf 7896134315035445444742) (lf 9150593965840568942644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 1098983324385181746) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932939) (lf 3342697) (lf 828760194145517618) (lf 42333143932939)) (node (lf 8781505959233624260750) (lf 927827290380009496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893181585) (lf 9298276015816687157320) (lf 13893181585) (lf 13893181585)) (node (lf 139104664461493) (lf 122609640112210) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 109955994902552) (lf 134153572876356) (lf 12013723795)) (node (lf 31339772698647) (lf 1008923970718318616) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549291054145536024) (lf 1004410478170505224) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 14020088513050675216444) (lf 7305757404690416893960) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 51129237020685) (lf 1116994973108994106) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860085) (lf 9150395804158429397038) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925283) (lf 1098983322371915796) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 9395994636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 882786900221427845) (lf 3260747) (lf 13288128548) (lf 882786900221427845)) (node (lf 127005875364007) (lf 819734302119346192) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 1080963973643862070) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974385) (lf 14966784056) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 3449251) (lf 11946131506) (lf 1171471)) (node (lf 133603213615283) (lf 1135002771930857496) (lf 133603213615283) (lf 133603213615283)) (node (lf 50033618214931) (lf 1080987063388209228) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 1099005865245966440) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925139) (lf 123156241842200) (lf 134155988795496) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 8264925057125391384604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 14966390792) (lf 68725987057755) (lf 68725987057755)) (node (lf 14093889000144529899614) (lf 6789068428839538032652) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 720662262378037388) (lf 136350381572172) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 139100905971869) (lf 9298086850338686091310) (lf 139100905971869) (lf 139100905971869)) (node (lf 7449944167) (lf 115455096930340) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 91269397528596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3359063) (lf 6936804525309719674918) (lf 1122313)) (node (lf 32438747488267) (lf 927820693310636048) (lf 32438747488267) (lf 32438747488267)) (node (lf 99740291179273090748661770) (lf 1080966172667117626) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 111830139851395719213236274) (lf 1004418178778546244) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892706439) (lf 138549404860483) (lf 891813887463702584) (lf 13892706439)) (node (lf 29140480991253) (lf 1008906378532012056) (lf 29140480991253) (lf 29140480991253)) (node (lf 16376283332) (lf 9298140915524447191126) (lf 16376283332) (lf 16376283332)) (node (lf 141303956283625) (lf 6936642379230459625480) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 963870385950048390) (lf 1080953531236483100) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136901614297269) (lf 900805692481929244) (lf 136901614297269) (lf 136901614297269)) (node (lf 778319) (lf 945860934504169484) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 7231871351402665394188) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564833) (lf 1080983768276009050) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 9150422829054728552500) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 1044926379995160614) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 8560136008302017871892) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 801734195516096548) (lf 1597573)) (node (lf 794657) (lf 981863889643962384) (lf 794657) (lf 794657)) (node (lf 98531217785703672605851654) (lf 8855364995867386429492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016073) (lf 882810542271004722) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403029131) (lf 3490145) (lf 6936804527508742930474) (lf 10403029131)) (node (lf 61026049810471) (lf 8855446040869469945872) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879339946054) (lf 8855401035659521736776) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16712114419) (lf 1099000917913403462) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187977) (lf 85764256006168) (lf 8560235109484052758588) (lf 1187977)) (node (lf 103916265447573) (lf 117653516156952) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 860280996443275272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 93467615510536) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 1116991671687995444) (lf 12550643867) (lf 12550643867)) (node (lf 138001260044443) (lf 8265123215508996046876) (lf 138001260044443) (lf 138001260044443)) (node (lf 106994141370981130044981282) (lf 909808494965243924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 8560136003903971360780) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1044936275599491108) (lf 1409392645)) (node (lf 1368103) (lf 8264925050528321617936) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9298276004821570879540) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 1004410481391730744) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167521805) (lf 3457393) (lf 846774592655032370) (lf 5167521805)) (node (lf 1974417) (lf 1080949679992307736) (lf 1974417) (lf 1974417)) (node (lf 16175079625) (lf 1080977167783411788) (lf 16175079625) (lf 16175079625)) (node (lf 2023543) (lf 14966997074) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 5100560408) (lf 1098987168514932806) (lf 14161436819)) (node (lf 11437512781245968597014) (lf 1008926169741606936) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 67626206978123) (lf 909801897895477256) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754468946164) (lf 7305793433487435923464) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 85837127663781805736280084) (lf 963880282359513160) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 900815588086579246) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 122607492284452) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 747678904554389524) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3490125) (lf 127550328897572) (lf 4764803079)) (node (lf 1368201) (lf 7379535378184181071888) (lf 1368201) (lf 1368201)) (node (lf 128106595147913) (lf 9150593966940080570422) (lf 128106595147913) (lf 128106595147913)) (node (lf 202318730371182) (lf 105015977672764) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 5301739535) (lf 3375485) (lf 134152364916786) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 927840484519739416) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12470512451469747699730) (lf 1135039055815114828) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528440393833) (lf 5460866824533992112136) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12147925125) (lf 136350381572120) (lf 12147925125) (lf 12147925125)) (node (lf 1515577) (lf 810733699934355484) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 1004384090159480844) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 747674506507878412) (lf 2105567) (lf 2105567))) (node (node (lf 846764701413179532) (lf 981897979403911246) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 138551150198940) (lf 9150593962542034059310) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449927719) (lf 14966030372) (lf 7449927719) (lf 7449927719)) (node (lf 3178789) (lf 6789203541226405904404) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760533807327459983364) (lf 3539287) (lf 7305757421183091310630) (lf 79791760533807327459983364)) (node (lf 129204361715851) (lf 1080943082922934288) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410416439435) (lf 9150593969139103825978) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662515) (lf 13154902084) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 783715955024183312) (lf 945857082992246840) (lf 9346855575561)) (node (lf 33538930286613) (lf 900822184887795736) (lf 33538930286613) (lf 33538930286613)) (node (lf 134154513055892) (lf 9150666042126304673878) (lf 134154513055892) (lf 134154513055892)) (node (lf 1153058410315284712) (lf 9002677715489687502856) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677893641) (lf 1135014318951071772) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 8265042150715703230492) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 9396019212) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 6789203536828359393292) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564827) (lf 1117015865977405536) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 7896107282434980642868) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 1099000915765919782) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359023) (lf 8560172037099036901396) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 828760191729549348) (lf 1597575)) (node (lf 123156108116112) (lf 1134986279256260624) (lf 123156108116112) (lf 123156108116112)) (node (lf 127007486189767) (lf 8855401024664405458996) (lf 127007486189767) (lf 127007486189767)) (node (lf 8255266891) (lf 1004411580500721714) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624270987) (lf 3195235) (lf 9002857878166480322602) (lf 13624270987)) (node (lf 11142328842320922066958) (lf 9298239956233342550032) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13893198023) (lf 8855419050058031251528) (lf 13893198023) (lf 13893198023)) (node (lf 16443662517) (lf 122609103241290) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570207763) (lf 107214463729688) (lf 127555966140476) (lf 5570207763)) (node (lf 846777897163571348) (lf 136347495530520) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8120885321) (lf 1004400582565707784) (lf 8120885321) (lf 8120885321)) (node (lf 16846250171) (lf 9002812823478508863496) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 1008906383028650038) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 8855446047466539712540) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 105013293318164) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 8560172032700990390284) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 103360267517988) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 7379508356586416799760) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047028807) (lf 8265042165009354391606) (lf 7047028807) (lf 7047028807)) (node (lf 16175194319) (lf 1004413779926663224) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 3424627) (lf 8560172053591711318066) (lf 86321394720907)) (node (lf 32439284424723) (lf 819750793317302296) (lf 32439284424723) (lf 32439284424723)) (node (lf 131956429406408) (lf 1008923970718318668) (lf 131956429406408) (lf 131956429406408)) (node (lf 7986667575) (lf 1564764) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 113254932439064) (lf 127556905664586) (lf 29139004497941)) (node (lf 135802102669491) (lf 1080987063388209176) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 1004418174752014344) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105000128700) (lf 111059801817096) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 86322065875085) (lf 1117002671837872200) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107741) (lf 9298059828740921819182) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 122608700391460) (lf 7852564549) (lf 7852564549)) (node (lf 3195157) (lf 846758097832935444) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 1099005860212703268) (lf 11208302727)) (node (lf 1515657) (lf 9297996761853464100880) (lf 1515657) (lf 1515657)) (node (lf 15638012041) (lf 7600959380553625829434) (lf 15638012041) (lf 15638012041)) (node (lf 1974511) (lf 14966816828) (lf 1974511) (lf 1974511))) (node (node (lf 5301723143) (lf 3506557) (lf 7748479288848530505784) (lf 5301723143)) (node (lf 1482805) (lf 1080962874132037656) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 9150548944137946316878) (lf 14430134419) (lf 14430134419)) (node (lf 66528306077753) (lf 6789032397843495747592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 783715955829489692) (lf 3691192343) (lf 3691192343)) (node (lf 8120639543) (lf 9297969746852769595420) (lf 8120639543) (lf 8120639543)) (node (lf 68725718491165) (lf 860285394758287372) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056415) (lf 882782497342259212) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 981902379597906006) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 819754093328646196) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 778276) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 8560090972305744085012) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205143287027277828) (lf 3342681) (lf 7305793449980110340134) (lf 9740205143287027277828)) (node (lf 1053937981793255562) (lf 8043708236831480463376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981897982089117834) (lf 963880277192048712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315699) (lf 1099000917779185732) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784716) (lf 900809545336029200) (lf 127555697705016) (lf 1224996691971784716)) (node (lf 64325255864341) (lf 1080966172666970136) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839151127) (lf 9298167939321234718810) (lf 5839151127) (lf 5839151127)) (node (lf 1153058410315186360) (lf 846751500763168776) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3825410057) (lf 95668450983982) (lf 3825410057) (lf 3825410057)) (node (lf 11585104750433446281258) (lf 927827290380402716) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12987084341976450695200) (lf 81370236092436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 97865930522636) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564815) (lf 1135039058432458864) (lf 1564815) (lf 1564815)) (node (lf 11953832472922519257092) (lf 9150485879449511854132) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282196226605860044872) (lf 828755796300333098) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506479) (lf 9002902902068126203924) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p41484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15cc8ca5241845a490291ec3db247949ae10a91fca39b1e0c8e651eb87ee47aa8f6c3f723d947d634091f4a3a70fdc8e952698436160a8d6c0612359468e11791a2a3bb0fdc8ee51b787da46da8e0c3f32381465e1f99196a3a315cc8e8518b87b6462a157c3df055d12a62bb84a884f708b413d427f845a09fa13ec22d04f9102e1f9840a8a8715cc2a1448587ee121223fc3f708fd11f61fb847ca2c708bc8b1434f87ba0d3a1a9c3dd06a50d561ee835487430f6c1d0439b87b60e6a1ccc3db0731094e1158252850308b414042d5845e0b5216cc22f05b113961fc84e488670fd421945178aea145a28ac5750a29144e2ba8512869b0f741a6435187ba0d4216ec22f05b90b5e11782d685b708bc16d4283845a0a0a21ac3f5086910c61fa8430885b0fd4216442f87ea10ba240c3f70901120e1fb84828a1f15d428745118aea14422a5c5730a95151e2b985468a8b15cc2a245498ae6152292dc3f524b548c61169230a33f15d48cf41d7845e075a8d4c3dd235145de0259176a4cf171435a47c7919e1f1a932c03f0805498e9088402a4c3169435a4811919e2042463c68f080620e4463525f8f86231a92ec05f00d6118292dc06b0bd610d292cc22f0e2e1c4416e525781da03a4015440387d6100a3e7c82f0f9d495638b839aa4a709d41cd52518c7a18ec2da48cd919e2332779d2511de606c40d98ed69de73bcc0d68ee4a4a33bbc77081af1e61493e3a9875b0e6d49361f5803f028e4844201524b87f20fcc27a524987760e9c5b552478aea1b342108514a48b0e9c580524388c2127c21a524187ee18ac2da523f8092464a1cec3db07391fb641087ec8bd317a42f2876e858708a4161523d8e2e0e728e2c787238948ee2e980570bfa48e603d9183915a1eb644687ac8fef460c3fb523781aa0a721cfc3db073d48d61ed8717073d48ce0cb81d2a46318ac0528280a45f1dcc344872aa45b16ec2fe522b8c9219142da453389fa14ca914c461094a10d2913ca6101662dba912c52b1929488e291851d0a42329a910c17f02ee3d3a90fcfaf1f52121c7d0521d889216ec201521b89421212568d16515a20d741b48be695a34594570835f15a148663ad92178ea21bfa90accc919ae153c667512b8916122489552138cea13c241cc88d10711f0e44687c2a42320ec3e2c8210f89483e2468ee8a41b168c2d28722a41718dc06a829aa4131dd438385530e5a195c903c8d911b622d2902c777042e480e1de83e6a40318dc32b51ff8ef20f928fec5690efe15fa8fdc8030f791bd61fa85770aea10d2376c6ed0dea1dba8fcc177028d200e4698802a3ef41242e0912ea3eb04dc27251f38f5220ca8f8c035080147be1fa806501e210d28f6c09b08fd47ae0cc819508fd47a62ba916d0056064c10051e79046479647287f6a3c722443e4c8db0f91478632c91dfa3062162066c7130e2216d2064c0c9002203328eec09b0901476e313848108fa008c38c85b4a3b3078407f51d78e2a1cf28eac6370cb1474e04d8482a3a31c642708546a39f15a410b91cd0afe20ac44bc899112d473610b83e8a39701248c3802aa3931c3c0c88380a38f0f6c38f91c58c761dba2c1c5710b05470e2b983db0e421dba8e0c04d081546fe30286f6a37b1a8c39d41d78d0204dc16c41d583aa07a40eb51bb85e604740a451b98b7a08d28dbc5d900b210628dac07923671f643d4c8d50f51463608980c6915320c4201479990661e64454918c8e031c5c3b746fd8e021d4c37e51b18f0e1cda8d7c79510610ff61f583fca35b167c2cc8455086146ae02191aa880b0fac20251ab821e031a085c1c90216030a8d4c6d102da0d42424c84911a620c28d3c84911a61f5a8d2c10f0115468e33f872105b5468608f8148a33f1b440b68512a33b05248cdc7db0f8322c43e047d383ce220c46d87d2a3331ba4377876ea32f012c20551958e2a151a8c9c0990185463e1fb918ea323461c0ac518f8c56029424047a18b721ea43d687990f42230c456868f231b163c2fe518b8e3e0e6a8c4c099054209fa8c3c129024e0802434c0f500e2461c4348033006200b406680c7012e026c6f08fc720a613b40e584e920c2410c39f905920aa15143938535167921a601a8033209100162ea80050bfa1f8643487e0a30f00cc0178f668e8315dc32584a88e7f1cfc3a887408fcf08bc18a91628f4b1e943f351858fca21164468844a3072394459483d91a621223cac7951079001600280010baa09028c0c83d10d3234c45347e991a61fa23cec79d10d145fe2e98416a2fb17f48bdc799115145e62fe858f0d1545de2e39176907f1e6441f517787e6116420548518f4221428bac8d30fc11fae46587eaa2e717542fe5171820645be44a87b591721ed28b6c16702d600aa8b5c16902ca00aa8b4c7150332151a8b3c0d5020103ee05980faa2cb0d941ac836315e5458e095867705b145860f581f303a5457e58f8cd10a3a330a8aed0f5091243b28acc1ed03ea074a8abcf99091a446a859d0b322ae456482282e32179456e372817f163d42ce85982f905c20bd4816515985ce0bf48105157a2ae42ce85982ed0606407a859d03b05d242ca8abd02f215a0bc4873515580c6019c10043ff87d60ffa8a9d15322aa00bc0198f4aa2ab454c77580391dad454e0188037007a3b628a8c21707c9) (q (ReplayFast.packedGroup 6 0x74a93bca4916ba303497a92770cc612c460c92ff26030acc5d752ff840e02d406b80ff0f6a20a43d88859052218e424d846518524aac8eb8c36a4ef30cc97a8a4916ba0eec93b52fd8e2e1cf297dc0d50c6e46fa97cc1f524694bde0c383a903714aae1df92aaa5eb29245ae8c0d040e30bc979c55b077647e2978c0d501fd4bbe2ae87770afd486e0c3870907050a4614882b724354a563bc92eca437292494a921aa5db0f9c975c72d25cb22c4412529584260a4494a84b1181a306406b92e50e8a1de461b80b701fe1ec442c92e98936118c2328c2925cf1c5495452e587460a4460684b118324b8e06b92e1842602dc95d521b9492486c61752db84d60e0a90dc3a3042a47e43c18291252a30342ac8c3725162ffc05b84ad24364aea967c7890b050a46619878107460a4432b88bd105a4a44570c20f15c10a46619829114922f9e31b82b1175d0a466068c33252a0e8c4cb899525b60f345f78781042602dc94892cf257620ac411882510522ebc06781e101a6034406b87b710321fc445b8c1902060a3c14886570caa192c434826911961d2415787d7070209143c982bf17cd4b6e96d8c33074630dc3ba8213252220a445b86570c6a306457092e100e612ac5ff52e184260e8c619929110561edc60680b702054b7e0398100a5b74a541d18c2f25b6085c8fc8c0d0a9a30a42b992dda2d2136c610851d15c14b6e61b8c2f0746303496bc55925ab085c8fc5295a5ae30cc15b8a4905662ebc06a8b5d04120f641e880b3252a30bc1d192bf01fe1d143d88859181a4b542588c18a5ab1c5c96a52d796ba0e8c96b8a4905622ebc96cc63725714b5e5ae9295185e0e8c93b529596ba4a5460652b98f024ae296ac49b08c6119495a8c28a5a7078495d52d18fbe20ea967c0d504d603fc90592cda3ca1ec2965c70f08ca14fa964d16b06a54b1e070849ca4ef4a5c41587b70f02082493b8c0d016a4aec06b8c1909562ffc0398ae0a58b15748f152c38e42152a8f1c20b016649ac8f1889503c21ed407f52c181ae12742218658a57f035495d52bd8092031295dc3e7251a03fa95cd297256f49f432b529f8eea157c0c4870708ca1cb494f853ea56b068c2a447cf8f9e2382959c1910e1e0e0a3e5c7cb01fd4ac68e891d2a55f1a6c39b523ba47615fa956d28d07cd4aae3bc83e6a55306642a452a78c6a126a952c5eb08654a8e0c485570e0e14fa950c81923114a7e41088dea3c7082c8f1529d8c6a3062947c775251e49aa93cc70911c618dc13588b323ca206493c829aa537479414d529983461c842a4465b8ec6145232ac65b0e8a195294bc20925214a561d192938416156c8fc528f9122225445888b7251d4a463c083e6a51f1cb43a48656a51b1edc415528b842e47e428c854d184230a4944c57509b645a2943c3e705224a163f98828a5071e0c1f351e3a4d6478c0dc51f98f0647e2940c8b70cb149fe38a8548a4fb20b445e527b817a0a4293cc1e1070549de08180b5181949d62bf9273912e22ea938c8590f6149be31c829ca4db04043dc86588f971ed43e552538f3a20da921c7070a79481e903872ca4771cb490ec8b1112147e68fc83e6a437035c60c520187ca47e641591f1912e15fa8edc199185145c610a80b722e215fa8ecc05b00ba08028e2d1d9037122860f388a0a37f03fc32b87b98f7222f2463c5bf118d46f620e8514a377035c08051b982da1b448cf84dd06aa04dc16d518984d20e0a8bfc1370d020b6a454c5bf115145e61fb924291d70fdc90d48e98b7245e2473c4432475239601891f891c71dd490040fb840e03ea46dc3df24a5236601a921c91ab1c4c8e248d387d647c2467c3ed22fd232e11191b88217010c08548c587ee476a45fc03f237522e636191be91331e148de488d845a4622138c22704e111ce1f78472910b084c8b3457f8ad215fa209c3ed082510661f6841884870894121423f844a08fa120c225048108f6112823c88df0fbc2374235844608d2162c229058910061f58400905f00fc1ff44d787e2135a20ac3ed0829105e1f6841688370fb420d44d387e2134a26ac3f109a914ee2b5853a8a7f15ac29f449b8ade126a092c82f024920b6417882c902b20bc40a4801905e20023dcc82f0f71079e44c81e68f9b22643e648579132215a42fc89910bd208644c88848f6f22643db400d904200323efc8210fbd1ebe41087ae900f2084403479f911a1e7a435c88d10d522de45c88b690bb22e442e47fd91721ff23f9c8b90fe519be467866e9017233c4054873919e21ca458c8db11b1220e46d888290ab236c42a481b91b6206a404c8db10111fc646d87f0913f239444f47a391ca1e8a440c8e5110121be472886e90b3239442c481991ca2062406c8e51019229645888c4911722c4445487d916221f240bc8b1102d22264658888909b232c426487b91aa21ea3eac8d30fa91e4e469879290c7234c431474f91ce1d3a451c8eb0e9d2286474874e913f238c3a7466f917e19ba2cbc8a10b2d227644f85968fab22742cb47d1914a165a3ddc8a30b2d079e3ea81e68f471f440f341258f760492006c7a300191e7e3cf800c8f371e6c00647978f2e00323c9c793001914f62b5853c8a0b15b428244998ade126224bc56f092d12762b7849c88db0fbc236447187de11c226cc3f109b149561ed9254a32b) (ReplayFast.packedGroup 6 0x5fc03d5403893e463aa00c5d308254ffe0308432a7fb024c3108470a7f71b7434753f1834e4fc29fcc11701154fde1ed83dd27eb04dc34082dca7e7011c20553f18e4a0f5a9f7c3df27db198415c53eb9002228a9f4c3db07be4f729f3c669023a4f9c161880510061f0c460814706d21a3a9f3c35f06ba051c92f868ea7cb19dc16b53e3888e100a9f0c04127bf232c3ee8839088a100a9eec09904f54f6e2258600a7b3051c8cd88caa7af110c2e9805708314f5601e93d3828e4f468cd8234a79f01049c553cd8bbe10ca9e5c66d0246135a9e4c179028d4f1e56e93c595b6153c57153c38eb21d9c37f4bdd97ba0d7456953c1914a1f6a9dfc3b923fd4ef6384889ea7770eac0b186bf057a0d6419a91ff2773203441153b78f024aee10992baa76b20b4451467b8cfe19ea396c7090e594ece2e49196a7631a6c356922aa75f160c983c7530a294a2e2f7928b08c14bbe0709306a43b153c383877704164bbc1e2921ca75b08640e9522d888a48b29d5c0330b820bf49d4c07b274f46cc11a53a583461c842a353a38f0a1a8c37d53a18f1a1bea9cfc0e301ca00aa9cec78d24d14e6e94683e8830b02bc0c281b8a733061c3848380a72f1b3c1aa53958eee153c2bf53938f1a160a9c8c21513294e3e35f8163066d486e1e3826b24354e363ef87d0a717170c20153898a52147467c5387a2d600ac1648350a70b18d432b51cb813208b48e5538386c2057c35d8336a7034e0487f86e1229d4e0636e86e522014dde9128b41161a147c5975225a44648946795373a6e64dda9bfc5270a4a2ae29b9c52726e54df60b68516a6f7153c55d53798e0e48ea9bbd375193214a458453758a36147458853738a4a1464599513da43e44ac89e41358a52457a098c135026208029b8c51b15612e762ac855b0a9a2e729b7c4db0a1d4db69b685590aba2ab29b6cb210ab62aea9b5c197079207329b4c20f07721de41b183e4a6cf1de4383855325d94d961ed819704014d8e0cb839ea6c31dfc383854f0e594d7e12282aea507085c4119282a5e7058c979535d874e4d6e13592b2a6b3071c8c3535785be4c94859535587064d341f35353842e4d4613583a70e1e0644941934f87064d3640d8824a3b7476c20047ef8c6e0e9c135828f0fde1fcc8f288290536076c9484997879a265a9a5c21725054d26387819110320e0a9a3c26b074e0a3c3f787f323ca20a414d874507cd4d160cb923ca687479441183e8a633227c98c51c5840e1edc3e691c4a2df45bc07f53418efe085415a481382c61afc0f3881306694cfe02180c2a67b136c289532fa65e067416a533b80aa090a997c1d7265e0b5a99cc62905014cde09f8205036d4cd6383872ca6671d2c19a5331a6622e842af8cd0a66315742ac8b88a65f19fc2a3532d808a022a995c1650699217642e8894a653064c0a681cea64f0af48e4532582560b52991c16d0a29487690e872a979b035c06a8bcca643139427b523b8eee48ea98fd21d0afd4c3e1fc83f70a894c3628e8ceca603065c0e852f38d7e0cd2974c1a10a914b7604592b58036056294ec207016646fa945c06f020149de9388100a3e31f3c0dc489da2f622728f4c4db233d062e0c58380a3b717f461bd17b106530ce3b0873c985f132c2784c1987762b82606c5e7086513fe41081890e0e079c27f853c97ff13b439f4bef84fe09ec31592b4975f220c4484b5d904214fa570c3e7037229263e6882a932b035c07f44cda5a2100a15ac63501ae46fa148c4cd149212f461782b5042e0a442668a49097a30bc60692f316ba2b841de8c37074e2fbc0cb923504d21e1c3c184b518322ebc31c80e105361ffc4ca91f095c3133452484bb17fe303425e8c2f23f24a2c9864a4995c213340898c330f0229242598c190c6a08741488657117a20b494883bb074e4c3c5ae4be7818247a2524cc2f042e30346198c2f0efe13349798b5d0432044c524857f112a22dc5f386569853064c0ca802a94930a442a691da899b292493b84cd1852198c2588c0d1832084c06b8291016e03fc3d88859262630dc39e92e90e2e1d145f783a725c130a6524821318661e0493b84cd04364b3c5248c33181a02dc2668c2901ae30642558bff186e0ef41f3882b10521edc45b810322c7112c32a4c29949230cc60680b725f62ebc94e83df24ee133410d8571052246fc614862f186e1e2497083a717de065c91e871703a2080439d876f0692458a614ca4926263032610c201068a0aba42dc88310b5133693b8a49185e13343318c0d016e265498082150522035407f87b10f6a479444a857f0e8a1ddc14d8c3704d209ac5f78997832e48d24cac2910ab2153461b91d7185113365248c2f24ee30cc15c8c0d098a13242bb864b01e213342ac854d186e4b7461444cd886e125405b877f042a265c4ca926b22e2224c448889510e621543da88b70922124c07f86570caa118c01a85bb03c603443a586310c6612a4206841d184214142018831107a1f542668472a63b17bc0378460a637064c0a681d09093212420153199166195a98bc637112a22dc32b53158ea61d6c39e53138ef20ef497053118f124bf2987d23317dd4a7606780f1253a46fa986c559186d4c2e364876ea6131194983c639093519ee33d876ea60b18e414d53038bfa4bfe8bd87d8a5eb1c7c1cf51dba3b6))) (q (ReplayFast.packedGroup 6 0x34341ed81ef03ee0f7433b82d7061e0c4c6908d2703a21b940bc81b1157124ae2e985b90dba17f445388ab10c6229430d8d1b27ee34ec27e811f0cce135a30dc5b905e6371a299c3ed1a2e102c22c868b086e1d843ac81ef03ee015c579892b0a6636946aa8daf0ba616e436e85fd114e1e544678419092a13f46cd93f71b0a160c6cf82290cd23af43ea85490c364772299c057086e0f74018817700f61eac3d487c110fa1f6474c8ecf0a660dd46ec82df0b8208d2299c17707ba5064723853322ca3ac447293f7023a389a74cc03102ee16446b593f71c5e35746f14e8384aa5062495c45915e610dc3ac81ef09ce507c2c1892b0062015c0bb807b0f4e1e544318e831d6213f408f8e878832163c26b4e838ba6233c20c849509fa50547558e9910ee119428d8b369257015c3b3941d03fa14541ee8da51b36174c27e8419108e1f7c49586e51b120dd416f942b1af92bce02b843707b61d641ee87670daa1bdc355869709ce0b5c5798da51b3636142e984fd024619b471cc41909ae38863ce884295e710dc5794dd38b7a36d698188ca95e700c402b817700f61eac43e85331d6238846ae8dcc902b37c4a0e875903de3a2c6988d93006220542c18db50d2e2bca6dad41d1d0e507c0bb803107ba21dc3728e3906ea1a7c579cd6d1b8121de59d854d168120566f8941d1b2605dc0188e8b0ece07f428a875907ba1bdc74a85b90dba2ccc57986bf02c613cc26593f70a0a387443b82f3102a4f9c9c7468b9a2e102c12b8437283a1d843ac81ef03ee1d9c27684e90dee151c2c18dd31b6a3a2c74a8e871d0616e436e86670d16507446487df1b820f6c1ee803311960bc416f93251c393af62dc85fd11562294345c68b0ab2154c67e4db583de1d642c181f70ec2151c3b386f7283a07f428a94291d7a3ac427e8db51d6213f47678ebd03de1d642c187670dee50740fe85150ec20f74a0c8dd906ea00cc18b830d28461cec72c85290e4e33d2a14c0570eb21d9c37b941d03fa14541ee85d328523ae427e8419108e1f7c495941906ea0b7c6f1942b8066232aa14c5d30b721b742fe88a70f2a233c20c849509fa505474c8465284f2ceca12c51d19f9374e0f787590b0607dc3b085470ece1bdc0fe85151ba5508e02b807b0f521f646b58ecf1bb2389c2e082f1046935ae02b807b0f4e1e542e98591083213f475c40af9be2345c20580af08b613b412c84e90eb21d9c37b81ef0b0607dc3b08547283a07f428a8d6b1ba734c46a38d511a8234ec36e84fd1b6b33cc2a68cec9ad71d643b386f703de160c0fb87610a8e50740fe851507b60f7412a9419125635ac0bf8ad116022d0459d81550a9a2ae41d492d49ad738e427e8e4092572ccc6798ced02fe1e0c2a691ce9243148c2948a8892372a2c50e851d153102be6f88d170816096421b8df1283a02bc6d28d9308b634340178813902605fc12a8d889027015c2e9807b0f4e1e5420c84fd1b36139c6d785918b721b7447340af9be2095c3b38df1283a07f428a80af1a6206ae0d5817904aa34820d5c0a91ba6351c0f7875903ee1d9c0d58d3b09ce073c6a886f7284506ae0f781f709fa073c55840af83fa00dc3b38df1283a145421b83db07ba35ac0bb892b00ae01ec3d387ab0f825094057811b017a052c16f82d51b6906a62b780e103cd02be3ca83ed006e0f741ef8143028e06ac0d480af0f26164448d89451242105c070856d06b2204aa12c03700f61eac3e0811d124a02bc0a1492ba83a3702492c11d04520f6c1ee807b0f4e1eac3c987c1124a24ac15e8146a8471b7455c53d986be282a6b5c437283a0f741ef8d6b04a6014400c801b27b205dc01b83db07ba0f7c03d8d5d0f521f6446582df050e0b5413d8df8a7b300dc21b83db07ba3a2c0bb93d900f616143d487d9046a0b7c17782d51c4d35ae21b85cd1ad63a2c9ecc17700ae0fb401b807b0f4e1e5420c84fd1d624fdc27394231c4d35ae2d285a3006e10dc1ed83df1ada0fb402b8d6b27b21f7446582ef050e09f46fc53d980ae00dc3d68e0782ee01ea6b5c223006e0f6c1ee82d705ba0b7c08d8d6b119535b61ed83dd02ee357470e82d705ba0b7c08d93d89abb047417793d89a2f50741ed83dd07be003c0088013005a0134023804b0812094c2d185a50b9a178414182dd1aba345c70382871b81345e1ed83df0506345c6be82871b05345e1ed83df050635b468882871a2d374e0d78d409b8f19a49fd4d6d87da0f6c1ee82dd07be0a0c02b9425090635b424580911ba6371c2218ebc9b8f088c02b83ed07b60f7416e8dc70f2a1e4c20c811f023a13ec2728e20a84b1d643b3941f0dee509ca118dd9284a378aa13c7590ece1bdc7138e2f284b112c0bb86dd1621508e11182ef023a35ac46582350b823b3a6b5c7d70fba1e4c3e180af029135761ed83df050635cc6aa8d6b1abe342c6ac8d5d08860bbc02b8481119612543eb8795119d382643587dc9b8f1e9c05b80789adb38241438dc69abb35cc6aa8d6b1abe35b46858d591aba0fb411482ef023a015c04988cb28431e7c3ee541f8ec207dc2738546a83b0f741ef941b8bd601ac1295419a8321b943708ecea833391c36e8e50a82f184437b541587ba0f7ca09c47d08fe50462d1801904a5503e2e3845923815036045940b80320312a04c1130571501e3ef8234a80b) (q (ReplayFast.packedGroup 6 0x43c73e4d2b802600848c64d1188a6186227bcddd09ee170c73b44f7a7ee0f6c1ee8e991c0634440208d511a5635bc6aa811f09ee35ec33b8d6705ba358c7288013003608d43ee87c31072051c2018175086e022c68544f79c0613da695d3f71b5234ec7588e41008234aa720d3f71d62047c02083db07ba3b3c33b8d6705ba391c7288013003608d43ee87c31072051c2018175086e022c6a34dc1802600840634d3b80824fdc1308dc1060e08d43ee87c31072100c21b80c9034e46840a58e4102ea34ec9e0c04301164c0e00c80c69b8301046e08e51046a1f743e18149034e032273ec043281939ce0098e6b80420312728c3db07ba0b7c17d82d70cee394272ac4031b13494c26b4d7384c236226a8ce031aa2044c6aa4d519caa34447018e991ae613dc057804101ea0bec11a87dd0f5a4bfc3e18d509b83046c6e04d5185f6010408693f707b60f7469d8d51023e19dc0a482dd034e3aaa27bc68327ee13da6b9c0af008203d417d82350fba1eb497f8d7304c6342a72acd110082380c9fb81131ade35546b18d2b1ace35ea71ac56d09ad363e2ef91a49a570c1c6954d6787b60f7433b830f05ad34467018e9927ee0aec7398d671cd6363c01e8e5527de3444695c2350cce047c3eb87dd0fb6218c3e188a509ae051c291868e9a2303d415d8e55007a02bc6888e7d061e38d411a87dd0f5a4bfc0868d2aa5ff01540ba80749cab0b7c1838d109c073a641ed83dd1a6a4c942d5831125fe359c72a9303050a380a97fc3dd07b64c9416f804125fe501c46452ffa7824bfa55fc35f06d22afa9e0c2631d914c0e1ed83df18914bfe1ee83db264a0b7c69a86650fce4bfc3478ed0a5ff0f741ed932505be010411a87dd10720c3469a859d0b4a100c21b86d5015e08dc13391a58cc2186275ec05500f53a661ed83dd1cee010474c932505be4f7a74cce7700823a649ef4eb98026006c9fc4eab8026008408980c49d334fdc1ed83dd05be0b5c33b84f69d2b010c8d24e8f82263a0a238c53508e13a2e01082dc9d070f7c15c4e1d80f2460c2fd4e178dca17f2704c5d30bf537c60bf93aa9b9b08d49688400815f37c412c80ae9b8f16ac1414dc1823e0f6c1ee93f705ba19dc75c4dbd85fa08d26dac035080647cc03c4d9b8f2a364e41884029adb09f4a08827a92571eb469840af815e24ac6b5cd6b0b7a16ec6de4d6b9ce6170c6ec492b815e24ac6f84d3587b60f7409582dc9a63015c03d4d1b8b561ad268bd2ff0bf1133602084cd046934461ed83dd1cfa4f9470b492b92563b22624c099050524ae49582571a9524aea0e8e8f12563772579c839080524ae73b8af3088624ac4694af38066174c221805707be20ec41987af22f601e42fd80f50c9e0ae2495c0330ba6110c02b83ed11b220c441d88330f2a1ebc8bd88cf00f601e42fd85fd041a035c05b877b0c6a46fa0d5c62b014a0a0a057c0af080e06aa492ce0909ad227601982f1119506ae6f880af0b6e171c2e483df07ba1664129805f07b6166c00c859d00360b7402881ab1a9509be44e85fc835750743b381fd0a2a06ac741826e8a674bfc2fd426f88821d643b386f707b60f7c1418c99177a318c27e85331bb23ac47058e27006613a41378da502ee2492299ced11bba11042e985fd115e1f7c1ee803311ce232c0bf82df05e231220d5ce8b1b82387474a80330cd20bc436e868f2782232a057cdf1283a07f43b385330a2a24ac05791c1232e102c0238d311a1a06ac68540af9be224ac29980af15e531a640a8cbf026a2c5a579c45b04aa351c3ac83dd0ece1bfc69086e5102524ae12c8df08b2316f417d8db48a6702bc6f885910a65204e58f835d18a1164649584590eb207bc3b3859109da1bdc2c188148b2324ac22c8437283a204c2c893f715e605dc63481770eb21d9c7458dc11ada19dc37b8e950dba2c7a634d3f707b60f7402b84fd00f63ac46e687a91ad61f6433b88cb05be0b5a579cd9b09fa364a2c8c591102700cc0188d7c8b235074495845915e613f421b8591102636922c8c05707da0f6c1ee83df02ee2be45618ae7126e01ec3d487d90b22389c08e879704d6023413d8e0a8b2316446348de309ce3732634c3dd0b7a232c47382df06ca0af436a8c4986ea3842579ce8b1b26370470e803115e524aea0e83db07ba0f7c8e0840b001e004c01682530b4a178416e892b1d16364c6e08e1d15e705dc6ae492b83de1d642208b050a3a160c641481589f6457c28d852316351a2e2d184808a6702bc6f8941d03fa0f743b383df0a2a14cc2f08253001e2c5c20586170d16330a299c0af0ece37c4a0e81fd0a2a2c5c40a817702fe14cc3b38df1283a07f428a8b1707b61d641ee868b19861bdc34b837305ad205605787671be250740fe8515162e05dc0bf87671be250740fe85150a662c5c1ee8c4907b631a43ac868b19861bdc1b984ed180a0af46c2468b8ece37c4a0e81fd0a2a1d640f785290b0632fa299c7590ece1bfc6c48cc309da5062057cdf11a2e102c12b80af08b21d9ca0e81fd0a2a10dc1ed875903de0f7434588150a6634346a385d312563544273941f1a76160c27e811f15e61b54355869705ae346c688866d0b7a135c2fe917b10c92bce686811f09fa35042e98af31a3619b426b8865107e104c24a94151a6a14d45968ced1b3f14a46754af39a82) (ReplayFast.packedGroup 6 0x47d47448e1b19be1994114826e8c3b15c42ba85731d8d11a63b294710eae1bdc2678ecd08d21b746d98dec88d33b3423485d50ba65092234cecd088a00ec2dd944b106220f47548e39106645ec41d87af0f2a0fac3b287570dee15d42b98ded0dc61b643728e5309de3a242d2861d07f247d42068e3104521f542348df70c3e489412d8d311aa5187e12d846088d315c42b991b7082e146c2918469166d18768ba8ecd0aea159c2bb94251d2e08943ea86210c3a187c4518801085a1bd422a80511aa617ec03c920b048136ce2dd858f0baa174ca1284ef007615d42b9857707f247d4a258837114a1a3c6d9925b1c3e0bc46e24db39bce0bc46d954258aea15dc6fb925b1d2d37b601d85bb07d615c42ba85731bda3aa4a258831107a38e427783f923ea38c411487d519be3b1ea138cec99bf15c42ba857708d2339c66f851d28b13a262ba8573285938e62ba85730b261994238942d1d7537b601d85bb289620dc4528ded09dd38b609582da9bdb16ec2ba857307f247d409684e50cca1a3c6f082f11c59133ea388ecd1d3e3b1c04885b928f238e42678e7109121014419917b0dba48b2267cecd1d8e16e43ab876509d23abc37b86dd099e112c21f8d4528ca3a22267d47907de15c42ba85730aee51ec27e8e8924b651946f68d45044a01542fe88a7115a1e4c3d684cf284a01eaa3dc5750ae615dc6768cdf08ca330a71cd4790002000c01d802f1ce2351427494651d5e3a2433384fd087e38e2a3cc5750aee17542e98ded24b63a22a3bc2a104a551c6a388daca8eb14d471354738cee04ac18a82daa8e313ac27685710aea15cc7538ec31d6e39ec2448535197a331c28e8b18a8df15cc2bb91eca8db1724a30441780b2176420b546b8a52337aa34c11309811e6e3ce879a9b3f15c42ba85730a46367aa32c5750aee5192a33cc0916ae1544603546580c21144217546389121012a30c45b27e5517e2ba85730aee11fc23e80210b5613926c2cd85107551762b98577090b02943158484a8b719dc16d54598ae215dca2c40db81b6037c3c95459964a146c59454578d562b8aa2ad2e50e51514e1c283d2a7a34f440a054518aea15cca11544f889a13c2a26c38507a1512e2468404a4bf051c92f8690a8930d441a982cb288f09342da537ba6f6511c59b855d1679511e2a88557168551160aa81d0a887038498254418aea15cc65e854f198950fe3af87570e6d50f63588736a87748440a154398a5e21ec41954378f0218d41099435a5020fa2a19c78107c54a069408828a863085c3c187070a9e0ee49df942fa5ca1caa912c6d50ae215d42949224a85b04b4272542985de358260ec5231839508e1fc91f4a83b0c1c11a541986520dd2a0ac061085d4b4e3c4926895c3157c05a82070eea0efc9698ae0a8231c840d1839ea5db1de438392eca54b01ac952523d879648f29bdcab326f62ad2a06c78b0dfd1c063c387009c2f30dc2fd4921888a16ec70b491b9242246a9fdc5b927f5501e02c824088e302442458470a7e30a1c78b53e7a7ce0bc41798eeaa7cf3bb41838efa89b3164c26c53e18bbe10c29bec2db1d8b16ac1404eb1870a48c2728ce2109a5391e1c282809c5f1c542a14e258c56120a492c5d500aa090244ec6670246249444e4e11870a0b6a6fcc5d30886015c20b4daf8baa4cea6d4c5d3088617f26d2c4b30861363619d82d89b0b1f140a34d838da24df2690c59b0b32127c218801909012f6e01c80331dc51bce9298404858b377427b8e771a420b146ba86f317b60ba41778d8c97b71bcc2e1804117b6363411a811d0fba1f0c41c81490806069c21b84471a76349a5edc0410b8608d43ee883908061f0c3798da9023a05240d381b1086e111c72346f38b8601046c28e15060208d43ee87c31072100c37986ab17b636143ac81ef03ee052c0e8858326fe35ce2958ba08de72f6c1ee93e11c221bcc1ba42c5864a38bc6ba82c51bf238525edc1b11c490b162e18041058a36bc730811d046a1f743e1814903623b1245fc7830afd0b1605783db07ba0b146c693e91b063a641bc8da517b60cac6b942c58cd2170c02080af07ba047416282350fae1f6c40188a505861a3c19586d506ea38ca162c11d0cd2170c02082350fae1f743ed88030f86229416288bf07661a42690ce771bba13dc7288d211c5e0c8c02093c90fba1f0c3b083db0eb236a439b83d5034e4f9c0a44d218b86010475893f11b5201049e487dd0f860f6c6908e1127c2069c6a883d0a7c305e40a553c98b86010411a4d21823a170c02080af0fba1f0c41c8149028e100c690832b279134860d38437088e34ec69053c98eb207bc1ee85830a56149c62b86ab17c53ac66af8d551ac6047417782350fba1f0c9e44e519bba39dc27b8da927c238bc7158ed1023a3ac2717ce511b0a0c1c71753e1a7c24fc66d482ef1c554f862e18041046a1f743e18da927c24f9e08e8e2aa7c30c641ed83dd0292069c1ea86a306e93ac6334803d0b823ac411a53dfa55647ee3d18822a34308245704ecf82260322758c3db0fba1f6c3e188a502924fc43484e998b864f82728c2f105de36ba723cd3b1a81389e091866d09b11bce37984451c4d37e614293e91bf1234641688d0900f0dd436a85fc8fa30b1440387d09c831df41f44e03a3f60b0a6bdc7a51075354635883d69a77)))) (q (q (ReplayFast.packedGroup 6 0x2f6a7eec3b327313b1e10492aa91b71c7c46d48d987d6236275dc78322a13abe2b991689d3f08bc1168e7187a639be1ec8e55832e0e82679c5bb19e5393e2df93e29c8b1b449914e438bb617743b74e3f8d760cd242ec57f10ba127271bc4db1c4706642a34e1380d210ba6fac1f303d6073a6ebc5e30861374603282009b97092c1a9449981ae12626dfc11d22f936de2ea82409b3f367c17882ef1ffd367e7ee8307219136266c490d5060e3f7a6c4c2f105de40226b8c67b05b535a62bb80e70401252611583f50bd603324a3c947129216d26b2c2090426083c50248158daa205465f8529162d35864f2851d13e9351610b820f168134fe15e83089a7318d406b882b10521edc42f88b725820402697c6430b6930661058783183134a63c191ce9a4b1dd432b4d1f81ae345631a849c99db02641404cdf8eaa1d7439b4c998f0a1bda5aec54d24d5237e2a98707266a4d9c46f81d916b930be35586fc9723062410581b88f970d7c1ae8b408acf082405980d70f964bda233c7950faa119c6fc425b8876499206dcec319be096c06d85710aea07c40fc85730ace13f427681cf0fa62cbc65f855519d52cbe2ba85730ab6154465e47d38ae215d42b98b81172215345c9456781b6139c75b43ed8a9e2c8212dc0db19be139c75b85c909ce13b412d8dad28de13f4a3085710aea15cc1f68d3902ee2c5c596854d165d0fb62b885750ae614d46758cbd165a15646cf8cef0d4651ea12dcdad28de15d42b985771d5e3a7c27e94611a8a05dc58b8b2d08ca2c8a06dc7d30bde036c6d684eb08d230bc2dd8cdf087e096c6b08d711ab619b409184fd0082395212dc7d30bde036c6d684eb19be10fc61785bb1bea10341f6846128de37840208403106220cc431917b04b613ac6e2922d0dca390c71f8e1328ea39121f6c5ef08d2326466f843f1bea0fb42b3825b19da36dc6e88d1509fa19b40918d8899db16ec0208403106220ec43187af1a6234fc68f84fd279532662dd8cdf087e37d41f68c99244a159c12d8ced115a20e468a80410805345646c8d1499db16ec6e285f70c9e15c42bb8113098d326666f8df5081a17bc90e47d38bde036c6d68cdf087e11a46178df50fce0cec3e985bb1b8a356c6b280410f371b943cd47d381b636b46fa87e70676393c66f85ef185e036c6d6843f09d637d43f3833b28de1d943ab86ff0fa637446e58ced0a6a375a3e9c6e50b763714020879b9aa648b22b3c7650bde1d5c37f843f0aea15cc3cd86e51c86359427e946f192638fc29a8e448a770c3c16c446b8aea15cc208c67509c9036e6fa8257185e337c21f85bb007e100c41d87c5027610342f7846101b6104427885730cea15d4272811b07f247d42b8817902ee349468f8d1505de05240d88ec71a520c645fb441181b605dc6a240db99be10342f78461185e10fc2dd803f080620ec3e288311bea1d5c2b885750eca15cc2bb8b0916162c1c586892f193234bc06d811b023e047471193750cee1bfc3558d8c81b710441f6814301b61e4c105818908d6159c28184fd0fa614ea697c571161a15cc5858575161200fc201883b0f8a1a0c33a84e502363aea64cc13b0aea15cc2a884f1028619d408d84e4985f337c21f840d0ae215d42b985ef1ad230bc697846102ee2c245858b0d26ea1a8c589854f1ce130be6b485750ae630bc737867509ca36fc08d85bd007a32649e98e371be939a608f93d4985f35a409d8c2e9c6f05e471b4d6999be10fc6fa840d0bde11a46d68d6909d639bc27e8e711cd2487612b84609cd315d42b98c930a6a51bc734519d8cee1ad28bec03d233a08d28afc1cb247d136617d823488e314d426c84709d8f1474911813f0d562fea6f5c0010805326617d8c991bd638de12d8e369933337c21f82ef05f61d5c2ba87650bde097c70986ff28a2390c27e845b1612489464c4ebba49a050c9ba86a3243a2c4a754c3cd0e75337e2ba857719bd14ce29982349d3700f4a0e4e978d460f623dfc7a90f7d3a268ba87a69d0301542fe87e1048139fe04c827e9ccb1ebc4234e5380aa4ea260ece39183a2b7271cc51b0a522b62676c5750ae61b9427e8cec9c6302648c64e1f8226131270dcea70a6a3ada707c113232537de2a68d008fa3048c33687d09bdb11148ed4de786a64c92234cde108d251746d14dc58aea15dc2ea85d319bd36ce01081589b630ae412a82ae9b470a1c7074d99825605626a9cc37080533ce22488d299bf3a4c92d8df491870bf414846e3862e0f62268c79309a21f52234c0a903e207e4a3884691b4636640e7848b1b623b343ab85710eca1bdc36e8cdf099f2e242a88cd088d351c426784690dc6230c24587570eca1bdc2b8857522bd337e2b98cca9187133ca3884690dc6122c2748ecd0dba15c42b98ebb0a6a331c2ba85730a3632f2371cecd1d52230c36e86e291871d5c3b286f68dc73b342748e9b0dc61e6c225843f1a725194740479b8ae215d4653937519311b8e2b885750ae6113474084fd19da33cc2a68cc28c3f45f4461461d87de51d4091879a88d3133ca388ecd0eae15d43b285770dee11a47348e7f0dba187c6f5861d0a6a1b8c7378437087e3a2473285a508591b8e2ea82250dba16e41f785351cde3a2466f866504dd187e73f86dd0b720fbc2ba85730aee496c73285d3087e187429a8e6f07f2) (q (ReplayFast.packedGroup 6 0x1be2abfc5d51ba555f635286faaaf71e0432994dba4fa4a42a24c36d29de5122a23c36d29de05b4a5194db288d55e63c08656aaef14a4582557596ee14a4555557387ea0fcc2305571842e083c1048ab496d355c41d583bf16d155c663c83a91745555609b84f4a43f1c1c0c485570a792d8e5b1835d1571315e3e58c5698f755544ac4b6b98f60eac1df8b6a98f72ea41d48c7a98b72d241ae8c5aa27b15642bf43819c7e077e0ef8380a257157c53a5127a43e44f4895848d224d55be02c8242aadb05540ea556b83d6160aab4c0d701aa2f2aab3d4d726ed06de1e281b6a99b53349579250aacb056c19b55639fca42b4177902eaac31a7c190555faabe0d8c1b28a1caabf0a441b48a08a94b0164a5253d98086022a529ca5306d24f62529ca1d06ba294a42ec77710b95576aae83b9077e288aaaeca2f076e292a214c42900d92f4e28e8bd297a314a42918bd0aab704b42775559a2fe51cc27852af8eba1d54957429f81c20a7a553c35f154d555e1af8926aaab0d744d15553a8b645fc27a55518a5214ac4dc554f937a27d42938956aa9b1df41f2554b87562d92a45d48b2a9a552c59f554d8a52148c678554b8a362cc2aa4c5e30869551e2448ff8aa8b3f1c179902aaa8719dc16c554185e23f82a9fc35f15e154f626f8512aa7732ac1b48b0e9733156c2a68b9898ab1ae435d8c54a70f372c9c35539aa7211142258f2caa7344142238f32aa6f39149bb55358b8e53b2a99c5e3085954c610e8582aa471664a91552f803a0064007824b22d601b2a96cb0d06d2329aa95c369191d5346a688b1aa6ef4dcc9bb54d7a9c2535aa94c36906ca2b4aa93c77d0f0232aa914d2290bc61182a92c76b0eba1da43aa8e4329da548e2cd864caa431de4683522f8abe155c6634a4984120edc9178a490369547e3118480812f025c04a8200aa3b012c061551b8c4a09faa8cc0a10401545ea8b8cf70a3232aaa8bc5250a36325aa8ac2c7247a07cc1a8551389e213e433a86b4aa230064218550f82b60d520dbc7070aae06240db4c078ab2153c603550d8a3e2b62a85c05d02dd54263aa8763282d541e42f882aaa0b0074218522f84120edc1f247cf8b4a16ac32641b7836e1f3c917550386c60a42a80d3bd1045237e1cd88df073953dea7b8354a9ff137428954fd83e64652a7dc3730d564e82a7cc50f09ce1182a7bc1f3074153d620e850ea9e701240ac54f18d62337aa77c22b045e0d3aa76c5db0c3134be3238d2ea9d70b3c1ce52f7a2264bdc88344e189c2388aa74d3b119bd53961b6824529c9539e122837129455396165834ea9c7144c287816b086153861fc83f50a1d537e11783f90d0216d2a6ec7550ec6185c37f54db85960d42a6cc43500d20d52a6bd16d0a29535626e850ea9a703cc10054d1990645462958cd090b7454442d9168a99f1c1c0c4872b0f9e06daa66c6ad19bd532e1c2827ca993008400d80f2a98b0b1c8d4505f82da0d527e1cd891b3e110c77b4d899b123f0ca62905ea98f015c9eb946f9cca01e277bcef728dd531617983072051530ea169406a98307a42a35463a8c632942958d0298b30da41ae8c58a97f08646b454bd86da0c9aa5dc1f306a952e60af8e3e8f2f1ea43cb52018f0648027e1cd891f89367e6cf8fc2a96f204419b54b5a3fe4b9499a54b382d6094a9d3d3a700e952c60208404a95f015c9bc8e08a95b0c8c16683d6a957461c0b754a9880e529e35985caa2bb45747c654a58bb2106aa51c16d06a5528600d808aa93f42a4850843b214552767d98fa108763e9aa4dc03300723ba2a4ccfb31dd2110c7d354979e8e44b421e9138a80f1764a035495a27e3ecc244912ca8cb04cca32549384120efc8ff488391062092a48cef505de3c728f8c18923e24cd29f3d3e71e7a10e479d53e7888e11048924ef7a7ce3bdc1778f1e837b0e1419141bb837607640de548f89b64e92a46c2f11efd239608e88e4986f30dc1fe548b9a062d1428e8cf6a9132c141b48c86a90f0e141eb4e1186263842828d0ff1e561124876502585e63ee27e1d0511f860bcc812544b812e512aa42c0470115520e8248f670912414a9dac6bb276952060d183a0a8ff414c824848720b151f693480c8a8f7015499154798baa2494a38c7e10bf551be9f38f08a84b1df41079424a8cb0e1c16d54638a4e14a4655540b801e502aa2cd05d209e10ec824544b8386030a735c0491cd550b63f28845236d4b1600892c4a84f015c6da5425a7064ee41f2541d80623c029e9c38b05014ea609582d8a733110c2249124a6f3460c03c4e6b839639ac0ac537582621392992c24506a54c8e01a932288af115c03093e0a64701e4469d1f311a54c260cb839c99e720e467952f789123e62965c099018d4b1600c808aa58344bc8a084891f694afe09782d8a5570e7c9b1819f019549e601a844900aa24947448078a44b12848ee522380c210c290ece170801237e050827e91530fac45447d18ef2237a30ec3f10fa108a6114861c9bdb16ec6f641358af204d2475c62311d547e62a793789abb00f46ae43b1876249e28fac213257d2e462a88b90a39f043499f44d9807a13628bec03b28c5096e2dd825a8e030f6c38049218baa24828b4c0e1261145460c892caa1ab084c97850c9878e4b12804c21523f1372e0b48dca9fff0eec94b4bdb8082) (ReplayFast.packedGroup 6 0x49cc935435b875e0d6ab43d1df22d1546613d809d2a315a1635286fcad071b1c37f493d927a24e40155681ad02540c58f568186ca0da456a567f8c0e18342da54aba9560802b3ecf67050a3dd2b3dc5a90b421862b3cc3bd074e31ca7fdd61521860bbc7fd47d188ca1f42b3bc599086559d62d1859b0c31577e11695deace7184c3c583710dfd0b26164834cace330a40e6566fa14241241438fa088af127c22b4e8b8b563a2ab36c3db07ba0c3416a566b841e084c50c48038baa0cac2fe88a722ea200c1218009058559a627e93d6accf0264b02c1cb11af044c95e480d8ef258140a543819416283415e8a0886b70d6c15e87090ee61a241c088d70e510e064068819070159960cc966384360742b30c6c50a1d597e35386970b6959761ef86490edd068618991a8833b06840ce5633808658cab2dc8e10e5120d641a8562acb31c8471b4aed86d20d7c57656578e3216d423a8548acab15b45c056538ce619d4711565183461c841ce48e191c220b41f3419d833a00aa975c4db29aa4dbc288875b0d9a07cc8b685b508f6152a1f2d2eb07c957c6af885b4ac9f07d42a552c383464b0a38cc7190e3a16d2b26ce210829494e2df9252ac971f7c43f564989b632cab23d2e7198d59162b7856b012618842395643856e0322b20c78b2bf958fe3c695fcac7b026c8d551a7a34e11cab1dc09b0092031ab1cc09b018d22a6a008795115158de183942aac5315bc2b59628a4a7100c92996358cce15ac2b684d2ac67026c01556318ada15a40bb852f2c4a218c43c562f9c425892b16c87d108550062b7856d280158ae43e852eac5302442365627835e158ab12c56b0ada047c26a562388da20f4443562180ae10529edc6e527b5574607095d0a403085c900561f87ba1b1c3b74e25814a3892b0cc06b2c3158761e7873eac37005401180c6a2ab45541295615ac2a0c1c1788fda9efb3d8c1788f7cac3317ac21856178d9a1452a86c52b2a194ce61c69338ac2b3f041799022ac2719ec16b467da00a3fe424390008cf319f433c876e8a2f1b243b7867d0a2d19c633986710edd584638b83a0ac1f474c38f862b073d58361099202ac1705340a9925686ff4d341bf560984260e9c1f3526f81c249bab03c6c30d8216d28eac781110a1ee48ea56058e921ca2b01c637246d580636293a2a737084c9cd55ff8e965642936c21301ae1e0431a926cabfb1b1437b55fb8c2250329cdd39b020157de30295f6abf311dc25455f78c160332afac7850e6d40967a582f31eb1405e8129016abe708640e755f18046120aaf7c695193157b62848069086501fe362851480fb01fc000807cabd70f249b155e9885a54ccaf3c5e70edd579607087f6abc7390c30c55e18c6e2ee2757ceaf0e2a13ac39b55df84560abaaeed231055d576e10995b0882313e420884f0abb3019421755d784260f9aaeac2130f0234e41f347f78c6e195c3fb829cab231decac855d384d64adaae8c63925de427414e53eb8ade18e49f5829cab9f4e6c07f53d1807a4f42a82c5a92a09573615782b8ab970ed41de8c00ab9318d4ad852ada55a040aae3c635029547c610383c7016647c2ae2c3b90ef250bc9b455ab8c4e11f20efc8271046204440c81df06692a46351873e94ff1ac439f4a598d463262328c715146a1c5c389827d0ca21c54381871714b24d54548866114fd4d561d3826b0f0218dcad5829b03b607849aa55ab8ff2479440d8823070607649484a7f8e661c5438b8a59074e09ac53995ab14fe510c95b87f90fe2429c245828eab571c543ad84ad09622994547852519322a4a95bd44325de427642f87fe8ca31c4c38b827d0e2a28d452c83a704d6427206dc0db1d99052e3c092b707c505160a580030289126e23286350eea154c38386511176208442f853f03c2126a9f1c03127c54bfe01892feaae7170cad554ff8d9253faa72c6cb29c9539e36394e6a9730d84a5c54d58d925352963c639258d393e01a8e4e89c31c6427054a38da2528a912c62324494d161e6934489a30fc426844ff8ad613fa610c3df184148a6ab99228ab871ac419355c1894a375a6b0ccd5199e14a458e44cf899e332a4abd5c11ac2255aae0d5c1129e148c4f055c18a52146c4a355bf8c4611f2ad1d05d2b463ecaadec0a1072204cc0d255bb8bb61932adcc41d1c8922260f98546906b222441a4dcd8b8601046e652758efe49d432b55afab5e563aadbc2c724a956d62de844300ae46d2ad9d0391f1a0a1c84c55b1a52256be93e9578a023015402b9010ab5b16f48a755ab8b764172ad4c5bd0b8644b2ad3c31709f11a463338690a6a32c3457b8ac126a22c2a91ec1a3247955deabb8c86ab4b0d7c57455a3850e42a29f8cee927e23c1aad0c055236b00cc8da8234ab3f41248508285220d421602b80552109567601e8ef0ab37508c19152818d5e172a5b2c36916352d8e3c09281252d2a9e1dd83a716c920765538b628ffb20743fe9442ab333e64acbd09d050e410a553c369154d56561af836915e1032e00a80230195564e1359442ab2317d432c4c578ec6178ca7195328f971f2c62b836915dd555e1078209155531eeaab8c7aab1f1e041f4558d8a2a4ddaac5c35f06d22b9aaabc3692aad56261dd83e0a4e749cc32a55878456099aac2c155064d194e3c08652ab0705dc7f255818d4a))) (q (ReplayFast.packedGroup 6 0x25666b283e092ab1e04a1a49539a72563a4a5c5bf0805251e1e692fc926b085497d492d888643a2493c78b282d247e792843b1e51246621e844921e1243e31b96872af123ce1318c2e91a71e14ac0480f910a4b3491b48098c2e30ba3cbc4b7057116c60c493de8b5b1b1c1a945a7806a234a2cfc1890aaa0eecb4b43f9a226441c243911a87ef1e5c03d43f5841e563a1f9d1811b510ece1e6878725f90d867dc8fd105e23f52014c3b906ca3aea012c23724dd007e1e49300802f00a41f9801707ea0fdc1fc801f1b06538428896ed0ea61d6c0f585830a8613bc278813b06c20564358831d063625a40128c7b077a4382012c025003e5bb44ae852914050d861fc83f3003e13c4b7681552dde007cb7683f507f2360c2d8802907e60b6427793450d062b441fa83f9003e1444a70815b0d6e5bb46c1836113460a444d882bd07660cd21b0c02507ea0fe400f851102b6360c2948927123e167c496402587ea0fe400f851103d653843a9858302b65bb46c1802907e6005c4a989f713420d8427784f10d0604ec3f3802513f61ac40ac8991268a26ac2cfc2bd1c7e0ece4078809075a34fa012c3f907e6007c1fa851103d653843a9858312a65bb44fb84ef1b0613c43f3813b0d060fdc3ad854303e616c42cf87250ee65bbc4b486b512da0c74102839d0765007e4a5801f13c60094969939d2ddd00964a5801f0b5a169c2cf85b1128e00a41f9801707ee0fe44b384ef09e25bd40ac89e70d620c6c18e831506d227a41df90d921ba42b4870902f0de6437a00fc98d2dea26341f983f92e2e007c27784f10d625bf200fc01f0a4614844df8a0312e612dc25c89fd121e2b844e8401f8052007c012801712b2257448c851f126a12dc25c895511e62b8449e498d931a5c5c96996ee931b4c3c1f983f909de4e7492586830d46254c4f6899113f61c1cae296ff1395252e1f983f90af213bc341898d0a3a5c54b7a86a30d564c3c4ae891f1296153c3bb821707724c7c395498d87f20fcc27786830b62167c2d685a7128e14a44f396f50d461aac98789e9131a277c2a79706ae33184c133571792a6148c4fb57158a3614744ac568d877e5a32b89c3bf25a95c4625f84c92e1f039c254570d8c2e1bf2b85c77927355c2620792c6a4970554355924a89ff13fc4158ec68e571c1c3bc872a9297252c28e89ecae0f16c42cf85ad0b4e251c4ef89e90e0e57127eed34d1fb9468605991a0a8eb07e43b746f38082170c24386f328e95c16363834ea2fb20f4418917cae07065c1cc5701801a214c23956ff93f6154c4f656fd8052005c0ac56fba73a1ad2b7cc7b721a95a3e163834f069a1d6cb4756738d8e59ca469c8d300f55bde3ad87510df555f63c2957caadf044c893516f8bb255ba7f1c75b0e7127ce10a8977a2de15fa4b4c96913e625da7eccfd91fc549d610a9274addf16c42cf83f307f213c4b7784ee93e727cc4fd56f580520fcc00b83f909e213bc355815893e715444f94fb1a0b6409c17390349efb3df47d843b393da26ac1d994ce92d325a42ab855d13d925a64b6854f12d15bce3c79268837302d40dc56f1858e0c82b77c1550d695bb636294e0add707cc0f581d0add3446cb73d059050a429a987c199261d1d060788740adcb0acc13f56e3a8b645fc0999194adc31844b2041bd837a0c9a1bfc70906fd5b7e7f89043060e448a816d02d06063f8a816d02d1f920bb47dd502d85d60c1481656ddadba14ac2928adcadbb2fec2948ad2adb71aa437e56d986a6179c36893fe8e5b0eac39656d7959a149c5de4ea389123a8ab0ac5e70d8a4ffa7fdd6151ff5534e04b94d2adab0eec51756d38d8e4e8a68dc59b1a355b2609b919e97cb2f941ae96c8ada30bec26656cf82ce5aeab66c09d013e18b2a9ec6c52a7956a63b187550dfd55cead4957320915b2e3a98512ad930d6456f56c782ce144a5f2cbe506c62bc2b62c27f04f618a41ce4e1787fa175470b56c38bce1b1421a56c1839653ca814cfc505d640a2b5fc5bb0baa4872b5ec16d086913362e184ccad771b1428956b9841615442bf56b78ab649d2b5ac88103c214f2b59d65f2bf9200e33482e71005498e9318144a0bf1b4482f4ffb9ff6412ab58c71f07415abe0bf8d30a80b0154a024e519ca24f5ab56c5eb04aa46a412956ab803200449fc56a7a30617f2260c4c12c570adc25f4d219bf24614492486d893e58622cac0a50c5609fa26bd62b10850fc604f84a308fd050e2d2859d0c3102ae690849f0816003c008868b086101de0bb811f07e200dc02b844109fa135c2ca858f0832211c3e287af001a050c055807689af05dc08f803700ae13f426b96a710d95aa624f8430ac9b015c22084fd2c9a1352b53c7c50f5e050c05a8076925724ac3ee50bd8012050a7ecc2f106060c1c7ec4fe39fc60bbc18090bc9fc73fcc1748fe2ad4b0824ac7882b0f6e084c06b96a3816603fa956c213077602cc95656a1a51a03f2b4fc35d2b5d06e60c383b30371484e90986b4ad3b1a8c39b569b856e3702985c57526155a6633d82dcad2f02f48d0569582da1b441228354ad27143421a5691870e0b72081cc59168903f607e81db02055a3e0f9839cad1b1de40c48557234149de06b93b6975f035c93b8d1e8a7f15fc5d7853ea69f0ea494b8187269d53ae38d94eaad1716ec2248db4ad13) (q (ReplayFast.packedGroup 6 0x3f4600b916a9f9b005c8b6402b802e00aa2dac0170b690ebe1d793269f73307414849e5a04a3da24abc017233218a4b2f45b38b6616842d785a912ad26f6117822b06de5c124dbc9e5137a26e428d89b693cb3ee4292851913c93ee64fa851f13c130662a88c189f5341a41438f709ec700ec7b14f798d8a5032794c1f728e93c9610983e88e5b1de439646538c6e194a787c3a320593aee03596ac9d3f1c5439b4e558b7a36f271fce9f019538062f396929a7304ccb484c7b8b7a1362501c2172cd50b260b282c893ef1b04af749cd879656da4e0c099267102ae22680aa935f04acb364989802e0a4c0c892569253155ca67426d8886531a11dc35d2849063e7a181772009032e116823b074e08bc116818f24aa032c4d783b504da2622065c22f045a063c92a8929019608bc116818f24aa14a496989a8934b02dc8df49358efe24d24ccc6c514b109b60c7822f0d4a0dcc19040cb831e032c117822d24aa09b24b0c78923ad23be1748fca8c3b15a4117822b0f064d2c415882303ce34e444f429583220a4c15c426d92c256620c7c18f045a08eeacc81132c3508e615b89cc831f0ef4117822d031e0e9c1dd89b32e0625d20c7c18f122608e411d837312b62804501852b13f212e44e0423b832216cc11785a1045a266411d89b304d6424480c82bd05e2269484f8d830d6908ee4cc823906ae08bc1168399032e060c4ba820907c220ac3e6823b212240641779597036908ee11c8357045e08b41cc819712ea08241f0882b12ba27c42b58c7b134a060c4ba820913320644013822b002a256c0ac815f027e079c14a8fcc84730644117822d047209ac4d9895d073231ec0cb89f1030626944ba856b041208ec4cc83591c7e20ac1f0423b845e064411c826b04da0c84355822f06420c7c4d984eb05be31ec4d28191044208ac500835f09da42b4817906f21be436411d85c30c3908e6117822b045a419c8489097065626946c18a0106d2256a0c7c191045e035472a89b3074e09ac0c789a51b0628043be96091046479440c829b0e920e0c0c3897504720db44fb4239832208b472a89b3074e09ac0c789a51b06406411790910b66168435a899905e2427a0c7c191045a39544d983a704d6380480c822f212208ac833821301aa23bc110832b04720cc415e82bf07c2425c415825f04c2079c787909b12b6063c038942128553956109819101aa03d41178023045608b400a895d073231ec0cb89f10306269406189750ad60eec0598f6d1ef20cac19891fb07c138fe0c8822f045608b41ac90ad20de425c198829503cd0cce41191e51056035410992370666079a6c1c22f04560dc4b824d398d6e543a63dc22f045608b41cd83990eb652ea25ac85f258d064625a82b10321280e4ad8529140127fe35186fc93df3f1c172902a93bb140448249db8bde099a450c6b12c39064625a88a103220acc26249d7ac220f424e3c7792c1927161098954934f035c9cd499b8c6a56ba4c3c155039d2616329927d2865260e117822d1ca9254e109878112a526062fa8b6292c30e9c1dd896092ff08b49f8497d81ae277a4bcc2132b1d159e3ae873c832312d40c882b30acd257e0fd82ae923b16cc2d096fa91ef084cae44567856216bc45080230902586c47b8567123a4b4c4bc80b712bd25e647a80bd12bf22841168fa91eea3d9c142897908ca240c109895f276d25e67b3822d1eea0a1445089d724ee241a48ec7890e2a449c2a184e70e6d159e3c485af00461204117822d1216276c93492cf12de07a493f961113de26b42aa856691ef228447b88a1045a247405b8f751ece0a144bc927713b925e6989821312bf033cad8862f2bbd247648189130c6a0ef4ad8820f11e123de48589db13fe035c9894191896a0ac425a8191056622842614191920212d40c888f70f02258c25a88a1138618d406b929c832322840c888f7896e2732450c0f10c96577a0c8c901004616bc24089c30ade18d406b88f7032212f4aef4191845e08ac82f89c5004e0074011822d002a07d40fd83550d6e1d6c36392a90742273c49e89c7134e1dec0b0820d0e1e064445048f7938618d42b7821b120208bc115822d133612f415781f50b064b4c9ce87710ea2274c4e783a10d76084c1af83e92a02269a25ec75524d112d625e84b5281112f625a82b9097a26144bf85af0b42008c00a84b3097212042059126897b25fc4bc84bc896b25fc4bc84b5130a12f696a855b0ab215344af898713064a244c0851d123912d64bf84b511ee02dc50185a1002a12dc33084b112fa102ca82949c896b12d425e8984896b25fc4bc80230b5e4b542ad85590a9a12d44af4a0392f2586c25e898525aa032cb0d84bd130a25fc01185af0ab2153425ac987130612d424092e693fb18d44bdc2172b6125e61d383bd076a25ec4c389e712f127ee88e903f05e242da4fbc155063d27b630b826693d31dd4394495d834625724f3c22f045a0f2c92a49e38c8a0aba4efc77d27351d0e10d81ce8e63065c1e981d48e5f1cc43a1872e93a313b427491469397005c351875b2bee32624dfc39d073226c63148e7e9357085c31a89549347026c95e49a199522ddc2ab8c9c932317542de85fc92db00fc4b6498d8ec61d5437b49738d8617b24b6d43b080525a63bc942f07c5259e1dc8b8a92bb08bc11687210741) (ReplayFast.packedGroup 6 0x207c0ad835706da0f8447888fb1046057c8f281e70e9a0a6a0adc0fb0b4223e4065801d12260f3c47a89e711fa061c40f819104d60824117822b045a056c47d817120c637ec847832f03cd05c6115822d02e2079c198832d20c905c6115822d1bca0cac6ff415b81f6168447c80cb003a244c1e788f513ce23f40c3881f041208bc115905f069a24140ad856d03cd03ee2d0818d01f605c43c08783132612c44c741718322035406583a325c2262a07dc19101aa032c1d180fb079e05c43fe80cb079e1e043be896f12e20dcc30996848f6709ac06a87ff105624220b8c0fb13ce084c0c681710f921ecc41547c981960e8c9a59291135212c44d647b381665be40c841718166084c0c880d5268d03ee109801d031a064414980cb120e26cc4ae83c9057227c44ba8189016615ac0c880d501960e8c3d980fb00de1f2441587cd03ce06d40b8895a8f93032c1d1822b2bae0f843be83572e3228023d9c9f112ea02cc06583a30f661f245c884b113f1241e00e819101aa09ac48387b10f6a4794414890985361d14b04490783224bc405b89d2903f064413580cb07461ffc40f88e385361d2496d4295905222dc471401d831a00742568294803b063448382950962242400e89c89213032c1d181910ef247d496b8940920f032c1d181911202242448586372412241c4ae9434921324040c680cb074612c496b890892cb184c37e4941816e272249ecf5b1f1e0bc47bb4923860e3f5a481c6c50df5201e8ba917b1b5e0ca440348ff8e0e155c4b4484babfa1d4471b45af9d3e1d4c98f45a1852a06342d084b10b5e24244868525095a23fa2d7c0cb031a0b7c14a85a109620e8c0c880d50b5e08549a5882b0f6e0404037822f045619842568267136e1e8e82f83748b5f064406a80cb074612c44fa89c90efa4b822d0c295031a032c1d181911b06184c25884ad0b4200744cf89c904260d6405b83e1251a4bc200ec19101960e8c3c1934b23ea20ac3db80b700391686b0d80150b42102c11688ff004f59bc22295a2803b0644013801d0046005448089b5035224f2281c557248506e6103855f03710cce26d8510835301cc442418d83220ccc06a81a9031a16bc06583a30a061e8c3c187fda5c2258a3d1c21501960e8c0c880b30c3b4bc429cc7b510524d2a281c19101aa032c1d189a912d6505c3b887790efa27e44fa87172d390cce0d4818d0b5e23d448488fd12ba241c2a880cb07464b520d4c3330351082e13587fd243506a60c685af01960e8c0c888f512062424105818704d64adca2184630ffe1fe442f81a910364b1c96d87030e1e241c281854309b62412199c18d0b5e064419989d912d609ac10380b328864b349784333832203540c680cb07460ccca2389648667032c1d1819104d6510c8f29282831b16bc06583a30322063448189090ade18e43c1934b25aa20ac411885f25de4b1c23183331226153c483819912ba151447e84db13ba4ef2199c0cb03220f3497388fd26a6241a0c6c0cb032214e40c689f913b20f344d4826b256e510c23187f925ce206c9ae89ea831b064406a80cb07461e0c0c692e1138506360c880cb07461e0c8fa934b10561edc442802f1046479442f92d50c724bbc963944324de122c048818d0a6e212a0c6c44100ae0fbc06583a3269620b44118783042a15a40c880d50442228c28091b7108e2104006884d27fa06343d1861d066605cc49145398a72260c06583a3045e08ac9a592d51056208c2ac854f10be47944f0899d20be250428e89d493c3064497792c7288649bc9fe88530f4a45ba4c1c0cb074606444ec877923ea575c41588230f6e217c8f28885258e49bc017822b045e267c82f89e1081e45bc6c187e513ea1eb42918d308a73032c1d18191289227643bc856f0c72575c4158823104a217c8f288b125de510ca3a89a91306257438189eb113e4cd429c8332a8eb09ac0c854498322032c1d1877726964b548fa882b104615642a787b710be4794442802f1386212e97792c7288649bc22093fd10a6212c3d7883f1a6214748db54478f06505a2d7d4472c3616bc01184810bde0644149801d0b4216a41168015057212dc2058431224e26d4a4e949f050e5162a23c191052608b4b0d82b928771984ad15435876223f26e8c0691ba150be30586050b6947c62ab91f0a38b02d48e2542d8eea1a241b2872925ca50caa12c6a30f0a3a7aa10c55923f927161b289c4a82f02cc95d54099852073a06dc2370bd2178406d53dfa08a0bcc8104d9389a2364a9d8c0ef00554e7e1dd92d4a70f1de41de94b4a63f136ca7e933ca4870624921888329254c3e2878e450d920b62000c0010012051a97ec5a90bc2177c036802aa5d70db48c8429f8c720a7a964c77526694a7610596b6a4ff160c0f5933c8c0350b48b745ff8c0216142ff4e078062381a2f1c5e32bcd495e20d9255a30a501a928c259055d005e00b96b2a497005cb3f522b802e597a8fdc0172c65475e00b95f0a397005cb2b4719802e1c628c0c01725d5067600b819ca2db005cb38516b802e582a5f3c01717cd30a600b8c28a28f005cb03511d802e4b2286ec0172891436600b9446a13f005ca66509b802e54ba84bc017270d34be00b8d2ea123005ca745067802e4ec2816c017273d409600b91caa033005c9154fd5802e4942066c0170199))))) (q (q (q (ReplayFast.packedGroup 6 0x390e2ae854f16e938860cf819b833600aa70fd17b0bfd30362868c0c9c370d741b48c509c2b39bc1cd4e118432267a6ffcfd927be3efa6fdc4750e3a593c2544de58a3614a45964de184e650426e8c38522fd37163b780db2b8136b62e194b09b4726241574d8585421652033c06700c608026bcc1370d0236326b8cff1221e3cd46ab87a90fb231ec8214d5780ae110c6ab4d5b8b7245ca6abc175006201ea6a7d39702ca1392677c5bf24c930960df8200984339841788e14973b3f340a98df4972302841004b2f8d56184c1b986fc96470db484b4aa9890211fc313854693d7080461489ea94031b1437f49f993f205fc0bb8fbc93f33bf40bc8eea81b7036c6e849f581b64baa2f1c0db0bc5255e06d895693e3036cb0949eb81b646424f3c0db29a5278606d94aa93bb036ca8c49d981b65a624eac0db2cb9145e06d85169393036c6b849c381b6578a04bc0db012d19e606d86788ce3036c33849bd81b657a24dbc0db22a926ce06d961e935b036c721470181b61c0233dc0db0cf526a606d9358933f036c9b2499d81b64092098c0db0261264e06d8c20931f036c8ec48d581b623522f4c0db0bd11bb606d86ec9317036c8cc498381b6471a4bac0db230d1dbe06d876e8403036c100497181b619e49ba496f879e1ac4ac2496ba28e1bea4aec0db037e4642347c0db1ba210c230fc5b90c3e1a3a3b4cb9d0ed1256e2ca9298928316ec20149138cee3842486c0331ba5242e0198e52921310dc26649079cca15c2482c033271647cc480c0331d7923f601082808ebf11043af48fb887e1d7a47cca19142a146c50e48f5801e4ad2476c359141520160228d9881b7036c76147fd862206323e9c44909991f2611b826688e320f443184708edb00fc6c2882e8ecb05e4926475f89fa15c471093ca88d7170c171846a8eaf01140ac4577995207e45894575807e498a2b9c6090b6915c627e91b688d752c496893c887e7552c5be41f98a3a149c64d41f1a792170c96894b081b71f242b880db03e230241f987650ae215d4355881519a107c62b9857503e2508c2b8857683e31f4c1f981f103f21d5c3af84eb08d65a6c0e7475f8ae215cc2bbc0db0f92331c2bb8d791c3651746d18de08aef15c42b980db0f92331c2bb91ed1c351d5e3b6875f0eae1cf416f81f9100a1ff4a2e83a107a120163e480db0ae22e14275846b1d5623b44028d5a91db06bc6d64805a852355a3fec5710ae6036c3e48e1b198d1f4e2b880db0f920fcc3b2cb1b0aea15c465f876518d214844938c828f93036c2b885750ae631a43e9875f0eae5a72234ca7b0a9e29ca233c2b316950fce1f981a70f921db21f9c3f301b615c42b984670f92485423487d387da036c28e944088d304ec2b88577196a334c58d8635077a083c72f957b039617bc2348d788f93036c2b885750ebe1d5cb4e8c6887db0fb458c446781b61db43e98571170a1d7c3ab851b0e6e1a8c5c443f383e207e41f981cf08ce1ff43af876d0eae1cdc06d87c90eda1a8c28d8b888ffb07e40f883f3039e119c3e4857301b61db42a887fd0d46146c66547fd83f207c41f981cf287e1db2233cdad03f207c41f981cf01b615c45c2876d0ebe1d5c39b86b108ce04fc58d476d81b615c42b9876919a6331c2ab8b848ed31bd45c5854f17051bd62a8855d199912ee05c8c0e88cf036c2b8857328cd0fce2b885771c3d036e06d85730aee1bd423e40db81b615c42bb8e1f0ff9036e2b98577100a11f475380db0aee15cc402847d0ae251a43fe40db900a121c73d844d1d26116c6a784bb003a19847668dc5086e193c3b687690ebe1d5c3b284670bda036c39b8ed51bc223b436e80331d6e374c274945107e5119e7668de11b8a10dc2338665080e16d2233c3ef044616f42fd8467114d23c600793028347015c0d148ed8ae215d42b9853509fa33bc2ac8cea91d32eec2ac8bbe900b1da43af86f50c5a1ff44028ea7090e39ea402c04b0b36465c25d92ca8ffb35e42458ea68deb166c2d185730aee517c8f6847f0ffa004400c840b0dea20143fe8d7908b211a440fc13b09e520163fe81f103f213b40e78dad1d6e35e474984fd035e1f4a3fece7b091a35e23e4cb2f0fa51e7e351924e8d33156469445a181ae4c121fec3bf07562aa20d0c31903410fceaa283072a810cc67da828721550cbe2ac9200865b1aa434c85b485870b0c594851b16450b0e28e946a844307248c941a389fa05dc08f852f10f21e544318e86831b04acb60417187e64f5a0adc2dd05b20c4ca0840fba61e059c28840dd8dba11141fe8837106622948bd88e881b3068c3909411073a16540eb92c28173301c60485531849007607d85a111f2007448989e711fa08bc11580d901720afc47d905f137a241447885231219036607d801d1226168447c819113ce23f4135822f045a424a05cc22101f6007448980cb0b4223e41e788f5045a23b40118015018606444f388fd04d6056c06e80d902e23dd405c879f100a1e4c3eb822b031a08d42c482c32b660cac834418d8b4203ec47c801d122606444f388fd04d608b480d41718322168407d88f90196007448983cf11ea279c47e826b04120e8c1ab83e1104a1fc414780fb0b4223e400e891301960f3c47a80bd1201056e2d080fb11f2032c00e8913079e23d44f388fd030e064413582090746) (q (ReplayFast.packedGroup 6 0x1df41f14f339e6610fc79749d793ae0f62b9dc311069930de6148c368bd302bc2f457399bea054cb965737838645cab9ad0a307a55cce8f591268c7718f431d4e438ef21ca49729368934326847218b7d0aa2328ab98c42108465122b97c19d0a893b0e0fb8ec2ae5b07cc0538fd0ae570ed41de8b5eae530e9c1dd8b66ae4f39dc2668ddc9b7338cc6fe82851b712d4e1d383bb16a55c961ee8fd1005608040998354ae474f7c10053eb81c24faab90cd1711955c7e16c8e70a71734e49c553658aaa154464145178a2e585c2da51d9a3b24d940208f5a8bef16ec2fb4f4b807e3d2ab8ec6cd0bd957de0b395f6ae375354b8cc5b528eb1b34a3a571787b60802b8ac6a32be95bfe78b8f06a74f00cc9d354d38396534c1ec5069a0d24052a38c5d528e236ba78bd6ff1e2d3ea67d49014ae0f168c21a567d87ae0f6416383a0a50f0ef494354af8b7a00cca57559986264672a69c31129a50a26acc967d05120a2c80d4c379c420f5a2fbcc370bed5bfe1428f34a8f7170ca3d56fd82ee4deab7dc42300555bd61ec83d70616520284cd099050a4392834d069050a41eab77cb6d2b315bb628e8c7eadbb18a413e4b6d87762db283bc05700aa41dab6ac28b1f195b261488ad50a523022b5bd4e113655ace2e4840aad5b09ec9ef89dcaa034f7c13f859b0816003c009816e8ddb0f6c1c2898b0dda0c8aa7ed4fd07ba53841c59500ad3b417cb0c8e44a9fb0f7413e89dd0c5253f2b4dc27d04f6166caef5699990632245b7855d2d2f4b546415693a9c254441ed85e32a220e2c3475691990e1a24644568782da1b441638354acff1774369567180324f825b6c3a7077a2db2b36c3fd157559ae0368c28aa2309f413d85a32a21597e3c38738acbb0ef41d38c64acaf58b4588835f15c9593e338867b064958ce16883d2ac5b0d741b48c42ac3f141c27a552baa562c1aac5cb1315565a345854813ab16204ab0ec50709e13b7e48d83509daf3b5c76f53d381424f4ab0dc3171cd5584e1c282d70b5633b2b08c275070a583648d8354ac17008413d56098c5a16d2b03c0a1050157de26f8510abe32b2c5e88bd6abdf519410055e98b7e170c83055e78b8a1ccc4e1545d87421c6ca2e5427813612a27fdcd9f1ff63bdca138d9f1ff610f477b55e384ea0f5aaefc0110815571616383d6ab6f026c31655978ec61d5437d55858e361c7c9255583ad9246a2ac0c5df2c2d552e1ed876f2927260ca4955478ece07f428a5545829e00aaa9fc71b0741543e3ad950eaa5f43b4795843d21e54e669cc89dcaa331d9c0fe958c97cf02fc5f354e18c525382a87c62d12355426a318b45161e149459f54818e425202a1fc1c9287d41ce2ea85d320e518ee31d922b2a114f7e00c93deaa030804a7ec3430edd279e0e1809713ce53a600780c6836f04fc0db54e1871a09f2a69c3a107ad533eb618460a99b1c54ad59126a98f2aa489354bb82ee3caaa5ac91b0edd52c63ad838906a152ae81d901f05e63ef2a14c0db085d234e81c94291fd10dbe363836f11a5527e3c289b2a92f3aaca7940fb83ae03eaa49c71b0b694c2e98586cd0b69521e2ae8b56947b28241ae8a3ca8eb10842f6546b9d1201eaa34caf706b62b92a33c4ad24b5517e2dc86df02e1517638f85b4a8a30f7c2f191eea44305fc0bc8ef49daf48840bc8ed69dbf488476f5001aa8e4002218c5e30861246e36786cb0b6923e648d88f8a8931c640ce8548a88f16ac16e544185260644324864524562632a1fcdc1018e05bc04b54358c4e1dbaa14c2ef21614ff637586f10edd4f8e8189037087640ca9efc02102dd49364d481c7038249329ebc38b07a14e661c58200a7173b541005375988232ac11d8b0e9ddf05fc7774c0d80d23032890c09d01e5438e87186e50dc244825d9cbb306ba2b329b2c03b23b14d669ac9105087e440a9acc439088a44329a3d49727323cec21d8f3c9ae335c4872530f9e8e4c1621f8f3ca1cf02f405b8a24a1c7439c36e90e290071b7c2dc8802a38f17b406649bf813226fc13d4f15a38e3e5a777c1791ddd3c4eac18f209e233c4c78a84871e2135c66b8911ea60708dc05782011fa226da975c7850e714b6e0fa81ed03a14b463ad87510df14ad61de83bb16f94a0e1de96d492db05dc9f1896d107600243d78e06a4cb0bec9ea526380964b2a926c16f0401490e87383071fc948762e991d89c3f393c36e8e1f106547ce25484c4a3b316ec90e4e1d80aa175470e504585fe41128e3c6df1f35466656083691779464e04b80c68c27184c3c592192ce646462f48252a30f04ac01551738222041410051559ece16f47d950a38432425e0cb81ce827307d40fd8138a127516c16b81651d99423e3c29065819a1cda74bc6ab1d2d418e2738510a04b0b4413c802a9faf0f64a4383229f1f5b741484f75833a151a77ec7190a853b56097816e98b34fd4191410398b254fc0814c5386ba314a766c5ad06a6177430c4ec38ec2152274dc5c11d35121624292309d7b4e940d54be195b20d745f04eb79f9a1442753d62d0a593a4e43e852c92d748ac4b54485a74a1212743c67b05b1261e1e9898707ad39ee8278fa7050e428a737c52119e90e5e1cb82809ccb1c642a447bd872e0a0a238c11f035e00dc23887bd0291397e8bf92992845041e08382009ca73d6c81a81af1f79) (ReplayFast.packedGroup 6 0x60b691a94112e9560ae8ab910696cb2d9466858298bda552ac13c29106d22b72c12c3651681608e0a681bf01b600aac10d0ed21f6121c87a581f89c6388ac0ec55719f9606e3308266b0332f74575caef15b2149c28c835915d5605e59a8b430a362d22c0aca6b177a604e05b90d4b0232c549638ac2b01f07d4036580d92c2104291cd2390bf55b1e73994f2acdb1a6c35685b496d30b749fa96c696072e4c5bb43fd96d20ea42948b6a87530ff4b3683a91605602e1f8974b08fe00644f058098f1e0adca3e47238c521c8a93cd61924f1601ebb182d8b00b192c2625803981a12a2c00c2df07b15ffe2ef84a892af08b44ab57fd8eb61b04b0457fb884601b2bfcc31128995fde229806c84ef09dc15755dd8c961d0407895dcafeb072c06457f392360d4a93cd4a3085a384c2f3835299e7249493c87e5016e33cabf8c9250fc2356abf7c64b2fdd53a6219801929d15fbe07882aea9d30adca748432afdb055427c5467a8ce1182abbd57719055eee13a97baafd70ef41d38b02afd3246c1a757e78226498abf2c11309915f8e31286291315426684c9038adab4394b6a9038afc3072c76757df83ea0ababeed76305b90446082811112e93a4e41b86dd1d255f6e8f581d299eb341c2918cf4ae9f0a041444693864e004cba7468d8d26162434647bf8f7e05128efd38523be347a8f8c77523e155160ab9544afb3072ca4b57d782da3842beac20f1c861d24ad757d381325f46152951aaf9f156c939d27323f95f36341880d18615f2e41488b70ca95f261de92d4a5cb4734972880c95b314642938ad893671e2c4d95243a48640babe3d76305b55b3e16c81d72d9d0e6e84a978c83370e6c1ce827303355f16ac783e92ebf1df46815095886e5d7a002c0052afd405e17790b486c30d8480b82ef060e4252bcad3a52f295f0e1458fb2af8332241df8b6e97f3109c208490f97f22fcc5d58bfd121e2fd2300c4fd0c015efe7e782ef20d95ef602182571b454d0e3be9343288514ce2de85d50a655eee4c489e2a38f337c8e3548d9f6a52347b3534987c234a49a48822af7317048a757b7871a0f4abdac795082d430e65c8cb10a462c525a6c6370c6a2d324b3c96716ae0efc607504b867a408e1c382009e1f3c3c18182e921853c3e82582ed204537fe7878dfe92cf0edc4b34ff59fbe41027a9cff51f3a06c47a94ff5836606b47fa55498c965522bd9c0bd051d5d860f99760af631bf42739660af5f08bc61457ad8ece1d6437b57ab8392070c100550f8ec6543a930c59924c15ea616d87cf13915d8e0979762af4f51d406650139f6e06c480957a58c7a17b2bd1d36f0eb638dab41c78d2d055e8636386f6af3f0664af9501da9060bec8005017a02e407232dc65b245540068008f54983f30b456f851d183d5e76a1a847caf37550c33b9717826604bcb8b82d6af3350d424147b9a3761ee49c25797963a33042918cd4af2b388c1ea57938f02269abc8c7850df150d63119434aa070da4a81578f978614745e2578d822a320abc5c12d0ead555609595548cb718a431293fc8a2f196c28b50f1af1643ac21c90f0af1710fc22290e8aeff0104bbf57898ab62df2bc3c74925291a2e24f868b24455e160f684a8a96b0f74a5a523d858e48f2bc1d51f090211fc38e93fc9b8f0e446e382dcaebf0454baf8b1aaf030cb4acb55c5864e57141914f4b80763d2abbfc039007a3d4abbec75b0ea21bda7f7cfef170d5dee1e4821eaef33894b2881aaaeef16ac13f57758b4a1392bb9c75324d15dc666c83bf17115dbe5088a790a4629c27f7ccd70a06332271cce3905213f7e7f7830105d23f7a7f7d0b905de3fbabb6d0231f820bac81e576183d607324b6c44712d9387e2228e1ea04b08b481256af88825abaa0bc3bb282d4e1e2a993868b6308242d8569f841e5a7a8b6c0cb22d952be22194ae96a70ed45a946f58ab61bd2964c5532591056e33b815aa4a3192c928574d878e49ea86cc6d121b11c6e38d9760aa7b19fcba64dfb8c8637ea29dc6770a75059e0b3953c9c0301a47004089810e020c044801d005517a611b85e8ae030fbcb8044ff8aae13faab3d54f2acd16c62b585b0ad3f18dcb4f480d877a20328d0c3bb23413fae18083031fd55daea089422ac130adc00e96089a730c8c69c8326836f08140db502786060bb48134edf86a253bc7e84c799dbe08ac1a6429fa3ca216414f92ef04d2118c316485b99fe33a45ec885b18f14476a77911ca693331c9a48c6caed30d8c5885767995e0da4589555199a20d946044aed95da3402aa7d54f2aa2253c2928930aecb0da41af8af495df5d9456e835915dd5d961ae836317c52f765ee835906c62b92bb1c13304015d86167839a9d7f3afc2468d74a8ab1da490043e58ef20f928ffc77928aa47fa5c9cab50a422e4abafc521197d5d763568fd4aeb716ac314967f0edd5d667e6851298cb0ea463257578a52149c64356099faa5822baacee909123cfab76c0a1050504c627881310821045608a85190a4e2c5a08ad6ed1609041e08a8106a6174c2c3b7574387961c5cba15753a28e2962ba8c7870e795d3e19183cb05b95d361c482d6ae97028c23f5749817e0304015574787120c2c4e44e1187b238441e94be782d62f9aba2c20907d15d0e358965eae831a8c52c875b2cbd5cfe38b965eae7b))) (q (ReplayFast.packedGroup 6 0x1bd637a8769170a2e8c2a98b96a2432ad49b88ab885070a0cb76809d2e4511a62348a8f31c229d2234d12108d163862a98a9ab1bf4cc45d4855b1a0d63762ac855f16b1636e3b785ed0e3142de85b91152216446447d9078b1b3480460458a7b14e0a42890c5590a9a2a52156c2ad2241635e3c686fe8c0b451c37f860512d504e615781391b4563560538510b1a72e645cf58d1a6da2ad29abc7ad001201ea629c36918a525760fb895c856b1dd415a4bd1a6ae0c1237ac6f517a160be8c7982eb05b463cc164dc78142371a345c4550d154eb60cc93acae8f1d44ba358a58d9a6292c31c64730c5480e3c68a0084ef1de490140e981d209da928c0f124a1461e1179186847308e400e49bb803a0adc4dd50938cee424ab9cc1fb2e715d6e312975aae67070cb9955e78e6a579ab08c22d2c214c0e115930292bb07a44ae49f587ba27d2a16c3b9285913fe10484feae8f1d74ba34e438772390a3eac6310c661f52c5fc509084662fc1005719afa223f226ec4dd2e3134062298514974322943464b9b9a022e845d4854f1735257e18293a921650b2e165891b06a640644af40a783e607ec0534f4f9fca06cc0d88f4eb19f56d479858cd9852074ac65d32503f64d7ac64c2451b45631e12a97ef057136ce0088db2b03b5f443b750e182a605340154d01b03a15742a88d009fcb3f9487081af1f015e9e09593a92f4e0b52c62d72d06a1630e7e482b8b18302f405b8a2a81bb16e406e58bf81425512c5ec50d0401490e6e080c9132e0b7247ec8fd0edd409e15c8255204d48d63c4873aa3df47bc15c413385b20b5c0999234a08b091415c4ff3816e288a7adcf83099a3d6a7f5c2ab05713f2612294a29f7f1b7c6ad4abd957a0a427dec54d16790c161828ff31f7a41147df4fbd85f20bdc7e44305a4863fac81d83051f795f063a997c099fb2e842aa8cfcb177114c25458b9923616d46978609049a107c2f658b78ab615345cd4ff385f60bd417e8ff2b16b246c86e58b3869e0d34ab5c7532ad562c63b18da2b15f11842558434b15b294c05a881cb1570964a5158a9849a0d4a55ec3691579629e1b48aa4a45f5d8c16a4bd1a45e2f42c52c4210a1d628e12a8354b1431d240a551efa3de496c1574b9394f6289c2ab8a72818b4b6c0624b0397262c0c5b9851d1555608ec1184c8b13f51940e7589d82ee1efac4dc44d1c8961ce00e844d30e61312c4cc375233e4ddac11c44d23e50fcec1183f2b12f04b475b5895838e07044c754a180265282c49c291180a148c56a5891867e0e243b7588f87b60b520cec19d0a9550a62928527163d42fe7fb82ef217d35a66b49428b11b13bcaad84e4b0470ea42958b6a9fdb3fb40bb8f2cae4b1e24967871503de26b2af8d09b2e4933fe0e2982297a737fc7dc4bd199a6155467f4ac7abe22f445638acc97a357c45e88bd2b117027403280f2aab7556c27c47bf8f7e01ea1adca9906b62912c0ed81d1a0d0d6e54d8a5106b6296ac44d04126152b1e28d8529158d353e2d294231a9d3bae01a803f1dd50446a7981112d8d621e952919f283562162a6855b16e9620e1b6941a9af735ec6d758819a3658341ba587f894e1182c3ec1f3070e0d52c3dc521198561e663280b530ef14ac28f8ab098cb14ac28f8a14872b0cf419f83951e5208021f9c3f3077e319288bccad077e2de2379c6f3222d2e4e5c985270a322ac2c3ac7e703ae13c2c39d3b109511a0634084eea76303ac9d85871b07a054c0ea586f9a5e618ac36cd2f098561aebb189d8b0d332145b792d9176d619e3aa85ec9fc71d4c7f15865898654c425f5863884e5c726a3ce77088e11146a358618c6e052a610cc211b75029e0538fccb0bf2d241df8ab8b0bb1b74abf51098dba396285ad03d216a0bc488457a78cfe4d8a888cbe3175a2b74b4f8c2c872b08041ca97c6a20b3f441aa50b9835a3eb2820c75d2f4d1bce88890b9220a1bcc82051a3a346388ac2dd7cb2b1d3c263a98f08b0b302e4618585783321512befc0cb0e360e6480c97dea04f5fbc2624f098eb61d8c9854efb883e13124fdd02713f50bb678482ed1df5461605a80fc9ecb1b747b250d1a30a45ba82dc5410821409e813905b05d24342be0c75b0ec61d9c9855717ae2e0b62b4cd7c12d31189e31391dcb0ab0a441b48ad6b0a707148c9520fa41e3cea1cbc0a1072d23f6314839311fa27622a5c7190a9559ae0e99159085a59aa91cc0550baa48e2c28c595224d613e53a80b3170961361de83bb1745612e23d802ab093129c347584781aa4c4ac22c0cd0e71610e06d82010d1e03ac015584187ae0c44a404b91813a2e42bfec0972579489e09589c8a1cf439c9134ee787765ff2476c8ed14793b8e1ed93a52f3924b64968ee7088a3b8a496c44708963e7a48fc2b7273a032248cc92d1232247ac1fc0d5273560f68b081d322b259aac1dc6b1236160e69138b6f19125a3464058378efa47d2a1fc0c9018e0064a1f46f98f3e1be2c1ad1010e4e43eac19cb1306ba3112b2dc7792cb55ff61de8aba8e470e4c39157698d865ff2214c16b085154a6a9497690521509e04a9426885303bc2145255a4aa105a875ca6b06d2283a791c0b3103924b6875892d1e453c96792928d21a95cb60fd972cb04f07b48b581ceb04b609c1b19824b06343b47c6848d21f560be9b194112b55) (q (ReplayFast.packedGroup 6 0x15c03c87a722ea36bc36e908c8f43454ca9b843713ca0cf49cc87a093cb417c7dc43618652044c8a98119021203d4259904117fa367c77b8d891f86015c03c91410f4e1ea48ba87d91b5e27948a583611ff612cc25c81190226042415b910d2d361e2485183d8a2970a1c80a4bfda0be12cc25c83a3052254345fac2b715a62ff45fa9111841e5722886d4fd2a36548caef5041856e0cf482087891c21410619e97632f520b4caf745558226454c08c82b1021203d42aa83750daa2d34a70939903e64102866c2b71a524442820c1cf22192d36b2f8e7b2b462d349f84d4faa024e6267ecd9f1dee36247e18b4d8ba6015c03c91412d4d1556158825506e613e41ab81090226046486682df0746454ca2a8437095e1e841168269290e0f3c1e596ad04fa09ec2cd801123022d3415b8d61208215546944b4daae203d49a4945d19fa156c5a6897a99fb33f46a7914b169a25529a4d57128664d2441184cf23ca57842948af916324d4c56155e1996a510c5e25487a2a60b7c21b87a1273237d4a4347a181ea1e82a43c30b05be521c1eb55a78dea5172a43d4870dea256e4ad9480a90f03d4a2e5455874604640898109056e03d49bb84fb290e53842ca93992d3607cc1e483cb0a924c3ca2a96992a4e569aa43ce7b2b4609b49f850cd85be0e8c08c811302120d5c15b80f5097212cca988789290e4e646fa930f28ba61a486695572b9257840a5577789ca57a69ef9776a90f454c07a965f0f43568c9f894872bd2452c3d0530fb1d64c3a6d2c4b91b4963ae22598e9888244e2c73cb7b16e6148c5555375856e4dd2c6ec0f516be40fa44ed059229a450c7a1889d219d339e673944317ad634e9bd8b9b0a5626825ccc97119f91556c698b990aa95d56be383548e4719ec391876eabd3421403c51c78e6e493c8e35379a6f217f2917c385245d54ce07a92b52bd2410a9cbc7892a613ca62f18432814310b4a9985e7014116962d29465272d1ef6baa8f3a8143028479486290f79633e36f9060abd33cd488f95b5221d47deaf491f6a07f442c88c98cf207d521e8308f492b6a44eaa2ecf4320b244d4ada91489ef71cfcb954f6f9ede200c7bd40a3814612028c5d3f12cde1124ad150a18626517281ed5b520a90e4605083911d8a5f1a099c67702651f3ebb187ce8e37462c38d4c338eb230ca78fc28521410bb617682e906063c7a80bd01720792d7ea4398dd16bd521e60794871811601e0eb84ee8f9f601c3e78e86b1cb39ec21c966eb1c74fc4b37843d1cf563863cf93a2a05332cc2818cba9feb3f7c8148ff4a6cb5a5c5b793651901637e84290cab16f272c975570784f609f400c9706b11f4c5452c57ed8f3e2962bdcd2a5055e5fbca99578b9f6644b42469148aeb326ac65c5731a086441c79a890520f530de0368c36acbf568c9f884431cf5533e9528266a9930ef41dd8ba8a88f0e14a2394caa2974504a6794c9210a46d28a0c5bd0b724182865cf1d1e0e0bc47a44b5f96be156c6185053a282414c17890caa26f333cae38cb48e3b4e9491882810e3a150a650cca116f543365bc855f19594316781844b20af415c8a582f121994136862904d05e244daad3cb770b3e3272820d041199d1c6e38d85b4aab7447c36e9122a53b18dc94e5555af7208d2a67c6dd1e91532636e9060a53f0f641e887172be9371e10097631b8d32866508caf19564a7c647510dabea0f62799cf33089611048865157994a33c428f8d02a16b613488d45558aaa33ea820cd0319f62e7c3be859e9a9f155467082092b9125c62bc98b7099d18f685a873e89bb13743c384f90c2a095415984ad0cbe172c31e8e9f003a13bc39f8737038e1d84388904112e118f631e84dd0f0e0acc27c94971a9e42d61e887170e6d353eb2f87172dba0a2226ec4f91a9e26bc26e863d0cc6197c1e998912169353e26e84f90c7a185412f825508c212b4331865f07b20f4c0e081c707b613bc06d8d4f06ea5b0c4934d4f88c2417c6a784350d9e470a6bcd54b244d137631e801d09de18548ab917f1af2075c19f86630cbe260ca6485cb09b9455e31e86152ab613bc25684f922ae5b843c589272f5a2634bbe88b92f4219e4a67825f0566139495480d9246245e44788288a2af18f425b84f906ea095482f8fb918d23c3c1da91572c760fe2a67d78b11ea533a379d6bf0de553662468f66a993508ca6c917e92e325c4a6484e4a9b3470c19f96509a9f11846a785e70869519e0f4945c8c7b198431e4d4f88c2508ca338d4f29b118f6bf6863d09f20c5c53f463dab4e13e42e583730cbe198c0ab84b7043e0324256801d04be0acc12a846130b20a248c7912718d218f428397310a12552c37a89dd07fa395a31ec63d28e93d3601084df2eb103ee72280fa93cb27947a68e9b1ee542d6aaa8e869e1f3c3c85a572b87765caa78dcf1b07a13d967b28f6887cb0ef41f25867877a4a52743d88f1d0d6166278831b09dd614e064804930a5603e5548544ae4707040ac46218c4209c2b76c09501e5275636789d49e8b013c6fa81cf301e502278dd481067e470a611cc230a3a30c2781cf031e8a0bc478d40b98172616266ec5690ada15bc66e5331a662637c66c53718a8e1bd26f6c55d0ab629ea615ca2b144e15645174ba38bd2094a5cbc6e51bd912ee3a99866817312ec05c854d1855) (ReplayFast.packedGroup 6 0x12bc6d9835709de075c158846f2ca22fbcb77446f8dea11fc67e4167819623d407a84e9009a11346cc8f750dea27ea003c6d5056e03d425f84952efa623cb9581672a723e6488f910722463cd42dc803b08065a2c4188833000e015402b883d22f641ec887922d10da163497b846f2225059e06588f501ea13a4026840b02b236647ba859902ce1bd421989fb93f640fa709c28306e64a7a5fac2b7096612e43c69864921f085c1078adc8507098414147a181964382217c27f04f618a4984428385060dd43d0890f022602841ab825502120ac408c897517ea0a241c8842f0b2a36cc13f827b0c5259441ce81f306aa4c54b9586f519fb27ec7a24bf5809a05644fac42f05112776314827e8f430a0c1ba890f0e7e044c10e84b90966028407a82550212277414483910f424d1cae58bf51e1e432cc6f968b223d277625c84b3043a095408480cb09d2013420589f5233e45842cc966a921f243c15880a113ba042408c81c104020a0c1ba816d19f9367e8938c6899fb0e8c1ab8d9e921f095408c828306ea042405089dd0382080467e82b129c21654954833d02da0e8c0898357096612e43d0890f224e4d1c6e3cb05190e148c63f490f897212cc2ca84e91b8e243c829948d0916415c826914309fa2272487c2b7052254344874dc7856e430cae3979699fb0a0c1ba8109023202844ee81c104020ac41d1835719fa05b46cfc2b7291661845634cfd8142044c1418109023227749678375038208041a1833d02da25d41e98e712a7e52043a884e519fa05b42d993772e7212bc7714cfd83820dd4100833d1ce21d4493449dd8142042408c897505060dd415882551b66056437183d1002a013482585cb20be27749eb827f0b2a168c2d58e6509ca13ba4eec3d10e2e493ca7b48df8ede0d048c847698abe154c5ba428381420554141442fa2c248cc4ee428381420a0c18b873e85070a0c08c82b10212028418b8113061a0b7c2178317061a0a24bbc84b90196449c2309859317e31a2217c4b901ea11342178b6d309a59443b4945c885f556c998903e8507028418b873f02320ac4050831702260c341b6828305125de4217912719fa5a62217c2892d3610bcb2886f525aa42d2141c15709660a0c144977911bd33f6a9c892d19fa0a2ca4148df856e449c46f92b530d1237e67e953885070adc20584e90b32166cc3287530ea2538c46f8283051135a61df8aaa99fb5dc42958aad077e2c82650c4cd1e753266220844b2261310e0e58317292d303606587893089028613080a097a7171c20547cfa396508a2aac1771ea913d6b3b840a885f613495a83bb26fd0d8678281771f8906966df8ef48143095408482b1022604641b081a5014210bc1b9837105121f3c1ab977d25d65cacb6f8b5f219910be144842f089a13d45e9837489eb0db41928dc700d23b5428484f4885f0a2421783751b3e4dda217c289056e0db41928dc7181a01a4ae088fd0e7e1e42050c1a506c2046408982b1097212cc2aa878d2c7e10bc06d80a10511155625984b9034a0d8408c81130562042412a85548f430dd43d08d9f0d9e10b22aac2892a621d4c2aa87a186ea367c1c88e1306a91556144836d064a1e846e341a586c2069422684f8834b044c0d283732efa57d42aa432f87b237d470841a5834a046408982b102120954197937718860db48cf905f02da408c8bf4c438746454c1ab80f506ea0b7c1e584f92d36568c9f88dff2282310c70e937498873f0c0a5863717790cbe0d283610232044c158810904aa0d5c9bb832f2fae0dd2197c2b70f220e8c07a82df2c56129462195a327e237fcabb8fc3194e0cbc6574c43a9c24e64606876e8aab5cd41ec438fa49e32620d2c3610232044c158810901ea12e425995050aaa0dcc3c6963f2d2610bc2168e131ad226f4ad1800f0032006c2cc8e11071e1c548a081a5081633f22aac4b309720d8408c82b102120954621855506e9310e1b084b30972046408982b10212095415b80f505be0db4650936b2a22568c9f88dff1f862c446218cab2d3e2ef267ed3f1009e462cb99966f185201449914ca185be4b3c25984b907460adc7fd910d19fa5bd46ff8ca0a21b0adc58f8bc919aa083c820c6372b613fee25984b901ea33f4ad193f11bfe3f0e8a086dd20c256848464dffab46112c9f84cfda7321e8670985a58a1213ca2aad04120be10b470985a51ad10d8608c8113056204241b0855506e60dc43d082890f9e5df4975972b19fa37fcc6e4cfdae2e03ecaf48dc68f9f5d844ee9761133d1e8615b84b909661e343e7963f05125ab4bbe92eb073a1e840cb972a8aab0d8408c8113021209542aa837519fa0a245e9cd9f17a60e4619e83909e8b4bdcc6c4d9fa0be05b41c8c391040133f625c84b3259e1e845fec1d52e551e8679996df17e915561b0811302320ac4084825506ae0db419297630aaa0a246e397610f422ff4230832505be032c07a94a9081253548c08fcd05ba09e4b8d94f12b4d2ff6ab889e5856e2b1ca4586372b5d1e86144859505be0adc25f970f29e21e822aac11902120c94bb182df022612e41448dc72ec215543d0d30f2a6515563c492590e710d86089915302320ac408482550aaa0ca41b6837121360d843d0953713ca08bc19e833f040261f41e897af08123d124f2c43701ea367c77b8d8919fa)))) (q (q (ReplayFast.packedGroup 6 0x436e8e891caa15b043c7dec04728b9239e372817f11cd3c8602196389d1f0b8c86b41ff83fe1dac2544e619cc2157c2ac8b769cc35e246544e0b884e59826feca790a3e29c26eccbf306c62c126ddc1f503da073a6dcd2a52fde5764bdc4d479e3e5a0269ac01d09ee07b40fd809501de4384bfe46f3806a1bca693d25b069d3086a7697ff0c3105a60b4834c97e3007487043ed87da15647de48079062201c4194b6b98d23794694475fa15a3c8483790df0ebe436a27bce8f0cc22dac61080af046e02a41338bf11a6a13dc2ce946097e3351c1908bf098434fa46a387610eb207dc39b94d296d7097c4d78d47015e2fc416f831716d636ec72c8d271b7200cc225957e96d71d643b08d470e721d9c37b93e907b630840aa8b6a98433b4436e8dd9050a382a5f8c7590ece351c37b876107b658ac39c8c2105222fc46dcd1091cc130861da8c209a8f07f43ac81ef0ece13ac27685130b0639dc6ee8d4705be1aac266843726ed351e6ee81ef0eb2160c0fe876709d6144cb3b8d4727d20f743f3962b1b72185cc0c8dfcacef09846a3c3dd0fce59dc18d962b1a8e10dc9f4876b03fe0dd436a84ed1cee377408993cf099a36c441983b50c9e45ec2ff8e58acef351c21b83dd0fce4f0c6dc82df09da5c9a6dcd3e907ba58ac5688db89a8f13b46ee8e7707ba1f9c05782372cd6099c6a3831b2c5613349e7883322f60dd436a83b513223962b35c10d278158ae9f481f70396275a719c061011537f66fe82851c651c2ec1a90e483171c2c160818aac0f30b415b8a44a42306c401f8149242210120e6cced2c0e0732af5d34d264d55de1da8bf1877a0e9c5f84ce9832e57acabb4ce384260f8441587b701fe035c6718ce9196a154c6704ce9a5ae153c6594ce39976338c2a68ce88733065cbd38398abdf09cc15c55e98542099aabbd79b0741534605480fca8535344a149576abbf0a94add55c183e607dc9cc55a7b17a1dbaabac1292e4519ee12980191d6d0e5633d8394aab738841ce553fa0f60a2c7b8510d85e261721cfc201073e44343b75533860a0a42a91d38113215436188834eaa0b536c13982c70ec61d74a7b55018b6a406407454fd8ea60cfc74354e389de47042794f099e12143aa6dc021002209cc6d154cfae5a543c1a954c19d764a928d9cc7b02ea46ca0b8c4fd02e1526e22384cca90f06c40a24dbd8b8200cc6de51b3a36601f2a2ec06108a2022aa02c447280951563639790a81305dc2238574a337466c0a253d391ea016c007895d038a263a9d4c1c930925eaa9bac4eb0a254daeb508978a61b127c2304abd957a0d941b18acc9bcb15346f2930d10ed4d4e50180fea693535c7a696faa673280c1f452fd8efa1b9a0c9c1f503264bf278fcf1f07f14cc600e801300363704a04532fa61e4c8e6e082daa61f627c0ea527d84920aba852cced24f93c7ea3f8f1f2dce0a1424390a4997b15b42b58cbc848f091c15c5309a1360dd2975c2b9253f0a9c13346f98e6e1be493fc7130e22492a93ed3d3039d496680c82b8a45f072c39f47a183a606543d0522d819660f2900d8a306e92fae1d38bea97cf032c5f39160a3f30c6c1ba5191a3da5d2c0e74ffb8c6a3fea8c1c1fb3005459e83e900f05e241aa8a5d393098d44de9ff94cea2630e6c05e8b0297330f74bd68374899f2e642675113839e0c5c0e9510f822e001a886c34930d5433610a916682a3054402750cbabba0ae2862cbf3016e28fa1cac3952e2d4136130904ca16b075c9d2932e89bb0adc26e5057933e5d52829c4c12de6130a30ac61508c1413612c981a86df1c44389924b06dd40fe3ba9384a04749e47224ffb841a0da4ad74fdd88a64f82762c2d505ae00847624fc5a9de0d3c33b85b49f874ce4c0e4fa5858e0a027a5d77f1e953df67ee8ec69e8b536c3294f0f8ca649f49a54f05842e083c58d4f0396360d8c6044ea39d4635d276ac6b11d3d2f7e1ae836317bd159e3aa85669c274f34a674e1182a6073c02584f09b53177c22996a89a9f136c93f85830eb653024f8c76f067e27c267eca6b01662dea5a6c05b01e527d6030932c913b109c28a47bf8a422e52340c0310f7d15f65bc8a2511ee2dc225fcaab0abe2c4a11dca55154208ec50f446faaea2dea141c409009d059e2449080822341ec6799106814309a414440519dca3eb42218fa4800f09840288113000e086415889f480a30a0c1c78007050602849ce977d06e60f4c02881c102260ac41b88255021226a408891270b2a5c7c34083a082230424708977d131a13bc0eb8e710b2a04442a484610a125dda088c2b7097e0e6cc3195ed2e1d014600380a102260ac4141837106e60d5cbbe95f51c7e13a4711939d009a0e8c10c86d5029a40b4088846f086e12bc2269661249a602c028857d245e059c07a8b4d293602ec7b3416781ea059c5a6949b20b115f61d180f50afa22747be90571e0641348a0802f0b1b01e48c18da88afb0adc0b39201226d059e15b921502ce0fb42be90412f1d11be0268e3f205a13a41d1840b0b3a4ea4b8f85951a9e13ec23789fb113a16324fdcc8319123204b4b857d23f111be23790c5113b5234245905288df11bc2c6c89d20ad11be15b921502ce149c1f64167978a3134b4f8b1a822302e4866400781420a0c1b9837117ea384c0888007019662dcbbe972b02ce) (q (ReplayFast.packedGroup 6 0x19c603c8670937b01e44de49b780f226da4d6c079135926a603c89a8931f01e44c748d580f223524c5c079131525d603c89748edf01e43b7420180f2080260cc1891831222699e84db1111352e03c82b7003a46c446a966c9a83044c9ce940a9a1b0bf48054d0b841a4b7a629c213133530ce322978097331d6ca494211842208145c24b9784ea537a5b5c2bb2d292da61b4954c96ab01e48874b0395aa0d6457349af8dfe18344b549a1a4d2131242dc6c526791e5e3c286a300f21b1488786fa8ed7004c1688ede8ecf302c601979314811d86a0d919f24b51d6685083d68e731ce422084391e591ce688184471e5d13de025963888df1b74805400780f2001a1c9c3932db9105e7a88f5d05f63e021efc3b507762d521eec04d1b310f6e7da912305164182170c0792c5507f617a82e105ee3eea0fbcb19163a2ab450891f1164107be22f97f683573914a6298832d0d047e1958416815f1904c02407988de047c1ef81ab00f202bc11b81fd07b61d640f781f707ba1d9c2c1951926ee53fc2898b6904ce139c27483231f7a3e3c08695f307a22f42237c3df023e4f0a1efc3df00f206ac2e4919708de2e5c1ef807903de13b40fb81cf0ece07f4273851308de097c3ac81ef0b0606ac6868b031a8111be1ef8079035613b40fe875903de1d9c273941f0b06144c9bb83730d46047c0d583db03de07dc1e995771cae074472c844b13410f7e768811f1d92097c6a58ddd015e175408f83dd2f5a112c1ba86dd05be2432192c46f26fe35cc55a411f83ee0c949f783df2be613dc08f81ab03fa1d640f787670b06144c89844f7a7de0adc03c85c703561d640f7876709ce160c13086fb0c32177ca8c411f864a047c1ef8d54823f0c941318d0b27de03d40578031023e09846b192ff02ea1eac3e0814705f63562235c30726ad0f7e03c85c70356470208fc11d023e357c9fb8d6e864b45dc03c41ff98a6569459441ab87be06ac25c879683570c941ab81ab07461d9c03c844d03fa145405782370ed611642f6876107b60f741ef846b09ee02a402593e902260324b1c801d03fe18b4761873906ea2b1c47c8b6b079e0354671931310b51ce691597ac89ef13dc192876700f211340fe8515015e08dc3b584590bda1d641ee840714b20dd42d986b120c913de0d583db03de07dc4c3446b864a06ac3b38079089a07f428a845907b631a41b98d6b2f590c9603c845908b63a8a0d5c0cb0ece01e422680af046e1dac22c85ed08b61d841ed875903de07dc1ef826708d62e64bd68739064a13dc4d78289035609f42cd8e650b06444c27486f507fa42da192c07908b61164057823704ce2e641ed81ef07ba0f7cbd3832504fa3a2c13d446b80f2116c22c844d015e08dc13383db0eb207bc0fb83df09da359c0e897a70356139c2c18c331d862db4162c6f5216d01e603c846b1d9101e6162825f00f2352a5cbc25f1a150b1672582c51cee00ec05785d5172e02a475f4d758b76476a6b5c6a307a501e6162846b1ad602bc02a8e77006a01bc6ba823707ba3b242248e1d01ea383403c86d50f5e20ec133837505be0c5c18c91b51afa33bc6f14e1d9cee11ac6b58ec91d0602bc22480350c9e5be405b8e1c9aa724842228d529d471f240574e5b822e099a706c055006a16ec2ea844926f135d61628e0d1bb90b161628d7488d73774be2846b1ae938ae08e814088d711ac706c28b1cb511ae6ee82612f8a39dc1ed83dd07be35d41438e4b1c1a06ac13d8ea30042511c2358e2aaf8b02a4162c4f705895ee6018989cae8b1e04ba257a99f8e0a147e957a78512044c06480cb11e25e460258c2903a15e267a1844b2291446688c8ff11eaa06cc80257798896381abbbc5ab09055d86a0192c0aeab127c8ee574789821374262525f82ee00c492f56f988925afa88cd119036206b47d751199f3206bc88d50b9a17206c40d78f96a17342e488c5617814e1454b0b875b2c11385e1048e408c4316ec70b458d8886015c2c6409381261882b28ce252ca248c2a5bc6a3316d1feea5b87faa93f108423052079a4a1dd4903429d8c6e0a721b7c36f293d1ece05b96f90f655ce61ee86d111a95cce8e08326ae5b174c21f85fcae4f033439e53d58626516a9abc03d1d364f549ab87dca74f4f5400493a6ae4703ec72f525f823a19a492f571b8cbe1322b8bc10f08b639f69968e7d2a0305549e9402380465402ae0c1f52b8134d60738d34abbf1894aef53d389ee4f4aa02c03528095bee27b9852addf0f1cbd94f4d80263d324aec1f512b9068e22081a2933b13dc4ce4bef93ba2fbab73c7891d3d53f63b194fca09b098c82651838ec6460aafcc6cd11393d2e1fd8f4a81d703acafc42ad80c60ab2b54c7612e8d2476969891c81d3191407440c38092030c612c1c509ee3092b53d19d31015a860659870859708bc165568ba39a5f12376c38d0dd9424e2e29092a9df53bcc624cff809233faaa3d84107b1145eaa38516a1a3032cc66419b8196066a20bd0d1082d59de1d692b28ee70db4811474f8ee61aec3a7562b972209fa2b9c60f0ae53f963bd8775195d3e26af482b89e9f3d3c7f28f89035a3f9aaecc22d274a06acb974bf785ea3732305c6a70c161bf2569cbfb17ee14745694b03835e2c0aa69c77d0f06329aa2ec7810ef2335a884d2192b5218b286fc36d0645) (ReplayFast.packedGroup 6 0x3b046d588a91d49219e3a88888887b2e3465880b514f9048e0cc874281f739e433682650ade15ac2b685690b9203ec21e8867024632746468c951372594c0cc91cb1a5e073c2139784824737d4132844d0245219e07d8df50ade15ac2b6821b039e0664433844d095649a49838cda90cf09942b5856d1926139cb659268887b03ec6fa82650ad615b4055843d0436073c8f581990956418c649443d815603ec6fa856b0ada15a421e8c9d0666325221ec0ab1bea0994091d06303aa0e8c3a6856d0ad2337425684af19e2576c54440fb84ca17246bb946110ce113422c80fb09ce048c6878d331a7a58bc26b41238246121c0d9d6311d09048e01782650b9215ac2b685691b2a369c6d08d9d087a394409188430b1219946c3887d1116239c29685651b161b54392830f0d6903ee6bb886704ca1724a308d77089a09942b7856b0ada15a42738b711a1e36846ce8d950366048cb268ff11b0e046c18993d501f64e9467584ab19b5219e13285c928c215ac2b6840b09ce004c00a894116e2343c6d08d9d03663fc40918d87062619dc9ea82d9274a467c64941238ade15ac0918e272c9a219c6ca884d0156365c245962896e306bc6a196311d59250613285c90ade15ac2b6856916e22ddc5b98b7524a6109c0558efc90f7231c21e8de904ba34b2336ce7909da099226bd401087a3522236c4eb04c9115e33681231c691016222894084b710ec749825a84cb11b46bb84d7080a09946d58ed308ae21fc3ef96371bbd099676984d71cce3a446a690ad04c9135e13291771d95121e2b6856902ee110426b843c880b09948bb8ecb04ca5c5c2028d4d1da658d4432887b08af15b42b493f6887b15bc2b69620880b3ad4274826584ca50d47698e790b7e00d4a0f843d1bbe3b04b1d8ea5090e101422b883b0fbe36f22b0d6391d39115e76985bf080a20dc445856b0ad2158472687272c36397221ece7904ca3b4c9fe8daa84cb39e47608ed31a9a377c0208e551d96099421e8e4d1d220bf422b81f1090e3a92a1ac113283f11b46bb4e0581360264702540f806a00fc68753fd8ada15a47278177088e50e29fbc6dd089614b2929d36f0ea6353a8bec21b1c461d442c1494b8a2255ac28748c78ade15b4a5248a9812215bc2b5848b2c4645f2236c8a91cf23b4c2368e91129635347338ecb0b8e231a733c56d0ad210fc733494b915239e42368e911da615bc2b685690882015c20a884310fa14b429786dd02ee3b2ca078daa88db22a473c80ab08da3a92463c8a928c239e2236c091115239e4769856f0ad6252c236884f0f3a222cb1a8eb509d2231c6d5494b89163b02463d17d1d8122a64548ed30b7e00ec72a88c71d963a9421e8e9108ae322c6a68eb5088e494a21eced31caa3b2c2b685690872252c41888370f2a21f421e852d1a9a1b84753c2651c99322e2b7856b08ae177c24f8d4d085a111c26d8c8a915322a421b8ed31cf2113422c8e911d9650042dc86dd0f2a229cb9648a9a7ee3a9c769803b11523a429fbcea7007610dc769894b10621e547658e9108be10f46a653b58ade15ac2b6964919613a9e2298ecb1da600ec72a4e678dba3a9ca004e059c0a59147334e558ada15a472a517d8ad615a42459626918f12248be96288f3316fc4a58799118d46bebe0936e915310ec4544e93a35e500272ac4451d26252a68bc78d120531ce21d940098df1c84954443d8ade15b402b843d082931ae1a5834330351fee3fd923698cf267c7414c4f8dbe345c72a4c4798d631cc6338c7118de0f8c2b587070c6a4ed2527cc4f149e311c9f7c9792a0e347a9f4c2132b9d4f8663e8c8914c2035c3bc83bd25754f0e842807aa7535f2c4e350f58bde19527c3c0db27c13e166fc805728dd3d5ea9f8f569eef0e144f848df849a092c06688de9ed74c542f6972691f73ddc7c58f871f0a23ec7b54471a1f643e47c690f51fd2234c2385399b0ee639a9c5c01d057240646d8537f85520ae29bcc7890e794d5ea5a8e869e473c8c529530b9196555276ed10d1db94bfe77a92df8896401a926c31704cd489e8c982b8924752ac491900b23e30bbc86b492385e2248a8edc7890e6e1c5c39f92d307a1464e324927c8f7f1efc55c517385720db4c65492ba85600cc49551318782444e09f8ff080f301e4bee439f80f20e7a887c079297d440e03c95a6a16f01e4c4a50a180f24ea25c8c0791721279e03c89e6a0af01e482b4f0980f23c227e1c0791f852f9e03c8be693e301e44f84f2980f23ca21c8c07907210e5603c8394a09701e482548df80f2237a391c0790e45196e03c865a9ea301e4c484d7980f235e2797c0792d593b7e03c943e9da301e4c6d4ec980f25c6247ec07911f933fe03c8cfe9d8701e4c444ebf80f2489a751c07923253a2e03c98429d0701e4be3495780f2255a73bc0792fc5396603c97989caf01e4bb14e4b80f25eaa70ec0792869378e03c979c9bbb01e4bc1413180f204c26e2c0792eb5041e03c81069b3301e49854d7d80f24e626b9c079271535be03c964e9ad701e4b9b4d6780f2579a6b1c079249910c603c84309abf01e49fe461380f2184a033c07900cd356603c8dc49aab01e48b949eb80f227aa347c0790d1d036e03c80da8bc701e42f149e180f227824ecc07913b1272603c89c8938701e44e1409780f2025a33cc0790cf1))) (q (q (ReplayFast.packedGroup 6 0xca419d843c80cb1714032400b81f6044c00540658bbe3442005c01d04ca07742e28069018605fc2238ddf01f60124001856b0ada15a49e78831106e20f4431887d111614b436a800b1d0a177c22980650c3236a47ee819d09623272005c00301f615bc2b5856d09aa134c005811b0b26199423984131c7638f40328da8882703ec02482650ad615a418d94f324ce069c39285650ac1077603480c302fe111c6ef81dd01f60124132856f0ad615b47598e4906364f3c4ae8831107a218c26a84d308ae002c08d85931c525b04a79847328e6468cb078ea08187077400184890826030c74684550871030e209848908be030a209c1dd0912000c6a48d3308a6030e21c8d4c80cb0064032406983ba104c21b844701f6106c0348d49021e10e2034c0fb0226000c07d8265087234cc0348019013602649e68d371a32467cb2287e7109e2dc468e4069800634cc2ef801d04ca171407d80490ad615a40328da9279a3f740ce8fcd2d76129c61084b1166d01960348065018511b6034801b009206fc0e28e8a887339f407d441b81f601240018e851a7a105608b8e328827377c12ec56d0ad250e49e741e58ada15a4297856b0ada21e443e8863106e134c2c4840283bb07740f2800301f6043c6e1845513e9079622281e504b70b7c26641e583ba03ec02493d3088a000c07d856d0ad2043c0458455279e20dc43e825f0a5a1b9471d41dd888a09940ee8d3d1a264f3c418886308ae104c68e41dd888a16ec01a8403106645ec418886301f602a43a6856b03ba07943a3856d1d6a135426980090b1e36d48df85fa80071034001841504ba106c12d934709ae1e5441884391a7a2364759443988da096c20d940f04ba1054206934709ae1e5441884030b76369c2438d4884b70974001826504b610e475984eb1b4d10e620d8c730f2a20c421c800309024f3c6e74481883610e463987951062096c13284eb279e35fa12dc41b04ba096c6ed841b04b610e412e93cf10621e5446384808837105413280031cda106c20a825d1cea10fca0080fb1082213470291aa8913044c07d425d882a39e421c84890ada15a42a18d4d04ba37cc463884310fa11b46d5852f02f23a9a2a1c48908da121c6d5448980063ad220dcd2d09d6121c6c84415882a09942e4919701f5105622d8265000613b42738d9d090e34f2001c00301f61054432883f118e12242a18d911bd2121c20d8d2d2802010c087805f1cea117c0454543882a219441f80fb04ca17248bb919728c210dc26b448990ca20fc001826509da231c6f4841b280221ec73a441b888210fc696825d1ce91056001856f0ad615b4b12845709aa134c004811b0b1e199420d8847108621043d2887d109a105421f854301f60124220826509da38647028d2d062a12222a1c0fb1b2245dc6d3441581f609942b685690a5a10546c88d870b9245dc6d394610dca343c6c5853b061e3634194843d9b5e360220ac26509da3864209c7e7115251ca001c56f0ad615b421c841309aa134c001843c882715bc2b688650f3a20fc41b8413082a16146f54489a7a6461a240c2571bdd10f600485891b36105207dc43d1b5603ec24085430ade15b42558941276a26e465840fb891235dc07d803b0ad615a44a08ec11d9629f441a84048913120407d856b0ad225047608a7d0ac6221c4458863106e58944178eb50872322c74844819aee12245b99629107a20c421e80fb1b5a12046bf4b73891210f407d8d770ad615a474e8d97035e158c44588371b5a37222a1c5691282150c5c28a7d887a35dc6d581af1d81150e2a1843d01f60fec3a6856b03ba07943a3856d0ad207546fa83a31282331c65f8199221e2c6c53a83e7105620a43db88b71a16320c256841d199e4a2c32c49818cc61dba2a1c56b0ad215bc6708cdd087a03ec1fd84db09e110f653e8981087a09942b6856909d612242a185450eb607cc99e8cbe94fb260421e856b0ad229f25b8c79d08ad29f62448cc6930310f407d82650ad613ac2448981096212ac53e8b19197a3324640919f16e20d746254a7d8ada4a642a188670ea231fc53e8cc0930310f4244856f0ada26044338cb0930310f4244856f0ad632ca244c0fb1aee12242468e9c887b2504132856b0ad213ac21e898113722dcc24f850f0a221d6c0f98547198d2dce4a0826509d610f44c089b90ade15a465a4b718e9a07742228954937315bc2b5894b093e32cc433cd4f0ea6219a4c0c0fb0e9a15bc2b689b91962330465e84ab274a31fc53e87510f1a388c66196552e52260253ec74d24d25954b94844516c526e62b68569197d10f64a0856d0ad226e465f878f087926e64a0856f0ad626e4258878f1a9e32ca4dcc2b7003a0994275894101f60fec2b7856b0ad232d466384a1093e03ac256847506663c24afb8b9d190617143598757268d10f615b8d770ade15b425892690879250607d8d77091a3b02454c2650ade15ac2b6856909d64e948cf8ceb19b612ac64944819baa22a46e440fb9cf209942e480fb086e4fcc2408ecb08963532240c2651cf203ec21b894117a6005424086ef0dd21a5c70e924a890303ec21b8e791aee25045e98015002209942e484e70ada198405586192cea3c24241848113724ddc259917d2e4a61e467c8a8b172a2b8467b49b98ada330c2958b16928339e46bb826509da) (ReplayFast.packedGroup 6 0x1a3c3399195253213ac16b86d30d9e246c1a4810708f63554027902d03de00aa369c313025e556439a801b0d5a1a8c1e6987505a219dca32868f0ce64a6419f82b1056e08bc2448dcb1c3a34bcadd92288d1f05b492394a304b2041a339d53108221ff46d98d9f095e11fa097c4e70ce6467c33b831328ca0cfc2b584ed0d461cd434782db07a204bc6b595f28d1f54c41d183cd070a044c9f895b302fe31a48909293304919ce33b83130da615aa19fc3130036045c2b598752ab20b441c286ad0ad20aac39a87330cee0cfc2a18489068e021c6d1433f822e08bc12f82b904ae021c0448805299e3f54a51935708f61042083c11708c2046408484af01b65af4100401b8e665c5433b8313067e0b6400d92bf28ca1cd439998750ad60adc6b38375020e0ac45d1433f8d5a19cc244834706920cfc33b831328ca1a3c37c856a8d1f19cc33b831309120d1c1a4833f28ca1a3c37cc2b71ace041e08382668d1f19cc24483132ab20e1439a8733068e0d2419f85690df2099cb6c98e52a5256ca339c6ad0d1e19dc11786728d1f1cd4347953126ed1a3e18986770e6a1ccc72285e30da2122411794650d5a419c6a58d2f0d1e046415c46f9a09a270a369c2d90232042472b4561a0ce1582339d0190ac119b62458f3e8ccb3c9c87790f703463f9a30cd0f921e63cac0d18fe88b0b2ae41b28aa48ad70c4c2b582ab07a115ae189856b05a21a8c1ba856b05a2161439a8733003619842c9845b2941164e13382b3174516162c284890cee0c4c2b582d10b921cd439986a300265184205844d08b257dc36985e906ea099a2c2c6770b9208bc92c456b8b9219dc117856b24b215ac33b831305b20e142e494650e6a1ccc1178489296a139c1a3950f232a0fc44f182b88ad719dc18982d90ad60e142e49465055608bc7ea848909ce0d24a87919507e211fc10084b1043d15ae2e4858506760d1c1a2856a8b0b08bc33b85c90e661cd42b6801105723f547a8840b08b6606a2b6c9d5004515a615580c885af1cd4399822f0bd20d1c70e966c855719dc21283cf079a0b6c6e08425079a0aac33b83cf05b600848bf9465155210941e694730cee0f3c98781ed2dc60b6c01082ab11d648c416b8489068e0abc15c87350e6627c4009917f095a52842b485c504cd15a620584f08557109433b83cf079a0b6c16b801b00421cd4399856d067e27c47e182ab0ad21ab49c545698cee08bcbae42ab855615a47f5456d8cee10941e783cd05b637042b6456f854609ea2b6c425079a51cc33b83cf261e07b416d822f05ae0594010917f25a61ab42b587632a1e09ec159982309e115ae33b822f09120d4c7ea937e884b1ab421245698c7e03ca184c3b50611109621287870ad2251ca3981d48ad310943c389470ad229fc9f24569884a1e1c4a394732dd619dc98a88d521ba4c8a212c6a30cee4c542b481d5062a1f9ca3984eb02a6265c8cf856d1b9607540a989970ada45642b39315045e095412f82610ad6265c96982b904ea16d421293768adb57bc8c3456b845e4c242f690250b6915a698a92d30cee08bc2b48997128e4b2c009804905725bac15082750b6a29fc16c932504c212ec77d84c88ad34c5433b94732dd615a404c92cb04f6004c15082dd28b60c3c1a945698ace4c5433b93230cee45cc921450d8a0e143421184f121c202fcb7d4565856e00747ea456381b65b0a2b0cfd50571150e149819120311506b7f959f12da14c6bd48ff08007000c3a7452d80064c6226bc0032779079e00181e689ab000c45144d38006227a244c7350e661dba243d47f0cfa0c041fc44818f0a1be222bc5d5100d10f638b8ea888730174996441ba1fa40d417890ae882752b41ec44059cc2320c73084050aba3222202ce6116dd09966548a6716ee1de4a0b81e123410976abb83f92a7227ea0cec4f1056e06743ae878b2386136c2a080c924d255dc1fc95392f1906ce375878b056e00740d9825d232e09940fd92db00fe39cc202841084cb465c15b8264880b1d7412a8ed084cb13c43ae80c91b825bac829807f20b612a212ec6a30ce61d743c586eb06ae0adc00e80a9095a12dc0648dc104be189c230926309ce615c0f28d8d305227220f2d7032aee446c671846883671d7415b804909da58e40d984a903ca097c23041e5a92e0adc82941b3856e07ecb7d410f856e026447891ab28ee606a07dc37306e23a1a034c5c50ce216d2005c1c3214100060008e068007377c08780fb0006002c03482650ada15a42e181e51a9206cc69181790cc2019436a84d92c9614c20d9c1b303cb002c034844702ee09720d9c10f01f609846a4410f8016043c0bb80fb1a99043e0058069007e15b42b484452872101207dc0fb021e000e00181e5036634cc034844504c63a320f2c003036634cc00580691b8609740bc825f1c7506ce001800b00d2111c0bb825d1b8501a6005800301f609940348e630b92465ca3084371a66139c0d9410f821e0672034ce7901f60794132400b800603ec132800b00d236446ca81e58b920776226919680d319b4005c265001613ac6d5400b800603ec0058d95091206740058d9d281e343c03484471b4e07940bf82611b1501a60058d0f281e367422281e500d205fc6c5419d88aa030e03093d880d309942b5856d11b220c48ba886309aa115c08d8d870a76)) (q (ReplayFast.packedGroup 6 0x674c0d80c7056e032492d81c5012e14241598760833b12dc22680c3033a07140df81cb01b6137418d825d0132026c2758375233e0e5678f8c6884bb0adc5f8419d856e5b1c18d84dc81870adc0618049033a12b412e940b1ce65b0c49395fb0636056212ec19d095a114c22a8437056e1e2c061846d003a07140df85630d92249cafd863b00920c6c3c581c504ba13ac0fd86a303960adc32792cb072a5c0c12a957707f2567cb7f96e90de641ea12ec2b72df50676330878b056e030c0ce86c91cfa11b402486f7281a1a8c18d96c7038a072c9ce971b0982129c96583952e0613acc2b825c833b0074361819c88db00742269177232e13b42cc86f7033b14ec236940a8187198443d80c3232e4ecc2cc964129d1030e43d865f0cc21e2c15b801d11161be40ce86f714b2030c35586a707a603246e0954b23862fe4829419d8dd613e2061c6612e8221ec3c5865f056e23c429d876f0dee1aac0ce86610f1621ec15b88f10a761bdc35386ab0d92032482992691b825d04061865f003a097420884272a95222e43d8661254a1b1412a940c90f719843c584ad10f6496c12a8a0090f721ecb2181a70f16197c22684b7095a115433082b7003a606cba3865b0dd61a8c35586a72a960f4c421487bac861e2c32f844d08aa198415b801d0b32168c36188b90842178cba986ab10f637041e991c3082121ee0d382b31362210eab98540906b197c3b746f9a81a5854c0d46c99c3a5d52338c671088e11147a34671a25a112c79d453b8eb61b1479440518a762cbc028453b8a76014421b82b70cc219c4a4c94a104ae097cb3986fd2f62139caa18aeb11f519c6330853b00a21e2c21b82b71f7a19c437b96410d8610cc007801910f519c6330853b056e3ef421b80510f1619c42e4801d1faa0accb39941b04ce357c35184ed0df24bfc6ff96dd2f6e1c840ea96fd1dd119c633886750c7e315a29dc66100a210dc496949d2c2a097ca064051886e0adc9bb86610566014429d892d04ae097ca5186c915a21f2c42185270a4a0ef41d38b4916020eec55c87870d6210f2364cf83088a3e2a29dc0510cc210dc9bb82b72c8623c49ec93470982129c29d81cb1c96169628484f08a77198415b843711e24f649a384c1093e4ddc213865f0cc650a4159801d2a720ed47c794a702aa35bc2da853b04aa506c75d95c30da247a43918f1e8a7705543309573034e099c2a0809904f610bc4c1830f2c3d014633082b700a214ec36480c90132025415b8fbd086e4ddc9d988351f1e0ed42d296ff110f112c88f45a59cd6169241ac1a705be055441a96ff0b4b1694725483588964174803914f1d3605dc8cd46c9856610dc33082b700a23ef46ff85950a7600640089377003a1be4364919f310e5cbc133837510ca20d4358983b29c21cfa432d56d02aa0c6427946c980220adc7de82b30cc214242748b91043e075436487a38b36102a364c27d29960f2475d87a304cd14ee15982b700a21b247de86611bfe546c4ee8981056610dc33082b700a21b247de8dff13ba221c009800f10ca4ddc3a986d10a0e164cc4c859504f64b0c4ee84370df2538cc1d853b063210bc37a4887886e0adc0288fbd0d9221ee432840a90f30f24ab648658cc2166cb728dfe8df33b942258fac8d930adc199c04b018d014621b9377056e0074199958d0a1e13a40288df50d92012ca6b4051886e4ddc199850f09ce4dbc15b82b310f2198419283bb1e66590c02888350f0e1cdca708dfe8d9310dc9bb850f09d256346fa84370cbe1b22199c661056e10dc43c833329321d8c364d42709810cce15b843710f20ccc025866129310cce21b93770eb61d4c15b82b310f257dca9b8661003a00ac7e68eb7066613a427386c904aa01b40fa81ed0e6e1be447881ce8df3547443246c9803a00ac9bb86c90d9a1d8c3a982670df2018c1938d390e9e087c9814879a6ee57dca9b801d258a097c023802b1f9a535c75b94ff0ea61d8c27484e70df234e4193898f0e9e087a432c83500a1218e9bb953729665632421c7cb14a6149c3c1852523ea2b32420c05b095120fe5dd8f2514cd20d69bd852b173520be417852b30f520be58f851f162d13fe6448a6118fe2dbc6408c7d01ae13fa403c76f0e32396237ccf8f15a21be2402cc65143a148454547fd8c5a537a347c179297505260a2814902ee1a3a3d2c30b1ba11e76019959c8e9f0c8c1e489d88e9b0adc00e83d3173239c23a3cc2b1bda44ac54d410ba58a010c9ec944b0216263a37cce8712451b4e17d8d0c8d1f047478e4673869608022b5c45904cd1586b6a90990833026499f40df8c6a119424b92a701be10621a4d25124621d0219fc30f07225e6a076c11301d904be7968f3903623bc2076c30f0d460dd4076811902120e42076c289003719dc11787330e6a0c4ca32801b0d460cfc076812f06ea098419e8d5505ae102427695f307a20b44816811920950b5e23085e3020d04be07683130d5a1cd433b822f0ad661d4aac85611ea103b619f86a30d5a006c1898735074604bcc3a9559079a0e1416b85690692122436880ec86930b5c3568677045e1582076c22f0ec61b3c1a3950f30360ae49af97ef03da03b42c191790bde56ccc1293f1058605fca45863516c6161216bc33f025e0c4cc3a955905a20f3435186ad003619dca328735045e) (ReplayFast.packedGroup 6 0x7cc08992d3039e3abc37ccde525a905a612581688b3b163c98a8dca868b08bc10c83cd003645fc9278dcb2f5e1bcc0e793291c5a40b4277859d0402102c1a281170ad51bce6b581652e910216236835725a6003c06081530b1e428c1e780850de6006c8bf84f28de746a4027840926ed1b2610c822b069630a46b58201265240b22c7c2192636032cba487a103a911b61ab896f15a10f1e55f8bb2859b2054adc9428830f061c13588e283ef1c9432782111d8e20a445b88250fe21de41e3846d142203240fb80b3270a0a3c7cc8b15057209a41eb83d901e2192cb7a948124a256cc9af82cd02b61bf4409446d842208241e3846d252a1d2495c446d9d8e20a445b855d16362fd458f84b90caa17d45824467a3ce271a1d7c4b718d108461088aad075e14ac5b743af84220ebc5c2852915590ebe25b83af1aca08443be8aad06d20fa441488b709562dfc9c28b86875f12e45c28aad0a5208465c483af155a14745c086c50a4e2dbc108835708ce2e1c2bc896306e6185c2c78a591a521b24353840709f108465568467170e0ebc2368b6106ba0fd441588970a4e2dbc2bc82110efe2e244b1851d17021b1430593a30afe1b2637a888909b6629438c4541ab0a4862236c3af0af22ab41088467170e2e2428e852717022dbc722919f23d256e4b69840d09962e0c5bf8b8b0dea1c1c31a939510ba5ad4447446788ce2dfc1d784ad08d9119e5c4878b075e1984233835714022e0428e8aac88db2dbc2938aac88cf0adc51380d7075e1e0c8e689a727d220ac03780a910be11b45b7844108cd11b65c4967316c20ebc8e6882323ca209c40886610f1611b45008b810f924e3a236c66117120ebc1b98aad0a3a2e043628a5908d90ebe5c48b85075e198415b8a27096e2dbc2588b7f155a01cc06b854117162ab43bc939b06ae1b222a0c4b70cc22dbc556852113322e021d7cb89170a2fd45c38b89170a1e045568a27075e2dbc2a0835707ea20a445b84ab270a2dfa2a0cb89170e289c1d78b6f0c2e30bc2a043af955a0ebc37985212c022e02379c3af155a01cc10787810f1a258c1ab83f512a64e6c4138b7f03c603543e38b4b0a4206043258b8102764b3c35186c503d613e437b876f2bf2171c06643af955a01cc3c6896317161bcc1ab837306e20fd4b85895316ae259c5b08823104a03545bf881911622d2c325852117021b146a7876f17061c0c1d78b6713d2561434186f68de72e2c556878d0de62d2c37c8b6106ba0fd44a98521104a2dfc5c088b10c961b14481876f29f61a0c381896713d11be6a73852117011bce55680730f0203548ea939b0bde1b261ae968316c119e693897088c7f619c1de87492b61119e96384668c27101c832458f96ae04ec1ab837116c22ab40af820f07ea209c3e3880b030201bc3098b8b12ce163c00384b90d061bac27586f1170a34fca188b67170612bc77192c28c27258c2edc6a3139657d22c7caad06ae0fd45138829116e36cc5c589670b1e12ac81f8b7e8b1f2e1428e900917021bd4362933d09b653d40f9980e8a83185c5ab8aad06c627fc1fa882511622e2c30b86fd0d062032236c2b3095a2d2c5bf83d901430284a21446b8b7211aa217c6dd007a0c1c74d8dd30fb6163c45293fa83cb1224bdb8d5e821f10343a040c7821e12cc06341b382260a22087c2610226130425084a50c86176c3aa82b7021e54d45e985c7002a25aa087c1170966190c2ed87550ec6043c4d7953728524f9cb2b915c821f08b44bf95b331c605fc49840c785620adca92811927261302061c2b7018e043c1b9866101861e2c00e865f04aa25cc0d986a30dd60f4c353954a8367031c15b8dc1021e586c1b996730cc21e2c37b977d0d82493cb8f926309f1043e06396730cc21e2c15b940d24321b14478859300863b7a063c2b30cc20adc06388f10c26099c15b8661018e59cca0686c3021e1bf400e8f2108d9031e12f842f096e031c1b983572ce61984061878b056e007405484610096150496588f101923704b1c8c291d0e06ccbbe873f0a9207920d9cd5f0b9206ca2a0c2b7003a18ea217c0c7123e1302063c3732ce60acc33080c30f160adc31f94272356031c0648dc1009601240d38e87085e210a286c4ef0cf26232236d10924550e5603182a72dd909763be93e8833b0adc0ce80c882934cf4201847f0cfa20ec3e28148833b198c0ce82b711e212b4baa809b23d61b242d184350a0e2aa20cec2b3089a0adc12e865f11e2067425680c3072a03cc2368e4b1c02169421a85990de60db42a0446d88aa114c22684ad033a198c1ca846d056e069c00e884327ba39fc28689828ac74b342d0446d856e23c40d384350b465b94421439584ba113432f819d096e030c23685990bce10841ca86f306da158a1cac099012a392c1ca46f3856e3704478816e8ac75bac2a0c4dd0912484a236c44d056e114c478819d095a115421a85a501320254ab981a71c96150212ec19d095a113422984550186606c92d8563012a026404d9643034e0acc3b0941b0a12392c12e957308d9158e15b80c9095a113422a981b24b6114c92e819d01860adc0d3865f0cc60accab98761283603cc28385091c961b243b789b104ba11b60d595c308da59e4acf96ff0a7725b47f8446db0420fe433e81792fd509766a39098833b12b422a82b70092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3442f849d1a3e07845c993371481140e0f7896704221a0c43396810a32140c1ec8ff08a332c8447f8b188a07517409f8557040a303a26fcb210a062c620f7d2d30972032496781eb248e1bb428c84b70d461c7431284ab0972184c35885e125a608443b3806f08c213c426f801d2cda07b4141825903de00ac07493ec8ecf5a043b3813f163e28444be8b148c4b1bb438e84f1259e07ac92385190972007435680cd26f2006cb3686b103d21e2496985070ede18944eb45e18dda1c7496781eb248e146425c801d0d5a03349bc801b0d621a8c43384ab0bc21e5e56883750ee760c48f698208e3b4b3c0f592470dda1464226889e8ddb1bb496781eb248e12e400e87890d6241949278d0129511bb696781eb248e12e400e84b725a6219c2558db311ea11fc376871d0d5a13acb3680cd1296144c22a8fdd0ec618b435183751f111c7696781eb248e12e400e87890956419492784070a2a3f742e546eda5a623d496781eb248e12e400e8789095639148cf989b1fba13ac2e590648c274b3c0f592470972007428c86a30d5a1ac406693790036177c2f0d1a90da2628a2efcad106ea3fa228cc4b9003a1e2430984f8840b0da470b882511621df41df851906d208144338cc90a563204255899b1965155e0d38cd92ee23b1c41288b1199614662ab9334884b168c2cd91a480ff48344d640758cc201d403f878d08b2171c130840b002a181c4b585ab0a320964212451988b2171c2058015018e61b2212c45900ea01fc3c68607084a619403a807f0f1a11642e3840b04c24704481801512d616ac009939309e607a48e584e4884b116403a860700fe1e344ab953112fe61921c3d2d515963d1459f42cf966a14645a1407f88b2132415880750c0e116426480c7098209842e3840b002a003c8bb807f08665c3c212840b002a1204205800f08665c3c2ca91c109e60b3cbcf959b065d0b3e8e084f30816005414483d907ae0c8c16783870f9d01fe03a8459099209842e3840b002247048bb879700fe132430380c7065e0f64b95896312ae2fbc18280b922350cbeb9a81d480ff11642e387970c0e031c13093f3238245dc35583232dee0cbca6f84db0bbe02ac315807f1bea1bd49f895b31cf6250482c817700ae1104493958a8bbf171c355973323821bb4b4d862c865f1aaca71407588b2171c2058011234a59d4a7685dd0bbe01d4b88848326de4dda03ac32f04c211642e393f3234a17842ef81432cea102c008800f238245dc38e82b102320424259827f13320c8cb99807512a61dcc6b994232f3e57123b9c773130501d638e84b308b209842e391a50bc2042408c82b101ea0cbc2ef85dd0b9a050cb3a917710ba102c008827f13325ccc8e0832327e600b40078d7306524fc4ad98e7b1282015c0ba80750f4e45d499d8fa89333102c00a93f305120c4cbf48983a7e256cc73d84412cad1c7622c85c708160984008832f234a177cb3a91c10986260c9f683490e8206f424184e70e39260e22c84c30b8e46942f0897fafde4fb24aec77d0ef234224a0cf551f8e0a1c7e946b5968a32ac0398a9c865f1ad422c85c7234a177ca769675081600448e0917712ba476c22c85c722ee59d44a0840b00224704158810904fe0cbc144495d89925c4415884830b2a5e7c4ae896387b20a224aec73f07a24e9426d93768d6b11642e391a50bbe17740a1840b0022139c35a850f26ee254eb3a91a5272e5c9496784c3090607b46104941a7da171c8bb84592382102c00884c9098625048d285df0bba53b4b3a83490e82120c8e1948f0f120f644a3d1190f7f4e643df98e6928346942d181230e86120c0fa8c2092630c1c3699100924f05dc22082fb2f7202f4582490780b211044838e06820b493c1eb40c58ede0e244e44095820a0254062491f9ad6072475148fb9dea06c47a148eb86020c0c80548e3814a1c7471248c7800e099a454c3c7103a040c94e87ca91470bf4747489f89ce252a445c1ed0ffb0ae412c89e28ec3496c28387608ddb0c8c37687fd09e521ee0fa982690bb144c287816b1fb9210e7f4884309ce440481c811704c643fc217843f1f7a43ca421d46d09e51e8618390388df312c4a1446f381361b26025918c884b1bbc212461d870a248a110c38519da0264b0985ab0ade0b6ca328e83002605946aa82208b3b032487383d9256a3e62236c6eb09121a543509018884b1ba470e8068807700ec01a80411db10d167a78210833f2db4b95819f29d616d413c92f4845746a421a85e71a4d041e05b91f4810b0214351878506ae493c37d4085a5a60214501810707460f3cc1296812abe02dc11582b30c3a2af2115c10707464b4c1ab8085079e609423683cd2d0208ac82282b9249e4c941a781eb03f63a0c2d592af319648c46769823224d08ae15c8fc9208a4b4c155834f069a1d8c0fd935f24624b9c37c4107810a11b41ab822b0572159c98a8dcb020d08ae00e87870e7a1cfc98a8713084a59b4126834e820f4c94c6581eb03f645844ce96ea810b2284042821908da0d5c96998252d020ac455e859d07460f341a291a902d21e84115823704ae093412c86c918521bcc0e7810709d2210c257840710ba165473286f890bb46a4a7784632ba20b0a421d529310e5a6cb2f4107a5a6041c9bb47a186ae11b48d492d3304a08641a7834d0ea6) (q (ReplayFast.packedGroup 6 0x13a47ca44158d060c9c0228f97086e10fc20a8f928a07140c727467d9fe2558c17d82e52041189688f8613af8641722f0c0611081155e0bc926488d705dc225846a8a5f112c6ad450390761ebca0244df9af6236226cc1d51de60842211d8c723dd0fc601094db05b50e5630b9454840b30544cd8c2c83433fcc108418386ae228c7d84149af621182053c19d08c1024e0e081c7040100069c98503089a11540a480010126029c2758ff10cfa0e5418c81a110263fa2053d19f0bc247e425581ef096e12e40a4919f0bc2160c3b881830126140c226868310ce608405382110a3208142ab40a78a06024c25584b70972467c2f085830ee21d4c28981fb030607cc2118fdd08aa00740aa8e1107e23e2405343f1afb20a0e4ce90988307204c56881550c25024e25c8503096e07bc43384ab2b565d2cadf847d23da0fc48818d1b04021dc40b685090bc2055418e831b2daa184c40940018a06219c255813b00025d2c1f882010a121782000c50308aa0004347800103060a0c281844d084612ac7ee957310ce15e427d84370a5e21fc3ef877309b251fa000c1830506140c22a844d02a2052421184ab1fba55cc25c801d03de15e427d843709be0dd4368919f1e9a0fe4a3f800105de18940bb8f3b1e3a100c9ea904b1ba220c41bb96ed1e7e3c443f4829301251896297887f10fa1f143d7883708063cec1ec8e07034e42f2000c235099a1f7479d87c30f5a05dc00044df86320fe2141c4ab096e12e40a4850308aa04ec054839503de219c1418a7314f65a3410886ed0bc10a0e05481ab28ba575c41587b702ee03f20d5cb1d142249dc58a41838a06115409d8149089a108c2558fdd2ae61a0c0f78867086e0a0c893839505be060c0d584df063245b477f82110aeb05dc28c44df827640c44fc85190ae906ae09d81830a0611541ca842309563f7422681ab09bd060e2818455072a204c0d0956d0305137e16f84219e5643b43e990fe8357140c22a839505be0a0c0a4844d08461a0c0f78867086e0d5c18c916d042214642668fec833701047754151807e00f4a0e414989be0e8c281845509720074210842303de0524064972b0d661a7c187831b0b6a0a0c31241498292137c2818455097211340f78867095610dc1ba82df02aa007c8c881512fd619f4a3f81771941052626f83a30a06113421184ab1fba55cc22a84b9003a07bc433843702da1b448cf84eb0336069c0e89191032a065c61483b52fd659e4abb802d0cfa0c3c0bb81491e75066e8cf85830ea213ac26f83a30a06115425c842303de0324b958b6d05060c3c0cd81aa89bf12e425b98c30746140c22a84b9003a113421181ef09be49a43a987510e3607cc0ca81970a2643849fa831f0ecd1c6e1d181d303a2012467f815501324aacabb44df874607bc26f84eb0fce160c3a987510a2607cc1ce8b6c89bf0e8c2818455097200742268421096e219c25585e10cea14242c187510eaa1d9c359831f29be4fd438d871d09bd1d9e43384ab0f2e0e5238ec6b3063e16d4ade862c840b081466b8cbb2d4a29ea309c1030c2607fa38dc8c52e9611fcadf96cd040118965b6819f0e36236c71096c48a07252c9d784b91c8a5354afb84b703de219c25584e709d6142c2c193930ea2140c93387970bbe53e40378767042237d4b75804325965c7a281c5830ee24e4c27584e7275e12e472284b710ce12ac21b82df0a060e8c18c862510261c7410880c91ca61334876471d9c8a4e4c9d784ab10ce07bc25b84b909ce13ac2c187710a060e8c18c862510261a0c6fa80a907c620ac41287b711621bb403780fd14f6203453b46ed89d6139c0a846258ee6040c52981ff0c2637d405492768c2718d452980d71aca2692281c6b30b061dc49c984eb09ce4ebc0fd81f309723914a6a84b710ce12ac0e88d650a06184c230862504c21dca309c1d11aca1bb430991273062463c9c546ed8ee218960818a5303fe035c31a89a48c2747b412f98208a0713ac9d781f303a24e4c25c8e451026084428180c904be3d3a281d39303de13ac9d781f303a2084443384cb1c8a204c25b8fef095640a431a84b91aca139c23085ef12a9137e97a827505710ffe34f85728307178427384cb097200742c187510d5608440f78867095615e422a84231fba060cb9480c909f610dc7798f53006a0ffc41b887d0a5e05dc0bf8fe9061e0a0caad418384223fc406490b91de6456c0bb84de82a31aac34f801f02a212ac43391910b061d543a887530ee2007425b81ef0bde01942b98e450a2a18b440996eb04d20e8c1f188231052206445b8183256619546644183988e30e20a8c01f0956219c8c885e1003a160c3a98f4d0eaa1d443b886ab0d3e1acc25b81ef29f210342848423084216d43168269172200ac0a8967927ba57a41ab831906da0f8c0e88a4f1046060c623881925660e0c3848ccc872b07bc25585032de6086c9ce9269123a12e43a987511e9a1784273867524ce118420685090c260e54b40945d04aa415c82f80cf25b64c3c1d180a927d229e4b9e93e9105629dc537885f1a290e568d494a3261e0e546334613ad020dd42308267283657a4b8f90988bc3513c4a54503896e07bc4b382110d06219c255850309724e4c36281eb0a2a144c20684231fba132c90183570a323fbc81485e110565d122f0c6350422) (ReplayFast.packedGroup 6 0x505cb798210804b0adc50884b1162a035c06184b7160a103c3308213004a0dcc56a8471096a0acc59093bf1056208c42f91e530220d2c22182692b4512d615b8a1104264b4c10883b712b220ac3db96a288e3035c10991bb2e161ed4590882925a60f841db8210804b12c425b8b050cc20092207c4b70cc212c45828357004b480c58b82b3162a103c561981108e221840378801004a606a238c2b7142212c44428679162910561f6841526d9106e2588b1487eb0eec059828e86f718d406b8d25282e2c849698210849b18dc1098b1f0efa0fd4194824d0ca627147a2895511662b541d183570db64794269920b246e0dec11b968f15f10fd631b8213102656ba126c63701aa1df437285f112f24e6c9f48823005e479491b805528d64cea001c86716324e5c590870700062b9c72294a3049a092c6d243e98c6e083c1fa8955105610fc25a425382ee3fa211cc149056e0fa433082b3047231a4a148e45095a1024409825319a22c6c53a8cb5178a31343be89a70c721aec0af806f0f921fea129d1cd1046479412995b304d20d2c2948a79197216845e4434b94222b0c2d08b1484a7473441587b70f0602a49658253213214a41d18a1123ea2b0a129ca7921aa2f2211cc2b70f1e51f40a4866104720fa425b948904a60b86ad1843f1cf5094e11c8149096e5224409968105665a6ca62882e8473106c3c7866105660adcad994e1096e197c3b784ff047209fc0088019258a102c13385990b92094c1a582e104361dca11cd5b308361984159864f047212dcb4d8385071653843c7865f0ede16542d1859b0b56518420591c11cca099c007801304a61b44272847089ff56cc20d86610566193c11c84b72d360e141c5859507460fa415b814907920f2c10884ff2dca168c2cd94610816470473282671e56003c191983904a61a0c7228dfd00e6146227fc661056656cc20d84b72d360f2c1e494e10f1e197c3b7859509620adc0a4801100324b1420582670b32172412995c50da213a4961882f09fd106e15981492daa0a24b408813083612dcb4d441bade20b1c276831e87d30fa40a4844d0df258621f4c661056e3ef4133414980ea15d422d81490dfa1a5c02580c302264b2c00e86fd0b9256a427b82b925d649f488485b4829301d461780750aea0524b4184b9095612dc22d86fd09da11342738579273a084442e8fe91e9e19941d181af1dae06aa0a4c14900ea1bf44ff8c2f09da0cbc10883d92231052603a8575089a116c617814913fe1bf42769219003a25cc20d83e90f061de4669497380ea15d437e84ed089a116c617814913fe099ca2e83e9048a25cc4be83630d1d25f6a2e8f05163a2c8456183b9052a0f9a1f4cf0504ce08dc42e83e9104e20443478b17271e2b9a347c68f1fd125ce56a8c090a3a30124b3d3f12b6605d44a0457580ea1bf42e484ed09ce1aac9d993f30816004400a89730dfa1a8c341921912fa1d4c2ba885d233e0e6a2bacfe907365aec4448b9d0dea08444b385751e4d25f637f86c5073525ce37e84ed27661aac9ce96830422217474b8f4e92c753f47384953963a2c544fe8b1a924f3ba4783828b1e69247601080991b4523fe06a90d525761d163d88745253523ce84091251e76501c74493c291c3540c5a4836515c5236e17d82f51fe1236617f82fd1f8d2316021841922be540433348c38b76354a14ec6370f621edc8f288bb053a196444fc23713b521fe1f3929112b921f61f392912ebd21765ef8b0290830d8c55c48379f5e0a1c85347c5a69e3172127c5990b46093cbf4476785ce3d62301c75b29620d441888ebe88bf436c20841298d86180cbd2403b80762f6c780802f1ebd00b609484ab0f9e045c3b3802d273a4b72094c11704be1d9c41b8129025a528422d845f243205344ff93710f8920de3e7811704be1d9c0168837003a4ec40ac90b7011600ac22a845f0dfa537430584a909d61a5c23c96613172358a41bc02d022e00749d887cf04be1d9c0ac826304ae486437e95a909d61a9c34b8e23106e115404484a9082e11e48eb48378dfa1a5c35395a9011601842f0841724820a223e7c25f11e51f163e28f9d0072411a3e2c0411ec51d9e7a5803722a6116c3b38f4b006e00b43e2826322a51f16b5986fc8f2f2634321864724551dce31e83d88ecf097c8a94037aefe3d7c01b8fc0830f479440c8186883718ec4d941838306106a38ec6ab17b91bee3b7921912ae1bea2e8c6c72239105638c8e3682871de4470872a8103050c933405384be098c029805fa8da1bf2029c45b0e36011c2e884ed09d2098c87180cb00320174030805f00b6020475b84151cfa014a20ac155052242cc9bb926904361d4c4cf8de680a7032c02385d109d2018400c8eb70102098c2e884ed21c6014c3df8cfd082a20122e8c263008e116c20585c90ba11c6e08b94848ddb62b470d4667819648fc04c81bf038a461c01589bf054625d22e8c32721c61bf4a994417ab5225ca20ac0b300a7098c7cb8f811eba16f402984ed09ce3fc420b8f9502f239a2029cf971f021b947cd86fd11863e5c2dc8f810d063c5416f8f5d06420aec20a8ee102fe112c6de890d2756242c3ee87db0fb2174402987ad102e45ec03e836b27b6084c19c93b92521105616f8f971eba3e0474c8f910d060c9c78a841504ae3db42ea861f0cce))) (q (ReplayFast.packedGroup 6 0x58e40e580a906ae615cc4c919f075e23e47dc8f1f2dd20ed4276922f19c5207e1ba8fd1103d08bea7e822e8ccf0124b1c80990cce0a8cbe880db23e5207e8b58200901f5a541ba47fb898a56e426447ef8042625a3e4c5d30baa420a30ac19d0c291e7606781e123120aba3b5c83720b11d9e2d5967f1c3919063208da28e1f015cbdc46f99ace0202373cfa31ede3e7a1cac37107291b6e0b597fa8cf300d4b7c419383e6064a27fc1eb09fd16a606594b6883716a420d46658022247201bcf4b006d093e2d4824e8cbb1e044ae456f813a15ba32dc01b2b31194e020879c8c7700843b5461d841e2da2302c1e92b8116be32e95de8b4361cc26445198392279a117c22f1af114062bc8de4839b42940e64193832a064a27fc1fb17cd12d6a8b91568933182c302447185be257a20dc59930dd1056116865a881f0b1c1a643ab8c3a0c1217fce87068e0312173c2e705fe3eea172d00b21ae0b944914383927a228c3b38f6886f702cc520434b817a0682166c0b7017a28b214ad7872b61093615282810e261dba0d5c7772279039e31b880e817f06ac5908003163602fc108936d2e2502fe0d58b21077a02fc00192d5163502fe05f826900062c6c0128b1d03562c843ba83ed01ce125431a918f2552615c94c870309b62be458b83ab269620ac411885f1032134c1c1850103c21272073c1ab16420ef40018025162a039c50881ab16422c6c1f680bf163a1dd449b893b2696576c41288290e9218cc31888b1116e1ca432a86830dba16e42f78b1f2efa212c9549095049a02a4918887915aa1a1c137424d80062c6c9a588250fe202fc0fbc269051d039e0018b1b03562c84126934b105222dc41288b107da3c140128b1d0eea56c432a87490bde1ca434186dd163e212c257839a817f000c7828025163a02fc0fb80e72b6218dc1588ac283ef000c0128a11017e2c6c58e81ab16421dd4073934b2bb623dc4128829052a1d2458a88b1116e2b0c39486552fde1a0c36e85ef163e095437e40e783562c841d183b92ada2b5205fc0031e0a009458e80bf162a18d412695b0817f02a40018f05163606ac5908025163a24e40fb8ac3126a284410c80c1017e039c1de87ef04ee2be4412899f11623f449b08b19282252041e490b483ef044c01281ab2fde08dc054800316362c8458e8a11208a0ef44e3897b251e2b9c9db88270e960fb40f18811033207dc42e833683ef5fbc001893904aa494412490db294e52a40a4c1492851000e0018b05004a2c740d58b21077a07dc50888f709562c520fbc00309722c12001c1ab1642009458e800314224ea42fa8b1f273a07da001c025163a12cc58a8635049a0b34108939d163e147cac88b17117a22dc416973d06ae000a166c24d004a2c742598b150c6a2d8c2fa8bf5163d09360d583bd164106ae0128b1d049a4b4c1088fff105222dc0d58b050f024e5c50891632559093658d81ab160a0dec2928b1f07361e1448182612bf906ae12684b9004a093496982110776284405984ab03550936166837b004a2c743c08b1b1e0a0d2c508824d04220eec7ff9417016620ac0f08c1918d21f3458c81b509b6207a1a5cb1b059a0dec0128b1d0f020d2c1088fff1056225c63496b90b5e2c621bdc6b10d06009458e878115aa0ed420792d304224a5c4138829119a22dc3518b1f2d020dec58285f52bfe1b9a1bdc025163a0ed49698211252e20a445b878109722844255837b1629103e3518ad5081e0dd458d8b1f0a362c5c368816d004a149458283b5237a254a207cb1b163e00942928b0515aa146c58b83b52696208c40c840f06960ae41558fc9268a2b9c57c9289264e2c62207cb1b15aa5a041da90e504222b5458f851b162e0ed49a5882b112e009458e878107a25ae4a478b18849b0094969808514222c741668b1f0ef610dc99c882318d2093440c928915862c6439f83a3079e0f3456a8af9264e47245b58ae686974b4c58d8085004a2c741668b1f0ef6085c8e6851b105620b458b889710be4a2458c84af162a18d44d591fd0db20ac426a8ac30a6e4bba166c7851272105208ace2d265d0096330802516361e0c08a835706962c7cb40881318d21b6c16691e9298a3f24a518b1516322be456182370e1e4faa1a5c357185e59cc42e41158cc2009458d8115081e31a48e6882323ca20ac42f87b70f060adc5088939095a2c549c889a7015201bc1598ac3069660449778269081a118c23094d50812101cb0b440f822a24e43c5840f082b1a8c4e58736881f24e408a8025163647344158897081e18ec58b878b10be209c4088661082a4db41f684e108361bf4bbe97a111721374c0f92a915ce1024203846324824e3c2568237162a368c9778ac2883724e408a863b0f16009458d91cd104a22c43c186a70d56030c341893908361d6c3759147255218acad9441b96422b541dc876f0e061ca220ac82b112e009458d8783056e2844109857e881f04540128b1b0f06198415b8a11042624e4b708415081e15fa20ac6c52dc21e2c4e589f70d423f543b7440f92720fb435384db314a105208ac0251636198415b8a111272103c20d91cd1a5220ac08a885f2c821b143538a59082a4db41f684db26de615c705840d08c6126458a441b881e009458d866106ae3de408a440fa852009620d82b71422035c0128b1f0efa) (q (ReplayFast.packedGroup 6 0x198403486830bde595c06084d9161d0ffe1e583c900d2098c330806504b212e400e93ed0192013c27286e904ea0ffa272c1f303ea30da1a4c0690b8a196c330825904c2064c00e93ed0692359c39a87330d3a15ccc598dc50ece150c316434987ae086c0d385c500d2198412c806503264fb41a4801d05be196c13085ef0d3e49a4c5984f10ee21d4449484370c1215cc99884e52552118c92087fd019e1c3c0ff899902051c3e13180690cc201941308f2b21e61c3c7f4492980d2198403293ed0692130a0c9c2630cc201a42e281130972013c8d28d6707ae064c3a1420b84162c92445c2610cea13ac9fa831f24cd1d666e088f102de5bea377c17f124d1ba62e286090eb113664c2874b0e922344b2d8b48893727245724209a33a346c4d241ad83aa02fc26c821102fe3d3a0a1cb43164a2cdc24d8b3e818f2aac5878b0b162608240638fe51ad224a2063d58b16162c4c0d681af028501a633086ef00d2007413086e90c0e26bc063861727da1ff492881ed22950306130868e80d301a413182610d56031c06081b32fb205969f8817f2b65031e30386e90dde09841168e77135d0306034860704c6185c1308113018e255c4b3406980d205942f782b10d46085c44580c1076a515a4b4c3a324665faa445c3bd0df74b54263c559017d059603486170af2131c9f686070dd21bbc13092510c961bea034c61700d2059459f894f074609842f7888b0562031c565898b0e0615049aa8afc91172cfc3c08a192f96575a0b2d39d1d2d03065a38f45159d01a606081651cee01a407a888b2725059606582610c0e1ba437789ae80d3059413080cb0c0e096430b86e90dde171435589691f8a01a406388ec92d31aac0b282590c2e1bbc4b4953111d925a673b82610b8a3b34b8281f325ea424a0b2c2610c0e1ba437781648183181c37486ef04c203040b2d0992daa5f4c37d40c18c0e096430b86e904c217140608ecd2e0a3f140f981651cee4bd4355945a81832cfc2f789690d462d0c57780c127522862060c60701960cb473b86a316860ac456583b105122bf40609585255525a659f85ef12d20ac4577957115961a9431b8ee72af525a659f86e904c217bc50c93a927462d0a321c643317512fe13086831e5654bc7f48177017e12fc4b48b1293af044c8ae49d181e262ea4e5c01d27da0f44152827500d1272635d88d0938b0c548ce49c380464fb2468d2fd11a239024dfd44909c6612a4dcca1f153614a4550420b956a2bf45a1820b159526cebb79797286e26b625590c2934f032cbc8411f9e163cdc08f8f18934b5fa4568499d8c6a19624ccc63523c24a9a0a8c1511f810d16c1883449307499c68d92b093031ac4b40497fa62a235232cc77b0cb125f62e190ec92ef0f2cb9f49218c1a5b6a41bc55922e11dde3bb855912ed1cee0c388228b9f1e1435289210e75135e2e784d687ab0c6424483d48a6b20dc90f853525d915de8ff82cf859e15da4bdc86506e90b3e16781f91cdd25ce94c92a907a1257e01094fc92bb0714a4b49539efa2bda49ec5d51ae90d2e1e4834a8e630f6410d8730878b0f14889444f8b8e113c6c7493babba131a490c7130e22492c96844058d460e3c351801d0c1a181c84740a58d461984bbe91b0813b027405284a884cb101469482648e631cc40e748bf89925c6c4c04419821a10623e9d3f12b6625044b3876b2cde02fc24684472da23d9a0ebc1d722fe528cbb54645838a48fa072c6452b2e192491540e3843207d407180e521c2073a2a8c2090aa222fa14ec29d21a91e6e7ff8829116e20943f8882b10ae1edc1dd80b324ee1e042cf957925c249ec8c286550c6203443e9942b234e123a3abc529195118a67eb8326872f18a41cb46cba9424cb485b87568117022c2f084c688bb1e6c131914f08ba10fc89d85f9822e3ef222ed0610bf23ed401c879b04c6453c023845d04be44049c08257211a55fc1ed828705be1b4c45190ab02560e1416d82d50d96372c9fc45f984c6453c22e810d04ae42342ea90612b5a39f4805825f22024e0437e82fb18f605e42ab82910fae1f743ec8009064e45d43e1917b1b6e0e8c0a292d90bf11e6e830845d225e2484086879b1cfa402cb68893a8f3711143cd492184c63ed4897914f124212348a64921a25e1114830804123ee1004419917b04ae4234490893a88bb1174830493b84be440222ec45d0f37098c8a7445d88ba44bc02091f704be440421b879b0baa095c846445d84be440408b84371f7a11749c0913b229e56b4b9688a7115e1e543ef8c7b2016095c846857113a124e67778f1291eb024c47a493786d232aa28fcbc30a3e2f22491c2b72a11247615b88a91025240e93098ae919b157c8e248b984c262aa395c5530e550dee3589234869748cc0e2801e85cf1b1490b8e36834306841a5837a85cb248c17282fd05cd220e05493e890f3118c1fd848e906f3b1c44192a2903f0e846a889d68ccf4ad4773852b29910ebe75e8e24845f483c7a141c584aa044c0e580cb037e07140248155045e4e742c196f30eaa0ae4332881e845f055408981cb037e071411782b90cce409a117c1cb037e071415986630cbe4c6c41b83af01325b944df85a30b3608ba41bc0490186044cb1c84ad1a6a12a4b7d93770a1262621d7c113075e13a42759746875f012406183750226) (ReplayFast.packedGroup 6 0x6fe03486752cfe0204255807f12c2222ca0885af238501b6034866100ca098c0e681ed0b8a09640f5806d01021164278819300fe032c13097f33166168ca1181bf009e26fa0e6c08108b213c4255819302f601fc13185c500d2198413092cf0b06544c3a98755063e04dca1180c9063e06b4893918f22e6056a0dfc17b0191064e040845900fe073410d819325b6599409841938b8a01a4330825900ca098c03f81cd04365a8404092d308b2032c13085ef02aa06fc4c182093042064a0e6c17b010201fc06580690cc2019426282b924a21d043158e2509c215ca0bdc143010201fc13180690cc2019412c82610bde0ac408c8113097205eca4581cd0b1e003c91641cd958e18dcab88f4512aa0bd448e8fb92d1e1ac41fe417b810212e4084811302320ac422c807f04c601a4330806504b20984a5186db02f6013c8b6891d2da905eea5187e709d6163c2878511123a1d6c98a81f30ebe0e741fe4143810201a412c8261039a05eca518143056212e448e83868287050c275829d0022003c0a185c500d219840bd807f01960194784850f05ee4c5468d42f78196551214ec14304c21714034866104b205eca5187e7039a020403f80cb00ca13ac3f798a51d6e0564ab089c282f707340bd81430102116403f826300d2198413085ef05ee044c4d1947f053a064c4c0904306d25dc214ec0690102050c0e685ef04c21984131845902f60bdc08980a90b8a0964a4588f90c120a745639497257a1a7c011429d8f02035414e42f785ee0e366348193097212ac0bf90c32ede49b4bcb42f79e0e05fcc1841cd82f6050c040843700fe098c034866100ca171412c82610bde07341d4838d05ee054c08c922c871b050c130903904c201a412c94a307190ea62f785c504c201a4330825900ca098c03f8081028605ec0e6843702260bdca518387071b0554568438784c240e217bca0311f2522c0aa9503201a40cc4aa9437018d073696984b9097e27140e698b30eb1073610d8153245905ee03f808108b2050c0bd81cd05ee0124b1c947f017d0bde03f80cb00d2171412c82612daa02140aa8208839b046408984af017e5f6ca41417b80fe032c2e280810c120734066937902f5073603f8ee7208505ee0a1807f00d2198403284eb0d624c5428791211f720edc821414384c240e40408459086e01fc13180690cc2019412c82612086050c7808fc120220bdcbdc81b1208d050e783819b13f24f0c7e387ab05ee1f04a439058818f18dc92a40c18e3e55b49b1811304ea4fb2040c0690cc201fc1318065018e05ec06080812cae2b44358814309da199c39c41438182098c91080690182020456886b1018e05ec77380c702f603040348081103a595c330807f04c601940e64081818e05ec03486610b8a46942ee807f04c6019412c826129460d3c76687bf057607ac9678081138a5a3c1f989390286073639c91772231050e4a98b128183031c0bd80690cc217148d285dd00fe098c12c826102860d3c76681eb259e02044e2968f01820ea4872417b80fe01a4330806525a6086c04081552ada5bacb32917726364ebc2084143839a09841318f2b00d2198403f80650d0617bc3f384ed2a5e050c0bd83871956255431a8637191e2ef43a0965124a10e1e13082631e5605ec034866100ca13b4a9786830bde23444e4874b12aa31020e6c26104c63cac034866100ca1a0c2f780c102861104879414396222b94aab89c8818f01a42e291a50bba109403f80cb04c6198403282610d0617bca9b93772b1a3c2427584e72dd655c406380c12a5e126c58840c7aa6e595c3e58ad10e72149c29286b130bd01fe034866100ca171412c82610bde0e8c06381432cf610948d294ed1ace07342ee8791063a1dbc9bb958d235e07ac0fd807f003e0e34ab898d3055e40141c3817921f5050e13080690cc209640a194a3074617bc1ff82b109b213940818f0f078d139626c83ff095e031c33080690bde139405f8d610d3b14a4bac44e584c20ffc0898459306113661ff811304c201a412c81432946116406386830bde1f2cc1887cb1e0a33444e48c4c87ff198406384c50b8a01a40a1806529aa0ae43a092510c1249020a1c0c7074601a433085ef2916050c501817daf964a420a1c0c700d21984a4584d907fe0e8c13085ef0562044c2578ac71e8a3c3c0be9571304a25bc0aa979f02851366063806918d10ffe06383a300d219842f7948b2f9650ca063c0690b8a196c330806504b209842f780c7063a13acbec98b312962b440e68459069360c40c941cd8cc201a437c4193897226ca063c26304b209841a494a30326031c22c84b9095603241ff80bf224e463c3e940c7832609842e280690cc209641a494a304c60194341967b084a359c78491af09ce0734060952f018d07369f3965683271714034866104b20d2403292d3043612fcb3d8425234a53b40408f092b020f2427381fb039a064cae644bf843600021ffc26300d2098476b86ed0d1d0d2603a80690b8a0d24a8980690b8a196c3308d670e6a4b4c25c86090b060f444e5801d28cd0d2603485c50cb60e8c131866100ca0964130834907920f2c1ff967b084a5fa426c82b10232044c084804f09ca08049ef827f07421c0c25f98e52cad136603485c504c21984b3d82590cb61094bf483a304c601946b293e704c6)))) (q (q (ReplayFast.packedGroup 6 0x28c08c811309da004c2268075022e0e8cbcf81cf214637d40ca851118d2005c28092d4802f03d41e982df076e0ac413d4015822613b4355832e802701d40a482db067e4ecc27385c909da1aac351840b001e004c00a832f014613043cb86f11abe1c0c35186eb0d060ea40f983e92cc2382c00b849f082a152c38f86f507aa5ba21f4c37102dd0ea6051957106ae5aecb9580a30aed0cfe5aa814885b7052408b800705b6139c8cf80a326ed0b6e0a480a3022e001c1ba93b306320c6c273886522320c920a4c2db0146052216dc07505b627fc08b81190562099c051892326ee0ea4273833e8753621c287919f0a221b340f989b6867f1cfc9c083a31a8a4104b6b8bd685b701d408b82b12b0e099c05182db09da013427491c10dfa1664c4393772a6e19ea16dc075022e044c158958704ce028c260849501ea454c16d80e31b0a5c3c3b187970c8e218a16dc2b700ea045c08982b104ce028c26084a52982621c952850709ce136c37e87910e46259c3b5938110ed038eb2f8e7b27e23e14ad140a381c60ea405182db022612cc08b9499067e463cb2f40e38972028c07184b32c32396a1d4c0a305b6038c25c84b3022e0ea43c6857508b10ea61f480bf05b60ac4259836908f20ea41dd83bd04224b4c66c447987d212cc07188130972408a1f4c0bf05b6038c158811309660adcad98269043a14ac5e483e9197108765e38cb719aa083c9a140a381c60ac408984b909662fd4212847924f23f7400c827f0146204cad940a389722fd421284b3043a11e47c380a300ea55ba23cc07505b6044c259811708f2449c8c798e288f301d416d80e3022e54bc25c8bf500ca109403a82db01c60ac408984b3022e5a0440988b90752638c1d196f104f911669019347243226f216dc4b901c60ac416d8bb7096631f431c80e1056e32143c080bf041e26d4b4f87f72b5e56c461d8237291237641d1968f0b9e59e2216c11330610b6e0718113096610b416d83fda2ba0e7e8c795b285b70ac425c839f158212cc58380e117ea0adca938b0f01c6045c16d84632ba2227c4cc42db89722fd41cf8b1106ca10b415881130966045ca4187bd05b6242c1fe439f885a044c89384b917ea0e7c08b84b30226109403280e3231e11f4b7395b312ce06cca9481552a8d0e7e2169573022e044c01d8bf50972038c25980f5224e60c48c796572a52259c0d9927905be0c741cf442d97ea038c1588113043a12e4259811700ea099c11b961907fa10b4b16952904964884276804d09d205fc0b29381259e05547a195d90ed232ba216c0f507ff43fc79590f31f1a40e42de802f04da148c2c643fd856e2c1c5878ac12a4e57921f9d0591ece123482442dba3ee05ecab94137ad061b1c03293a081c712e408b82b1022612cc09b800704c208749c993972a621d4416d831924c2346c21683d91c7e0cbc071815309da13ac9848f75268e11f48938dc6867f5e242458c991e7d0b6e00382db24c210b419f82552d410cfe00382db1a361efc14491191b6609fa16dc31b03aa251a09bc4b9022e001c1308113096603d45fa813705be0c6c18c82db272e252c0ea96190cce447c8218f3520f616f422595a085b7044c09b8117000e0c6418d8bf5097209842739573272e07543339119220e14ec79a413797ea12e408b8007022608742598375233e5a7433a813705b60424825833f05110ede73d95a312824fc40d1903c875302fc15b83690a3e330c66a8cb9041e1e041f395072e110e7ead193f11cf656d4c67858c821b043446242d582565fe41c281c70ade0e4416a438da9163d14563438798462b8a1b5c1771c550d2600d945285ef1b840bf836a853b0adc1dd8ba6841313a47f441cd86ca2ca20dfc6630f2106b62af82948327581c8208bac82d732ac2948b0e828757b42849774825f27bc81c411f91a6030617d82e31fc10206221892a80ff0714a794071854a23f2036d8a70b0a0d9c4204069823a0fda032c11f05be0984034866104b201b4a51817b0286020422c843700fe098c03294d502d613ac18f93f500e23cac4be8fe902ee43ec485907120de06c4a04407188b2098c16f8437019615cc26680c1103a04bc0bf8071210105ae08f82610b8a01a4330806d02f6020403f80cb00ca3c2428785110ea61d6c3b181f303d607ec0b58001098a37ec32184791c4a55141cf831e823f01a4330806d00fe0194a6a9267023e4c54287411f810201fc036806908b2098412c94a315a2098c79584eb09b6177c0bb80bf3042389484c40718066242c2e193ed052623ca036c17b0102116421b807f04c601a43308259032601b4a4588f9035a1ac40388ee72e6101c616f81430102116421b826300d2198403282590bde01c40bc817f24da133408f83151de101c60a1808108b210dc13180690cc2019412c82610bde3cac4be943700e208d426687d720e25ed487441ad80d205ec03681930102116403f826304b209847dc81ad2a063cac0bb8fe91b664af4b6a41ad886e44841db973080db02040c9817b0286116403f82630b8a01a4330825904c217bc03681ad316606fc06481cd071a02fa0e6d831045e2074c56949b07763e420dfc2df2d8e45941a441ad938a4c44a39406d80da07342c0808108b213c433a84ab032605ec03f826300d20984b3f81bf0822378c73991270359) (q (ReplayFast.packedGroup 6 0x28c05f8c09026a2d7c05c8529052214741158c04832709843384135b1b20ef460740eb8026087421680e3056e03ac051890f043a04d461a8ae311c20d745f486c71b960ac45d890410746163cb95413581d60ac407180a3121e03d41de92d7032503ae09a80a3056e03ac1b183b516862d1c96a82b1041503ae1b183c3043a038c05182b725ae2bbcc12894f0d8e372c59f829d1a4a4824ad888bb166e076cab8885f0b1e0f4c94c863b08c65d24953832f164a4384250849f01d50a7631b82b1159504d609a821d843a1b54009811701ea044c003817b05620954c288fa92cde568c70693f0845b09cc7e1422b81c61b1499e84db09fe4e941e9421d81c6045c003868306ea0d5c05182b7043a1a641de865d07c62094458880d0e5e1ca43958cfb0abe1c0c5cf8e3729150876051822d045634a410e8df6845b038c05182b71a0a30c41da986105622f62115c0a30a5234a41f6821da3d2032a104d42d039f0ee4c504185806a100a09ac0130859038e09a81cf0146038c134818512460c941dd9297104a1fc4bd99428830b0dcc0718185045a1a9424040e3830a038c3528373249e55f2071c0e30562044c0e780a32ae2045c15b82092b66040c40e83c70c6e0eecad84209800e0c6414440e3830a53c40718d8306dd038e08981350146130424a818529e2004c08b80f504124a041b6803b04ce038c43692a5129218b486c420991724dda09ac1cf014655c415b82090bde185c229813502260ac413095b30456391414483a3071904d6257918f0412114c30b85ef086e06140e782df0146087411581350026045c07a811304b201943de9483210a47dc8da424b802655ba115c0a32ae20adc3e58103103a5f3c409421d8562082413486170bde12bc0e7821d095e463c0c28013022e1ac400389d6843b028c15b8211017e087434e82c2841312bc0c280130146044c084811905620b1412a829d0412463c11589d72daa0f2c6be8d6d02da31a2115c4af231e004c0c281cf014624748938135842202fc5b28135247a0da44b8939e84130b1412a829d0562044c0c281cf0146082448e824b139a04d405181cf053a247425784370026045c07a93f12cde568c11594d920b108ae14482df236656d44a08e7b062208aa104c2c504aa0822162c185022e1ac446342c3abc2479c7ff429dad0a061209ac0bf2e522d9409a852925aa47a4267418582260a7405182b7058634140e78b9f05be55c4c26818519ca09dc41191e5058a09a4a2182da858b028c0e79571053a613416182b71a0a2e7c13b882b104214d467d882310322cfc08b82c518ea486c16dc2b117a90b16a0895472dea259a0c2c2771056208429a88250fe2215c3e680a3056e125466780bd0abe5d3494a81850922124c9e48705234d0b0e05181cf053a6134ab880a32b6241043a482b1178a2f645a7855f30cd0a760e7829d014655c416182c501460eec9cf89fd25264db42939699095e32ea162c1cf014655c414e82c3157614a45d483730d560ac45a890410a4e5c3495a42c3858608441de855905290b0e2ae83bf05290a760e7829d077a4b542ae855904210a7615b8ba7053a4a4c66b41cf839e045c1618319000d0b0e089956c839f073c161811702aa4882161c1cf010a044c10c8969058a0b6c15882c325a90b6e05182b7167e2d0c57e82b107622b2a162c3c924650b0e08981cf010a0adc1618b470a9e2ce40aa979e858708640e78085022625a4105c2172082131c56741cf839e082608995b2839f0ac4009859513ae045c05f81550d1d06f65aa837501da095482f4015864606f4b0594468027045c07a80750026113400a80072702073c87f8f2b21e644042dc81710b1a43e40188208839f004c03a8015022e001c9c086fd095e028c15b82b1039e626c0ff81030f960f1c070877f0fee08dc2b541cf81460adc634948b158e351482083a3076a0ef47dc80cb010a3f8c45495152491067e5aa86fc8197605c9c48cf481035e3caf094430a3a32c200bc0bf027e084200ac0150232042408984ed0026113404086a31bea021400b83cf20c6102406582b11afa56ca065c119021208040518117261216cc61440178102044c00b4081802a004c22680750146045c04083a30b521ac498a94f9076a3ee2040c015022e004c2768113019605240519571010105261058ff0819713b4009844d00ea045c0658d710196004c00a9315014612bcab8819f089a01d41ab84af0146045c15b85a929f2522cae382c28197028c0099571002a020604086a306320d5c2268375056239140e74081802a1ccc39a80a32ae2004c2268075022e0adc158856b2b0e17a435883d113fe102427393a50102391456390412915020608c8113002611342578ad1136e504c0e7838b31a9005608984ed0026113425780750146045c00a957101960e8c1ec82df063205240cf936d20b244d48a480811e85067e15b8b3f2b922c920a4c11701ea48841ff40cb814600542768013089a01d408b80cb1ae26134773972b0a521aaca6440cb89da004c08984e708120d5c06580a3002a55c42e4844d095e01d408b82b104aa0524355830f039e3adc8c098a5033e0b120e7c0a313c90526b958ff102921bd49d281cf041705dc49341cfa6da082a0a4d11522163cc44839078802b044c00a801789da075200ac01509ce) (ReplayFast.packedGroup 6 0x5a4aa2805a84870a4c12583572cae041421281f52a5a0914140803526be016c0fd973a83eb595c1228357020a0ac47e4829304560064a828279279a24ea082d657048a0d5c13383572cae041412182450526092c14e952d00b65a3c14081f4853b0ac49624243848a0b24158826708720114992840f13121d8c9af92c505010416b2b8357048a0ac47e482930496168c2cd810504ce01bc21c93ff1cfa54b41a6840f06220c54aee8c0d07b654ac31297670dbe06f453541058526092ca96805b020a1c4c1bd41f586ae595c0fa805b020a1ac4a5e41f5848a0b241588267265a0114c588dca806b0d5cb2b829304f206447e48245084a098c032828106420c9c6dc82cb0b6e171c144803500921d6c5914105acae09141ab805b2d1e0a4c13c82b11f9208acbb3810504862c445078b0f15ee084c9d487090dbe596a082c22b126e0d5cb2b968f04863fc40ba81052a56192cbf795dd050248c42d18f350bc210ca082c8f721d5016e1ab9657048a0a4c13c82b1020a07d41339485008e372c0b4805b0ec60b1c9af87a305010a565078b0f11ee2c1a0fac2450526064421285c72fd23e941654105852609e414a829303220d5cb2b824529ca0ac4133810b053a0b1c18982c3020a632ca538542820b1d8c9af81f50e860412161d231224e522214ec245069e0d3486f876303e607ec35986b10e864d7caf197e8852b0d5cb2b822b084a019419182c70502494419182c7052a07ac10d810526490a561588295264a1d4c3ad876326be07d44d0943d2cf90a560f981fb13261d543ae829484f30d5cb2b952929ca0ac47e482450456006496282790ec61d543ae864b2a92150c99285b703e6099c15280650b8e00d414ad4f1134259f201ad65706520d5c834959f246a5bfc01a824320ee08f457987e484f3595c12283570562004416498c91f920d5c96280190456384c04e84c284974664b2b83571f924dca121c3a32d1e5972115c22b26ee0adc87582132912595c159919906520d5c258952b0c72035433082b70c9e02dc97887b123ca216491b829b258e08dc02c85d9048609a48ba88a704ce4f048aa8e092b4508aea44822b096254b4a69965706ae3f248cc82b721d60354109952902da1b44125877723ea27cc1d1854d267a29fc651424b856e02dc875422bacae0d5c811421d954e329c6318a6b177a2dec9a580d50e7508661de92d68417157c7d74209803a4ddc9628fcd0a2d08162e985d520fd07f605a806c837b084c4e3928d237506ce06a80d71771067e62f926f176905ee1649633265504d652988130f961e0c8b841178b7a5c82089ca5506ba287a076cebb24b503ae33e81fd1fd20c04175901e81c724c47f440a38b8256b2009c2bd06b20e941bf93be800f028c0cf813502f6004c0718c09056e3c14b45882323ca03b408b8007017e03ac39f8113042204fc7f497d92b6609a4a1484af05625782089c0e3026a05ec051801318120adc782819f2d16208c40c80ed022e001c07583cd022631b4ad98269246259dcb234013856e04d4051817b1e0a067cb45882323ca03b408b80e3000e02fc07580130a525d5c25784f90e7e32e4bec95b304d2510c115419f81da03ac08b924f000e4e8a09ac0ed01d6038c04281350f0a18f20bdc0ed0026045c0898007306103b607586a302f6067c15b80a3026a3c14b458829116e208c40c882b10be03b425780eb01c6004c08b8c692d920ed40d98cd1196a26742f78461081a4b1c1588bc483671ab405f85291972273c4d586350bde1184a4f840d2cda03349638497093a2f2423181e120ce18b413482752ab231c4b4a837d057a31420cfc0a3056e35820bdc135056e067c0d98d2902f6156c5d28529156d06ce15b813501d6038c00980a3167e340c2918cf1022606f4c18419f826a03b425780a3033e06ccae3986105622f2a0d9c19f026a03b425780e301460adc1da890f0409067e09a80ed095e03ac0718d290496156c0bd819f074660b45a9417b826a092c07684af01d6038c0098117043247ac089817b03a660c4a66873505ae0dd20cfc2172b922abc2948b8e826b03ac07180a3010a6094b40806d026a4a4a076c0ed0146130407580e3002650a47c783b5033e4594216419f8d361ab4aa78d2f26ee54dc368849f09120fe2076c0e306ea03ac07680a304aa417c9bb4135877601b208cc5952b6504262ad80bd1f5d03ae08480eb01c604d41b18c0f021203ac07180a31e0604d41de80e302120d8ca81811906ae03ac96a85270a3a37640718617180e0b9c602413581d602fa08cc0e3014604240758f030146038c07581092e564b5405f836316bd042607181092e560f640519571026a03ac15b80bf042204fc7f8811901461bd40718db307b206cc1588bee82334e7c10e8cd28213044c071832f01d6028c0848209275a0f4c9d284eb09b64254bc68c6916aa5c32084c11301c60cbc0a98109023225d407580bf0026028c08b82b719ae334c4e985290a4e147466c8c89198a12bc3628cbb269226ac00c81950bde27ac868949f033e05b41e99543245609e4b584209814603ac782820b056e082410ecd29052a333a104c0a301d63c1405f820b026a045c15b921530c256c40be82090e9217bc7218683043a08ae1588bc8843b001c37e420b8232044c07183a3246655da09ac0eb01c6))) (q (ReplayFast.packedGroup 6 0xa5c96b8a67308e2eea14bc3bd19065a5c2a7978d190257f417384e11c6e1a9c12a841b0e31067e9ce801581ea083c13b882b0f6e0ef415b819f002a29ac05b92d7132a329c2588c8e802b005407a96f30a5230fc35d819f041e09dc2948825077a03d411593870fe2209c40888230ef21c9415b84c114ce327461f8523016e4e0c64a828f046e38dc13487032fde134c1f2829711d1067e16d80f4802b083c07a82d70456067c18a82df06da0054384866104ee208c1de87792cb63cac87f85b9207250ac3ec917b0bfe17ec36b84d6862b1c2413b882b0f6e0ef418a965a85b75bcca14419f81ea083c16b822b04ee208c8f2882b0f6e0ef416d965b07ca067c175836d062b0acc18a419f84560ef411b824504aa439418a83c918ba067c2ac84b118c10c5615b8725062a1a24c0a9690862b431451f90d517550b6e16b82da85d7198402f826685b71c0c07a82b72de64ddc36888be85af59cc07a419180ca480a082d345079a0aac39f40f581ea001c202810528c62c3a07ac105194a03d464f8cad0a9e5f220b5c00709910416642816b2a4e03d464f81050b3e2de2082cc85161e083c07a8c9f25a632b40b58105270d05ae9ce8b0f02d60b5c656416b93765c5493f97ec81eb05ac65687152e2a03d458788670322325a0b5c0f510ce325c0b582d7161d06462918caa82d74e746558523161d03d607a816b077a32b20b5c0f50746329438a889902d503d60c88ca501ea0b6c65682eb16f24a4c64242eba512101425a42db994a4b5c64242d796f2083c3bc8725222e0f9c415800714d2233464242cb832e1d0a163c06504cd0b161458fa08563057c35e84d30cd60cd214ec05b2a51056e8bb911e801300242d34147a5322fbcb6e92e8826b05dc05f412d842605f2094c1771fe1045e08b805f086e193c330808302521b543c584ad281a486406182b32ce65b0c22d8ba307fa43b487f90730bed04a608b805f095a04a401382b700de02fc159812d0a521e0c53c8bcd273504b6668815b14e904a602f845b095a0adc1fe8f213041045e00a8027056e021450182b304ae045cb40955f15a2609455e80b7294603543bb80ca822f0054330866304ae0acc02f845b095a115404286fd018659cc094885d025a0084aa18135006e0b0c8c79001290640740bc8116826b13ac3059127075e1d34144412d810e0adc00e80831852069c044811b026a04b4a634135aae600dc161918f2002520c80e817927a100febde95b2802b198414e805f056e007412b94a3028e009c0378087002a021452987cb0f06115440981350a9a20dca54918115d9005602f8087086e0b7c15b864f002a4b2c790909903963fa422a845b21e66084876803f1b9a487481b401582aa0accad9859521fe095c02f843705be193c00a845121da45746e686212019005615995b304ae0a74a51801521fe41cc02f84370c9e37d4831983123b243b214ec05f08b6009c0a38c69056e009c0a388f9016e095c02f829d086e0b7c7ad80850566032c5638779077a47d214ec2b711f2010c63492cb1b8219044508ac7308e032a0a3c661185d045e01e81171aba04748458557028e0cac2c48e02822f193c83690d30baa1b9408b415baad2277a02fc027056e4b14330805f02b6011421c932d1cfa01849bb95372ace14443ad84e909d646c414e96d521e242dc132429d856e08ac568805102aa3c8a0adc05f056e0acc12b802700de056c14e82b107460f1c52987cb0a72433214ec29d056e056c085805f05664b140138f8f2b6609ec302977b131e5214162429d856e056c085805f04ae009c14e8843058b60c4a14429d85be0ac4568415b80be0adc12b94a1004e056c14e82df060a550c158d4a326ed0a7602f82b70566095c013806f1f1e0a7411593772946570c1e38a530f96433429385250f6a2d244149204853b0adc96291ab2da9056e02f8027063e03ac7c7405f8cc200b602f80270186130412b802d02b60b0cad9415b804e030c15996731ef20e6c2ca915d185e6062013c4b709620adc013807528c2166c8d685c90dfa4f0496296e52b660b8411540278f1e49a40134015802a0c9a013c2b1058a1984159825702b6009c15b84b727820a7425892c52dca09ec2d1859b24465274a2c8f2305960b1c1c288a3069a068421c8322858f0a7415b84b72782527416382cb85164d62163c2b7293a3c8c32d98b285630b1433082b302b6009c15b84b7278212c43c796730dfe3de437e961505625274a2c828b1d2e4d62162c661096e0a7411596730dfa1c7411542b184364b1479794a12a162d344cf4027853a12dc3c78027045659cc37f86fd2ed21aa45ee4027896e0adc9e0802682b70adc25b866105624b140ad42c3acde568c4618fa882b71bf4b3982b70f1e12dc258918f278211fc93494a102b6520414483d72d0a0f42158c2b7096e0b0c258918f27820a74c72822a853b12dc258878f056e01bc33082b327820a748788061056210c2161d2c50d150ac6b6a94e12b650a7615b839f22ba298463e8bb72b662214134856284f30c6c4ae410d821a48fc0e2826684970c4ca2942438b92196a0fac52b279d06460038a68820b08aca9d405b800e00d411582b8806b0414b2b82450526092c1ab952d032200d4121805b0ec654320c8d657048a0d5c0fa8293049654b40c882c72d1e) (q (ReplayFast.packedGroup 6 0x171e003955c8b8b0074a5a45c1800e5dba2dac01d1b3116ce00388f88b63007473245af800e28f22d4c01d1235169e00e896a8b3b001c941432d803a0cb22c9c01d285d163e00389588b1b00749154589803a47ea2c2c0071405160600e91808703001c1c04577803a45aa2bac01d185115ce00386508adf00748a3456b800e557a2b4c00714a5158e00e8d2e8abf0074848455d803a419a066c01d0199155e00e8fd081e7001c079421f800e087a2a5c007143514ee00389148a73001c4884535800e292a28fc007147d14660038a448a2f001c504402b803a00aa284c00714b914060038a5a89ff001c52f44f7800e2832272c01d0b6913660038a3489af001c51044c9800e28ea263c007146513160038a368987001c54244bf800e2a0a25cc007150112ce0038a12895f001c50f449d800e2a6224dc00714d9125e0038a0e891b001c5264481800e298a23ec00714cd11e60038a8888b3001c54b4451800e29ba21cc00714e910b60038a788837001c52143ff800e291a1fec00714a10fe60038a7087d3001c54343e5800e29aa1efc007140d0f560038a38878f001c52043bf800e288a1dbc00714310ec60038a14875f001c50543a9800e28721cfc00714a90e6e0038aa0871b001c502438b800e28b21bfc00714550df60038a2486f7001c54f436f800e28a21b4c007145d0cfe00384c28667001c2624331800e2a6a197c00715190c960038a7a862b001c54a42e7800e2a3a16dc007142d0b5e0038a928573001c539401d800e007215bd72b1e690a5e1f8824c84f30c6468d426586c661520afc15f0b6106460c88d16825f0c3c8ce40c191a60304097422ba23e014c883907b0082230c12f90e4843b001c93196fe83bb001c7c441b3800e0ae208cc01501e903be1de91fe8193440417890b0818b0cc483040a7814e5d4438a897f23a61c5c39f87870ace0adc00e86610566312406482ab018a097c12a827901de17240ee8f6a81df198432795732b3e5bfc83496e91e3e19e488f90071fea484408e90d2818b0adc05380c912fe5d4438b82b31892021484c40a78f0e0adc33082b3018603bcbfa80c91b820ecc1e7811727ba099c05384f7018a1ccc2e485e90d365822062c787249e337c062938105ca0a42053c0ef0cc20adc064811704ce4b4c08c91b10b96252405384ad002a021448c40a7814e130208cc0ef0cc2030c15b80c9022e099c96988f10f0e0acc2b48733174617a48d49377095a14646358d4a81df03bc39987870cc20adc064825f25a604640d9819f268e00520d9c661014e178c0e181c909823564005849f2305067e12f861482330acc15b80c907664f7412a80ef0e66198400e804b09ee172484f869b03ba5824244971d0d9e3b7a077c6610f0e0adc00e8cdf2fea032412a92d3039203bc1998097033a101c8e34097812e465c26084f30b3257b4a1340ef856e19848d880c90e224b4c6e097f50e2a00743c385cb20ca471c0ce84c130c64c82016c25f022d009610d81992889005615980152de600b415b8119005a00945de8bbb0a522b02012c2b7005a08ac01283a3020e20ac3db90d5016e50a200ac015004a0e8c016822b056e0f641e890e70f0e03bca69883f1a521dcc00d895b310a4d92077c3d907a21c5c15b90e7005a08ac1d181071056217c258821d14d628c45128a6114c61df42cf92ef14ca118c4b94025802a0094ae583df07660ed45f54025802a00b411586610c9e447c077909904be0954b7f9069004a061e2de904281df0adc016822b020e20943f880ef015207da083d73d07c2084c53540ef8512005433080ef07be447c0c381072085061e00a83df005a08ac87240ef802a00b411581872dba5d44ae590e5030e09f43308015005a572c68d911f228203ba0c3c015005a08ac1d995cb21ca410c33095cb223e041e2de80ef8cc2447c016864f04be095479a907b004b5064a38401581de1c94016822b056e193c1de81070962099400a802525ae2c32083c10701dd04665358a670a52283a083c02d04561de41de83e310464794415885f0e4a0adc159810703664c4c08c410794c2298c51892ef22d2564c2318a652532295a077c02d04560adc07784b10566041c0cf90e7043a29845358a63146228943be80e10776385c2cf882314ca061c4b083cb14ad087610981b327d203fc3be87b516f620a4ac4419f81de041c159802d056e4ad45368caf16fa2efc0599836820f0acc258802d04560adc9698a6d195e32240d9877d016e4fa2077c1070eb6067c07783cf2629067e016822b056e60ec1324107805a08ac15b810704ca0acc01694d304560adc0cf8b7714ce02cc41f419f842e1e1c159802d056e197c380876f043a1c542949350820f2284077c02d014b32bc3ab8b12805b1984077819f005a0d5c1b980a5056e280c13295cb056e0f84083882b0f6e0b5a083c783056e0a5c34c810714d90a5e3c584c10c9e26ec14b8c8885af299cc098c8281df029459780ee82330adc3278c89004a4f8400a90e6805b259435186ab005a03be15b939d0b3900b634b86a70aca1e2c33086ab01860acc260802d04ce59cc90c859328362f7407781190951067e159819f056e0acc5188213138e0ef441587b7176e02dc96b8995177612c45dc419f814a2efa00ac0f50cc20ef415b89bb002a1e2c159819f0982) (ReplayFast.packedGroup 6 0xc2c7bb42f385e6497a1afc66310690cee1c8833b055d0d6e22587bc866b097c02f432f9d9e3eba184c21b133d0b3631a8480857b105c2c6426b859a0844059842c836f321c05b83e4829f053c209418f817a17720c1c4c505ce4d6c28041618b5e0d8c3a3401d8c920072009c3b704f6004c0c1818f0f1605840db847c82c30edc009827b0306063cb70847902c2184425684b90f161464198858526d2209c411881123ca1bdcbbe97a10d6e0ff415983352776131415d8501288609a470a418f866214641e1849d0d12448c1e9818f06ea03141c2835e836f1984afe852108f1060e13d833100261c2c1ec81b72b66146413d833100261c2c08b945303060f4cc0d82a112b611a20dbc51904f60cc4009870b2fb203667f487a12201004e13d83b7065e004c032837b05664264b6a83a127ba036468d40138566161426281b704f60cc428c80d906e214041fe826b0025036613d83b7057a0cbc341858504f60cc428c83c305660dc406c839e857b09ec1db832f0a320cc41e190e4836f09ec1db832f0d06146419883c31a3606dc15e81d5061214641db9369104a22c41598e7f0872504439582e6861309ec2c286830662140438480ee857b13ac0a9849d0a4611e48cf87e706b60e640cb852b073a11f43ad87390a2602648b041b79a3612741db832f066214641bf83c5036e36cc46b974e84f7116428c83b50b0a0f8441388110766140413d83b70a320aac3518309093a148c23c91a907fa0af4a5c427b8766140428c83b50b0a0f84411881923621c54173935d04f511663c3863d08be0b9c38a845888bf1e1c31e837f0d4612743be859f0871116639e83d100360acc4ad43a1a1325b54446826686f7045c2b0432f8a320d8c19783310a324da4413881107a60f642c283c30d060dec24e83750a460d7c23c83891c6e0e7e17387072cb50dee1b883fd06f60aec33b96cf25e611e2197c32f08b21464198868307b201949b48e43022e208c381870723ca0b9cbca84e73036414411b847d095a12e4937827b856613120dbc519066206dc29182e7291e11e2126c24d04f50c261ab83b70a321a0c2c283b507c2209c40586a3093a0dd4291825508f2417c15d82ab061204fc1bf437b8d060dd437586f106f61a54350846d091215940d9437b8b0a14641da83b706c60cc41ec83d3032e47fc381870707420b9c11681478b2a051a1afc3b7093a0954291905f08f10cbe198851907461a0c1db83632fa90ac67a3845b292908ee159941a8337107c25d40df8eae12bc1cd852b0936037c25b837a81bf12bc1cd839f03360d7c1d1823b0c3a209c430852b0a460cbc4338315093612ac261881110461df445e86bb0c6a1354158870d0cb20cbc4338315093612ac261853b0a7217542f987bb108a037c192435f87360e8c416861d095d066e1af839a82a3159c36d41438336194c0a8413185d23f6a07acecf0262041496980f5031e06cc12a8d2b03860714199866b2bba5f9c676841f083a166c22f41319d9e07140a1813109f1143e9a6879c8263050c07a82610b96097c76781c906321dc413080f504be050c230818f03663b3c0e281c9066619ac078841d261a270495481308287063c0d982551d9e012c3648e310cca19ac3aa86a881eb063c0d98d2b1d9e070c0e2833f0cd603c44e097e71c9603d424f8549028613c207ac18f067e19acbf3826904c2097c1d180a906ae4d1c07a828f0fe620a4a19418f831e030c053826104be3b3c0e296f30c2a00542609347094e392c27c831924c257b4278418f8cbe3b3c0e281c90d925bcc0c793b3012d063e69587772d521d6cbf38663014e0954130819d2f4a063c203874c831f12b40ce87770eb63b3cb79804b014e0954130825f038a069c1d180a906ae0b7c18c836d0c8e143c26d818f19c611a20c7c4370c9e452480287c9228217ec45687c3031e05123bbcecf0096247cbf3865f0cc6029c69581c50ede258c1a183190c8e142c279477180024e7448147698136377468d91dc8ecf13dc93b8afa8ebf63a47a3401d803a30ca003c0073181041e0038106820b001c0824645800e19123acc007244d044e00381128413001c104410d800e043214ac00705291d5e00389b88e8f001c476473b800e1d6239cc01d2691039600e80e48bb700742ed4405800e1012365c0070d95022e003808a8e47001c3fd435b800e0d6a166c0070599117e00e845e8a8300742a041a1800e0682211c00708451c7e00e887a8e3b001c3fe4719800e4fb235ac0070d691c3e00388048ac3001c2b04705800e39f2236c01d08d9042e003810a8df3007440342ab800e0aaa376c0071e451ba6003937e8db700747b546d7803a471a367c00727151b3600e88de8d7b001cc4546ab800e3592057c007015d1aa600389a08d4b0074b06469f800e41122bec0070af91a7600e90da8d33001c998468f800e4baa345c00726a519f600e9104848f001c123467b800e432a08ac007022919e600393388ceb001c6d8423b800e08ea335c007318d199e00e90648ca3001cb7d4647800e3b7a321c0070e8d190600e90e088d3001c2344499803a126231dc01d2fd118de00e98b4855b001c1564621800e608a2d0c0070b41182e00e95f08bef0074b5345e9803a3b0a2f0c01d2a89177e00390e68bbb001cc2745cf803a59b22e5c00711e1))))) (q (q (q (ReplayFast.packedGroup 6 0x6a4902934b239a079c1d186ee8357131c1ea81ab080a132210ec451097e06ac20284c283fb15e432181fd269608740d484510ab60dba10ec4c70ab6135a0fec3a307762a441c541a99056208c42f91e5258e46dc937419f9d9e082a0aed15309d23d820a0c00b0cc212dc01380153036110c6ff80f52dfd025e31c92c7213a0a6a028c097095a005425881a900a205740618d070a562d0a028c19f095a00540538141096202dc028419f8352067c04b84b106620dfc04288a104f506a625680150352149c29281fd080a0ea20fec097095d079e05380c3073506a60a084ad002a002c19a80b7089606a20e6c2c51ebd06a63c1821701fa1ed441483e7088a0e8c79d821d124d067e0d38ecf02bb050425680150cc20acc0058335089637fc2ca84e4828b09a46ff4141895a12c400a8097017e149c669840522a1025e256801509620acc04b8585017e09dc41587b70a4e10e40d48bc4812f12b400a800b089612b419a80150cc219c404b80b701fa1ed441489c6812f12b419a872509620acc32f814108d2190c1de81471e6a4fc40e481cb2766025c36441418cc212b400a83352f1104d62258f06816b3c5c07a93f0800f3b3c25b84ad07460f641e88717056646c4351801b12b6001c3b583a3095a12dc1ec82b307a21c5c8d886a30036256c00381451d9e463c09a845b224d001e26780b5000e156c2a685291565001ec12827b000e050205ac0bf2d02163c29480b4826b04d41ec414584224e7c21c85dd19a255440a0d56904b904d6330812108c20acca70835f0f3e0acca70983b026902d641587b7016904d622d8787056653841af860504d212dc25683a3043e019cc0d83750da231a415984b7158e16cc05b88fe80cf0ab403386731745048625684b70566538430286bd06be380410f820082371b741ed411799a610e423395e081f70f6415b402784be009a07cc265039a6152048d7f9070a0c4404283d2805f036c015400b81f20244005819f005d03e6048802f0016067422d859a8123002c12f811701f619841599573007616fc8968fb30cc241740178437080220ec3d7883107d6198400586130c4a0954256943b231e0d5c111913f21163d1c048947b00aa240407c879301ee0f840ae86630cbe20ac0f3837b0242434a08bc6611f66198401784ad2876463c89f80910cc2002c12f8f4704aa422c02a802f095a50ec8c7913f07de4174019822305661894a708437096e198c32f837b21a601a480384ed062e453c39b9149028e0bc405c406982ee01a207dc02f095a1984a1d918f09a902d621c8bc50bba435202fc4c728861142017c00b04be193c08c86611e8e00bc05a805f017e01cc0bb852b0a42401c21683f909da58fa02fc661005e3d1c3278119001602d432f866300be44fc07d8fb3018650a207dcf4720ba00cc12a908b00aa024409a900709d24514bc4822921a60c3409580fb313102d6330806b8c9e19c408c402f8cc23d1c3278119005e19c432781190cc2017e22080ab227100be3308f470c9e0464005867100be00bc96f84d5038a590a02fd3b309a900be0bb866120ba453c05183071d364e9c3ee87c3028a069c05a96431f65002e005864f005e046402f981b0cc243fc7a38fb30ce211049d991972272453c37e938120ba166403584332c32129c11d82fd05223b3c0b681551c960c9a005c64f005e046402f981b001619840548f47088244e443684d480af07f42b5402f801619841588fb3005e02dc02f90ff1e8e05fc05e838c805f045c1588437068e069c3308fb300be43fc7a39139005e015c0bf96af0f5641743e08df1229e13b480382fb028238acad186250236244c8694347889a045a158c19d0b3d045e1a3861500bf002c330806f022e3b3c02f84ad0562463cad1434780161984bc5400b8cc2002c05f8117004e3b3c0378347072e17745b28f8a872f08442948783255a10b21a3c00b068e005433081171d9e5c3474b8624868f10dc02f400b868e10dcc0d82390cc2002c2589619268d002e1a3843709821984159834704724d1c25880bf086e606c11c823b00d617ac21984a70da205b41af83970b7e194400589b10a6242640ba8f468b7f1894a7095a2872f087c7678201072e462a1a3c5bf303608e433082b321fe197c3318661225a41745fb8dcd223e0b7c17182fb2b46401ca7090d302560d7c1a38e868b7f005411c86148b5f11849a381188b3f3b3c08b86610c9e167c3af81188b3f19847678117086e3b3c0d3846120ba44e487f8f4700ae05fc6f8914f09da401c17d86808b37198407a911f08c25f9c82e8285215100dead980370585159629881792131158636e880c8a934e7425585490e9218d498983bd04264ea465c86dd2cb5152669288bd105a271a246c35d091a23dc61e453b8dda15a49db8102807343b4795826321fe095c83a85d51086116c276938120725c5c7c680390bf243cc21f8dd305be1b2cb6a4539a266122c89a452f88961396774866d2f1113567d99149091644fa1adc35b29290b4e27282d30c750e3e35184f900ea0e3a25dc0b70bb911f6347875888f3010c8e78e0f2b6d11b62df86908267006c099445f8dba14ba1ccc7510731116648f8ece882f192c4e8441388ba3d221e2c74f064d079637581e48743198438e439f8b72313a1cec2450d990e663ae860286f7) (q (ReplayFast.packedGroup 6 0x4fa2009c0270006084c028800b0cc201ac00a961930360d5c009809707460f8441587b7089653446ff409788965bfa009c05100d6586415986630cc2004c4d8810d2fce0d7cb0e89bc8027014415986bd004e01acb0c981b002a004c331800b00fa5384b49835f137a10c40f585070d8a006413f809704f213ca04bc31711e901f6225892680d7009c0098051056612dc0ce844d00d6165403e981b012e449c2f3835704d2045c69481470dea137420a8c690a0e1b444bd4097804e0acc028806b00fa606c1ab859504d20674226803b096e10dc00980030cbe198c005835f29c22774b6e8019238602ec08b8d290dea13748b081d526ea025a05dc64f016e520c97b8f57076a14ca04bc027124e1984ab9840d00060144159800b0c9e10d42e685fb115a20e40c280b5022e02fcbc7851d01aa025c65840b5a9060b1497b407d8ec203b41c9835e80d70674013844d007610dc02882b30016193c14493f12cde387c062806b06ae606c3b0941b24b603b41af958307124f52035c28907461984ab980030426002c32795b307c20954415807d1f521edc05b90d528f1009e22a83348027029c3308013089a00546ff844d00a20acc33195110e2e10c400780190f4609fa009c66100d60acc0288013004e1d84053803b086e01f498a80b50766048205ac2b300a25c1c13e97390ec2606c09083cf080a0dd203ec00b0c9e59bcb5f8fa8804f029c39282b30cbe002c46a870104fa0a24b37848901ba0312009c0a700060144159865f0cc6198432780b7002604642268027299a0d7a013c64f0cc2198c32f82b300a2000c05b8013023212dc3b0981b06ae009c05b97ed00be4fa412e878318ee1ecc5eb405f81ae03545e695690a522b12013c64f02320eccba180072629004e05384371bfe24b4a8887010e2e10c4927800f2d65000e02882b30cbe198c3308003002612dc01380151d9e37fc2ca805f00fa02d4b0c951130361c0438b89bd08621b14368800f06b60dd4b598976816b004c050c027096e0054005844b260901f63308013004e12dc00a80031d9e37fc13480510566002c263845101c202d202fc013096e005401380510cc2017cc0d961900fa08e49a3407d802612dc028802700be606cb0c8661002a000c767949900be01f4001859d0cc2004c01384b7002a3b3c6ff826900a20acc005864f017602f41b784d706d20384a2192b7012e1fe424581350ba622c41cf872e80fb004c25b8051004e606cb0c801500163cac22190f280bf000c2ce83570b1e19840098027096e00540018ecf1bfe09a402882b31056208c412885f23ca1fc4089805f07b20db41b980df2dde0dbca2184d68027000c03e8051056612e4262837f01c20284a21826902820cc4763882b10be060c1ab825f0026044c1b696f5076e0ff40af82e6830701f402884b905661314001837f02820cc4763882b0f9a0284a21826907763b3c321818f076e56cc0bc81ba828301f402884b90566131400180a124de08dca2182692b26140405382890796004c003835705d502861bf83bb2ae247944118ec707ce0f84198877d06ae638424e400380fa0144159800307664b4c28084b9098a0e9cae9959308c61fe4973881b0305000e01682b30142000c415882310be47940d581e702820c94264916925de564c18a846318de13fa0f3c1ab005a0284001882b10be044c41191e500fa0acc262959324de140411b83c930360d5c0094141835600b405080031056217c089882323ca0acc33084b7043600540f3934702821f44c048dff04d21654a709443255213620a0c0510566131c02f8239258e09a412a814083cf005402882b30cc61984b0c9693303603d46ff41ab80fa014433192690971044e050807d00a2002c3278f350356079c96381130971079e00580a11e6a01f415984c5022712dc22580148007014403e823b05660874016865f0cc619840fe8003066212dc00a84af041e18741f081e70736044cb5b8dfe800700b43bc827707c6083c1ab981b046e49bcae887ff10be161425b8003002a1194b8482db10ce0ec211dc4c304ee083c259421d899209dc10783de83fb193c0058f3503560384963809710c209a4400828924de08dcc0d835707c65cf43bc81e6835752bc82140a180fa0144159800b077a0cc426184c9096e038400a80a1016b10fc04b40a1850a04d203ec051056601f4447889b23ca20b4902934b239a0e8c1dd8357014200b4c0d8237010a130c93784c881430da41b784d7014e028203ec1fd00fa0e3410b87830afe01f42bc80510982190c15986630ab6154415c85731daa001cba8407d83fa0144259857900a2130421b802d03fa0acc005864f0356146c2ff88ad0f5a01f41ef80b5240a08749a540b5904647949379443046e09a4c0d80b51e0d06ae2bc8051098210dc01681fd042e1e0c2bf82b30cbe198c00586610c9e0f7c31c81ab108e1e543d788a700fa17fc36c86e5239a3cac415882304aa217c8f284d3258e4bbca2187030a6e38242318269255218b42db84690bd20fa20d5c2b303fa15e402884c107be10dc00581ab035208a637291cc835715e402884c1086e00b40fe82170566002c32785ff035622b40d487ad240a4d2c03e821d83ce0e8c49341fd842e1e0c2bf80510566002c32785290a4e14742ff88a70f2a07f4016821d0356) (ReplayFast.packedGroup 6 0x2df4056837505be1e6c644413b89362df405981190f0202b404c8ca906e20db46578c010a4604fc5248c9b0312219c65140e782321e0405680991952126c10d819702ce039c6228371195e148c64d816d0402033c441871e81cf026465480ad0652086c9ce834b06e902b6056849b01ce2df495a80b31d9e3e02073c49b023225e441488b70f02039c9c28c9081cf02646548167043602b424d811912f220ac3db80f1191202dc7c680fd0b9605dc1418fe8815b126c08c897910561edc64480b71f1a03f4bf08252814b02b406893e881332c4c08c877f0936026409d81f9014a039c5df9833307d02962bc82cf0232126c04c80a529ce60cc158936a82770264589813b0149026624d82b1014a02641b995cb0232126c589829b239a20ac3db81f9104647941568c452d3e2efc41287f10af21a2c9c880cf1922192c0b981f7055d05ce12a80998232126c10a8b130536473441587b7014a07e441191e5055a3114b4f8bbf0f9a209c408817302ee01bc2bc8fe901ca0acc3459391019e078464881b5013208dc19b874b2b5d02661578429013106d65be92b5036902660aa86412b960264a6d83d31f010ace24d82b1816e3222156c49b02320dc4a518fc9046e580c5df429b82fe2c4a073c49b0232528c7e4823701ce2efa052c579014906062bc80b4827707e408c877f093608341ab8d29239a4dac9cd88270152078c3e38181027606bc5be8df510b6328c2a68c88818f18d40634003800614ea0eec00303b90a66001847c852b000cbf2428780060a52045c00301150a16001872284ff000c43e427d800621fa13dc0030cb909e6001842284cb000c35a425d80061ba2123c0030d9d08ee001869e8473000c2be422580061a3a10ec003048d07f6001867a83cf000c33a41bd800619aa0ddc003096906ce00186208357000c2d041a980065e5a0cec003183d040e0018102831f000c766418780062f920c2c0032b29060e0018c5482e3000ca45416b800619320b3c0030365057e001854a82bb000c5ad414780062bfa0a0c003182d04be0018b268243000c5a2411780062cfa089c00307fd04360018ade8203000c61640f780062cc2076c00315e103860018ab681bf000c61a40dd800633da06ac0031671030e001833e8177000c19940b5800605aa058c00319a9029e0018c0a8143000c5a3408d8006309a040c0031c4a19acadf867480d70154bbc406984364c02033c5570699017e17490d680a31c24138403d807a1b942c840318da62364830402d82ce421a013d61107a100561768f348027413c03b905480170a8c7384007889600e2001c0130142019c01384370026000c10980510566002c330864f000e01bc2d7802d002a095401882891f5239ec1d1805507c220ac41187b723ca017c36a85ff114e22b43ca91750f5a233cb3489252ef2510c86a8941050e13a482a405f8006084c016806700620a241d183e110561edc1598051000e005412a80130cc20a24037821300be03fc05b80bf18d205dc7228941249a0dd2018c2b300a2000c0138067000e01bc016801504aa193c00986610b5e10dc00580a701863b3c36480f5038a02348348531044a01540bb80312ef248e43d5858b0b6e45040c387c100d204bc86783b5290d0056ad980a90186017c87d80150af64fa2016c64f00261984003806f0b5e019c00180510566002c1ab86e502fe08e405b802d1cf64554473817100660572016c0a701862f349898b48800f019c009800300a20acc00586610c9e01ac1ab86e5000e16bcb7f93f104720e8c05480a701862f3495d93130f06341a003c027086e193c00585ff11562294453879500d60d5c03380130006198422d802d04ae3b3c01b82891f5239ec0038059119e0b7c18e81bd0d1a1172035c06700d6097c0168ecf2b6501aeb7f93f101ea3caa033c00300a20acc005806700de01ac36a86e500be277a035c067005a1064013825f08b601bc159859504d210dc00180510016198432785ff115e1f7c03583a307760ed41089483279202d2035c06b0f064ab4893821080d7084cab4806b097604044e388ff0f6247940584067804e019cbf3861480d755a441588230f6e479407f80b72bc1019e1348003042601ac04083a300ce0f8441287f1051d019e159808129c20d7c134800300d60e8c47f86050c9e004c33085af00a2198c00583570dca606c11c8237055a019c0f580d501763b5c049821e81ab035cab48bcd25ae27fc5e740818cc201ac8aa864f002616bc1348027086e000c02882b30016249c040835727b61b940bf981b047222b411b87ad0176034c434807a817709a410980ff26261ec43da91e5112a0a6405887830afe15340a38ac88163339c4ff8bd8810319848aa80030016193cb6a82551eae51e406a90d50e8a4fa2035c64f002619842d78269004e10dc001821300a20acc00580b7016208e41ab825500d603dc04080bf02ee02ec1de83b505163f1c82784ed0ba645041ed85fb0dba2e8445540bb82e6193c0a49043030e0f84276953f104e208c1ed947928e220448f2910d26660a6a040c269004e10dc001821300a20acc005864f074653841f0835f10464794af080bf0a52020428e85ff0d8a229c65c8bc90f2a06a2035c213124e0e8c1f0882b0f6e46ec4428bc0804f014426040158152029c061825d2a42))) (q (ReplayFast.packedGroup 6 0x3e41d1934b011a059c12a825f25aa039414882612fda0dc41ab8829116e20944588293086e04cc08a819d070e203432a8d250b7218cc2fe861f114e19a48ba8f1d124a41b208ac08d06e20984bf6813307a6065c12a81152f6e38dc05c4115afda0f4c73896b10eba0454bbe40e581f21b541ba8e39101e46e41c2899702d502361d180f9011a03941e992d502d70a4407c85291c720406b2c93c481cb02341d180f9269620ac44b8f8f03ee4b9c14880f90a52043428b8adb16ba5b22046c40502020e8c07c934b105222dc41288b102ce0f4c04680e51f9205ac1c3408d81f24d2c4158897042e037c2a0819d272a38dc04640e5874603e49a58829116e2094458816b01ca02620b5c80d0d0643d437e4099813205462938ae281cb0e8c07c816701ca0f4c2a092d50c2e5c34341813325ca39c41c3827505420456a3a858c82030e8c07c934b1056217c0b3808507a6040430b811502c240242a0970d026639c413a82a12b52061c0b084990b1a0af40cd9475081a2f8468f851d15ad04ce85a80b8822b059c11d86c72e0a0e14ad498ca82030f4c1d180f902ce4b542a0810104765c142d6838503f60394157410181f22f74c0c85270d8a22249e340f981f20d5c08a40f9822a040428c825502ce084c4bc95af104a18d43f88c152fde09a41fa8b5901f20a3c1de83a7186204145f640f981f2146208acadd026610dc080851902ce0a4c08a8be315de25e4413881102a20a447dc93830a4605aca6193ee82d70a4c21b8c15083a495487941518a3204044bc88251162185cb8689ff2f9904560b38133022a08ec7e4806f13da3ee2099c1010a3208345fd852b0522101461893a9077a17bcad887492cb61a0c37e41158202146410680cd304a04543da882925220e8c54889c71861045628c80fd01f302dc60440cd85063caa058c4db10b607cc2a24057855205aa013c92500aa51aa00bcecf3055004e3b182a529ed004696980b10d621a8c356801109564b3c10181eb00260d5cb408ad10ad6015c07c80170e66006cc598c7906a208dc1228763157a0a7c3d88994802f02c435886a300262b441ab92cf03d61ab49bc931531520332009c01103de12ac05886a325a6004c10890c30b825a940d4401380224b3c0f480b10d6207bc25592d3002e004c01384eb022a3aac07a980c822b02c400881ef25a61ac43c484ab259e07a401384eb0d460dd40f586ad224e045401084110e2a258423d801b0b9e17142f286a4822b0044255878901621ac4893918f25a61a8c1ba847f2a3e3c6c4b0407789be4052013c4f1292e36cca63401381621a8c00886b1002e1e241ba8261259e07a425586ad25a615e422684e7232a004c07a8567073a0542009c4e7089a116c276801304c23d5480190071ffa3bd48a984fd016e09b2009c4e7089a116c3588261086e004c7d38fab03463ba2009c32900263d0c79e8f410cda18046f183411e19004e0bb8013004e01dc8a181af016e0e32013d1390a7235745548de312be431a00bc0b1002215e4141801709da11342738618802f4b4c7679830802302c4356869b0d461ac43c492d30186158c2c181e903d607b40b38115054200441ba802702ce0a84058869b0d461ac43c4931526220a5c900401182ce02c434d86ad0186158c35887890b0607a40f68115054207ac9698ecf00ca1a8c00b9379262a4c440a880cd264a0934215842715a200446d984f50689005e3c4858303da02c434d86ad0ac64b4c76786a30d621ccc00d83d1316609d456885cf0b6a178c25488e309d6139c7f49831002e624a08ac0b10d5a1ac4969919326be0334099881f26f102c63c487370e223a7c05881ef311a01d422684070dae199c124816681631e24969863d022a160c39f831709f201d41c78357018607b410187370e2e1c0c1d18e9f010206f412f826903a6084405f80b105661f1408c42b3904a1fc4147852b04d5074e1ab8ecf09aa0f8441287f10a5e177c147411581861e24969863d0b0607b40f587370e221c5c3898cdf249e3a7c39f8ecf2746074c08a82b30b320adc11d8352856f030c15b84e90a2644dc2548e25090656ccb55965f00b50ade62c84f2856718dc20591c10d2504563c492d30c7a337c9278e9f2502045433341d381863b3c131807509f214341cc8515093e449c4098f2b21da3e3422385de822b160c28681eb113902c6720958f016101fe969819923a2219c10d83d3022a074cb32931b02ce01fc39d824531650ac6bb28c5a8537116c27c4283886e01bc01c9039279e20c48ba82831fd20fec15882df01820c1c209825720ea61d4194916f05350ac681c806f121200e2156c2e505be0eac9be428380de00e421b9039279e20c43ca828304ae13ac83a90f90ae20a6e22a90f2850710dc81c806f00724f3c419917b04ae098c83a952321fd047608e876484a756cc17d894083ef06d496981f7017605cc0fcd63d0de64c320fbc1670abe059c0da80850e3e079cad941b5820a48c20c4c0852b6505ce928816682db1c9c209413f863a5f62056c0ad162504ee069886907ed039e1498166815b02b404c8ca92ece60cc1b186c729f63002056c49b023202b44bc88250fe2039cb2e82b10936046493b8c9103ee06f2073c0ad0936039c5be92b5016604ec1b98c0107b244c44ae8f988277039c09d849b0232) (q (ReplayFast.packedGroup 6 0x1fc2028b4280ff0034012939d01790096058800d004a0e8c05b807f1682084c13b93a92b9220ac59487b7095603f42258b1080ff4e740588025074602dc2c295b1262609dc9d487490c5e033c41285ef2cb61fc4341828f04d2079c37e4025816202dc0068167004a023406583c31f32172c06f939d04264d9c59d966500fe378432040df87861dd4058894d12a2161405a95b127524a1c21b87490c6618c4119826f0d0e596a065c00d019500960068025019702f4548939d168502f65a480111681009600680b1017a2d0410983bd26ce009459d40bd86e64e7440480b4801b02c405b800c805755b4046400d82ce15e405d800d0056060420e874108c607dc05880bd24d65e8c1f640bd8162224444a88550f6a22dc24780fd0caa0fec98e402b8056086459a80bd080a2c242928b32817b25140589341001a08543bf843701ca2cb42a68b5d24e645c44f99275111e22440f080d101a621a43a486330c62220442a853f0a7a124c2dd8114805700340588215030200ac438887510de21543da88b7111e03f432a8b5d284201bc2f780df10f24c32015c0b1126a4d040068579086e02f42ac854d01be07dc59e84e101f2032c270847708ea06642c981f909fa3eac27180891f6611dc9868ee9080e1024690869d005609447b840f988ea146c5a48593093e07e47d340df8e82105c20f851b01be066497392a90b622d24353977c81bf2cf4bf68b3a817b4d0410a877f24d649cc8b889f324ea22440f180d101a621a43a586330c621fc442a8101092612442dd811508c6043c282400d817a02c476780b70162037c2ad90c923c60f0400640df8af202d405d8ab301be634438a9715157203e4265919503e604247178fa1093e101c2048581224104262bc80bb07f6449c24f851b0a222ac207cc5791f56136c89040df816224d45518917086e125410a877f24d649cc8b8927513e6224c448874b0c6618c40f180d101a621a44398855092612442dd8463022a1d04206841d0a0a2ac205ec0b1016e153419740b1816200442578029071a02fc76780bd041502c61db8029071a02fc76781088053044c01480e5021900a6014811302be03e41db877f01be023416d80b1095e02143518a910f0a10f41d184f7072a19e4af583ae816303e41db82db0a9e1c1c07c83b701be02342c283b9247500a606f808d0752049425780f9076e00a44158897016202fa092c0f90b66021407c83a90b0a3904411881901be023408284f7074a4a2416d91c905760e048d4880f02cd044e089810d821a12ba089c49701f20edc20285250751043607c83b701be02341dc86fa81f303e400884af01be02340af939d285a0ea207cc011095e057c06f939d0ad6073c04640df81f2037c00884af017e0ef40aa96652236154c16d40f981be004425783c909ee1c240b383a302be1dd410d80bf02aa4e741d4869901f2154c16d88670332048c1d885cb0d7214b43178635096612ac0788497040217d40b7865502fa4d7c45981d9254103e69ce83a9002212bc384815f0e5a481c46e8635116e12cc32a84ab0bea125a06fc0bf076e037c1e78219095d037e06f8a7f095d037e05f8219076d02e611d968e8163057c1db85852841029e0e281cb0641023608680f9011a12ac0468011014e2b8c06f8c1a814f044c04680b90522029c0a08ad70c3a20944588c032592304c43385231821029e08980b111ee029c089877925c602c2089c08d0022044c1de8c1a8227023400883bd15c6037e046801101be02c47fd8c5305220d5c1ae813717d103e607c810d811a0044b9583d903423b3c7cc40f981f202e414840f9811a004407c80ad0a562b8a07cc0f9077a04342fa80b1025a03e2086c6d52a5203e43c080b1077a575c41288b10ac24ea207cc11901f20a44295810c81f3023400880df0ef20464058810d00e602e4956815c81734e7404640b1811a145c1078113002214d41e380b1077e171c0d640b1811a4e7428b856b052214ac28f808d0a2e083c08984ab1336106a04cd21900ca5bda046c0f9011a0264058852905222a4406f83bd25ae029a058c10d0133054404c8ae3024a2d7c09980f9011a14a41c3829101721b1499e84db111202c48b094f50c4d0546092808d01f22a4498a82910a52307498f8adb0a9a5b22099c08d02662a447c74133813202b40a880f8824b04cc04c808d024a0a445488c0e824b03e4092926b113620b41149688824b0264046812501f104ce046809901f20034092c53515220a44294851681cb07dc973400d8efe49ac93a9689016e45c4449888f1122226c98b874b0e9218d4319863113e6206444087f110aa07840f180d101a621a4248849307de11242dd8101022a14f4239970110a6214407287bb0582062c006866e822b364c42484728203088c113828c801b16ec22483ef02021f7c072942b051a089c1bc800d022a11cc427883d114a20c42368cef0249045629e84d1118211b2080c853119211cc236853c81cb1fb43ef827128560a3204cc0f90132085439283bd27524a3caed92d70bde2d7c05c87492d92596c05f86830a3a212c602409981f20f1c2ac82170c7d02361d180f9011a0f6405a85db052214a4b64929315490236046825504c20e8c07c816725aa039414897ed07a6045404c92d7026604042938bf2826703e456c8ad2822b) (ReplayFast.packedGroup 6 0x1411f82df065203ec9ce8374803f007c1f280b5002202b408c8213077a09f447b8825191e1fc40de80c984d206dc147401f816a0dcc008806f02ce0a4cae5801f273a0f6205fc0012b46015c7d440bda072181c30680012b962f748219705031e0f4ca2981fb07420b4a04fc08d0396514cad982fd0189016e45180c8806300c406c405782ce0a4c2ea8e80803f000488f8f35208641ec4c887e11249001e02a8df08003001c12b8255000202f2004c1cd1f21001e15081668003027c000800700ca002492e81670476095c15384611d9e392c0e58d2b0b4a05ba004c00700ca095c12a81dd04ae09540038065003e0024884805705320cb202bc00700ca027c12b8255001248644ff822500ae39c2004c009011a001c032809f04ae09541128057027e0302004c09f04ae09540008007063a00247f4805b0539002612b800700ca095400095730012016e032867080130b7c02d8f2b21da05dc00680090ed9027e12a809e81570c7c075808c813f095c04f40018156000412a81670542159401240018096001c00f8ecf08b24ecc0e481fb04ba08ec3238001036502ae276800784aa095c003809f82ce0a8484c96ff013705fc012400784ae096412a8ecf039613e41fd802513f248848808fe921fe001c217406386460b940464057803608ec1ec803b83925e6a00fc01f0156015c01d8063063a01e605d801107b1018e02b8ecf04ae09546c28967004900ee00f82571b0a015c76780790156125401d849f1cf500ee0328dff27e2568c2e98df9108e1e543d788a71aae2504276831d2ae600ec04685fd06ce34c202bc0630c461794250805680c7026c04f82a700c6128c079409b8156095c12a801f00ca361405f809b1a5646342e586f30396392c0e181c904760a64065875b0ea21ccc72c86f90e421acc1e940cb80ca33a4065873507a60b7c01289f924421082065c76f02de142c70840bf84ae09546c280bd82ca0092055c25704aa3614b7f82892132026c8c680490a6205d4012401f803e361414480c500f20d5c05e82592b461b7c0b3821d0476095c94f8dff27e202fc16f80ab1cf6174ca2f890d09f6358c7b385df2e1a09aa055cd85017e096412b80791bfe568c16f80c50dbe0314055803b0f3259ba05fcd8504b201e41ab823b0dfa2b4205ec25904ae3614ad1807906ae4fc44b386fd001a456a03cc2552b65007e04d963d1a5646347679225017a012407a81c90386059c11d8259253e02fc3a880cb011a007c19193f500f2151cbbb40cb85be0b9416c90b52eed02fe1e2808d05fe0b9205ec09b231a012412a80a081731dd48ef40a588aa17b2050c305064e023203fc3a3075a01ee53f808c804b02fc006c00d00f60284012811700fe156c2a680e101aa509494480e5037501fe006807b0142009408b807f010a34a203fc00d004a045c9cf80e080f700340128219022d0096058800d016e00440508025033e0382012c21b001a00940908011014202c405b8167042609dc1de9367104e20ac41280d510221edc3f88199132a0a3c09782690c9603c4bf7935f10ce080411b8183030a55940764025801a004405080b1016e059c1098277077a4d9c413882b104a035440887cd0f6e1fc44ca828f025e09a432580f12fde079c9af8237032203b407b81630d7e0ce415d9481028e06e49ce80e0801b009476780b1016e084c3c092fb001a004477395d72b6205f47cc882b0c620f5c3db837701fa01bc41287f10bde01ec0a2828e801b01fc0588025001a2d0455a80b515c2176c5a1407f8162009405b800d0ef601fc008894d12a22ad405a92ad282e10dc43481e101a2034c3cd83f706ca04f4524407f804a3b3c05880b71dce3e6405283d6804b02c405b802500fe0414052c37702ce0a4c3bd86d50162029441488b70cae195431885f500f50296aeb89c712f20e8c1ab82b10172238203dc213105620943db87f101fa03fc43480d101a601ec3d387a90fd21f64138828f051a0ed4465407f804a1dec05880b7001a01fc0088085129a25442c28afd014a4dac4bc95af30b64fa41d38869104617d42f980d300f60fdc40c87a703161f5203fc025016202dc00697eb00fe02f457e8767275217d42558af6817b003401297eb00fe1dec05880b70e1202f44a689510b0a0ad4989827727524a1ca1693672b62596c068882b0be217d42f984cd0c621a1442b848f0b2e213423940bd801a0094bf5807f0e1202c405b80cb047602f406780c3016215240ed86e12cb5033e0b386d52fde12ac134829d051e17d43f888b50ca902f6065823b001a00940b397eb00fe1c2436a80b1017a192c25580cf020e143c98940bd816202dcbf5821b001a009403f80c3017a0db404683d30d123e6489185cb038a1da44d384868197003401281672fd601fc38480cb01f2033c3bd80b1016e24bc499821328d24ea494395b126d603bc2f885f3285618c4342938c819f033c05840f98daa02c45688035019f17d409640cb804a5fac06786d50196037e25581fe819710dc01297eb001a01fc06784ab0195033e47b80b081971c243bd80b1016e24fc4a18ae904264c4c13b80a526d61aec0ef82bf027502f621b80252fd61dec05880b7034e43947c680cd07a65f8416f8fe90d02034c970407f81622d0c10995c902fa2cac2fa84ab015900960068025017a)))) (q (q (ReplayFast.packedGroup 6 0x38a021d11f1e6a010c7cc4047876a0232021c001022100d6013907c802f006c12540038006005c2958024803b0c5caf44017803a005c056401d8232000c36a801d077a5cf441488b7104a22c42b08654803b00d4a9440078002249c8a980272a7e4052002c3c10119000e001800702ce02d4008878d008e0f641eb8373000a248401f40058002010c00180b50022001c02383d906e6099c0c883d70f1a059c0028db9124200742a086ff05c211e42b74047816a4e740014043816a000c9ce80b5000618343c6801102ce001c1eb803f02e6030a01fc22d04ea15ba01cc00104cd001e0038263007218940018a91000a1114014825f0dfa00c461784ed17f900e600380032c7a010c131825f2b52022c6a08e9480630b1482440078006001c14a939d1d9d001e00380031522001403e89270c4a019413080a107b65b5417c817f00623b9a003c0051e6a001c01c97e700fa447c130809b2da900e6144809702b5001e79a8007000900ae00082c680333bdc2258d88801f221c79a4007888e441a001c0050006003c003801900e60ef41cd4019877a2d22003c00304ca001c0b38293000241ec02a8019223e01941309043224643946de87d722ea08f412083290bae576c2b44019800a112c001400f801e0014001800700321cfc032888680334914039807f0a11003e003802b00224ddc002800304ca001c0b3800100325fbc13a873f00ca618c2e74003801e001c0018f3500570ed403d400f8006001c0b380c30c9603c479a94c9001e00aa018c155011900ae7958f3502ce000449382c70cca028461280491e86155c0b682b0801f001c00180c3000a0984493816700025fbcbf38670800f030c00780070006059c1498495005613ec0008f3d1e1a01642ec92568057001438780050056009429080dc8057084c00783a3000a4a4441587b701fa02dc417400f800a00e400283a304ca0064007870e803300640589111097d006603995d51651003e0b38007000a000432580f12fde12a401c80b10a4e12744338e24800f001c007802b003e0064134835707460014018803980e60092018c0b1041e0f8441287f10a4e1274008839b051e02a4216826b270e048c16b402b803209941d180050e1e112c09640198006001400c802b0e1e20bc05b8ee8805703d40034019800e098400180050ce2001c007801f04c2000c00280b500225f9c7a3873105be0c6418591411dd204d477a8f1d003209aa00fc167062e0b544074019834e36fa007c16700025fbc06140078006059c0008267000e003c00096672c0a5fbcb38400f80060004133844f058e13e2003c167000600041338425001e113c00280071e56111c876400f8002528c6dc8e130032391c0b44007881a040c2b4802500e608345d781ff093e1ef44094003800e0e8c00786ab000609a400b826b051e4a1413e4017802202d2001c0070216003c1d1826304be059c00280012fde568cad984c100220f641eb802b1cf610ecb37871b00ba103c001856901ae07fa007c00704c6097c0b380050002042c00b8045008e007c1e4808d001e00c4bf78385023e5162018c2cb0981003e0038005002e003c0228047003e0f2404683cd2d563ae412f81670062488c6eb802b24c20ab401f40318792023400097ef070a030200fc10b2d56098c12f806f003e00c401c844521fd00c60b38001010a00acbf7849f0502168c89b94a3224e204a015c40d24f2040c1588569017207fa00fc0010055005e00396ab04c6097c037800500024fe403090b7002e019c00f83c9005707f4061401f811a2b4401c83fb023e4f8a00bd3f9000e042c12f8017003e0f241c28ad12b65007e030800702165aac75c83a304be001400082dd03fa16ac14095b3020615a4aea81fe802f4fe402e800702ce3ae44c4806104be00041a987530ec60abc1c281fd24d21302003c25f02ce00040038705008602840558d3b1d2a018402e801706a65dcca9b40179d720aac33b954305ba065cbdd9663037e1acc1044007803e001c00b402980a6441a00bc08d14fe53240298017220e07c4821401f8056001e1318625000a0ed40298445220d001600f80b5000e0014008966b2daa00a49ce829c80534ad42ef8f98800b001c13181670526007c05a8011015a04641d1803103220014a0a802902161dd400095a32b663ea473d85d5280e031c3f191750cae1fac45388b513223efc2fe88b11ece406c3948587011e0142014c005016a007c1d18031000e098c13498d70d8e0e8c0378011015a027c01480b3273a08e2014c119090218d495c814b06fa1234014409f82320a3c3fa87f10f6e22d407e82cd1a49001605a83a30062001c13181670526007c00880010c9603c4bf7966b31ae1b043619615095249049ce85b707b2177c16f8fb31ece00147b8403182ce02d4008811900020f94109827d11ee209464787f101925fba003c01f016a00440568119019617bc003803127520f92018c0650022033c04683d9006202f404f805a819f033c1d1806502ce0044000939d09f218a48bb97ef12ce0a1a067c60d0c0e1e340328167002200049ce814f02ae169cbdd83d6800f032c032801f0002033c82190e51e6a41ec0039122819f02d400883bd0159032e0008267003f02d4008800104c2007c12f8f471e1a3c1c2de85d51322229c8ba81670526) (q (ReplayFast.packedGroup 6 0xc0c02f401784aa005c274804d0012059c01081c7006a0f4c024805d0b0600ec1ba404982ce02d405d844d037a238c3a0403b8ea61d54a6d867c806b0134010816704c20044bf6924f19be0dd490081fb26be06d40d9402184c205641ec81272fda493c9004017811a002401e9541201500260048021006a13b403d8016806b0024010801700ea03d401d4021801201d401480210092099c11d80a10012005c01a808d17a211c42d5867f111a4d8c1ee40498042002400b803500ea0954007c95d011a00a44758f35223e3fc4038800f00660c1c83e80e7004d008600b8035011a00840c68048804303d400bc03500fa0024276808d002e236cb6a807d0012172400b80350122467437886eb06e2550c0108ec90511024600b800900fa13b401a81d50022024410f816701560a22048c07d0d4600d41ba401780fa005c048800909da00d4129808c812300d403e8009048601d41b8953d1abe51040b3407d806a0244059825500120f6c03a80a3011a00a41818f35223e54fc03e808e8167024401a800900ea09540b380b3009a04ac16a89891b461d544c68cdf0ee60f4c0e3904b06e902ce0488051086e002403a80a30052025c3d284f28163004439840ad870a3b12049c45f1f9d00d601a800901260244186807b809600a40128e3100f5024e0048075006a024412a816705260c3c16f8029061a454c98587d722ea00a43128927124a54fa048c00900f301d404d407182523cd201ac00900ea0c2c04d400982ce000c01a80010012019403c82610c12183c27781d7172e45fa01ac00904c20024032807902ce000c21b832705be05542668ecf006100260b3829300f2026c12a80930122000c21b80090fce0dd437886eb00e200a4acf906900f62414b7f4009811a08c4014800912ba23ac79a8ff1223e0c1c0bb8034801300a40188625124e54fc679800881570a8c1c8409181360ca4049825500f202ac4ae807901360954194809301560cf40488d2b1d9e554c96d83088123059c04d82550126000c03c8329015610dc048802909e2556405682851cbd02b6986982f1d9d02ae01480310c4a249c26f953e81230234ab98029015625740488625124e115ca9f40ab91d65b7a049c09b061e0c3427c409180520f6c4938e4f006300c4883407981220c4403c87e7300d01e60b38079067a0244049807901220c4416a8051086e0984ab9802918861b8c00d8096812715dc0494079813601940488311300e024404d8065015a09640288079015502b61888dd109dd01e63078609012204ac92880790382072c0e3818902a6261cbdd82d280f30c4403c40ab8e32026e01480388123024407a84f90626024412a801704c255cc0148051086e026c9e795a327e2115c7d4409b89f2005cb37409189f2019401d84f90626023400b8252807700a4163801b06260f64112823b0075019e21b8050807b0c1c8f8402984be0144014808d00de033417a803d04c6095c115404587e2059a01ec05108b600a404d97d9008a00f4028806f019a095c1319575011a059c8b282310122228c1a68067069e093c0f580e90ec6173ca6d898681230244161409b80a2020c12b806f019a00a404686d3007a0bec17191650136030404fd4a302ce088432d801b2fde16640bd84350b125c8c278409b811a094c1a48fe0807b00a40288617007a56a44ff809904ae002e041804502ce0f641e994db0112461c00589a8807b014430b95a913fe00a4046806f019a0bd412b8087007a01fe054816707b219949ce85d10b0a05840c380fd0f6a20a4948403d80a2185c4ff8029011a01bc06682fb05c6094ca298fe0805300a422d80508053027c12b816700523b3c25e809a805301440b387cf04be01bc0668083086e095c131803d05be17840aa94a9099a03a403f80310051027e0b380b50106095c01e85e108aa02ec057809d2fdd00b60168f7080ff0c4418e86e70c761bb201ec25f00a2116c028802504c601bc066843705be095c22a84cd00fe081401e8ff8813719948d5407f82f23fda00ec01d1fe101de03b8301202d01de0988ff0803b0bbc8354005800a09ec956400580a202cc103800501160e8c00e806f04be5c3407e87b510524d2c13f401d8116059c002872500a210dc05981a700fe337c00e826100ee0a8c04d83cb246262ec05d409b811a51341c1407784c201d403b401da2aa025c00e808d289a523200ed155012e0004133816705be0074185809b229e434c7a382f3200d026e8a9800101363b642098edd1db5026e8aa81670526000404d80571ee1026e7b2930b0fae45d449286dd1ee5025e9f880c52b461b7405f400980020f6c4938f57001209848aa8625011f1b7402b400980023d5c49382672daa01d4281800881171cfc002c051034e0014045801386320f4412f81670e66006c39a86a300ca000410f8375101e275400984890686023c23085c909ce13b4b0884090271023e0b3945104f24f5c100408b800a1ccc00d873507461a8c032805101660004133806f0506059c04380fd0f6a20a49a587cb304a539403386af0ad901fe0d38ece80f75bfc0bb8530800b069c76780b31f321ac40024077800256cc0628fa927e2140cb374073985e0232030c5a90cf901763c68373273a1dca011c02302cd0166824807720b9014e38f816680a3000c0b340498da6) (ReplayFast.packedGroup 6 0xc16f840904aa002482181d509d22ffc0a691590026059cabb93a5010202bc0d5401384361134b50400984aa1024006800305be00240e384e902ce014c0248011273a49a41e983750eaa0cec01d400984aa101c006800305be00246dd81670026006c35186970de20f4c01f8246803736ec6fa84070bee07dc2ae81b2801309542048407001a10dc00182df02ce00940098293002e0a8c152801b06e202b40048ef680370dd405d844d036602743158eb100c1004e204939d04361d0c9348375089a36ec0ca87530c150036006800305be257400d801304aa000c16f801d152200aa00ec00305be004c00f401b802600340018bff004d004e006843700060b7c00e801307ba006cbfc80288027007412a801300060b7c2ed802b86ea00861948020805355cc04b4021800e01647834013801a000c16f804d09da0082006c25500060b7c1ab800d002600ac054802900222a4410f8375005e059c75580ab0e7e159ca2d92f903cd00be00383291fea5db482f85b302e24dac26f83b5201d00b60038143090e24f477c900f1f6e404c4b6402b80260034001816705260b7c02380428053004c001802785be007eb958018802703d4009800d009e118412a800305be00741e881670022087c2ed8cdf249e1dcc1ba94db30fa00ec168802e803b6004001400d800e000c00683b520850036006801380060b7c1ec801100250036003800305be0034226800305be0f64008821f07a2059c12a97ed19be493c1ba94db003a0a8c204860a803b5fbc05d400d9ef6410a001c25f011a09540b3800d062e0c3400c8003003e19140e28a7f0039007e0aa831706360dcc39f94c90236189200ecb6d29525f7a00cc007208500560038f068013001c1b0817700123edcbf8900a801b00940038fc702ee3c1a004c00706c205dc23740078052007403a80071e76014421b802c800f001c032801c800f00540038009003e0074019800705be00648fb82350fba20e4018802b001a114c061849f1c9e4b02006c00d00320074019800705be47dc11a87db102e002412c802680630074032801d005200649f38033001a001c16f91f7046a1f743d68839006209640bf93c2806343b47279100805b096c003402b8032007412c80650012001c16f800d006647dc11a87db102e07c4013d0ed21824204897832b05ed0076006809a8033003403c4015801a00a4004802b00c50036014800705be00349e487dd107201042e180150326100a006c01500523cec019800705be098412a9573225a42040068234802b001c0048019003a005401380291e6a01d47a3800705be002401485bd1e3a23ec0d240158012001c00e802700ea00640038015223e095416f908b2292401c02a81770362019c3404015800e00740048015004f0c6c00f401584aa006400382df28561f743d680270f861f5c8ba844b002a05dca4389012111009e7f8806b20f5007e0538ece803b00640148927003201d4312800705be50ac3ec917b0032095400e831b003e0a2c83d845f2245007600382df28561f743e185bd0066002488c801d0516446400382df00123fc46df90ba803f3ed422f8f70803b3dfc1b58f54803303d403a800706320c5c16f802922a64c2c3ed88a50032002401484131e8e3bd430d8f1c801b1f5c8ba800c8033001c18c82df00ea0c5c014915326161f743e180090032434c47290068033001c18c82df00ea0c5c014915326161f648bd87dd0f5a095400c908d00d6402a00cc46b012500567e7800d81ce2492003c08d000e00a4015800c801f27fc90c8e70801b002402d400784aa09840468007001a003c00c895d002900660468009003225747fa4019aae6112c4ae8033011a002403b80270039003e07a800d800e09541308029001a249c0468009001e447c17490d2801f00a45ed9573089600c4013953e801b001c007825504c2003400c8029045e0d5c0b3805127e21184152840d03ca007c01a401984c2003c00383a300120064bc581672b460a940f2880f035204b42e0401984c20954003800f001a019c0148bdb2ae60d5c0b3805108c2103400c80271f520a940f2801f09d600b4893803598d206a42e093ef135900b69868484804f059c149845700ae07d4013401980522f6c00490c109d644a484081670526249402b80270fca148c43593ca801b023400c9573011a00240068035005a434c1779006806b0024bdf402d82ce0a4c0148bdb004e015c22b817703ea3fe2006c009088e112c85f4007801e001c00684ed00f5003607a8007801e098400684ed011a00240148fdf002a112c0b38293000e05240bb82e91fc10076004801d060223ba00ec0090039003600784ed011a003400cc00900525242006c067001e1724130808d0012059c119800d0daa1a8c37880bf007e0f4a006c167101e02c42d98c69016e15540064017837a02ea00ac00900523cd418082e91dd9003e007895d011a002407a8fd8801f098400780a304aa00a4028843708c2025c00a976128065254016808f0f790056028843700522f6c051808d002a453c209912f0802115c846401580522f6c00482f12182434c36e893d20d9003e046825504c2005400780a3001200f40148c431dee3624805801905e21b7402b8fca802b023401a8261014609540048029002e189400a91670896023c1ed40358012))) (q (q (ReplayFast.packedGroup 4 0x1e0039032803f001c818401d800e412200dc007205d005e00390388027001c80a400f800e4032006c0072075002e003904e8013001c830400580060e8c006806f0506059c12b8087002e00144ff80992b52002c03f80130012514c01b400993fe0f4c37e800f04ea115415e4005802e0034001828300260014bec8008800b004c00680030506005c2b58ad10106095c0b3806f0536006c002806d010a0f4c0bd808929b609cc3b1875d006e027ca7b401b84ae00441ec83d30436425c04f98b2802f003412b8003050610dc009801706220c74003905d08ba40ac4019014802f55cc16f8283086e0a6c18980072056412408e8fc68027116c006400980125a02006c0030071002600383f28007014412f800305be003400481c504aa004c00b801b086e118405d930d083a001cab982df09e2121c72f8ff52eda2054016401ba73a086c934837526365bac03487532aa60d5200bc0f50011004e2268009009638c4006800305be005c07a81c5273a086c1ba81d1012a426c2ba40098012000c1da8018801300340048013003607040e3800708c2036c05d930d30fe1074a4189e106e231a200dc0030012004c230800d01764c34c3f841d094a0754003948305be13e40f381e518d1004e004800d00060b7c9ce837504aa0082004c007001a) (ReplayFast.packedGroup 3 0x6a006c23b2e0a16b416386770062021c2ab400b8016000e1308002800f007c006800f1c9e20c48ba9407000d002e0058016800f114c003400b80160004010806500ea00260098015003a140c00440218002099c005c06f00a20a0c01c800b002200842b4810305621dd4012820d0f72037a005c03900a20a0c21b825700de039c2c280210f9615a4081877f00261ee492a845500150086028826304ae009c0158089005a008401780230b52029201cc26300e500de1b1835915e900d616f88e080670b7c036403185be0112017c54302cd00b6074816680570b24046402985be15aa013c16729ca0232010d4a90119)) (q (ReplayFast.packedGroup 1 0x1c79540018016003402880050002099c1418029002600d40088085011600ca006c00b0dfa27fcad48051000a0034007803700270f0c00c400f876a) (ReplayFast.packedGroup 0 0x6039c000807500ca098c12c80510012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41484 : (runProg 6 (evenMask 217) (s41484,get4 s41484 0) p41484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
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
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h44 h54 h76 h82 h84 h86 h88 h96 h102 h104 h106 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s41484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,(R (R Z7150 u54 54) u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z4730,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1735,Z5550,Z1735,Z1735⟩,⟨(R Z2673 u20 20),Z6307,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u84 Z173 84),Z3733,(R (R Z7360 u54 54) u118 118),(R u84 Z173 84)⟩,⟨(R Z1074 u86 86),Z4879,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1920 u102 102),(R Z5756 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2958 113),Z6572,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4014 u102 102),(R (R Z7687 u54 54) u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1305,(R Z5000 u76 76),Z1305,Z1305⟩,⟨(R u44 Z2197 44),Z5868,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3123 u108 108),(R Z6754 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z586,Z4346,Z586,Z586⟩,⟨(R Z1470 u31 31),(R Z5159 u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u104 Z2500 104),Z6107,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6971,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7216 u82 82),(R u65 Z28 65)⟩,⟨Z811,Z4753,Z811,Z811⟩,⟨Z1799,Z5575,Z1799,Z1799⟩,⟨(R u49 Z2719 49),Z6426,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,(R (R Z7451 u54 54) u118 118),(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),Z4903,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2006 104),Z5781,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3002,Z6619,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z423 1),(R Z4069 u76 76),Z7731,(R u1 Z423 1)⟩,⟨(R Z1336 u82 82),(R (R Z5028 u76 76) u102 102),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u44 Z2251 44),Z5982,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3166 127),Z6818,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4456,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1499,Z5188,Z1499,Z1499⟩,⟨(R u113 Z2529 113),(R Z6155 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,(R (R Z6999 u54 54) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R Z7245 u82 82),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R Z4817 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z1827 44),Z5614,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u127 Z2841 127),Z6470,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z284,Z3842,(R (R Z7595 u54 54) u118 118),Z284⟩,⟨Z1254,(R Z4956 u76 76),Z1254,Z1254⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5804 u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z3045 127),(R (R (R Z6695 u54 54) u110 110) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z480,(R Z4090 u76 76),(R (R Z7817 u54 54) u118 118),Z480⟩,⟨Z1376,(R Z5052 u76 76),Z1376,Z1376⟩,⟨Z2338,(R Z6014 u110 110),Z2338,Z2338⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z6872 u54 54) u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z703,Z4586,Z703,Z703⟩,⟨(R u22 Z1517 22),(R Z5473 u102 102),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2550 49),(R Z6198 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,(R Z7043 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R (R (R Z7292 u54 54) u82 82) u118 118),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4859 u102 102),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z1868 u108 108),Z5668,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6530,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3879,(R Z7639 u110 110),(R u15 Z320 15)⟩,⟨Z1289,(R Z4977 u76 76),Z1289,Z1289⟩,⟨(R u106 Z2115 106),Z5828,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u44 Z3087 44),Z6720,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4142,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,(R Z5118 u102 102),Z1404,Z1404⟩,⟨(R Z2369 u42 42),Z6052,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3256 127),(R Z6911 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4678,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z5515,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u113 Z2624 113),(R (R (R Z6228 u54 54) u82 82) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R (R Z7105 u54 54) u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,Z7171,(R u1 Z9 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4737 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u106 Z1753 106),(R Z5555 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2683 84),Z6318,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u84 Z186 84),Z3745,(R (R (R Z7393 u54 54) u110 110) u118 118),(R u84 Z186 84)⟩,⟨(R u22 Z1084 22),Z4890,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1931,(R Z5760 u102 102),Z1931,Z1931⟩,⟨Z2978,(R Z6588 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4034,Z7696,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1311,(R Z5015 u76 76),Z1311,Z1311⟩,⟨Z2230,Z5872,Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z6763 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4374,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,(R Z5163 u102 102),Z1480,Z1480⟩,⟨(R u49 Z2511 49),Z6122,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),(R Z6978 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R Z7224 u82 82),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4760,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,Z5579,Z1809,Z1809⟩,⟨(R u113 Z2744 113),Z6439,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3794,(R (R Z7486 u54 54) u118 118),Z247⟩,⟨(R u88 Z1162 88),(R Z4909 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2029,Z5785,Z2029,Z2029⟩,⟨Z3006,Z6628,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z437 65),(R Z4074 u76 76),(R (R Z7757 u54 54) u118 118),(R u65 Z437 65)⟩,⟨Z1341,(R Z5034 u76 76),Z1341,Z1341⟩,⟨(R u44 Z2261 44),Z5988,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3199 u54 54),Z6826,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z676,Z4498,Z676,Z676⟩,⟨(R u32 Z1503 32),Z5192,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2533 113),(R (R Z6162 u54 54) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R (R Z7014 u54 54) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R (R (R Z7255 u54 54) u82 82) u118 118),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),Z4824,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1834,(R Z5619 u102 102),Z1834,Z1834⟩,⟨(R u127 Z2850 127),Z6483,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3849,Z7604,(R (R Z297 u86 86) u102 102)⟩,⟨Z1264,(R Z4961 u76 76),Z1264,Z1264⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5808 u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u127 Z3056 127),(R (R Z6702 u54 54) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4100 u76 76),(R (R (R Z7849 u54 54) u110 110) u118 118),(R Z484 u42 42)⟩,⟨Z1383,(R Z5056 u76 76),Z1383,Z1383⟩,⟨(R Z2345 u110 110),Z6019,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3238 63),(R (R Z6883 u54 54) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z711,(R Z4606 u102 102),Z711,Z711⟩,⟨Z1532,(R Z5479 u102 102),Z1532,Z1532⟩,⟨(R u113 Z2575 113),(R Z6203 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R Z7052 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R (R Z7305 u54 54) u118 118),(R u65 Z129 65)⟩,⟨Z1023,Z4865,Z1023,Z1023⟩,⟨Z1885,(R Z5674 u102 102),Z1885,Z1885⟩,⟨(R u49 Z2921 49),Z6540,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3885,Z7643,(R u79 Z340 79)⟩,⟨Z1293,(R Z4983 u76 76),Z1293,Z1293⟩,⟨(R u106 Z2171 106),Z5834,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3099,(R (R Z6729 u54 54) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z555 79),Z4172,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1413 32),Z5134,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6064,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6916 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4692,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5520,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u113 Z2635 113),Z6255,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R (R Z7116 u54 54) u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z7179 u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R (R Z4742 u76 76) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1783,Z5560,Z1783,Z1783⟩,⟨Z2690,Z6402,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z201 1),Z3759,Z7412,(R u1 Z201 1)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),Z4895,(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,⟨(R (R Z1948 u40 40) u54 54),Z5767,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R Z2990 u42 42),(R (R Z6595 u54 54) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u88 Z393 88),Z4045,Z7709,(R u88 Z393 88)⟩,⟨Z1320,(R Z5019 u76 76),Z1320,Z1320⟩,⟨(R Z2237 u108 108),(R Z5962 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),Z6783,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4408,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,Z5178,Z1490,Z1490⟩,⟨(R u49 Z2517 49),Z6131,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R Z3316 u96 96),Z6982,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R Z7228 u82 82),(R u1 Z37 1)⟩,⟨(R u22 Z881 22),Z4803,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1814,Z5583,Z1814,Z1814⟩,⟨(R u63 Z2808 63),Z6448,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u22 Z259 22),Z3823,(R (R Z7576 u54 54) u118 118),(R u22 Z259 22)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4915 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2064 104),(R Z5790 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u106 Z3010 106),Z6662,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4082 u76 76),Z7773,(R u65 Z447 65)⟩,⟨Z1355,(R Z5044 u76 76),Z1355,Z1355⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5994,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R Z3203 u54 54),(R Z6835 u110 110),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z690,Z4508,Z690,Z690⟩,⟨(R u22 Z1509 22),Z5430,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2537 113),Z6168,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R Z7033 u110 110),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3668,(R Z7264 u82 82),Z88⟩,⟨Z962,Z4834,Z962,Z962⟩,⟨Z1848,(R Z5623 u102 102),Z1848,Z1848⟩,⟨(R (R Z2880 u40 40) u54 54),Z6490,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z302 15),Z3864,(R Z7629 u110 110),(R u15 Z302 15)⟩,⟨Z1273,(R Z4966 u76 76),Z1273,Z1273⟩,⟨Z2102,(R Z5812 u102 102),Z2102,Z2102⟩,⟨(R u127 Z3063 127),(R (R Z6710 u54 54) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z502,(R Z4107 u76 76),Z502,Z502⟩,⟨Z1390,Z5101,Z1390,Z1390⟩,⟨Z2352,Z6026,Z2352,Z2352⟩,⟨(R u127 Z3248 127),Z6890,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4616 u102 102),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5495,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2596 49),(R Z6212 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,Z7069,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z152,Z3718,Z7333,Z152⟩,⟨Z1049,(R Z4870 u102 102),Z1049,Z1049⟩,⟨Z1896,(R Z5678 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2940 113),(R Z6556 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3974 u76 76),Z7657,(R u79 Z346 79)⟩,⟨Z1297,(R Z4988 u76 76),Z1297,Z1297⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5857,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3110,Z6738,Z3110,Z3110⟩⟩,⟨⟨Z567,Z4182,Z567,Z567⟩,⟨(R u84 Z1429 84),Z5149,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6080,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,(R (R Z6930 u54 54) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z746 79),Z4706,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5531,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,(R (R Z6286 u54 54) u118 118),Z2652,Z2652⟩,⟨Z3528,(R (R Z7126 u54 54) u118 118),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7191 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R Z4747 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1789,Z5564,Z1789,Z1789⟩,⟨Z2694,Z6411,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R (R Z7432 u54 54) u118 118),(R u65 Z226 65)⟩,⟨(R (R Z1150 u24 24) u31 31),Z4899,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z1999 u40 40),Z5777,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2995,Z6606,Z2995,Z2995⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4052 u76 76),(R Z7727 u110 110),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1327,(R (R Z5024 u76 76) u102 102),Z1327,Z1327⟩,⟨(R u44 Z2247 44),Z5971,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3162 127),Z6808,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4418,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1494,Z5184,Z1494,Z1494⟩,⟨(R u113 Z2525 113),Z6140,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R (R Z6990 u54 54) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R (R (R Z7236 u54 54) u82 82) u118 118),(R u1 Z41 1)⟩,⟨Z934,Z4811,Z934,Z934⟩,⟨(R u44 Z1820 44),(R Z5589 u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u63 Z2826 63),Z6458,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z264 22),Z3830,Z7585,(R u22 Z264 22)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4919 u76 76),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 Z2074 104),(R Z5794 u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z3024 63),Z6670,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R (R Z4086 u76 76) u102 102),(R (R Z7794 u54 54) u118 118),Z455⟩,⟨(R Z1367 u31 31),(R Z5048 u76 76),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2304,Z6000,Z2304,Z2304⟩,⟨(R Z3225 u118 118),(R Z6844 u110 110),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z695,Z4574,Z695,Z695⟩,⟨(R u32 Z1513 32),Z5465,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2543 49),(R Z6186 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,(R Z7038 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R (R (R (R Z7288 u54 54) u82 82) u110 110) u118 118),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4844,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z1856 104),Z5650,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6522,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3874,Z7633,(R u15 Z314 15)⟩,⟨Z1285,(R Z4973 u76 76),Z1285,Z1285⟩,⟨(R Z2108 u42 42),(R Z5816 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u44 Z3079 44),(R Z6714 u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4116 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u32 Z1395 32),Z5111,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2362,(R Z6034 u82 82),Z2362,Z2362⟩,⟨(R u127 Z3252 127),(R Z6904 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4634,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5505,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2610 49),(R Z6222 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,Z7096,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3725,(R Z7349 u110 110),(R Z164 u20 20)⟩,⟨Z1069,(R Z4874 u102 102),Z1069,Z1069⟩,⟨Z1913,Z5704,Z1913,Z1913⟩,⟨(R u113 Z2952 113),(R (R Z6563 u54 54) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,Z3994,(R (R Z7676 u54 54) u118 118),Z364⟩,⟨Z1301,(R (R Z4993 u76 76) u102 102),Z1301,Z1301⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z5862,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3119,(R Z6748 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u44 Z581 44),Z4314,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1452,Z5154,Z1452,Z1452⟩,⟨Z2454,(R (R Z6096 u54 54) u118 118),Z2454,Z2454⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6960,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4718,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5546,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2669 u20 20),Z6298,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3538,(R (R Z7135 u54 54) u118 118),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,(R (R Z7161 u54 54) u118 118),(R u1 Z5 1)⟩,⟨Z758,Z4732,Z758,Z758⟩,⟨(R Z1736 u42 42),(R Z5551 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,Z6310,Z2678,Z2678⟩⟩,⟨⟨(R u84 Z177 84),Z3735,(R Z7366 u110 110),(R u84 Z177 84)⟩,⟨Z1075,Z4881,Z1075,Z1075⟩,⟨(R Z1922 u102 102),(R Z5757 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2965,Z6578,Z2965,Z2965⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4018,Z7688,(R (R Z379 u24 24) u40 40)⟩,⟨Z1306,(R Z5001 u76 76),Z1306,Z1306⟩,⟨(R u44 Z2198 44),Z5869,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3124,(R (R Z6760 u82 82) u110 110),Z3124,Z3124⟩⟩,⟨⟨Z618,Z4350,Z618,Z618⟩,⟨(R Z1471 u31 31),(R Z5160 u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6110,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6972,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R Z7217 u82 82),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4754,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1800,Z5576,Z1800,Z1800⟩,⟨(R u113 Z2738 113),Z6428,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3773,(R (R Z7459 u54 54) u118 118),(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),(R Z4906 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2007 104),Z5782,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3003 106),(R (R Z6622 u54 54) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4070 u76 76),(R (R Z7732 u54 54) u118 118),(R u1 Z426 1)⟩,⟨(R Z1338 u82 82),(R Z5030 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u44 Z2252 44),Z5983,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3175,Z6819,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4464,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1500,Z5189,Z1500,Z1500⟩,⟨(R u113 Z2530 113),(R Z6156 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,Z7000,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R (R (R Z7246 u54 54) u82 82) u118 118),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),Z4818,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1828,Z5615,Z1828,Z1828⟩,⟨(R u127 Z2846 127),Z6472,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3843,Z7596,(R Z294 u86 86)⟩,⟨Z1259,(R (R Z4957 u76 76) u102 102),Z1259,Z1259⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5805 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3049 127),(R (R (R Z6696 u54 54) u110 110) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4091 u76 76),(R (R (R Z7838 u54 54) u110 110) u118 118),(R Z481 u42 42)⟩,⟨Z1377,(R Z5053 u76 76),Z1377,Z1377⟩,⟨(R Z2342 u110 110),(R Z6015 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3232 63),(R (R (R Z6879 u54 54) u110 110) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z705,(R Z4590 u102 102),Z705,Z705⟩,⟨(R u22 Z1518 22),(R Z5475 u102 102),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2551 49),(R Z6199 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3418,(R Z7044 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,Z7294,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4860,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6535,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3880,Z7640,(R u79 Z328 79)⟩,⟨Z1290,(R Z4978 u76 76),Z1290,Z1290⟩,⟨(R u106 Z2116 106),Z5831,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u44 Z3088 44),Z6721,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4154 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1406 32),Z5125,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2370 u42 42),Z6054,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3257 127),(R (R Z6913 u82 82) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4680,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z5517,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u113 Z2632 113),(R Z6230 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3501,Z7106,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R (R Z7172 u54 54) u118 118),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R Z4738 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1761 u102 102),(R Z5556 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2687,Z6338,Z2687,Z2687⟩⟩,⟨⟨(R Z189 u76 76),Z3746,(R (R Z7395 u54 54) u118 118),(R Z189 u76 76)⟩,⟨(R u22 Z1093 22),Z4892,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1933,Z5763,Z1933,Z1933⟩,⟨(R Z2986 u42 42),Z6590,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z390,Z4038,(R Z7701 u110 110),Z390⟩,⟨Z1315,(R Z5016 u76 76),Z1315,Z1315⟩,⟨Z2231,Z5954,Z2231,Z2231⟩,⟨(R u63 Z3137 63),Z6769,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4386 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1481,(R Z5164 u102 102),Z1481,Z1481⟩,⟨(R u49 Z2512 49),Z6123,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3295 127),Z6979,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R (R (R Z7225 u54 54) u82 82) u118 118),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4764,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1810,Z5580,Z1810,Z1810⟩,⟨(R u113 Z2745 113),(R (R Z6442 u54 54) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z249,Z3797,(R (R Z7488 u54 54) u118 118),Z249⟩,⟨(R u88 Z1165 88),(R Z4911 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2061 104),Z5786,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z3007 106),(R Z6658 u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4075 u76 76),(R (R (R Z7764 u54 54) u110 110) u118 118),(R u65 Z440 65)⟩,⟨Z1343,(R Z5035 u76 76),Z1343,Z1343⟩,⟨(R u44 Z2262 44),Z5990,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3200,(R (R Z6827 u54 54) u118 118),Z3200,Z3200⟩⟩,⟨⟨Z682,Z4500,Z682,Z682⟩,⟨(R u32 Z1504 32),Z5421,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2534 113),(R (R Z6163 u54 54) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3355,(R (R Z7025 u54 54) u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R Z7256 u82 82),(R u65 Z68 65)⟩,⟨(R u84 Z951 84),Z4825,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u44 Z1838 44),(R Z5620 u102 102),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u127 Z2852 127),(R (R Z6486 u54 54) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3854,(R (R Z7610 u54 54) u118 118),(R (R Z298 u86 86) u102 102)⟩,⟨Z1265,(R Z4962 u76 76),Z1265,Z1265⟩,⟨Z2083,(R Z5809 u102 102),Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R (R Z6703 u54 54) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4104 u76 76),(R Z7850 u110 110),(R Z485 u42 42)⟩,⟨Z1387,(R Z5093 u102 102),Z1387,Z1387⟩,⟨Z2347,(R (R Z6022 u54 54) u118 118),Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R Z6884 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z714,(R Z4608 u102 102),Z714,Z714⟩,⟨Z1533,Z5484,Z1533,Z1533⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6204 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3455,Z7055,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,Z7321,(R u65 Z130 65)⟩,⟨(R u22 Z1025 22),Z4866,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1886,(R Z5675 u102 102),Z1886,Z1886⟩,⟨(R u49 Z2930 49),Z6546,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3886,Z7649,(R u79 Z341 79)⟩,⟨Z1294,(R Z4985 u76 76),Z1294,Z1294⟩,⟨(R u106 Z2172 106),Z5853,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3101,(R Z6731 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z556 79),Z4174,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1418 u20 20),Z5136,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6066,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z6920,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4694,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5522,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6256,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,Z7117,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R (R Z7184 u82 82) u110 110),(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4743 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1786,Z5561,Z1786,Z1786⟩,⟨(R u84 Z2691 84),Z6404,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3760,(R (R Z7421 u54 54) u118 118),(R u1 Z213 1)⟩,⟨Z1129,Z4896,Z1129,Z1129⟩,⟨(R (R Z1950 u40 40) u54 54),Z5774,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R Z2991 u42 42),(R (R Z6596 u54 54) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4046,(R (R Z7710 u54 54) u118 118),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1321,(R Z5020 u76 76),Z1321,Z1321⟩,⟨(R Z2238 u108 108),(R Z5963 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),Z6785,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4410,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,Z5179,Z1491,Z1491⟩,⟨(R u49 Z2518 49),Z6134,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,Z6983,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R Z7229 u82 82),(R u1 Z38 1)⟩,⟨(R u22 Z882 22),(R Z4804 u102 102),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1815,Z5584,Z1815,Z1815⟩,⟨(R u63 Z2811 63),Z6450,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u22 Z261 22),Z3826,Z7577,(R u22 Z261 22)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4916 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2065 104),(R Z5791 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u106 Z3011 106),Z6663,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4083 u76 76),(R (R Z7774 u54 54) u118 118),(R u65 Z449 65)⟩,⟨Z1361,(R Z5045 u76 76),Z1361,Z1361⟩,⟨(R u44 (R Z2266 u42 42) 44),Z5995,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨Z3210,Z6836,Z3210,Z3210⟩⟩,⟨⟨Z691,Z4510,Z691,Z691⟩,⟨Z1510,Z5441,Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R Z6172 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,(R (R Z7034 u54 54) u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,(R (R (R Z7270 u54 54) u82 82) u118 118),(R u1 Z90 1)⟩,⟨Z969,Z4836,Z969,Z969⟩,⟨(R u104 Z1850 104),Z5630,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6492,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u15 Z305 15),Z3866,(R (R Z7630 u54 54) u118 118),(R u15 Z305 15)⟩,⟨Z1274,(R Z4969 u76 76),Z1274,Z1274⟩,⟨(R Z2104 u42 42),(R Z5813 u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3068,(R (R Z6711 u54 54) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u106 Z503 106),(R Z4108 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1392,Z5103,Z1392,Z1392⟩,⟨Z2356,Z6028,Z2356,Z2356⟩,⟨(R u127 Z3249 127),Z6891,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4618 u102 102),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5497,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2597 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R (R Z7080 u54 54) u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3719,Z7334,Z159⟩,⟨Z1063,(R Z4871 u102 102),Z1063,Z1063⟩,⟨Z1897,(R Z5679 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2943 113),Z6558,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,(R Z3976 u76 76),(R (R Z7658 u54 54) u118 118),Z349⟩,⟨Z1298,(R Z4989 u76 76),Z1298,Z1298⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5858,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3112,(R Z6744 u110 110),Z3112,Z3112⟩⟩,⟨⟨(R u44 Z574 44),Z4184,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u84 Z1435 84),Z5151,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6090,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),Z6931,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5542 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2658,(R (R Z6287 u54 54) u118 118),Z2658,Z2658⟩,⟨Z3531,Z7127,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R (R (R Z7200 u54 54) u82 82) u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R Z4748 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1791,Z5565,Z1791,Z1791⟩,⟨Z2700,Z6412,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z227 65),Z3764,Z7441,(R u65 Z227 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4900,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2001 u40 40),Z5778,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z2997 106),Z6608,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z406,(R Z4061 u76 76),(R (R (R Z7728 u54 54) u110 110) u118 118),Z406⟩,⟨Z1330,(R (R Z5025 u76 76) u102 102),Z1330,Z1330⟩,⟨(R u44 Z2248 44),Z5978,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3163 127),(R Z6814 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4434 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1495,Z5185,Z1495,Z1495⟩,⟨(R u113 Z2526 113),Z6146,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3323,Z6991,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7237 u82 82),(R u1 Z42 1)⟩,⟨Z935,Z4812,Z935,Z935⟩,⟨Z1821,(R Z5608 u102 102),Z1821,Z1821⟩,⟨(R u127 Z2834 127),Z6459,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u22 Z266 22),Z3831,(R (R Z7586 u54 54) u118 118),(R u22 Z266 22)⟩,⟨Z1235,(R Z4920 u76 76),Z1235,Z1235⟩,⟨(R u104 Z2075 104),(R Z5795 u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z3025 63),Z6672,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R (R Z4087 u76 76) u102 102),(R (R Z7796 u54 54) u118 118),Z459⟩,⟨Z1369,(R Z5049 u76 76),Z1369,Z1369⟩,⟨Z2317,Z6006,Z2317,Z2317⟩,⟨(R Z3226 u110 110),(R (R Z6846 u54 54) u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z696,Z4578,Z696,Z696⟩,⟨(R u32 (R u22 Z1514 22) 32),Z5469,(R u32 (R u22 Z1514 22) 32),(R u32 (R u22 Z1514 22) 32)⟩,⟨(R u49 Z2544 49),(R Z6190 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3410,(R Z7040 u82 82),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R (R Z7289 u82 82) u110 110),(R u65 Z115 65)⟩,⟨(R u84 Z1004 84),Z4845,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1857 104),Z5652,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z6526 u54 54) u118 118),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z315 15),Z3875,Z7634,(R u15 Z315 15)⟩,⟨Z1286,(R Z4974 u76 76),Z1286,Z1286⟩,⟨(R u106 Z2110 106),Z5823,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u44 Z3081 44),Z6715,(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨Z512,(R Z4118 u76 76),Z512,Z512⟩,⟨Z1398,Z5112,Z1398,Z1398⟩,⟨Z2363,(R Z6036 u82 82),Z2363,Z2363⟩,⟨(R u127 Z3253 127),(R Z6905 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4638,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5509,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6223 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,Z7097,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3726,(R (R Z7351 u54 54) u118 118),(R Z165 u20 20)⟩,⟨(R Z1070 u86 86),(R Z4875 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1917,Z5707,Z1917,Z1917⟩,⟨(R u113 Z2953 113),(R (R Z6564 u54 54) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3998,(R (R (R Z7683 u54 54) u110 110) u118 118),(R Z374 u24 24)⟩,⟨Z1302,(R Z4994 u76 76),Z1302,Z1302⟩,⟨Z2189,Z5863,Z2189,Z2189⟩,⟨(R Z3120 u108 108),(R Z6751 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u44 Z583 44),Z4322,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1456,Z5155,Z1456,Z1456⟩,⟨(R u44 Z2466 44),Z6098,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3269 63),Z6961,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4720,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,Z5547,Z1712,Z1712⟩,⟨(R Z2670 u20 20),Z6299,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3539,Z7136,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3560,(R (R (R Z7168 u54 54) u110 110) u118 118),(R u1 Z6 1)⟩,⟨(R u15 Z759 15),(R Z4733 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1737 u42 42),(R Z5553 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2681,Z6311,Z2681,Z2681⟩⟩,⟨⟨(R u84 Z179 84),Z3739,(R (R Z7368 u54 54) u118 118),(R u84 Z179 84)⟩,⟨(R u22 Z1081 22),Z4882,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1923,(R Z5758 u102 102),Z1923,Z1923⟩,⟨Z2966,Z6579,Z2966,Z2966⟩⟩,⟨⟨(R u88 Z382 88),Z4026,Z7694,(R u88 Z382 88)⟩,⟨Z1307,(R (R Z5012 u76 76) u102 102),Z1307,Z1307⟩,⟨Z2215,Z5870,Z2215,Z2215⟩,⟨(R u63 Z3126 63),(R Z6761 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4354,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1478,(R Z5161 u102 102),Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z6118,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z6973,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7218 u82 82),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4758,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1801,Z5577,Z1801,Z1801⟩,⟨(R u113 Z2739 113),(R Z6434 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R (R Z7466 u54 54) u118 118),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),(R Z4907 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2009 104),Z5783,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3004,(R (R Z6623 u54 54) u118 118),Z3004,Z3004⟩⟩,⟨⟨Z429,(R Z4071 u76 76),(R (R Z7739 u54 54) u118 118),Z429⟩,⟨(R Z1339 u82 82),(R Z5032 u76 76),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u44 Z2259 44),Z5984,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3177,Z6820,Z3177,Z3177⟩⟩,⟨⟨Z669,Z4466,Z669,Z669⟩,⟨(R u32 Z1501 32),Z5190,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2531 113),Z6158,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R Z7005 u110 110),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R Z7247 u82 82),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),Z4822,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u44 Z1832 44),Z5616,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u127 Z2847 127),(R Z6480 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3847,(R Z7601 u110 110),(R Z295 u102 102)⟩,⟨Z1260,(R Z4958 u76 76),Z1260,Z1260⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5806 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3050 127),(R Z6698 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4097 u76 76),(R (R Z7840 u54 54) u118 118),(R Z482 u42 42)⟩,⟨Z1381,(R Z5054 u76 76),Z1381,Z1381⟩,⟨(R Z2343 u110 110),(R Z6016 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3234 63),(R Z6880 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z708,(R Z4598 u102 102),Z708,Z708⟩,⟨Z1519,(R Z5477 u102 102),Z1519,Z1519⟩,⟨(R u113 Z2569 113),(R Z6200 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,(R Z7050 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3699,Z7295,(R u65 Z127 65)⟩,⟨(R u84 Z1016 84),Z4863,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1873,Z5671,Z1873,Z1873⟩,⟨Z2912,Z6536,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),Z3881,(R (R Z7641 u54 54) u118 118),(R u79 Z331 79)⟩,⟨Z1291,(R Z4981 u76 76),Z1291,Z1291⟩,⟨Z2135,Z5832,Z2135,Z2135⟩,⟨(R u44 Z3091 44),(R Z6727 u110 110),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4158,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1407 32),Z5128,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2371 u42 42),Z6056,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3258 127),(R Z6914 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4686,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5518,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2633 113),Z6235,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,Z7107,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R Z7176 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R Z4739 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1765,(R Z5557 u102 102),Z1765,Z1765⟩,⟨(R u84 Z2688 84),(R (R Z6342 u54 54) u118 118),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z194,Z3756,(R (R Z7397 u54 54) u118 118),Z194⟩,⟨(R (R (R u22 Z1099 22) u24 24) u54 54),Z4893,(R (R (R u22 Z1099 22) u24 24) u54 54),(R (R (R u22 Z1099 22) u24 24) u54 54)⟩,⟨Z1942,Z5764,Z1942,Z1942⟩,⟨(R Z2988 u42 42),Z6591,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u88 Z391 88),Z4042,Z7702,(R u88 Z391 88)⟩,⟨Z1317,(R Z5017 u76 76),Z1317,Z1317⟩,⟨Z2235,Z5958,Z2235,Z2235⟩,⟨(R u63 Z3138 63),(R (R Z6777 u54 54) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4400,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1482,Z5166,Z1482,Z1482⟩,⟨(R u49 Z2514 49),Z6126,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3296 127),(R (R Z6980 u54 54) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R Z7226 u82 82),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4766,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1812,Z5581,Z1812,Z1812⟩,⟨(R Z2750 u118 118),(R (R Z6444 u54 54) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u22 Z250 22),Z3799,Z7567,(R u22 Z250 22)⟩,⟨Z1167,(R (R Z4912 u76 76) u102 102),Z1167,Z1167⟩,⟨(R u104 Z2062 104),Z5787,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u106 Z3008 106),(R Z6659 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4076 u76 76),(R (R Z7766 u54 54) u118 118),(R u65 Z441 65)⟩,⟨Z1344,(R Z5042 u76 76),Z1344,Z1344⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5991,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R Z3201 u54 54),Z6829,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z688,Z4502,Z688,Z688⟩,⟨(R u22 Z1505 22),Z5427,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2535 113),(R (R Z6164 u54 54) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,(R Z7031 u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R (R Z7261 u82 82) u110 110),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z4828,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1845 104),(R Z5621 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2855,(R (R Z6487 u54 54) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3860,(R Z7627 u110 110),(R (R Z299 u86 86) u102 102)⟩,⟨Z1267,(R Z4964 u76 76),Z1267,Z1267⟩,⟨Z2095,(R Z5810 u102 102),Z2095,Z2095⟩,⟨(R u127 Z3061 127),(R (R Z6704 u54 54) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4105 u76 76),(R (R (R Z7851 u54 54) u110 110) u118 118),(R u106 Z492 106)⟩,⟨Z1388,Z5094,Z1388,Z1388⟩,⟨Z2350,(R (R Z6023 u54 54) u118 118),Z2350,Z2350⟩,⟨(R u63 Z3244 63),Z6885,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z718,(R Z4610 u102 102),Z718,Z718⟩,⟨Z1536,Z5486,Z1536,Z1536⟩,⟨Z2594,(R Z6210 u82 82),Z2594,Z2594⟩,⟨Z3456,Z7057,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3706,(R (R Z7330 u54 54) u118 118),Z139⟩,⟨(R u22 Z1027 22),Z4867,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1893,(R Z5676 u102 102),Z1893,Z1893⟩,⟨(R u49 Z2932 49),Z6547,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3895,(R (R Z7650 u54 54) u118 118),(R u79 Z343 79)⟩,⟨Z1295,(R Z4986 u76 76),Z1295,Z1295⟩,⟨(R u106 Z2182 106),Z5855,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3106,Z6735,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z557 79),Z4176,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1422 84),Z5137,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6070,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3262 127),Z6921,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4696,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5528,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R Z6280 u110 110),Z2645,Z2645⟩,⟨Z3525,Z7118,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R (R (R Z7186 u54 54) u82 82) u118 118),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R Z4745 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1787,Z5562,Z1787,Z1787⟩,⟨(R u84 Z2692 84),Z6406,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,Z7422,(R u65 Z221 65)⟩,⟨Z1141,Z4897,Z1141,Z1141⟩,⟨Z1977,Z5775,Z1977,Z1977⟩,⟨Z2992,Z6598,Z2992,Z2992⟩⟩,⟨⟨(R u104 Z397 104),Z4047,(R Z7719 u110 110),(R u104 Z397 104)⟩,⟨Z1324,(R (R Z5021 u76 76) u102 102),Z1324,Z1324⟩,⟨(R Z2240 u108 108),(R Z5964 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),(R Z6789 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4413,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1492,Z5181,Z1492,Z1492⟩,⟨(R u49 Z2522 49),Z6135,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3318,Z6986,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R (R Z7234 u82 82) u110 110),(R u1 Z39 1)⟩,⟨(R Z888 u20 20),Z4808,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1817,Z5585,Z1817,Z1817⟩,⟨(R u63 Z2814 63),Z6454,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z262,Z3827,Z7578,Z262⟩,⟨(R u88 Z1218 88),(R Z4917 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2066 104),(R Z5792 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3013,(R (R Z6667 u54 54) u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z450 65),(R Z4084 u76 76),(R (R (R Z7792 u54 54) u110 110) u118 118),(R u65 Z450 65)⟩,⟨(R Z1364 u31 31),(R Z5046 u76 76),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2300,Z5998,Z2300,Z2300⟩,⟨Z3216,(R (R Z6837 u54 54) u118 118),Z3216,Z3216⟩⟩,⟨⟨Z692,(R Z4554 u102 102),Z692,Z692⟩,⟨(R u32 (R u22 Z1511 22) 32),Z5444,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R u113 Z2540 113),(R Z6182 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,(R (R Z7036 u54 54) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R (R (R Z7281 u54 54) u82 82) u118 118),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4837,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z1851 104),Z5640,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z6494,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,Z7631,(R u15 Z308 15)⟩,⟨Z1282,(R (R Z4970 u76 76) u102 102),Z1282,Z1282⟩,⟨(R Z2105 u42 42),(R Z5814 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3071,(R (R Z6712 u54 54) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z504 106),(R Z4112 u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1393,Z5105,Z1393,Z1393⟩,⟨Z2357,Z6030,Z2357,Z2357⟩,⟨(R u127 Z3250 127),(R (R Z6899 u54 54) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z722 u110 110),Z4626,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1549 u96 96),Z5503,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2598 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z7081,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3721,(R (R Z7341 u54 54) u118 118),(R Z162 u20 20)⟩,⟨Z1064,(R Z4872 u102 102),Z1064,Z1064⟩,⟨Z1911,Z5702,Z1911,Z1911⟩,⟨(R u113 Z2946 113),Z6559,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,Z3978,(R (R Z7665 u54 54) u118 118),Z353⟩,⟨Z1299,(R Z4990 u76 76),Z1299,Z1299⟩,⟨(R (R u106 Z2186 106) u108 108),Z5859,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3115,(R (R Z6746 u54 54) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z579,Z4186,Z579,Z579⟩,⟨(R (R Z1443 u76 76) u96 96),Z5152,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6094 u54 54) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z6944 u54 54) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4714,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5543,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,(R (R Z6288 u54 54) u118 118),Z2664,Z2664⟩,⟨Z3533,(R Z7133 u110 110),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R Z7201 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),(R Z4749 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1796,Z5573,Z1796,Z1796⟩,⟨(R u49 Z2712 49),Z6414,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R (R Z7442 u54 54) u118 118),(R u65 Z232 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4901,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2002 u40 40),Z5779,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2998,(R Z6615 u110 110),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z414 1),(R Z4062 u76 76),(R Z7729 u110 110),(R u1 Z414 1)⟩,⟨Z1333,(R (R Z5026 u76 76) u102 102),Z1333,Z1333⟩,⟨(R u44 Z2249 44),Z5979,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3164 127),(R (R Z6816 u54 54) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4438,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1496,Z5186,Z1496,Z1496⟩,⟨(R u113 Z2527 113),Z6147,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R Z6997 u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R Z7238 u82 82),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),Z4813,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,Z5609,Z1822,Z1822⟩,⟨(R u127 Z2837 127),Z6463,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u22 Z267 22),Z3832,Z7587,(R u22 Z267 22)⟩,⟨Z1236,(R Z4952 u76 76),Z1236,Z1236⟩,⟨(R u104 Z2076 104),(R Z5802 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3031 63),(R Z6690 u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z465,(R (R Z4088 u76 76) u102 102),(R (R (R Z7813 u54 54) u110 110) u118 118),Z465⟩,⟨Z1370,(R Z5050 u76 76),Z1370,Z1370⟩,⟨Z2318,Z6007,Z2318,Z2318⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z6854 u54 54) u118 118),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z697,Z4582,Z697,Z697⟩,⟨(R u32 (R u22 Z1515 22) 32),Z5471,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u49 Z2545 49),(R Z6194 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,(R Z7041 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R (R (R Z7290 u54 54) u82 82) u118 118),(R u65 Z116 65)⟩,⟨(R u84 Z1006 84),Z4847,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1860,(R Z5663 u102 102),Z1860,Z1860⟩,⟨(R u88 Z2892 88),(R (R Z6527 u54 54) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z317 15),Z3877,Z7635,(R u15 Z317 15)⟩,⟨Z1287,(R Z4975 u76 76),Z1287,Z1287⟩,⟨(R u106 Z2112 106),Z5824,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u44 Z3085 44),Z6718,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4120 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1400 32),Z5113,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2364,Z6042,Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R Z6906 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4646,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5511,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),(R (R (R Z6226 u54 54) u82 82) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,Z7098,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3729,Z7352,(R Z166 u20 20)⟩,⟨(R Z1071 u86 86),Z4877,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1918 u102 102),(R Z5753 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2955 113),Z6566,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4002,(R Z7684 u110 110),(R (R Z376 u24 24) u40 40)⟩,⟨Z1303,(R Z4998 u76 76),Z1303,Z1303⟩,⟨(R u44 Z2191 44),Z5864,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3121 u108 108),(R Z6752 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u44 Z584 44),Z4330,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1468 u31 31),Z5156,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u44 Z2467 44),(R Z6102 u82 82),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6967 u110 110),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4724,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1733 u42 42),Z5548,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2671 u20 20),Z6302,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3540,(R (R Z7143 u54 54) u118 118),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3561,(R (R Z7170 u54 54) u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R Z4736 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z1752 106),(R Z5554 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u84 Z2682 84),Z6314,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u84 Z183 84),Z3742,(R (R Z7375 u54 54) u118 118),(R u84 Z183 84)⟩,⟨(R u22 Z1082 22),Z4889,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1929,(R Z5759 u102 102),Z1929,Z1929⟩,⟨Z2972,(R Z6586 u110 110),Z2972,Z2972⟩⟩,⟨⟨(R u88 Z385 88),Z4030,(R (R Z7695 u54 54) u118 118),(R u88 Z385 88)⟩,⟨Z1308,(R Z5013 u76 76),Z1308,Z1308⟩,⟨Z2229,Z5871,Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R (R (R Z6762 u54 54) u82 82) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4366,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,(R Z5162 u102 102),Z1479,Z1479⟩,⟨(R u49 Z2510 49),Z6119,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),Z6976,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R (R Z7223 u82 82) u110 110),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4759 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,Z5578,Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6438,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3793,(R (R (R Z7484 u54 54) u110 110) u118 118),Z244⟩,⟨(R u88 Z1161 88),(R Z4908 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2010 104),Z5784,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 Z3005 106),(R (R Z6624 u54 54) u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4072 u76 76),(R (R Z7746 u54 54) u118 118),(R u65 Z434 65)⟩,⟨(R Z1340 u82 82),(R Z5033 u76 76),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u44 Z2260 44),Z5986,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3196,(R Z6825 u110 110),Z3196,Z3196⟩⟩,⟨⟨Z671,(R Z4478 u102 102),Z671,Z671⟩,⟨(R u32 (R u22 Z1502 22) 32),Z5191,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u113 Z2532 113),Z6159,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R (R Z7007 u54 54) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R (R Z7253 u82 82) u110 110),(R u65 Z65 65)⟩,⟨(R u84 Z949 84),Z4823,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u44 Z1833 44),(R Z5617 u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u127 Z2849 127),Z6482,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3848,(R (R Z7603 u54 54) u118 118),(R (R Z296 u86 86) u102 102)⟩,⟨Z1262,(R Z4960 u76 76),Z1262,Z1262⟩,⟨(R u104 Z2081 104),(R Z5807 u102 102),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z3051 127),(R Z6700 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4098 u76 76),(R (R Z7842 u54 54) u118 118),(R Z483 u42 42)⟩,⟨Z1382,(R Z5055 u76 76),Z1382,Z1382⟩,⟨(R Z2344 u110 110),Z6018,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3235 63),(R (R Z6881 u54 54) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z709,(R Z4602 u102 102),Z709,Z709⟩,⟨(R u22 Z1520 22),(R Z5478 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2570 113),(R Z6202 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3434,(R (R (R Z7051 u54 54) u82 82) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,Z7296,(R u65 Z128 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4864,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1874,(R Z5672 u102 102),Z1874,Z1874⟩,⟨(R u49 Z2920 49),Z6539,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3884,Z7642,(R u79 Z335 79)⟩,⟨Z1292,(R (R Z4982 u76 76) u102 102),Z1292,Z1292⟩,⟨(R u106 Z2170 106),Z5833,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3093,Z6728,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z551 79),Z4168,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1410,(R Z5129 u102 102),Z1410,Z1410⟩,⟨Z2401,Z6062,Z2401,Z2401⟩,⟨(R u127 Z3259 127),(R (R (R Z6915 u54 54) u82 82) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4688,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5519,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u113 Z2634 113),Z6244,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3506,(R Z7114 u110 110),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R Z7177 u82 82),(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4741 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1770,(R Z5558 u102 102),Z1770,Z1770⟩,⟨(R u84 Z2689 84),(R (R Z6344 u54 54) u118 118),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3758,Z7411,(R u1 Z200 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),Z4894,(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨(R (R Z1947 u40 40) u54 54),Z5766,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R Z2989 u42 42),(R (R Z6594 u54 54) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u104 Z392 104),Z4044,(R (R Z7703 u54 54) u118 118),(R u104 Z392 104)⟩,⟨Z1318,(R Z5018 u76 76),Z1318,Z1318⟩,⟨(R Z2236 u108 108),Z5959,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),Z6782,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4406,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1483,Z5170,Z1483,Z1483⟩,⟨(R u49 Z2515 49),Z6130,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),Z6981,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R Z7227 u82 82),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4767,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1813,Z5582,Z1813,Z1813⟩,⟨Z2806,Z6446,Z2806,Z2806⟩⟩,⟨⟨Z256,Z3800,(R Z7574 u110 110),Z256⟩,⟨Z1181,(R Z4913 u76 76),Z1181,Z1181⟩,⟨(R u104 Z2063 104),Z5788,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3009,(R Z6660 u110 110),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z446 65),(R Z4081 u76 76),(R (R Z7768 u54 54) u118 118),(R u65 Z446 65)⟩,⟨Z1349,(R Z5043 u76 76),Z1349,Z1349⟩,⟨(R u44 (R Z2264 u42 42) 44),Z5992,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R Z3202 u54 54),Z6830,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z689,Z4506,Z689,Z689⟩,⟨Z1507,Z5429,Z1507,Z1507⟩,⟨(R u113 Z2536 113),Z6166,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,(R (R (R Z7032 u54 54) u110 110) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3666,(R (R (R Z7263 u54 54) u82 82) u118 118),(R Z87 u82 82)⟩,⟨Z961,(R Z4829 u102 102),Z961,Z961⟩,⟨Z1847,(R Z5622 u102 102),Z1847,Z1847⟩,⟨Z2859,(R (R Z6488 u54 54) u118 118),Z2859,Z2859⟩⟩,⟨⟨Z300,Z3861,(R (R (R Z7628 u54 54) u110 110) u118 118),Z300⟩,⟨Z1268,(R Z4965 u76 76),Z1268,Z1268⟩,⟨Z2096,(R Z5811 u102 102),Z2096,Z2096⟩,⟨(R u127 Z3062 127),Z6706,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4106 u76 76),(R (R Z7852 u54 54) u118 118),(R u106 Z495 106)⟩,⟨Z1389,Z5098,Z1389,Z1389⟩,⟨Z2351,(R (R Z6024 u54 54) u118 118),Z2351,Z2351⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6889,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4614 u102 102),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1545,Z5487,Z1545,Z1545⟩,⟨(R u49 Z2595 49),(R Z6211 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,(R (R Z7066 u54 54) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z7332,Z141⟩,⟨Z1037,(R Z4868 u102 102),Z1037,Z1037⟩,⟨Z1894,(R Z5677 u102 102),Z1894,Z1894⟩,⟨Z2935,Z6548,Z2935,Z2935⟩⟩,⟨⟨(R u79 Z344 79),Z3971,(R Z7656 u110 110),(R u79 Z344 79)⟩,⟨Z1296,(R Z4987 u76 76),Z1296,Z1296⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5856,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3108,Z6737,Z3108,Z3108⟩⟩,⟨⟨(R Z562 u76 76),Z4178,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1424,(R Z5148 u102 102),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6078,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),Z6922,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4698,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5530,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z6283,Z2647,Z2647⟩,⟨Z3527,Z7125,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z7189 u82 82),(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4746 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1788,Z5563,Z1788,Z1788⟩,⟨(R u84 Z2693 84),Z6410,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3762,Z7423,(R u65 Z225 65)⟩,⟨Z1142,Z4898,Z1142,Z1142⟩,⟨(R Z1998 u40 40),Z5776,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u106 Z2994 106),Z6600,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4049 u76 76),Z7720,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1326,(R (R Z5023 u76 76) u102 102),Z1326,Z1326⟩,⟨Z2241,Z5970,Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R (R Z6791 u54 54) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4415,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1493,Z5183,Z1493,Z1493⟩,⟨(R u49 Z2524 49),Z6139,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,Z6989,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R Z7235 u82 82),(R u1 Z40 1)⟩,⟨Z917,Z4809,Z917,Z917⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u63 Z2815 63),Z6456,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u22 Z263 22),Z3829,(R Z7584 u110 110),(R u22 Z263 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4918 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 Z2073 104),(R Z5793 u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3018,(R (R Z6668 u54 54) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4085 u76 76) u102 102),(R Z7793 u110 110),(R u65 Z452 65)⟩,⟨(R Z1366 u31 31),(R Z5047 u76 76),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2303,Z5999,Z2303,Z2303⟩,⟨(R (R Z3224 u110 110) u118 118),Z6839,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z694,Z4566,Z694,Z694⟩,⟨(R u32 Z1512 32),(R Z5464 u102 102),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2541,(R Z6184 u82 82),Z2541,Z2541⟩,⟨Z3397,(R Z7037 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3677,(R (R Z7287 u82 82) u110 110),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4839,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1854,Z5648,Z1854,Z1854⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z6518 u110 110),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,(R (R Z7632 u54 54) u118 118),(R u15 Z309 15)⟩,⟨Z1283,(R Z4971 u76 76),Z1283,Z1283⟩,⟨(R Z2107 u42 42),(R Z5815 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3073,Z6713,Z3073,Z3073⟩⟩,⟨⟨(R u106 Z505 106),(R Z4114 u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1394,(R Z5106 u102 102),Z1394,Z1394⟩,⟨Z2358,Z6032,Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z6901 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z723 u110 110),Z4630,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5504,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2607 49),(R (R Z6220 u82 82) u110 110),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3488,Z7095,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z163,Z3724,Z7344,Z163⟩,⟨Z1065,(R Z4873 u102 102),Z1065,Z1065⟩,⟨Z1912,Z5703,Z1912,Z1912⟩,⟨(R u113 Z2947 113),(R (R Z6562 u54 54) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z354,Z3990,(R Z7674 u110 110),Z354⟩,⟨Z1300,(R Z4992 u76 76),Z1300,Z1300⟩,⟨(R (R u106 Z2187 106) u110 110),Z5860,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3118 u108 108),Z6747,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u44 Z580 44),Z4188,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1447,Z5153,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6095 u54 54) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),Z6959,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4716,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5545,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,Z6292,Z2668,Z2668⟩,⟨Z3536,Z7134,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7215 u82 82),(R u65 Z27 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4750 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1797,Z5574,Z1797,Z1797⟩,⟨(R u49 Z2717 49),Z6416,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7443,(R u65 Z233 65)⟩,⟨(R Z1155 u31 31),Z4902,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u104 Z2004 104),Z5780,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3001 106),(R Z6616 u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4068 u76 76),(R (R Z7730 u54 54) u118 118),(R u1 Z415 1)⟩,⟨(R Z1335 u82 82),(R (R Z5027 u76 76) u102 102),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u44 Z2250 44),Z5980,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3165 127),Z6817,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4454,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1497,Z5187,Z1497,Z1497⟩,⟨(R u113 Z2528 113),(R Z6154 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z6998,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R (R Z7244 u82 82) u110 110),(R u1 Z44 1)⟩,⟨(R Z939 u20 20),Z4816,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u44 Z1826 44),Z5613,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u127 Z2840 127),Z6464,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,Z3837,Z7594,Z275⟩,⟨Z1247,(R Z4953 u76 76),Z1247,Z1247⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5803 u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u63 Z3037 63),(R (R (R Z6694 u54 54) u110 110) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,(R Z4089 u76 76),(R (R Z7815 u54 54) u118 118),Z471⟩,⟨Z1371,(R Z5051 u76 76),Z1371,Z1371⟩,⟨Z2319,Z6008,Z2319,Z2319⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z6861 u54 54) u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨Z702,Z4584,Z702,Z702⟩,⟨(R u32 Z1516 32),Z5472,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2549 49),(R Z6196 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3413,(R Z7042 u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R Z7291 u82 82),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4848,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z1863 104),Z5664,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6528 u54 54) u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3878,Z7637,(R u15 Z318 15)⟩,⟨Z1288,(R Z4976 u76 76),Z1288,Z1288⟩,⟨(R u106 Z2113 106),Z5826,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3086,Z6719,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),Z4130,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1401 32),Z5114,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2368,Z6050,Z2368,Z2368⟩,⟨(R u127 Z3255 127),(R Z6907 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4676,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5512 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2623 113),(R (R (R Z6227 u54 54) u82 82) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,Z7104,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3732,Z7353,(R Z167 u20 20)⟩,⟨(R Z1072 u86 86),Z4878,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1919 u102 102),(R Z5755 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2956 113),Z6568,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4010,(R (R Z7685 u54 54) u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1304,(R Z4999 u76 76),Z1304,Z1304⟩,⟨(R u44 Z2193 44),Z5865,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3122 u108 108),(R Z6753 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4334 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1469 u31 31),(R Z5157 u102 102),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2478 u40 40),(R Z6103 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),(R (R Z6969 u54 54) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4726,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1734 u42 42),Z5549,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2672 u20 20),Z6303,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3542,Z7144,Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41484 ok41484)
