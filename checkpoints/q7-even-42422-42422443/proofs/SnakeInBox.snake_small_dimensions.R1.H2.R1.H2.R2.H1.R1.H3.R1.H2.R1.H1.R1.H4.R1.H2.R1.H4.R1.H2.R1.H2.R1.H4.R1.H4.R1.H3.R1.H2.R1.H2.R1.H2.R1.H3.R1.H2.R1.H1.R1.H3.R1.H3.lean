import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s38226 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375389) (lf 9002749773083725561864) (lf 90117)) (node (lf 1564827) (lf 1116985074618007587) (lf 909834881834975280) (lf 1564827)) (node (lf 1630403) (lf 123158187999256) (lf 1630403) (lf 1630403)) (node (lf 16711983273) (lf 8265123247394833252438) (lf 16711983273) (lf 16711983273))) (node (node (lf 22541666230281) (lf 3424585) (lf 7305649320498383061004) (lf 22541666230281)) (node (lf 22542605918217) (lf 105565598990371) (lf 8707809066472044118084) (lf 22542605918217)) (node (lf 999912930287337614) (lf 837764099965665320) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 70926084186161) (lf 860277698713649172) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13892706439) (lf 3309941) (lf 7453286327881157722132) (lf 13892706439)) (node (lf 1071961176664260750) (lf 1117010368419266646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248573974) (lf 954865387127341114) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 93464864358442) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 11544059928) (lf 972886382169604132) (lf 14429642887)) (node (lf 2040001) (lf 7896026197850478526480) (lf 2040001) (lf 2040001)) (node (lf 1585337444088922144) (lf 1080969475899916342) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056831) (lf 108858027147334) (lf 1056831) (lf 1056831)))) (node (node (node (lf 1204363) (lf 3309861) (lf 74772159791112) (lf 1204363)) (node (lf 15100813469) (lf 117660831809622) (lf 118761349333040) (lf 15100813469)) (node (lf 1035945575865442498) (lf 1117012562409111576) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846266603) (lf 105014367084580) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 3342673) (lf 846753701128798220) (lf 2885787659)) (node (lf 10994520702000933650442) (lf 1135014320964337722) (lf 118760812445770) (lf 10994520702000933650442)) (node (lf 50033618231379) (lf 8264961092519480180776) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 945860935041040404) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520417976457) (lf 3506557) (lf 891794095449096212) (lf 88520417976457)) (node (lf 11289920815357227327522) (lf 1135030264486920288) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123159866687700) (lf 1117005968829251662) (lf 123159866687700) (lf 123159866687700)) (node (lf 16712114393) (lf 115461539381296) (lf 16712114393) (lf 16712114393))) (node (node (lf 6107127827) (lf 123156241842200) (lf 91264834207782) (lf 6107127827)) (node (lf 138001394393259) (lf 8855364976076177129488) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 8265096210403906191418) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 14496292944) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 7453367386077380771848) (lf 4630814725)) (node (lf 1315106069458231330) (lf 105564794544174) (lf 9003074055346641010738) (lf 1315106069458231330)) (node (lf 12175256455500754599946) (lf 963864888726962204) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441399517284) (lf 891787499385962504) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 15944059559947) (lf 3473755) (lf 738671705970737172) (lf 15944059559947)) (node (lf 95119232770189) (lf 136352529645688) (lf 95119232770189) (lf 95119232770189)) (node (lf 8929188018558074372242) (lf 8265069178910537269288) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329300565) (lf 891817740586237988) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013723795) (lf 138551552344099) (lf 9003074038853966594068) (lf 12013723795)) (node (lf 16443220147) (lf 1116971880478343184) (lf 16443220147) (lf 16443220147)) (node (lf 14698569883) (lf 1135030262943416416) (lf 14698569883) (lf 14698569883)) (node (lf 16846250203) (lf 882808887433527356) (lf 16846250203) (lf 16846250203))) (node (node (lf 85835946946058649289785356) (lf 927848736091652124) (lf 1062968270456193062) (lf 85835946946058649289785356)) (node (lf 139101174472891) (lf 94568469200920) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693637) (lf 1080981571198910550) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 5460866824533992112136) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 1098953083654373384) (lf 2617434119)) (node (lf 88858040197222780681601030) (lf 105565330522147) (lf 1098997068951617596) (lf 88858040197222780681601030)) (node (lf 1941701) (lf 1080969474155085852) (lf 1941701) (lf 1941701)) (node (lf 7584211023) (lf 860280996711710732) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611119757) (lf 3178861) (lf 6936741465019331723284) (lf 11611119757)) (node (lf 26941189349415) (lf 1135020368882270286) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416787) (lf 954858790057574446) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 860285396503117862) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 927848735286345744) (lf 1062939679261065252) (lf 117108525670547)) (node (lf 30239992635415) (lf 819749699845537808) (lf 30239992635415) (lf 30239992635415)) (node (lf 2072789) (lf 7822347324439237607470) (lf 2072789) (lf 2072789)) (node (lf 16980599021) (lf 107758515519556) (lf 16980599021) (lf 16980599021))) (node (node (lf 270359) (lf 783718697226534947) (lf 891806190077001770) (lf 270359)) (node (lf 1564735) (lf 113261241024536) (lf 1564735) (lf 1564735)) (node (lf 7986798663) (lf 9150566958536455831630) (lf 7986798663) (lf 7986798663)) (node (lf 3293453) (lf 7453151213295266594824) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3490077) (lf 747672310303211528) (lf 155655)) (node (lf 1564815) (lf 107214062059566) (lf 1062957271447273520) (lf 1564815)) (node (lf 11953940565910645915652) (lf 954876376337989656) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131956832239784) (lf 8855446079352376918102) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 79790579942186610048679940) (lf 3260747) (lf 747674509326467084) (lf 79790579942186610048679940)) (node (lf 1333091880732508168) (lf 927843788759089210) (lf 9003074065242245660740) (lf 1333091880732508168)) (node (lf 6510223439) (lf 963864889532268584) (lf 6510223439) (lf 6510223439)) (node (lf 13577380161132323242032) (lf 105013292957716) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 26939175854093) (lf 3408249) (lf 7231970434992514236436) (lf 26939175854093)) (node (lf 62125695688745) (lf 1008926176385433690) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441649815) (lf 1135009372222488634) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693423836756623476) (lf 1062954526829281322) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 18143619751945) (lf 107214866432024) (lf 945846087204864036) (lf 18143619751945)) (node (lf 1531963) (lf 8855274904083629555728) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 8265123229802647207990) (lf 15101272225) (lf 15101272225)) (node (lf 974943) (lf 122610043633734) (lf 974943) (lf 974943)))) (node (node (node (lf 1597587) (lf 3375401) (lf 1098953083654111240) (lf 1597587)) (node (lf 1008911880453062800) (lf 123156846370912) (lf 134154915053616) (lf 1008911880453062800)) (node (lf 5436399685) (lf 6862945485923151052828) (lf 5436399685) (lf 5436399685)) (node (lf 16040943787) (lf 105015306608690) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885902347) (lf 3293523) (lf 8707745985290935238668) (lf 2885902347)) (node (lf 102816082665643) (lf 116561320345684) (lf 118761349333072) (lf 102816082665643)) (node (lf 102157552558725185994768402) (lf 864793394311282728) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 1062954525352886292) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170764) (lf 3408255) (lf 9002902902068126203924) (lf 87970662170764)) (node (lf 12282388627) (lf 1135043458626453624) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007636) (lf 1080980470345105492) (lf 136354476007636) (lf 136354476007636)) (node (lf 2056315) (lf 129755190755376) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 138551552344088) (lf 972880884745601062) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 8265096187314162008080) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 954876383585796174) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 134155384815696) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3326257) (lf 8707745983091911983112) (lf 13221568645)) (node (lf 11611218085) (lf 954858789453594670) (lf 9002893916859104002108) (lf 11611218085)) (node (lf 14698537163) (lf 1116987276057837596) (lf 14698537163) (lf 14698537163)) (node (lf 132507057873069) (lf 118756383121416) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1206980094371930122) (lf 3375457) (lf 7748371182666264117268) (lf 1206980094371930122)) (node (lf 130303739125901) (lf 954876381639639118) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135158341) (lf 9150539916047970631720) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798484) (lf 105014366961700) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161436819) (lf 756694357259911184) (lf 972868789983297572) (lf 14161436819)) (node (lf 1548453) (lf 8043483056850111528976) (lf 1548453) (lf 1548453)) (node (lf 138003407855771) (lf 864791195690647598) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 945860937725395004) (lf 2072701) (lf 2072701))) (node (node (lf 10478020867438799912972) (lf 963877533110681628) (lf 118758664699946) (lf 10478020867438799912972)) (node (lf 103916399599773) (lf 783718697226534936) (lf 103916399599773) (lf 103916399599773)) (node (lf 6778560549) (lf 1080987068757049440) (lf 6778560549) (lf 6778560549)) (node (lf 17248821441) (lf 7231754255613330292744) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208302727) (lf 3277117) (lf 1062968268442927112) (lf 11208302727)) (node (lf 100617059377319) (lf 927841589735833654) (lf 8707755023276515573828) (lf 100617059377319)) (node (lf 129755929673868) (lf 8265069172313467502620) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449731119) (lf 882810539720867852) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3342701) (lf 9002776801278559600660) (lf 3154255887)) (node (lf 61026184060967) (lf 981901280086278228) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564368581) (lf 1116988376643207214) (lf 14564368581) (lf 14564368581)) (node (lf 8121147447) (lf 909832139229970470) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 963877532305375248) (lf 9002812838871671652388) (lf 14295408773)) (node (lf 12282388647) (lf 954857688666898448) (lf 12282388647) (lf 12282388647)) (node (lf 1826911) (lf 8265096203806836424750) (lf 1826911) (lf 1826911)) (node (lf 17249050869) (lf 118760409694271) (lf 17249050869) (lf 17249050869))) (node (node (lf 221199) (lf 105564390883363) (lf 1062942977796210730) (lf 221199)) (node (lf 1581247) (lf 123156845821976) (lf 1581247) (lf 1581247)) (node (lf 2023655) (lf 9298167932724164952142) (lf 2023655) (lf 2023655)) (node (lf 3490065) (lf 8707529810309797806088) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 765686706665242632) (lf 1138821)) (node (lf 2214830105) (lf 12886311075) (lf 118760543928368) (lf 2214830105)) (node (lf 1630279) (lf 1008922871206674456) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 9150593986731289870426) (lf 1925227) (lf 1925227))) (node (node (lf 79174032212100) (lf 3408207) (lf 882782497342357516) (lf 79174032212100)) (node (lf 1384615) (lf 963872585778118714) (lf 9002920943954426413126) (lf 1384615)) (node (lf 53331750412305) (lf 1116987276863143976) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248952557) (lf 882786897200971796) (lf 17248952557) (lf 17248952557))) (node (node (lf 44531361882121) (lf 3506553) (lf 972880883537641492) (lf 44531361882121)) (node (lf 1369155862660497448) (lf 1117012562409111619) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 8191327264458147414166) (lf 119859653738586) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130805) (lf 107764957872176) (lf 16712130805) (lf 16712130805))) (node (node (lf 1261021641035644936) (lf 13087801368) (lf 972892979239469092) (lf 1261021641035644936)) (node (lf 32439015923739) (lf 981890281547448336) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 954868686601748538) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 111057050402890) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 7231970428395444469768) (lf 1409359877)) (node (lf 352291) (lf 136350985904248) (lf 8707746006181656166450) (lf 352291)) (node (lf 180325276237892) (lf 9150341751067296202780) (lf 180325276237892) (lf 180325276237892)) (node (lf 9224444023324234301610) (lf 666607518017028104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3359063) (lf 945832893065330700) (lf 11476770955)) (node (lf 102816082649227) (lf 119859855229018) (lf 134154915053648) (lf 102816082649227)) (node (lf 120410953392339) (lf 927847087629516840) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 860278799299035172) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 11544059971) (lf 945837291111841812) (lf 1543675923)) (node (lf 16308920467) (lf 783705503086870544) (lf 16308920467) (lf 16308920467)) (node (lf 67626072629275) (lf 1008923975818674262) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615675) (lf 882810542271004722) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 94568469520412) (lf 8707745999584586399782) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 8265123208911926280208) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 1117005970171428942) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 1098993770618060882) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 972886380290555912) (lf 11074183301)) (node (lf 15369347237) (lf 1080959579020197934) (lf 945859281344397372) (lf 15369347237)) (node (lf 129207314800843) (lf 9297942725255005323292) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517101) (lf 1062924286098661384) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940491) (lf 3490145) (lf 6936723450620822208532) (lf 9731940491)) (node (lf 130304812884109) (lf 981897979403911246) (lf 130304812884109) (lf 130304812884109)) (node (lf 1531287650685304900) (lf 9298167911833444024360) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 139104933028069) (lf 118760074936356) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46731190509587) (lf 878297594512916496) (lf 972870989006585892) (lf 46731190509587)) (node (lf 2007205) (lf 6420223621556246741008) (lf 2007205) (lf 2007205)) (node (lf 16980386011) (lf 9297996778346138517550) (lf 16980386011) (lf 16980386011)) (node (lf 70926889492541) (lf 1098983325056270396) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12684861595) (lf 1080971123422527516) (lf 846770193803214890) (lf 12684861595)) (node (lf 16980123837) (lf 1008898681950502936) (lf 16980123837) (lf 16980123837)) (node (lf 1876133) (lf 1135039060378615920) (lf 1876133) (lf 1876133)) (node (lf 3285391) (lf 972854494452875272) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 6567707499954620760076) (lf 11208417415)) (node (lf 127005875364007) (lf 963877534855512118) (lf 972888583340376132) (lf 127005875364007)) (node (lf 61028197556295) (lf 8043744272225569259548) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 909832137485139980) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3441009) (lf 909808493555744788) (lf 5301985295)) (node (lf 91277957943850287122169894) (lf 1080980471888609364) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307415701) (lf 927841590339813430) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130803) (lf 118760074952742) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910023) (lf 1008913528579162128) (lf 7305793448880598712356) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 1116987275252531216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 8265123225404600696878) (lf 778319) (lf 778319)) (node (lf 16980549869) (lf 1062957277017636932) (lf 16980549869) (lf 16980549869))) (node (node (lf 86441664369572614215221262) (lf 927848736896958504) (lf 882803388063301680) (lf 86441664369572614215221262)) (node (lf 17248559293) (lf 105564793585688) (lf 17248559293) (lf 17248559293)) (node (lf 16040911015) (lf 8265105231896812109908) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 738665108900970504) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 846751500763267080) (lf 1138823)) (node (lf 6509830169) (lf 113262785298510) (lf 115454224498736) (lf 6509830169)) (node (lf 47834057990151) (lf 981902372551442456) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 9298276025712291807322) (lf 7315742763) (lf 7315742763))) (node (node (lf 92368641532036) (lf 3211601) (lf 118756651433996) (lf 92368641532036)) (node (lf 11342749833) (lf 1008913531397734458) (lf 1098987168514834502) (lf 11342749833)) (node (lf 7583965201) (lf 7600842277067709333544) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 909808494965243924) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907356971112272592904) (lf 3375485) (lf 7453367392674450538516) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 1080987066810892384) (lf 1466419) (lf 1466419)) (node (lf 123709622509781) (lf 138551351410812) (lf 123709622509781) (lf 123709622509781)) (node (lf 141303956283609) (lf 111063492804656) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1946378259) (lf 116561319460888) (lf 9003074047650059616292) (lf 1946378259)) (node (lf 94905178124557991190806554) (lf 1135012668878323728) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942187) (lf 1080969476168351802) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 1098989367538212938) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 7748479262460251439112) (lf 2483134469)) (node (lf 1400995) (lf 819750800632234030) (lf 945853783786258482) (lf 1400995)) (node (lf 1663051) (lf 837764099160358940) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 105012487651336) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3490135) (lf 8707809035685718540300) (lf 11476885643)) (node (lf 8633859947400709554314) (lf 131954483134576) (lf 1099008065946943596) (lf 8633859947400709554314)) (node (lf 133605361377491) (lf 1080969474960392232) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329415253) (lf 860290893927120932) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10134659219) (lf 12886237251) (lf 972892978165727252) (lf 10134659219)) (node (lf 1466533) (lf 954842291477086224) (lf 1466533) (lf 1466533)) (node (lf 12765696389844702937114) (lf 1117012565899018330) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980599003) (lf 118759201955890) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 878301993364799516) (lf 118758396526630) (lf 1286173)) (node (lf 173731159187514) (lf 8855446040869469945872) (lf 173731159187514) (lf 173731159187514)) (node (lf 1597603) (lf 1117009268706312276) (lf 1597603) (lf 1597603)) (node (lf 17249050865) (lf 129756868477023) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3424567) (lf 9002920909869565952008) (lf 1105927)) (node (lf 30239724199943) (lf 1135002774548742190) (lf 972892980850081852) (lf 30239724199943)) (node (lf 13624713357) (lf 864793393505976348) (lf 13624713357) (lf 13624713357)) (node (lf 16980484269) (lf 666609717040283660) (lf 16980484269) (lf 16980484269))) (node (node (lf 95118293082253) (lf 3228003) (lf 972868788909555732) (lf 95118293082253)) (node (lf 1062952877763674252) (lf 1080977171206242382) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311307530437) (lf 819750801236213806) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549861) (lf 1098983323445657636) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190509573) (lf 878304191582781456) (lf 891802890870849572) (lf 46731190509573)) (node (lf 16443220117) (lf 8264898028930557345808) (lf 16443220117) (lf 16443220117)) (node (lf 1843413) (lf 1008911881324986414) (lf 1843413) (lf 1843413)) (node (lf 14020102025499227619388) (lf 909834889686761540) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 103914386137229) (lf 94569274605603) (lf 7748515309948968140842) (lf 103914386137229)) (node (lf 12684992669) (lf 95669054717976) (lf 12684992669) (lf 12684992669)) (node (lf 16443547845) (lf 8855392031758801862734) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 6567707497755597504520) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3342661) (lf 972858892767887372) (lf 1122313)) (node (lf 8486322021408760414342) (lf 1080971125167358006) (lf 118760409792580) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 9298140883638609985564) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 118756651819020) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 3539313) (lf 1062930883168043028) (lf 13892722831)) (node (lf 131403384971431) (lf 1008923975214694486) (lf 131403384971431) (lf 131403384971431)) (node (lf 9002984002601856041108) (lf 1080963977670688822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880279) (lf 860290894329774122) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 1134996725959720976) (lf 972885282657959972) (lf 5838921751)) (node (lf 12953510057) (lf 7822203192758487072784) (lf 12953510057) (lf 12953510057)) (node (lf 1827023) (lf 864793395250806838) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131196) (lf 1098986069003329604) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564833) (lf 1008913530189774888) (lf 882808885621522480) (lf 1564833)) (node (lf 581699) (lf 105565598990360) (lf 581699) (lf 581699)) (node (lf 16712081639) (lf 8855446078252865290324) (lf 16712081639) (lf 16712081639)) (node (lf 3424537) (lf 7453223270889304653832) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 747672308155727880) (lf 155653)) (node (lf 1826971) (lf 1116985074618228776) (lf 107757508788272) (lf 1826971)) (node (lf 1663171) (lf 131954281152536) (lf 1663171) (lf 1663171)) (node (lf 16712081577) (lf 8855419057754612645974) (lf 16712081577) (lf 16712081577))) (node (node (lf 1677860873) (lf 3457353) (lf 738667310071709708) (lf 1677860873)) (node (lf 26940786663433) (lf 105565599850554) (lf 9002956971651933814852) (lf 26940786663433)) (node (lf 1071978770998050958) (lf 105564660367400) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722499121) (lf 738671709124853780) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892968591) (lf 3342709) (lf 7748434233061047418900) (lf 13892968591)) (node (lf 1071961176664227982) (lf 1135024764781297750) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 1008908582655885370) (lf 119311441748167) (lf 119311441748167)) (node (lf 9150697582724241866934) (lf 945860936517435434) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 13087637528) (lf 9002902910864219226148) (lf 14429905047)) (node (lf 2039977) (lf 864793392700669968) (lf 2039977) (lf 2039977)) (node (lf 12987084341976450596896) (lf 1116998272918945846) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007735) (lf 945864779774967878) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335435) (lf 3326245) (lf 945830694041813000) (lf 1335435)) (node (lf 12953329809) (lf 119858311487578) (lf 1062964968028782640) (lf 12953329809)) (node (lf 963883583311200390) (lf 1135026961187029016) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726091) (lf 105014501302310) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033271307) (lf 3162451) (lf 972880883000770572) (lf 5033271307)) (node (lf 10994736881380318601250) (lf 113262583898190) (lf 1062960569982255178) (lf 10994736881380318601250)) (node (lf 63228026200147) (lf 8855256902879259574312) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846332147) (lf 945837291984273428) (lf 16846332147) (lf 16846332147))) (node (node (lf 720655664502898824) (lf 3539325) (lf 7748524305053594992660) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 1117024662070427760) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1117015867454570708) (lf 1135020367338766414) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17249018073) (lf 115455096930352) (lf 17249018073) (lf 17249018073))) (node (node (lf 6107127819) (lf 123158389325848) (lf 118758396264486) (lf 6107127819)) (node (lf 102816351084699) (lf 9150512881256066826256) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 8265105217603160948794) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 14967046224) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 882780299124572168) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 105564793757742) (lf 7305793462074738245692) (lf 10773348921001831055364)) (node (lf 12175328513094792527882) (lf 981879287236476956) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441600868452) (lf 105012487913480) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 15944059559941) (lf 3490139) (lf 6936714443421567451156) (lf 15944059559941)) (node (lf 130303739125925) (lf 138551351337084) (lf 130303739125925) (lf 130303739125925)) (node (lf 8929206032956583854226) (lf 8855364989270316662824) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582389332) (lf 891802892548751396) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161207443) (lf 89619861536784) (lf 6567788577942053109796) (lf 14161207443)) (node (lf 12013838485) (lf 1134986279256260624) (lf 12013838485) (lf 12013838485)) (node (lf 16846119115) (lf 1117024660526923888) (lf 16846119115) (lf 16846119115)) (node (lf 16846250171) (lf 909832140706365500) (lf 16846250171) (lf 16846250171))) (node (node (lf 10477894764999764770828) (lf 954852741669879836) (lf 846770192460939306) (lf 10477894764999764770828)) (node (lf 12685107373) (lf 105563585478680) (lf 12685107373) (lf 12685107373)) (node (lf 7315693605) (lf 1117010368217940054) (lf 7315693605) (lf 7315693605)) (node (lf 17249018049) (lf 6051162634893771505672) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 972892977360420872) (lf 4765048839)) (node (lf 88859811120685952419553314) (lf 105565331415094) (lf 891820483728162884) (lf 88859811120685952419553314)) (node (lf 1613965) (lf 1116998271174115356) (lf 1613965) (lf 1613965)) (node (lf 7584210991) (lf 105012756086796) (lf 7584210991) (lf 7584210991))) (node (node (lf 6346382602072256233604) (lf 3244397) (lf 7231889370199221420052) (lf 6346382602072256233604)) (node (lf 26941189349391) (lf 963886879429279828) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295916693) (lf 963865989312331822) (lf 14295916693) (lf 14295916693)) (node (lf 8121147507) (lf 860290894061338662) (lf 8121147507) (lf 8121147507))) (node (node (lf 14295408787) (lf 954852740864573456) (lf 1098968476816900132) (lf 14295408787)) (node (lf 65424633258023) (lf 837764098355052560) (lf 65424633258023) (lf 65424633258023)) (node (lf 1745053) (lf 8265069182209072152622) (lf 1745053) (lf 1745053)) (node (lf 139105067180221) (lf 122608700489796) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270351) (lf 783718705078321192) (lf 972886382572257322) (lf 270351)) (node (lf 516155) (lf 116559775957016) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 9298140911126400680014) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 666607517010395144) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 972868788104249352) (lf 155659)) (node (lf 1826959) (lf 100067102187574) (lf 1098986069003108400) (lf 1826959)) (node (lf 14295801989) (lf 981897974504865816) (lf 14295801989) (lf 14295801989)) (node (lf 136354878750888) (lf 9150593984532266614870) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 92918464454791) (lf 3293515) (lf 765688905688498188) (lf 92918464454791)) (node (lf 11342766245) (lf 927848738104918074) (lf 909835981749305414) (lf 11342766245)) (node (lf 7583965263) (lf 981879288041783336) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991998988336) (lf 860285395295158292) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 44531361898509) (lf 3424633) (lf 7305757411287486660628) (lf 44531361898509)) (node (lf 62125695688721) (lf 1080983768276009050) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164807) (lf 113262583971918) (lf 135804116164807) (lf 135804116164807)) (node (lf 206716307161204) (lf 1098983323848310826) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10330320810210796666888) (lf 12885188632) (lf 118758262308900) (lf 10330320810210796666888)) (node (lf 33539064487979) (lf 927847086018904080) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248821409) (lf 9150566945342316298294) (lf 17248821409) (lf 17248821409)) (node (lf 974911) (lf 1062958370959122502) (lf 974911) (lf 974911)))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 801715505831755784) (lf 7158066364012550996100)) (node (lf 1335331) (lf 123158389948512) (lf 1099008059235991600) (lf 1335331)) (node (lf 4765294601) (lf 864783497901178908) (lf 4765294601) (lf 4765294601)) (node (lf 16846250187) (lf 107764958093380) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3342675) (lf 891789697402585100) (lf 5033517067)) (node (lf 96218878664843) (lf 117660630409302) (lf 1062964968028782672) (lf 96218878664843)) (node (lf 102158438002440724053245970) (lf 8264979106917989695528) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 1098983322371915796) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170760) (lf 3441023) (lf 909808493958610964) (lf 87970662170760)) (node (lf 16308953267) (lf 702640708586242064) (lf 16308953267) (lf 16308953267)) (node (lf 1794139) (lf 1117009267364134996) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 129749620613168) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698127515) (lf 878294296783290396) (lf 882796791798988838) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 8855391997673941401616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 981897981350068302) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 118761350226002) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 9002893888271801679880) (lf 10000375941)) (node (lf 95119098552453) (lf 954870335063883822) (lf 891816085681651772) (lf 95119098552453)) (node (lf 15772278987) (lf 1135001674567352348) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 118760074706952) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1206980094170578948) (lf 3408225) (lf 972867689397911572) (lf 1206980094170578948)) (node (lf 103915460010125) (lf 954876383787122766) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 8265123222106065813544) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114419) (lf 90166329475108) (lf 16712114419) (lf 16712114419))) (node (node (lf 7748434236364146507923) (lf 94568939913232) (lf 765702099828031524) (lf 7748434236364146507923)) (node (lf 1548437) (lf 8264843985735028801552) (lf 1548437) (lf 1548437)) (node (lf 9224371956382669815962) (lf 7822239238048180518958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 945859282216828988) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86322065875085) (lf 981874339434151964) (lf 7231925411090868355114) (lf 86322065875085)) (node (lf 139100906021037) (lf 105564390883352) (lf 139100906021037) (lf 139100906021037)) (node (lf 1941733) (lf 1117015865776078944) (lf 1941733) (lf 1941733)) (node (lf 3162371) (lf 7305541231908302716936) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 1098997065461956616) (lf 13355786375)) (node (lf 96218610196615) (lf 927848737836482614) (lf 9002902928456405270596) (lf 96218610196615)) (node (lf 1695823) (lf 8855364982673246896156) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 882782499154460684) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3285391) (lf 801722100888240148) (lf 5301739535)) (node (lf 25841409253391) (lf 1008922875703066708) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443449557) (lf 1135002775152721966) (lf 16443449557) (lf 16443449557)) (node (lf 7986896951) (lf 105014501179430) (lf 7986896951) (lf 7986896951))) (node (node (lf 954848892909928580) (lf 981874338628845584) (lf 7231970443788607258660) (lf 954848892909928580)) (node (lf 12282290327) (lf 963864887921655824) (lf 12282290327) (lf 12282290327)) (node (lf 794719) (lf 8855392014166615818286) (lf 794719) (lf 794719)) (node (lf 17249050861) (lf 118760410701892) (lf 17249050861) (lf 17249050861))) (node (node (lf 778267) (lf 105564391890984) (lf 1098971775352045610) (lf 778267)) (node (lf 1564859) (lf 131952938975256) (lf 1564859) (lf 1564859)) (node (lf 1892551) (lf 9150666037728258162766) (lf 1892551) (lf 1892551)) (node (lf 3522833) (lf 9002677715489687502856) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 765686708812726280) (lf 1204357)) (node (lf 2214830097) (lf 12886310979) (lf 1062958370958917680) (lf 2214830097)) (node (lf 5839118407) (lf 1080980466318344216) (lf 5839118407) (lf 5839118407)) (node (lf 7449976939) (lf 9298167939321234718810) (lf 7449976939) (lf 7449976939))) (node (node (lf 756683911430455428) (lf 3440975) (lf 891789696731316236) (lf 756683911430455428)) (node (lf 11342766217) (lf 981886984287633466) (lf 945864778902536262) (lf 11342766217)) (node (lf 62127843434513) (lf 1135001675372658728) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541484) (lf 891817739512496148) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44533509398541) (lf 3539321) (lf 8707709960891962720276) (lf 44533509398541)) (node (lf 11216124826914795094032) (lf 1117012567442522202) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571222) (lf 123158188621920) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130777) (lf 107758515421232) (lf 16712130777) (lf 16712130777))) (node (node (lf 1261025489527685128) (lf 113260637044760) (lf 9002956954059747770404) (lf 1261025489527685128)) (node (lf 67623924949035) (lf 1008911879311720464) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 963875885856505914) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 118760813355082) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 7305757404690416893960) (lf 2483101701)) (node (lf 417827) (lf 136352529481848) (lf 9002893911361545863218) (lf 417827)) (node (lf 180324605132808) (lf 9297915703657241051164) (lf 180324605132808) (lf 180324605132808)) (node (lf 1941613) (lf 860277697908342792) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3408215) (lf 118756651696140) (lf 13624254603)) (node (lf 129205167055019) (lf 123158188548192) (lf 1099008059235991632) (lf 129205167055019)) (node (lf 133605092925651) (lf 954868685393788968) (lf 133605092925651) (lf 133605092925651)) (node (lf 9224480056519836713138) (lf 860280998322323492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 107214061027363) (lf 118757188567060) (lf 3422724115)) (node (lf 102816619585683) (lf 819734300642705424) (lf 102816619585683) (lf 102816619585683)) (node (lf 12765696389844703002698) (lf 1117010366875762774) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8255135803) (lf 97862910869554) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 783715955829489692) (lf 9002893904764476096550) (lf 14698111115)) (node (lf 1548349) (lf 8855419019271705673744) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 1135020368680943694) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 1098993765584724050) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 9002902895471056437256) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 1080971124630487086) (lf 118759872921660) (lf 8412490009117514285188)) (node (lf 8634058124478159274122) (lf 6863008536317934354460) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091565) (lf 1098983321566609416) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95118293049483) (lf 3514795) (lf 7231871355800711905300) (lf 95118293049483)) (node (lf 846771849111306380) (lf 981897981551394894) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531287650685304852) (lf 9150666016837537234984) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980582645) (lf 118758262431780) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944596496389) (lf 819744752043212816) (lf 801730896981262372) (lf 15944596496389)) (node (lf 2007189) (lf 864783497095872528) (lf 2007189) (lf 2007189)) (node (lf 1794261) (lf 927847088032170030) (lf 1794261) (lf 1794261)) (node (lf 68727329366077) (lf 891820491177246788) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521223348365) (lf 1116999920441557020) (lf 972880885014036522) (lf 88521223348365)) (node (lf 106115557073053) (lf 1080956277062172696) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 1135043458425127032) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 6051198663690790535176) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 6936642381429482881036) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 981891933365026870) (lf 8707773037675025088580) (lf 6715398561535624495238)) (node (lf 100949364644900102929465358) (lf 8265105201110486532124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 76972189941772) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 3457393) (lf 81369229557780) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 1117009268907638868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443416773) (lf 954863188104085558) (lf 16443416773) (lf 16443416773)) (node (lf 16712130791) (lf 1062954526560845862) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 1080953530431176720) (lf 7453367401470543560740) (lf 3691192343)) (node (lf 1581239) (lf 1135001673762045968) (lf 1581239) (lf 1581239)) (node (lf 1843423) (lf 9150566940944269787182) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 1062957271447494724) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319067) (lf 963877533915988008) (lf 97861903990832) (lf 1319067)) (node (lf 1153027620231151776) (lf 954858784151683096) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781959) (lf 8265123246295321624660) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 6936714436824497684488) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 882780298319101960) (lf 1204359)) (node (lf 6509830161) (lf 116559776604244) (lf 14496170032) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 1008923970718318616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960523) (lf 9298240000213807661152) (lf 7449960523) (lf 7449960523))) (node (node (lf 1138699) (lf 3244369) (lf 1062926485121531916) (lf 1138699)) (node (lf 1384585) (lf 1080966176089964602) (lf 9002956972751445442630) (lf 1384585)) (node (lf 62128917192721) (lf 7822203205952626606120) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896979) (lf 105013293219860) (lf 7986896979) (lf 7986896979))) (node (node (lf 82209907429036952849072140) (lf 3391869) (lf 882786896194338836) (lf 82209907429036952849072140)) (node (lf 32439284424723) (lf 1080987068958376032) (lf 32439284424723) (lf 32439284424723)) (node (lf 136903762043093) (lf 954876382243618894) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249018101) (lf 111057050353712) (lf 17249018101) (lf 17249018101))) (node (node (lf 1946378251) (lf 117658683621400) (lf 765703201487142950) (lf 1946378251)) (node (lf 103916399648939) (lf 7822347307946563190800) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 1116998273187381306) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 115455096930384) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 972880882732335112) (lf 4630618117)) (node (lf 1466531) (lf 878301994572759086) (lf 1098976173398556722) (lf 1466531)) (node (lf 58829979639883) (lf 105564660269084) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 882810539452432392) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 3359067) (lf 1062968268711362572) (lf 13624369291)) (node (lf 8633913990596238000266) (lf 136352327729187) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605092909203) (lf 1116998271979421736) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867109) (lf 882795691482013732) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 116561319460899) (lf 8707809040083765051412) (lf 10403094675)) (node (lf 1466517) (lf 981863889643962384) (lf 1466517) (lf 1466517)) (node (lf 104576584825607806998102042) (lf 1135026964408533082) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980598971) (lf 1062954527366152242) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944730714125) (lf 837759151358033948) (lf 1062940778772955174) (lf 15944730714125)) (node (lf 12953559227) (lf 9298167898639304491024) (lf 12953559227) (lf 12953559227)) (node (lf 8929278100447367282850) (lf 1135023667215827028) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 134154915668084) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 945830694042075144) (lf 2617319431)) (node (lf 56628540203047) (lf 1135014320159031342) (lf 8707809062073997606972) (lf 56628540203047)) (node (lf 1941707) (lf 927847086824210460) (lf 1941707) (lf 1941707)) (node (lf 9298240007368016167084) (lf 860277698176778252) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10537279629) (lf 3260771) (lf 9002758786880050085908) (lf 10537279629)) (node (lf 8707709974640019669132) (lf 1080977173353726030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771155) (lf 837765199745728558) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980549845) (lf 1098968476817285156) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981044251920580612) (lf 105564056190992) (lf 90165322580004) (lf 10182981044251920580612)) (node (lf 16443023509) (lf 8855193839290336739344) (lf 16443023509) (lf 16443023509)) (node (lf 16980386005) (lf 1080969475363045422) (lf 16980386005) (lf 16980386005)) (node (lf 14020102025499227553852) (lf 909834883244310596) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10537312397) (lf 94569275613224) (lf 972885283060613162) (lf 10537312397)) (node (lf 16980091053) (lf 100067101294616) (lf 16980091053) (lf 16980091053)) (node (lf 15369543845) (lf 8043744299713359953998) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 6936642379230459625480) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13745036271623) (lf 3162439) (lf 9002677717688710758412) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 1116999922186387510) (lf 1062957271447371844) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 8855446047466539712540) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 1062954524816015372) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3178869) (lf 1098959680723877908) (lf 11745222795)) (node (lf 131403384938639) (lf 1008923977362178134) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1116992774689718326) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 882810541734133802) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1135014318145765392) (lf 8707745998485074772004) (lf 12282159251)) (node (lf 16711688375) (lf 8264925050528321617936) (lf 16711688375) (lf 16711688375)) (node (lf 1843297) (lf 954868686333313078) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 1099000917779185732) (lf 1056891) (lf 1056891))) (node (node (lf 1826977) (lf 1080956277062172707) (lf 103359462211632) (lf 1826977)) (node (lf 614467) (lf 113262583201816) (lf 614467) (lf 614467)) (node (lf 16175128745) (lf 9298167936022699835476) (lf 16175128745) (lf 16175128745)) (node (lf 3473689) (lf 738665111048454152) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 7231871349203642138632) (lf 286725)) (node (lf 1237135) (lf 1116999921246863400) (lf 945863679390810160) (lf 1237135)) (node (lf 1728707) (lf 136352327729176) (lf 1728707) (lf 1728707)) (node (lf 136355549855972) (lf 9150566962934502342742) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 2751602697) (lf 3162443) (lf 972867688861040652) (lf 2751602697)) (node (lf 26940786647049) (lf 105565599064122) (lf 1062968272469459012) (lf 26940786647049)) (node (lf 1071978770998018190) (lf 927836092513239080) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926083956785) (lf 860278798225293332) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 972875385979420692) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 1135024766928781398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 1080966176693944378) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 118760074985514) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 95668450738200) (lf 909817290051633188) (lf 963870385950048390)) (node (lf 16711688361) (lf 7600896307069098344464) (lf 16711688361) (lf 16711688361)) (node (lf 12987084341976450596896) (lf 1135012671428460598) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007727) (lf 118760544919622) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597579) (lf 3162407) (lf 118756382998536) (lf 1597579)) (node (lf 15100813457) (lf 119859855065178) (lf 1098993765584617520) (lf 15100813457)) (node (lf 1035941177349128326) (lf 1080987063388209176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726059) (lf 105014769737770) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 3227987) (lf 882782498147827724) (lf 2885804043)) (node (lf 10994736874783047434250) (lf 113262785462350) (lf 1098989367538090058) (lf 10994736874783047434250)) (node (lf 50033618214931) (lf 9150404808059149271080) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662547) (lf 118760074805268) (lf 16443662547) (lf 16443662547))) (node (node (lf 720655664502898824) (lf 3359103) (lf 972886381095862292) (lf 720655664502898824)) (node (lf 11289920815357025861650) (lf 1135039058432458864) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136354006221012) (lf 981901278542774356) (lf 136354006221012) (lf 136354006221012)) (node (lf 2105593) (lf 14497079344) (lf 2105593) (lf 2105593))) (node (node (lf 6107389979) (lf 131954482479128) (lf 9002812839971183280166) (lf 6107389979)) (node (lf 138001260109995) (lf 9298086833846011674640) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 9150566947541339553850) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 129749620613200) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 7748515291257270468616) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 107215270035502) (lf 882808886426894396) (lf 10773348921001831055364)) (node (lf 12175328519691862294538) (lf 1008900885000749084) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091627) (lf 74773166686216) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 3539291) (lf 7231862348601457147924) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 138551351017539) (lf 103915460059277) (lf 103915460059277)) (node (lf 8929206034056095482002) (lf 9150512894450206359592) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 909832139095752740) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013756563) (lf 107212047581200) (lf 7231871364596804927524) (lf 12013756563)) (node (lf 16443138213) (lf 774704907478597648) (lf 16443138213) (lf 16443138213)) (node (lf 16846119067) (lf 1135039059036438640) (lf 16846119067) (lf 16846119067)) (node (lf 16846119099) (lf 105015977574460) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478020867438799962132) (lf 954870333855924252) (lf 882798990016774186) (lf 10478020867438799962132)) (node (lf 12685107357) (lf 954848888546885656) (lf 12685107357) (lf 12685107357)) (node (lf 7852564549) (lf 1135024766727454806) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 630578717843881992) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 8707809033486695284744) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 105565330628662) (lf 7748524331441874059332) (lf 88859811084653856798556166)) (node (lf 15906414733) (lf 1135012669683630108) (lf 15906414733) (lf 15906414733)) (node (lf 7449927759) (lf 860285394758287372) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 3260781) (lf 7453250299084138692628) (lf 1171471)) (node (lf 61026184060971) (lf 963886881576763476) (lf 61026184060971) (lf 61026184060971)) (node (lf 117112149942421) (lf 1008901985586118702) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 882810541465698342) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312389) (lf 954870333050617872) (lf 7231925407792333471780) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 105564660170768) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2072733) (lf 9150512897748741242926) (lf 2072733) (lf 2072733)) (node (lf 16980598973) (lf 945863686705791044) (lf 16980598973) (lf 16980598973))) (node (node (lf 778273) (lf 783718698635870248) (lf 909820588586516522) (lf 778273)) (node (lf 516151) (lf 117659287601176) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 8855446074954330406990) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 7748299118475156291592) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 8707610875103090622472) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 107214598930486) (lf 909835981346619440) (lf 8191210140627507527822)) (node (lf 15369543813) (lf 1008919572671741976) (lf 15369543813) (lf 15369543813)) (node (lf 136355549855912) (lf 9298167937122211463254) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 92918464454789) (lf 3342667) (lf 765688907835981836) (lf 92918464454789)) (node (lf 11342766245) (lf 954865386523361338) (lf 7748542346939895201862) (lf 11342766245)) (node (lf 5436465169) (lf 1008900885806055464) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132323012656) (lf 860290892853379092) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 26939175854089) (lf 3449251) (lf 7453331363877431509012) (lf 26939175854089)) (node (lf 62125695639569) (lf 1080983770423492698) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211661586583) (lf 116561118855252) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716776947830) (lf 105015306240048) (lf 206716776947830) (lf 206716776947830))) (node (node (lf 10330320810210796666888) (lf 12886237208) (lf 1062939679261327396) (lf 10330320810210796666888)) (node (lf 67624059232307) (lf 954868683783176208) (lf 67624059232307) (lf 67624059232307)) (node (lf 1153045214564909216) (lf 8855446061760190873654) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 115457138689183988937637950) (lf 1098987168514752575) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3506473) (lf 972875385174114312) (lf 1089541)) (node (lf 303139) (lf 131952939393136) (lf 882803388868755506) (lf 303139)) (node (lf 5436399625) (lf 8264898035527627112476) (lf 5436399625) (lf 5436399625)) (node (lf 16846250155) (lf 115461539487826) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3424597) (lf 972886380558991372) (lf 9597722763)) (node (lf 129204361732267) (lf 117660831973462) (lf 1098993765584617552) (lf 129204361732267)) (node (lf 102158438020455122562727954) (lf 8855274917277769089064) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 1098959680724262932) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662154376) (lf 3506559) (lf 7748542319452104507412) (lf 87970662154376)) (node (lf 12550824083) (lf 756683904919994384) (lf 12550824083) (lf 12550824083)) (node (lf 67626072694859) (lf 1135023665873649748) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615723) (lf 134153237332016) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627475) (lf 94568469258268) (lf 7748515307749944885286) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 8043744265628499492880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 1008919579114340430) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 118761349439570) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 891787498379329544) (lf 11074117765)) (node (lf 125905692598437) (lf 1008901984982138926) (lf 972886383780216892) (lf 125905692598437)) (node (lf 13893197963) (lf 6862972507520915324956) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 118756383383560) (lf 16175177957) (lf 16175177957))) (node (node (lf 1206980094371930116) (lf 3440993) (lf 9002749779680795328532) (lf 1206980094371930116)) (node (lf 130304812884133) (lf 963883580894396494) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135158293) (lf 8855446054063609479208) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549875) (lf 945860936114782244) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220629) (lf 107213927612432) (lf 7231889378995314442276) (lf 1220629)) (node (lf 2007229) (lf 8855139796094808195088) (lf 2007229) (lf 2007229)) (node (lf 15101288661) (lf 864793394713935918) (lf 15101288661) (lf 15101288661)) (node (lf 68727732019261) (lf 118760075132988) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537361557) (lf 1008895937198424092) (lf 7748434245155675324458) (lf 10537361557)) (node (lf 12953559213) (lf 927833887449874456) (lf 12953559213) (lf 12953559213)) (node (lf 2007269) (lf 1135030264285593696) (lf 2007269) (lf 2007269)) (node (lf 3187075) (lf 7453115184498247565320) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 9003074032256896827400) (lf 11208351879)) (node (lf 127005338443943) (lf 954863187500105782) (lf 909834882237677636) (lf 127005338443943)) (node (lf 44535523139655) (lf 8265096193911231774748) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 1004410478438940684) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154239499) (lf 3375473) (lf 846758097833033748) (lf 3154239499)) (node (lf 61026049810471) (lf 1008922877850550356) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564368533) (lf 837769597792239670) (lf 14564368533) (lf 14564368533)) (node (lf 7986798647) (lf 91265841102886) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 981891930814890000) (lf 846766895268331556) (lf 1237015)) (node (lf 16577388711) (lf 1008900884195442704) (lf 16577388711) (lf 16577388711)) (node (lf 778331) (lf 9150539919346505515054) (lf 778331) (lf 778331)) (node (lf 141304224653501) (lf 118760409915460) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 188431) (lf 105564391104552) (lf 9002956957358282653738) (lf 188431)) (node (lf 1564855) (lf 136350985551896) (lf 1564855) (lf 1564855)) (node (lf 1892519) (lf 9298239990318203011150) (lf 1892519) (lf 1892519)) (node (lf 3178773) (lf 6125057697579801018376) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 972870987127537672) (lf 1335429)) (node (lf 6509830173) (lf 13087801516) (lf 111056043720752) (lf 6509830173)) (node (lf 6912860231) (lf 1117009263874179096) (lf 6912860231) (lf 6912860231)) (node (lf 8255283307) (lf 9150666044325327929434) (lf 8255283307) (lf 8255283307))) (node (node (lf 92368171745412) (lf 3457359) (lf 909804095509233676) (lf 92368171745412)) (node (lf 11342749833) (lf 981891933633462330) (lf 118760544010310) (lf 11342749833)) (node (lf 7584096337) (lf 6862972514117985091624) (lf 7584096337) (lf 7584096337)) (node (lf 1990771) (lf 891794096455729172) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398537) (lf 3187075) (lf 9002857866071852417044) (lf 44533509398537)) (node (lf 1369155862660497424) (lf 1135026963804553306) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9076798002144061472918) (lf 131954281644144) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2040055) (lf 122608700391472) (lf 2040055) (lf 2040055))) (node (node (lf 1261025489527668744) (lf 113262784528408) (lf 1062968270321975332) (lf 1261025489527668744)) (node (lf 94905178124558541550665754) (lf 1080969473349779472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 981890284366020666) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 118760812568650) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 7453331357280361742344) (lf 4630585349)) (node (lf 1351843) (lf 138550009159804) (lf 9002902918560800620594) (lf 1351843)) (node (lf 180325276237832) (lf 783720903631814684) (lf 180325276237832) (lf 180325276237832)) (node (lf 68727060930667) (lf 738665112055087112) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3424599) (lf 1062926485121794060) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 123158390112352) (lf 1062968273408983122) (lf 6862972516324592599178)) (node (lf 118211795902611) (lf 963875884648546344) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 105014366699556) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 107214597963811) (lf 1062930883168305172) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 837748699420622864) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765570287405265141786) (lf 1135024765385277526) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16980599027) (lf 945860937054306354) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 878297595318222876) (lf 972886382303821862) (lf 14698373275)) (node (lf 68723570860061) (lf 9150566924451595370512) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 1008922877649223764) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 1099000918718709842) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221798021) (lf 3326259) (lf 909801896888844296) (lf 13221798021)) (node (lf 1368103) (lf 1116988376039227438) (lf 1062952873400860732) (lf 1368103)) (node (lf 1663173) (lf 864791194482688028) (lf 1663173) (lf 1663173)) (node (lf 16175177901) (lf 1098953083654496264) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988683) (lf 3539297) (lf 747678907372978196) (lf 11610988683)) (node (lf 1062952877763674276) (lf 1008919577168183374) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1531287650685190164) (lf 9298239969427482083368) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712114405) (lf 1062954526426628132) (lf 16712114405) (lf 16712114405))) (node (node (lf 46731190542357) (lf 878301992559493136) (lf 846766893926055972) (lf 46731190542357)) (node (lf 12684927125) (lf 7600815242275805528080) (lf 12684927125) (lf 12684927125)) (node (lf 2072795) (lf 954868685796442158) (lf 2072795) (lf 2072795)) (node (lf 14020102025499227619436) (lf 891820484734795844) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10805813397) (lf 1134996726765027356) (lf 7453367404769078444074) (lf 10805813397)) (node (lf 139101174472877) (lf 1116985074618007576) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906676933) (lf 8043735292514105196622) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 6124985639985762959368) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 7231790286609372577804) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 1008913531129298998) (lf 9002920942854914785348) (lf 8486322024707362447522)) (node (lf 100949364644900102929432590) (lf 8265123215508996046876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 945832893937762316) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 3482023) (lf 945837291111579668) (lf 9731956871)) (node (lf 91277957943850287122137102) (lf 1135023667417153620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295802005) (lf 963870387358842934) (lf 14295802005) (lf 14295802005)) (node (lf 16712130775) (lf 1098983323579875366) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838675991) (lf 1080971122617221136) (lf 882795692287361060) (lf 5838675991)) (node (lf 1499305) (lf 6862972500923845558288) (lf 1499305) (lf 1499305)) (node (lf 1827035) (lf 9298140893534214635566) (lf 1827035) (lf 1827035)) (node (lf 16980549821) (lf 1062972120760156228) (lf 16980549821) (lf 16980549821))) (node (node (lf 1319063) (lf 981891932425502760) (lf 118759201587248) (lf 1319063)) (node (lf 1597507) (lf 105565330522136) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 8855419056655101018196) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 7231862342004387381256) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 891787497708060680) (lf 1335431)) (node (lf 10805813393) (lf 116561320181844) (lf 129749620490288) (lf 10805813393)) (node (lf 127008023109831) (lf 1008926169741606936) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 105012756471820) (lf 7181262891) (lf 7181262891))) (node (node (lf 1006739467) (lf 3260753) (lf 801717704855011340) (lf 1006739467)) (node (lf 1400875) (lf 1080971125435793466) (lf 1062968272603676742) (lf 1400875)) (node (lf 12396716473473078771728) (lf 8264925063722461151272) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986896947) (lf 81370236452884) (lf 7986896947) (lf 7986896947))) (node (node (lf 82209907429036952849072136) (lf 3416479) (lf 972885281584218132) (lf 82209907429036952849072136)) (node (lf 63225878470707) (lf 1117015865977405536) (lf 63225878470707) (lf 63225878470707)) (node (lf 136904298930391) (lf 1008919577772163150) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114393) (lf 12818448432) (lf 16712114393) (lf 16712114393))) (node (node (lf 3959660571) (lf 117660831105048) (lf 846767993437683750) (lf 3959660571)) (node (lf 103916399648923) (lf 8043708236831480463376) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 1135012671696896058) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 122609640030288) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 8707709954294892953608) (lf 2483200005)) (node (lf 1351717) (lf 837765199141748782) (lf 9002956961756329164850) (lf 1351717)) (node (lf 50033081278475) (lf 927836091707932700) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639371844329750628) (lf 882780300131205128) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624500363) (lf 3391835) (lf 1098997065730392076) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 136352328081528) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056162730178) (lf 1135012670488936488) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 882810541331480612) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 117658683621443) (lf 1062968269248233492) (lf 12013707411)) (node (lf 2007219) (lf 1008885487810838544) (lf 2007219) (lf 2007219)) (node (lf 14698569931) (lf 1080987067414872160) (lf 14698569931) (lf 14698569931)) (node (lf 16846315739) (lf 1098983324385181746) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143888187405) (lf 105564056289308) (lf 1098969576328790054) (lf 18143888187405)) (node (lf 106115557187757) (lf 9150666003643397701648) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 981902379396579414) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 134154915053663) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764803079) (lf 3522871) (lf 118756383260680) (lf 4764803079)) (node (lf 56628003266567) (lf 837769597188259894) (lf 9002956967253887303740) (lf 56628003266567)) (node (lf 1663117) (lf 954868684588482588) (lf 1663117) (lf 1663117)) (node (lf 1957999) (lf 738667311078342668) (lf 1957999) (lf 1957999))) (node (node (lf 11611021453) (lf 3309923) (lf 765693303735009300) (lf 11611021453)) (node (lf 1062952877763625100) (lf 1117005970372755534) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307530389) (lf 105564794617902) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443547861) (lf 860280998456541222) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981046450943836164) (lf 107215269789712) (lf 945846087204601892) (lf 10182981046450943836164)) (node (lf 1098981675118133396) (lf 9150341744470226436112) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 2072801) (lf 1116998272382074926) (lf 2072801) (lf 2072801)) (node (lf 139105067245805) (lf 1004413780731969604) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12684861589) (lf 94569274826792) (lf 8707746001783609655338) (lf 12684861589)) (node (lf 16980091037) (lf 102266124582936) (lf 16980091037) (lf 16980091037)) (node (lf 1892455) (lf 8265105228598277226574) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 7231790284410349322248) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13745036271621) (lf 3342663) (lf 738667307924226060) (lf 13745036271621)) (node (lf 1384489) (lf 1135007172595253302) (lf 1098986069003206724) (lf 1384489)) (node (lf 131405532684431) (lf 783720904437121064) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 1098983321835044876) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3228021) (lf 7231925398996240449556) (lf 13892706443)) (node (lf 855780147877691534) (lf 1080981569252753494) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426780905495) (lf 1135007173199233078) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 909832139498405930) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 107212852920344) (lf 9002893903664964468772) (lf 14429642899)) (node (lf 16711606441) (lf 9150368766067990708240) (lf 16711606441) (lf 16711606441)) (node (lf 1585337444088922192) (lf 963875885588070454) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 1056887) (lf 909835982755938374) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 1080956277062393896) (lf 118759872757808) (lf 1269911)) (node (lf 680003) (lf 116561118134296) (lf 680003) (lf 680003)) (node (lf 16712081637) (lf 9150666041026793046100) (lf 16712081637) (lf 16712081637)) (node (lf 3490073) (lf 972867688592605192) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 548869) (lf 3473693) (lf 7305658325498614562824) (lf 548869)) (node (lf 1564823) (lf 95669055676462) (lf 118760409694256) (lf 1564823)) (node (lf 1613893) (lf 138551351017496) (lf 1613893) (lf 1613893)) (node (lf 1117024664420122792) (lf 9298140915524447191126) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 2751668233) (lf 3244363) (lf 6936723446222775697420) (lf 2751668233)) (node (lf 1333088032240467976) (lf 107215270133818) (lf 1098997069488488516) (lf 1333088032240467976)) (node (lf 8781650092016033906830) (lf 954857690277511208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242064) (lf 860280997248581652) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1187857) (lf 3375481) (lf 9002812830075578630164) (lf 1187857)) (node (lf 26941189333009) (lf 1008926174237950042) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804250415303) (lf 1116994973712973882) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693423836756623476) (lf 118758665084970) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 13745439023113) (lf 107214597963800) (lf 972888581192892452) (lf 13745439023113)) (node (lf 136352328237224) (lf 8264979093723850162192) (lf 136352328237224) (lf 136352328237224)) (node (lf 17248821465) (lf 8855392018564662329398) (lf 17248821465) (lf 17248821465)) (node (lf 1007711) (lf 118760544133190) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335443) (lf 3211559) (lf 1062924286098276360) (lf 1335443)) (node (lf 15101075617) (lf 123156845821987) (lf 129756868476976) (lf 15101075617)) (node (lf 1035945575395639430) (lf 774711505353768988) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 12818571312) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033287691) (lf 3277139) (lf 972885281047347212) (lf 5033287691)) (node (lf 10994736881380117200906) (lf 116561118134339) (lf 1062968272872112202) (lf 10994736881380117200906)) (node (lf 102158438020456222141603906) (lf 9297978760649094119464) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 118757188689940) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724123619464) (lf 3383707) (lf 8707754996888236507156) (lf 79724123619464)) (node (lf 12550856883) (lf 1135039060579942512) (lf 12550856883) (lf 12550856883)) (node (lf 136354476007638) (lf 1008922876307046484) (lf 136354476007638) (lf 136354476007638)) (node (lf 2040025) (lf 14496292912) (lf 2040025) (lf 2040025))) (node (node (lf 10537361547) (lf 136352529055768) (lf 846767994779959334) (lf 10537361547)) (node (lf 138001260044443) (lf 8043735258429244735504) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 8855446063959214129210) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 134148203995216) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11074084997) (lf 3309873) (lf 972885280778911752) (lf 11074084997)) (node (lf 1315106069256880132) (lf 927848737299611694) (lf 972885284268572732) (lf 1315106069256880132)) (node (lf 99740291233317385788735498) (lf 1080958479038808092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 945830694914506760) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206973497100812292) (lf 3318163) (lf 738671708118220820) (lf 1206973497100812292)) (node (lf 130304812884139) (lf 138551552901244) (lf 130304812884139) (lf 130304812884139)) (node (lf 1744981) (lf 8855392010868080934952) (lf 1744981) (lf 1744981)) (node (lf 13724918087124272316500) (lf 909817291058266148) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161240211) (lf 878287698908119056) (lf 747687703466000420) (lf 14161240211)) (node (lf 16443138197) (lf 864776900026007568) (lf 16443138197) (lf 16443138197)) (node (lf 120410684874907) (lf 1135043457082949752) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 103360469008444) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478020867438799962124) (lf 963859940924637212) (lf 93463857463338) (lf 10478020867438799962124)) (node (lf 16980091067) (lf 94569274605592) (lf 16980091067) (lf 16980091067)) (node (lf 7852564517) (lf 1008926176184107098) (lf 7852564517) (lf 7852564517)) (node (lf 17248952513) (lf 6936606350433440595976) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 9002956938666584981512) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 107215270101046) (lf 972886384317087812) (lf 88859811120682653817520134)) (node (lf 1941645) (lf 8043708243428550230044) (lf 1941645) (lf 1941645)) (node (lf 7449927727) (lf 860290892316508172) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973575) (lf 3309933) (lf 972870987932844052) (lf 1140973575)) (node (lf 26941189316623) (lf 981901277938794580) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470319253) (lf 1080959579624177710) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147479) (lf 882796792805621798) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474325) (lf 963859940119330832) (lf 972875387053162532) (lf 14295474325)) (node (lf 11437512784544503480342) (lf 927836090902626320) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1135030266031145116) (lf 7896161322331974303790) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 141304224719085) (lf 945863680263340100) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221207) (lf 878301994170105896) (lf 118758664962090) (lf 221207)) (node (lf 516143) (lf 119858310889496) (lf 516143) (lf 516143)) (node (lf 1958119) (lf 9150593980134220103758) (lf 1958119) (lf 1958119)) (node (lf 3457297) (lf 972858892499451912) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 9002758780282980319240) (lf 1106053)) (node (lf 1318945) (lf 102266125443130) (lf 108857020432432) (lf 1318945)) (node (lf 1026937276495052932) (lf 981901273039798296) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355549839528) (lf 8855446081551400173658) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 756683911430455428) (lf 3359055) (lf 846753699786522636) (lf 756683911430455428)) (node (lf 11342766217) (lf 954870335869190202) (lf 972888583474593862) (lf 11342766217)) (node (lf 62128917192783) (lf 1080958479844114472) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194349) (lf 882810540257738772) (lf 16175194349) (lf 16175194349))) (node (node (lf 26939175837705) (lf 3473785) (lf 846758099175309332) (lf 26939175837705)) (node (lf 1369121227842846736) (lf 1117012562409111587) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076798002144061571270) (lf 117660630483030) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 206716776947828) (lf 105015977410608) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 1261025489527685140) (lf 12885450776) (lf 1098968476817162276) (lf 1261025489527685140)) (node (lf 67624059232299) (lf 963875883037933584) (lf 67624059232299) (lf 67624059232299)) (node (lf 843877) (lf 927847088837476410) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 1098987168514957382) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3162411) (lf 9002812823478508863496) (lf 872488965)) (node (lf 319523) (lf 131954482970736) (lf 972885283597484082) (lf 319523)) (node (lf 5436383241) (lf 8855193845887406506012) (lf 5436383241) (lf 5436383241)) (node (lf 15772246187) (lf 14497079391) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3490133) (lf 909804095912099852) (lf 10403029131)) (node (lf 129205167038635) (lf 119859653664858) (lf 129756868477008) (lf 129205167038635)) (node (lf 102158438020456222074355730) (lf 9150422822457658785832) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 1099000914557960212) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 3539327) (lf 9002920916466635718676) (lf 1204243)) (node (lf 16308986035) (lf 94567663861776) (lf 16308986035) (lf 16308986035)) (node (lf 50033349713947) (lf 981902378054402134) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 134148203995184) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 94568940011548) (lf 972885282792177702) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 8265105194513416765456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 1080977173152399438) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 1062964968028889170) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 7748524298456525225992) (lf 13221601413)) (node (lf 15369314469) (lf 1008913530592428078) (lf 909830484191166524) (lf 15369314469)) (node (lf 15772377291) (lf 864786796436111388) (lf 15772377291) (lf 15772377291)) (node (lf 132507057823917) (lf 122610043125768) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 86321394720907) (lf 3473761) (lf 6567788569145960087572) (lf 86321394720907)) (node (lf 130303739076749) (lf 963883583041880142) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135043605) (lf 9150593959243499175976) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 945846088077295652) (lf 16443662549) (lf 16443662549))) (node (node (lf 15944596496403) (lf 783715955024183312) (lf 765702101975515172) (lf 15944596496403)) (node (lf 1351829) (lf 774711504548462608) (lf 1351829) (lf 1351829)) (node (lf 1843419) (lf 7822257252446690033710) (lf 1843419) (lf 1843419)) (node (lf 70926889558125) (lf 1062954528037240892) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 103914386186381) (lf 1008913529384468508) (lf 9002812842170206535722) (lf 103914386186381)) (node (lf 12953559197) (lf 954855485616750616) (lf 12953559197) (lf 12953559197)) (node (lf 1876165) (lf 1117024661869101168) (lf 1876165) (lf 1876165)) (node (lf 3260675) (lf 630578719991365640) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 6051198665889813790732) (lf 13355835527)) (node (lf 100617059360903) (lf 954870335600754742) (lf 7748542345840383574084) (lf 100617059360903)) (node (lf 61028331806795) (lf 8855392004271011168284) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194319) (lf 891789698409218060) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239495) (lf 3408241) (lf 882786895388868628) (lf 3154239495)) (node (lf 61026049810447) (lf 1080980469741125716) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704738771141) (lf 105565331488822) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 945860936248999974) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910035) (lf 1008895936393117712) (lf 972880884611383332) (lf 1677910035)) (node (lf 100617327796375) (lf 1080958478233501712) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 9298113871936450363438) (lf 778327) (lf 778327)) (node (lf 17249050813) (lf 1062957271447273535) (lf 17249050813) (lf 17249050813))) (node (node (lf 778263) (lf 107215269986344) (lf 1062968270724628522) (lf 778263)) (node (lf 1564847) (lf 138550008840216) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 8043744303011894837332) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 6272631650169745866760) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 9002776794681489833992) (lf 1597573)) (node (lf 2214797329) (lf 113261241720910) (lf 118760812396592) (lf 2214797329)) (node (lf 5302181895) (lf 1135023662652096536) (lf 5302181895) (lf 5302181895)) (node (lf 7315742795) (lf 9298239996915272777818) (lf 7315742795) (lf 7315742795))) (node (node (lf 92368641532038) (lf 3490127) (lf 76971183046668) (lf 92368641532038)) (node (lf 1384613) (lf 1008908582051905594) (lf 1062958370958999622) (lf 1384613)) (node (lf 6510223377) (lf 864786797241417768) (lf 6510223377) (lf 6510223377)) (node (lf 7852679251) (lf 909832138022010900) (lf 7852679251) (lf 7852679251))) (node (node (lf 82208726765350394861289480) (lf 3219847) (lf 7305793440084505690132) (lf 82208726765350394861289480)) (node (lf 1369155862660448272) (lf 1135026965952036954) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9076798001593970114710) (lf 136352328155256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 108864469516336) (lf 17249018101) (lf 17249018101))) (node (node (lf 1269787) (lf 116559171977240) (lf 1098997067341004836) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1116998270368808976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 1008911882130292794) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 1098989372571549770) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3326251) (lf 846751502105542664) (lf 1409392645)) (node (lf 1368227) (lf 138551552737404) (lf 9002920932959310135346) (lf 1368227)) (node (lf 180325276221448) (lf 819749700650844188) (lf 180325276221448) (lf 180325276221448)) (node (lf 68727060930661) (lf 860278797419986952) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624270987) (lf 3473751) (lf 1098955282677628940) (lf 13624270987)) (node (lf 8633913991695816810658) (lf 131954281570416) (lf 1098997070428012626) (lf 8633913991695816810658)) (node (lf 133604958691475) (lf 1008911880922333224) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867123) (lf 860285396368900132) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570453523) (lf 13087801379) (lf 1098959680724140052) (lf 5570453523)) (node (lf 1548467) (lf 105562780139536) (lf 1548467) (lf 1548467)) (node (lf 12765696389844703002650) (lf 1008926174841929818) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980599019) (lf 118760075051058) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 819744752848519196) (lf 909818389563260966) (lf 8043618171440365453450)) (node (lf 173726931304476) (lf 9298140877041540218896) (lf 173726931304476) (lf 173726931304476)) (node (lf 1990819) (lf 1080980471687282772) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 129756869156972) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 972888579313844232) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 1116999921649516590) (lf 1098981670956695612) (lf 30239724216359)) (node (lf 15906463941) (lf 9297978754052024352796) (lf 15906463941) (lf 15906463941)) (node (lf 15906676909) (lf 860268902083624972) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940485) (lf 3162467) (lf 7748380189865518874644) (lf 9731940485)) (node (lf 1062944631225090188) (lf 1008919579315667022) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564368595) (lf 9298275998224501112872) (lf 14564368595) (lf 14564368595)) (node (lf 16712114389) (lf 1062939679261450276) (lf 16712114389) (lf 16712114389))) (node (node (lf 46730922074117) (lf 837759150552727568) (lf 882795691481890852) (lf 46730922074117)) (node (lf 16443220133) (lf 7822176171160722800656) (lf 16443220133) (lf 16443220133)) (node (lf 1794205) (lf 963875885051199534) (lf 1794205) (lf 1794205)) (node (lf 114852675792889672658419772) (lf 1004411581708681284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12684894365) (lf 1135014318951071772) (lf 882798990822244394) (lf 12684894365)) (node (lf 139101174472861) (lf 1134999473395925016) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676901) (lf 8265096221399022469198) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 666607514862911496) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 666609716033650700) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 1080963977066709046) (lf 945863679390908484) (lf 8486285992611741450374)) (node (lf 131405532717255) (lf 9150566931048665137180) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 118760074739724) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 3506545) (lf 118757188304916) (lf 11745239183)) (node (lf 96218744414351) (lf 981902379597906006) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416725) (lf 1008906383632629814) (lf 16443416725) (lf 16443416725)) (node (lf 16712130743) (lf 105014769352746) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691175943) (lf 1116999919636250640) (lf 7748515306650433257508) (lf 3691175943)) (node (lf 2039991) (lf 864786795630805008) (lf 2039991) (lf 2039991)) (node (lf 1827031) (lf 9150666020136072118318) (lf 1827031) (lf 1827031)) (node (lf 16980484285) (lf 1098986074036666436) (lf 16980484285) (lf 16980484285))) (node (node (lf 1319055) (lf 1008898686447255592) (lf 1098976173398310960) (lf 1319055)) (node (lf 565315) (lf 954863182198259736) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 9150566961834990714964) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 7305649318299359805448) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 909801896485978120) (lf 1597575)) (node (lf 12953329821) (lf 117659288232022) (lf 134148203872304) (lf 12953329821)) (node (lf 118211393151111) (lf 1080983764853276696) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 105013293342740) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812045835) (lf 3293521) (lf 9002812825677532119052) (lf 1812045835)) (node (lf 32438747488267) (lf 1135009371618508858) (lf 945866977925791818) (lf 32438747488267)) (node (lf 1728595) (lf 9150368779262130241576) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 122605479264276) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724190736521) (lf 3441021) (lf 9002893894868871446548) (lf 79724190736521)) (node (lf 11289668611578869858322) (lf 1135030262339436640) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136904298930389) (lf 1080977171810222158) (lf 136904298930389) (lf 136904298930389)) (node (lf 2040053) (lf 6375997488) (lf 2040053) (lf 2040053))) (node (node (lf 6107144219) (lf 119859854393368) (lf 882796790993518630) (lf 6107144219)) (node (lf 103916399583387) (lf 8265069165716397735952) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 8265069188806141919290) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 14497079376) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 9002857859474782650376) (lf 4630683653)) (node (lf 1315073083908046852) (lf 105564793585699) (lf 1098997068280528946) (lf 1315073083908046852)) (node (lf 12175328519692063694914) (lf 954857689472204828) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868458) (lf 891817738707189768) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1155085) (lf 3440987) (lf 6125057704176870785044) (lf 1155085)) (node (lf 103915460059301) (lf 136352327729219) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043744303020015894674) (lf 8043708250025619996712) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306045013) (lf 882795693293994020) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161191059) (lf 119857706909763) (lf 1098997066267262996) (lf 14161191059)) (node (lf 12685041813) (lf 1080943082922508304) (lf 12685041813) (lf 12685041813)) (node (lf 16846119123) (lf 1117015864433901664) (lf 16846119123) (lf 16846119123)) (node (lf 16846315707) (lf 882810542942093372) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 107215269888028) (lf 9002956955159259398182) (lf 33537050976269)) (node (lf 106115557187741) (lf 9298239956233342550032) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 1008923977160851542) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 1099008059235991647) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 1062924286098538504) (lf 2617368583)) (node (lf 56628540137479) (lf 878304194132918326) (lf 1062968271932588092) (lf 56628540137479)) (node (lf 15906463885) (lf 1008911880117026844) (lf 15906463885) (lf 15906463885)) (node (lf 7584211047) (lf 860278797688422412) (lf 7584211047) (lf 7584211047))) (node (node (lf 11610988677) (lf 3342691) (lf 6567806583544469602324) (lf 11610988677)) (node (lf 1433647) (lf 1135020366734786638) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 927837192293302318) (lf 14295916741) (lf 14295916741)) (node (lf 9298276040563618513108) (lf 105014500917286) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537312403) (lf 927831143100301328) (lf 118758262046756) (lf 10537312403)) (node (lf 1499191) (lf 783720902826508304) (lf 1499191) (lf 1499191)) (node (lf 1843357) (lf 1135012670891589678) (lf 1843357) (lf 1843357)) (node (lf 16980599029) (lf 107764957970500) (lf 16980599029) (lf 16980599029))) (node (node (lf 6936696433977169445004) (lf 107213927809064) (lf 9002893906963499352106) (lf 6936696433977169445004)) (node (lf 9298023808194401632412) (lf 12886310936) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449927719) (lf 8265123242996786741326) (lf 7449927719) (lf 7449927719)) (node (lf 3260685) (lf 7305577260705321746440) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1677795333) (lf 3375433) (lf 7231862344203410636812) (lf 1677795333)) (node (lf 26940786663461) (lf 1135014320695902262) (lf 972892981386952772) (lf 26940786663461)) (node (lf 1071978770998051014) (lf 819749701456150568) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974385) (lf 1098955282677751820) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3277173) (lf 7305712375291212873748) (lf 11745222791)) (node (lf 1071961176664260774) (lf 1080981571400237142) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248672278) (lf 105565599924282) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 105014769614890) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 107213658325016) (lf 891802891542118436) (lf 12282159239)) (node (lf 1581225) (lf 864791193677381648) (lf 1581225) (lf 1581225)) (node (lf 1585320401457250336) (lf 1008911881861857334) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 1056863) (lf 108864469598278) (lf 1056863) (lf 1056863))) (node (node (lf 1269903) (lf 1080971124227833896) (lf 891820483057057840) (lf 1269903)) (node (lf 1614019) (lf 119859653066776) (lf 1614019) (lf 1614019)) (node (lf 16175112361) (lf 9298239993616737894484) (lf 16175112361) (lf 16175112361)) (node (lf 3522841) (lf 8707601867903835865096) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p38226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12f21d8c3eb07610eae1f583aa87530fac1d44279846e09e213ac23704e909ee11b827a857708e415d44c5880a131225fc405097d09ce11b8272884f100421345178aee145a28ac5770a29144e2bb8512877f0fac1df433584760cd215ec2390579109620084248843100421044238802108a261c4050985143e2bb850e8a2315dc28845758cde4b0a2a5c5750a954eee2eb93bca73b08e49ce45b98b724eea1ebc21f07ad4c0e2bb93028c8708dc321536f82660c8c9b7815ca7d304ac9f3c06d04ed4f960c793e3919a1fe648687f8860309cc13c85f106014f8607b808e901f203c0f847f1918e1fc40ad482b921a20aa45cc8d3117121664868858a1a71b1c43b89009ef7434c7bd53df843e0fca9eed38712014f6e322864b0b750bee3d382fb04194f6611d873b0e6a0cd289cc0ff01f600aa86bd0d7099a132488e50d7a272133c93f44c1880a1302869d0d321ae133c8d650d3899a132486953d787de03dc97753d5846a17b49ae800f04f14f4e0ce81c4a7a31ecc2b793c9094222ec45e8927123a2324459858103c213fa9e7c5cb0c154f363d9925d2797085446a81c5101721b440553c9834a1ccc2508536a78f1cec1d545858ad61612207c049081d4f162f6860aa78740ec7e881bf1fcd4f06336866b0b754e16466890b921a242a92ec56b042a1602924c5ed0c0d46fe2ed938489831ac426051b3880a0ffc27c40d3834e034c0ef4fb58f72194c3bc4f7ba1b646fc26591b29d5f3abc7da84cb1ef5445688a925d09964922912d20b21f6132c91244c18292130229ac19f094214d29dfc4030c5e16ea9dec04d059e094a9ddc5ab003e09e21d6c3eb075920de4358836a77304fc26153b7a7624eca9dac04502d6006c04753b380d209e29d8c5f50be21e9a191c23306454ebe1858d5ca75b101409f84c0a7571cec1d653398f724ce29d4c40509811f6646387d8a74f011404a417f82fe02529d2c4010bd610929d1d26b24ea11b493e53a1846e17b413a539f81d20bd21d7c3eb075d4e7631780bd05754e6e10e80d902510c0e1f78302a7330bfc9cbc6790cea16ea9cac23101420a9a9c9c7ad0eb14b761fd861d25ba4e3a9c8c03b27194e3e11880ab054d4e362e0840890ef231c43b538b826a00f4266930527134bf40ad5387918e1fc23f9c86b0fe54e1602a8252a707169c2d48746a58b17dc96244838ae603e42415381919e23d4479868ca6ff1f2411383f2a6fb198c1f3830b01d20bca477c91b123a23ba9bdc0f702510f5e1eb93798f7a0fca2c1c56b0f6a126c2c1537784460fca9bac0a1264947562df91d4a6e7170c30c823101424c841529371a5c220629b7c12d0fd94db69a787b70f4d4d2e112934a8b1b1f242c6536b8e2a1c943d3484b81560a92096c9151095049e09681f7024d4da61848b768b1b15cc113858ca6cf03e40925365a6ca171c2e19288a6cb45ec2df917ca6c70a141419144a33f455c140919ea6c34d7c93d85c525654d7e2df85c124f90d961f28364a6bb1744129535b86d24b129acc5d126af0b049aac04d04a520e64938838a6a715ac2c181c326a3232c401c91d10054d3e39b87350b754d36111934b81ee04aa8d0d15b23420a048104253846a094a13bc23704ed4b1611b92c4a693173438f8606a68f067c29c53458cc60c2434652e58af2040c972534381ee049a468c8d311a14d061ea8778a67f012c99ec13900554cee1f58743267319ac3d353378aea0fac3a287a6a66b088c09153238b364c8c3205333899e04cc0ae53318ce21a4a122c22d10320912997c73b0f4d4cb6121932b8c7e4ca6471881ca64f22c449387f4a64b00bc08880c6a647238448a88d6a64308b401c8246a63f185c31e531d845a091a98dc6190c794c663a9863ea62f038c0e581d304194c5643988e3920a238a989c7530d914c460dc816a910b221448a886ea61f00640088090a61b221448a8818a617171401f84cf08114c26348868f0f4d4c1e266813502b94c162e38246a6071c040c18512a60308540f88581101a249c46452ff82ba4bf640f87ef91d61fba97dc885122a1f6a388c7110e2e1e9a97cc1750dce4bde0c992f58e1a4bce3fe88d312214bc63378692a5df19c418152ed87ca05cc37483670e1a026642b8927120d025e04c800f012d4bae2b9858c8e271c4c39187a68c8717b4148836b00e209e231fc6430b2218fa974c6170c814b9e3a183aa827304ec09c820ca5cb19ec24152e387de0c02426c5790cf6121a003c0070002213296bc579090520be96b882e91db1e343468925124e23b243dc91511091f363e6887aa5c3245441752df800a000430c82a4a3ab1d4c32048a78c32185c8ea47d18fa2229a428c7d110a1213630b8442904f209c48b884ca5bb110c3ea8834a5b7190496cc88525af245447052d5922e209a445c5cd0b9e45f217ec3ef05f91f563ea888a9063209c48b8830a5a743141a5916aa5a313c49674825922a2092967c3ff081d4b364278833920a20ca965c8cf0fcf23d43f352c982fa0604015417b82fe05ec01543f387d20fca963c5cb0d254b1603a8278a58715d42248482877f0efc10f83f2a583217c49389188117022c046802a848708b412152bf8f2e1e3c0d483aca57b2ae44ae830b14893f0695d8fc1005e00cc8374fc1a5763f4c01c8fc0a57700c401b803d1f85) (ReplayFast.packedGroup 6 0x1d4213547f877a51fa9fec10327f9533606394cb8fc621e2a64c40922ad531e22d8692a98b036c9b354c3817a0ae2a60c045276e00aa888d2612222133c92354bfa7e24f52a5ec1ff025552ee31792d6a973194c349549d842a0554a4e925ca96f200c0e354b582aa070aa59c8bd119552c648d8538a95f1ee43299330a8ff520415483f303e607dca3f54ad916252ae4648584a95309bc199802aa94f174430554a58f8e4dda428c17102de0c8c42887cea8fb06741da947ca94705cc0c9537984464de2409c7e71025224645e8890a94302143f5549f8b0a52769f18194a9371904a4cc7e311d1525e37c87a68d571aac3d35495843e524e3e383f2a9231e4c181548f88861f5440a548d8076032aa45c7cb2913206498e54878426520ca42c3b50ccd520e3d78584a9030aa43c78793075e07fca2e547fa8ba1e6c1d7547d8e620e5aa3dc625056d51e62ec92cea8ef21ac29b54759106233aa39c2931f9d51c645a8500a807020c08e468ba8061a2aa37c21b010651b62c293e303254fce3da93f30b0519d617e83030cea0aeaa35d2cb0b0951a60788474a8cf1d142a5546582aa063a327c64f0b75518e20986ef260305e428046678e6206741f187af042a15ac46488cb10be200c47f8397072a07140e3875b0eb24c0405086190d3204cc31e88e125c204b446b82a506461bb433388da8cbf04b446b83230dda197c46d546181ea04aaa2fc0f728bb0aa4971545b900a1fe40c754599006203aa2bc45308d151563ad94539016248aa28c225289f03e4095544d834a14e2a25c2bd05ad512614e82d6a88f03dc9cd544580d209daa21c66f01f24bc4094845f25ad51069f98584a87f17b413b543d82ea064aa1dc5eb08fd502ea05818ca87319842395437810a0472092c1ff024950d63978538a86721ac49054318b8650be990942da6521902a0ec215283950ae06d8128a85323dc346542782aa0712a12c0dd0251508e10a8584a84303e4094541f81ee4b8aa0ec58328374d440e354198ca24bc2a0bc0f727fd50563f3811ca82703e42ba54118b9a182aa07c661082611d2a06c19f032a0714a05c8030fed50262098434a80f067c3979405894214daa01c58511a223daa00c0f705524ffe33892e2a7fb19ec97153fb8bda4eca9fcc5cf0bd6182a3f5c11d0fd61a329fbc7d110e94fd63978536a7e71d6c9f8c8ff11954fbe2c193eda59604729f5c837102d4f4646d88c8a79303a408e53b780ca019c10648f983e2237a3f5c7eb11f14e7e3378484a7330064047538d8e5e234a9c5c0eb02394da68ab85c522c54d8e3d793d4a6a7132487753478caa4cc299cc67105fd4cce43388d4a62f19c416282fea60b1fe40c953018eb216fc3ad42fb87de0bea96ec04b262d467e2b59300860308dc180492f8dce4f42496c3ef273124ae11b93b6925308549a945358ada14d2493d363233d16063d98580923b15b49e447378e6e4ce248dc0ab25b9245e1f3939e922b0c349b4490d845a4e2a482c3f72719212e30e884a91eb1f1c34948d38ada4d1a463c03d2609230e2e3931c90db00fc999431f84660c7a11fc22d047d0bce1f382f2854708c415142a784620a9a152c2310549111e1fd844686cf0f941b34267845e099a131c22f04c50996117826484c308bc13042f587ce0bd2221c3fb08850bc61f382f0848308b412042a184620a82192c23306490c86119832088130fdc20444ab87fa12aa20dc3f90835129e1fe84a6895f0ff425744a987fa12a229cc56d0a7111ce2b884728a6715b4299481190da2042433c86d10cd2176436885c907f21b441f47ff90da1ffa3f5c86d0fd507c646981f0915f234c457480991a6202244bc8d3112d21ae46988c28fd3234c3f447fd91a61ff2006c86b001921264358848904721ac41147e390d61f8a42ac86b10a91f4e46387d2913f231c44f47e1918e1f82454c8c7115123ce47a88f2912b23d444a488391ea220a41dc8f5107522b648688ac916b243445a4881921a220247fc91d123522f648e88bc90c3247443048db924e236a3ebc9270fad22ee49388ba9163249c458488f924e223a42fc92710bd215e493885691d723ac47f486991d621a244dc9051135221e4828886908b241442247dd920a1f7244cc9171131210e48b884291af245446b47cb922a1f2a451c91511451e36497878c924b24a43c648df925a1e3246ec92b0f19236e492878c8b37236c2cd48d991b2166a46bc8d70b35205e46f859a902b23742cd41f1902a07c2409c81303e1204640b81f0901b20440f847d7901a07c2006c7d700191f4e3e9800c8f9f1f3c00647cb8f960032123c22d0b7e091a1ccc3e307310e561f18394872f0f8c1cb453b8ada14ea29bc56d0a6d13fe2b784fe8a0315bc28044758ae211d2220c3fb088111161fd8444887f0fec21f44ad87fa12b29eac56b0b0115f62b5857c8aff15ac2bf53c7851a4f529dfc3eb278d103e1ff840ea76708dc9d953bd84724efa9d5c3eb27554ee620293b8a6b717dc9ad45838436160a9c7c61d271d4dee111937aa6170fdc98553218b864c82977c3ef25dd4b462e792d0a5cf0fac973488b8ba2222a17fc3ef05fd0c161f78304890f15e424342b584720ad215cc23905710ade11c82b688a7100c22944818af2120223fc57908fd12162bc848486e30fb41b844bd880a)) (q (ReplayFast.packedGroup 6 0x1fb47588edd071655dc2328ee50b92010498e881925c255ca966c00100060a9c9668324aaef1fb4169557187d60fa4abb555baab63b7a41fc83f0f19556e3f68eb11c6e00cc7718e2307d608241f081f907da0fbc1f48285047e2074422955b1cbe048c0878b5317062dfc5bb8317071a198c1c18b37172e1ba4a9887b129d9556e3f68eb11c6e00cc142823f10324b84771955b2ae23b7416a838b2ae74e3c22f8ee8aae33b8caad87ed1d6238dc0198285047e207447183eb07de0fa416480b11de60af42e1956b0b4e167cab8956f2af655cc654557b997a18ec369867f0c0d55ce1f483b503b630aaab7cef31dc61e743cb83e92ade3bd2ab8c7ed1d623bcc2e18e3700660a1411f881d11c63b8c3ce879707da0fa41a983831dea1de43a98c071ba6361431d868125d9556e1f583e919fe556cab2c3eb07de55922edc0550bb64b3a3f6d571041207e4100834906a20ce41a78ee31dea3b8474295731cbe077c0df87ed1dca46fc14a8edf1c6e55e6091810f16891fb60df869902660fdc267886d0fda1fbc0968875064a4e441c58ef32aea3b72ab9c2972ae555deaba8edd071633faabac3eb07de51eaab9c04d26ba55c63ce83eb0f2e0fa412482512ae24d5c9dd82cb1dba3bcc771835106723bd43bc8ee10ea60e2c6ce55719dbe0d3c7428e5f04921e741f581f904020fbc1f4834906a20ce477181df1dea3b840df8c2b18b2313c1c583091dba31841618fb51de61d4c632556f8ef21d4c65e556d8142032aab5c3eb07de184430b82bd017a3ba2ab4c38b272b18649ca47dd8fba2072ab3c5cf259d559605882b4a5fb00f40ad92fd04854eb628193acaac7140c2f58426aac31a7c09b84aaaabf4c74363955d91d6207aaadc38b1db9556602992ceaaaf176420755558d321b1aaa9c5cf081d554635293b8aa9f0fb41f794d580d209caa58c3e30e62236a9e1c5a9084a1aba6cac239046e0bfa357c4bb0a2d1aae35786aa9b271cc43ad4d8f805644e4a6a4a85807a08fa540c213038d1e2e331849906161a32138c2710ab2365a36ec22509ef1f1497542718ac6316436b8d9b09e61ad45428a81098e08543d985610aa636746ca819f0e5e1b3c36e954f170609c46cc85830936233446488cb119e242c44788bb11fe1f9c46985370eaa10e431984f71b1e1984075843d08ea11a405f8929023204d4018878b00ba1f2c3f6815a89ef160c46688811192126c5418a8708d652c46a693970206121c208843501062fe2138c56318b215846ce8cff0caa1b3c5438a830dba4f0435a84eb09e6138436b85532a9e2e0c6ca819f1b3609c46a683e701d21a4c3c88bf90f66467c0b681750a26364a138c56318b215846ce8cff0d6a13ac27984f70dae154c36786dd2a9e2e0c6cd87b3042a0ecc9e180bf08ba4b946c784910b0a23344678bf910b21f9c13853c38caa2e0c16e82491952021404b93c2aa9f33fc6ca83b301ba553c32a82d908d24ef431780bd0bd6114ca8782bcaa9f36646cd87b3042a553c24a8584aa9f33fc06e872f1b361ecc1d988cb11fe1d5431982dd04921832aa6c1fd0a9509c610a8271010604623c5c929030e1c243c5919e84e32a1c54193c101ca03a46a692ef25c60ab412a85bb2a6209c46bc554b816e02b423454f7843603aca7b8584a7e31ebc9f855498432020c24b949eaa8f03cc07a802a872b06743988394aa8b1bfc1b8554387a60fcaaa0c21b092e1612a8fc6ef02f20d9aa8dc0f72a36547c9a6553f82ea1b9c27f553d90c22492a9dc3190d6a0d72a2ac3b528a954e60a1802aaa6f1614a98885d90ba2352a8dc37306fe4dec058823901ee088ca8d83f30f1e1e4c18185b9269a010c03493b30056169ca9b82bb035a0cb41d6553781ba4deaa8dc37f26f602c407b83bb079a19d415d85a72a3554d64798806a67f02c411c933e98d712542448c6aaa6708540cf941ba8364f52a98c1730dd20d9a307c907033a0ed4398860eaa5f060c28b552d8e5e5102a95c219032554a6373870899eb05cc0ba8cf4aa4f05cca904143828e050c106552580920252a91c01100320252a90c7b328db0864a36551fa5c60bf433c837f06e64ecaa8ec3d126f1546e9d9934caa331f1c998551787d606a41064debaa2e123424c8deaaa2f2ef42458ba2aa2b1f1c97855138f1e1cfc3a192c70b75528e04194a2a9770ae433994baaa23036c093550f8cf6040c24254e782f2539aa86c0b12a17189415c460f90be0e5a306c60d0b3a183a08dc0eb04261244a4192cb023551ae07f826f0605204e409811a838351ac08e410d833a0f8c109810d038204240879509901a1fe40c5410d900a20043fc87d7021a062aa83c05b04cd53a633d94e8aa0b0bf4a81c20506e154060418192a9ff18b415d54fd8e5e1d6aa7dc7fd10b5516ea2d81c8a9bf537c0e254f9808a0242a7bc47329eb225446754f384324fc2a78c1830a2953be1868c90a7e34f549f88758a9db21743c64d6581d603a46b254418f5e5102a75d139060553a60818302a9cf1bbc1b25471a5ca4e749fe4893a8e2224a982d305100953960bc86ef11f1538e40481c4a9c3514c0e354b1907222eca58937ca9bf20244325455833a1cc4a2a81c6a9bb1fe440654dba8a61d62a6cc04b01c5535e04093eca9ab0aac97154d3872e14e44358864a9a3067c29b54cf8bee) (q (ReplayFast.packedGroup 6 0x131c2658ecd1da21c8429285031d823b22173c0ef07c20b9c17488f89c430fac1f48bf884e304cc75c80ef07d60fbc1388eb30716388434f8ecd1d6a0b842708d4e9c433ae409982711d660e2c192884f10664e3c22e8ec484e356dcae08ed50c22170413848379f623af475b95dd07d60fa41a5834d1d023b64099803f0d3220dc7108901270e05740dc8e2307bd38862e2803f07d60fa4364874907be06e40ae87ef10ea102241bc6990b8a00fc1d983f71cb6388407782d1058a3b547598eb50c320b8441b8879081120de09980ef07c21fcc41b8855014a05740ad82a30646067410881730fae20040e34e239db21a642e2803f0e921b247118900814b08bc052805f001957761a5834d1d02133c76c55cf827e05aaac5c4c91d9a04fcac555b58b3e16bc36f55938c221902760c4291d813b962f58ee48b2f098c2cb83229f633ec419c9593067a3b62138c03f07d60fa4204887910e61fcc471815d0c820ed41388d90ab273ec419c8ebd2b6a396cae795931d0255c476695dd08ce3b5498995e2ab9f573c2338ed4ab9f16bcae08eb30c3255c476684c90d2e573c740833f1d7257963a986c911fa238c8ea55cfaae23b3426486972b9e240436487532bc70cdc75c55e185c23c3aaefc24919795776ae78900abaf0b04ab255c5904a0992adacfb12b6a171419c8ebcab6b3ec419e83391db13ec67d885c90b8e56d27d8d5c506763ec2aeac27f1cc53ec6aea95d70e0a0104ab880ef1f62133c985887910ea208c47582430d8e09fc34b8f209f630104ab880ef1f62102443c8823067a090c13f8f2c9f63132c7d5871d1f61575eab895d70996133c19e8fb0ab7f0104adf55db88124c5431e55d787da0fa41c380412bad57661408242abaf09f4adf55d5aae23a8419e8eab09923a2402080ef04fe56faacfc12f2b3d574e3d287970b7618143248692aba308240fc8128ab9f21dc98555cd8536572e1f683e92b931c9c1c355c5867655c40778e2b1eca3a3c01e95b52b8a090cae3c27f1e21571634b84cd026a0ff4077822f07c22064410881f11464e1c47584ab095a4c1c0ad86c70d921b9c0ba872f033e08443d5870d25f2244402d886b03e21f2c0538538ab871a0c7af5313899a1a5c98955c187d60fbcac155bfab76090aadec4cb081156ee7118820ab733bec1708f10ab6f0fac1f786252b0556d619e8f76ab670904ad8d3290c7956b6ad68818a59b0e2c9664e719cc255fc73855af8fb656b643d8442ab570d2416c55a988da246aad3c30b17e156962e684ef259d568e1f583ef2b3503be07783ed07de0a449d04f7f885610bc7bf55a18e3a1812acfc13507d60fb4ab883350d4e3ec2774c5cd0eea3ba2acec0a101463becabf8f58ab370b74169862505793bc61f583ed07de0adc77882b4ab330b0caba559790b22032acac1370f95564e1f583ed027a0cd2ac8c1752a52563e979818eab1b0c2c6aa558b83b605aaac4c5d30ee21b7aac3c8750d3223ac36355858a7a12f2ac1c0b10579560605080c6aaff0fac1f7957d8c5e02f415e55739172237aaadc61d0885512609a869709553bd62b880f103e13bce2fb807504f53bc62d3801904f53bbe02085c9081221e4411931c9dd72064410881d10f61f844718443018e124c31e47ed81461fb2772c5031dbf01ac2134edd815618742224eb181464c9272fc0a3019538de34a83249c4721dc2044aa783721d241ef47ed90420b8e3f080ca81df1fb475882e301dd18ee23181de85c7170c77985c908c23b92077c7ed1d6218ec01e931d104238dc77a82e301de2a9c72f4ac587b60f7461d4aa78fda3ac401e931d103a238c3b88ef32ab61902077d3872afa1fb4758803d045a388c1f583e107da0fbc1f4815b02ba08445628dbb1b2235546bd8aa70da606740b98db901de54c2562d3870fda3ac401e957d02ba056c108822d1c460fac1f083ed07de0fa436b86db1ba62b146ce8d851abe54c40ce817301df216c0f880ef01da1f4a171c74905c6397e778863b1c6e3bd47758ee5098e17343f68eb1007a4c7441087e107d60fbc38e86df259e16bc008804f057a397c76f956d1db93bae26385cd09963bc47778ee98e3a3b8e35286de9dc34b5c9d24edf9cbe3b7c31d42e39c6e3bd43f68eb10c7600f498e8821270e55f40ad815d05c6397c76fc1bf069a3b8a171c2e309d63bc2171c0bf0422388c1f583e107da0fbc1f48d0d1b2235546bd83b5033a05cc77181c7058a200476e8edf05c61f5a71bcee10fda3ac431d803d263a207c475882110ee1f849c3930b1dca38dcab986c89dc31a64a248ee09c6f131c23184551cbe3bac774955301464c9471b55738c7655f41f683e92ae635ec2748ef0aafb04d40998eef2ae23b82ab9c7ed1d6200f4363815b0f564bb2ab8c3eb07da55be0a486b1066951261f583ed0d2a1a5c19a81491ddd3a1605f94488c773a141a5863b06763b82968c05325a155ae4718640aab71864ab58edc8c771fb475895711de6170c771955b0f3a1e5c1f683ef07d23b7c1a9829b1dea1de4ab783870d321d4c3828d191abe1b1416a830911fa55ac471863aaae33b8c3f68eb107d60fbcab895730592189472f8edf057a00e404d957f10421f84abe557f8fda3ac498e85c706a63bd2abec7ed1d6200e406381131dd555ee11f95778fba031aab9cee32ae2) (ReplayFast.packedGroup 6 0x171c11680491c6d1036454804900aa10347ff822d0b8e38de71b881f118d38de2668697026a23ac3e886c709561c1427d852520d11b0e2928ffc881b16fc454804900aa00b4007840d0d8611547fd8ff9014638dc738888d10f61f8c47080c7093218f271bc46b08da10947fb46c380aa22a4024840d0c2e11547fc440d8b7e133434b8135081a00b436193211c6e1d3c40c8821103e228c9c388eb09564c1c36381bd25f122a6206804900aa014c016800f07fa3f4c7f5822d0b8e1a5c23084551fc63fa47f086171152240c738846b08da10947ef4903911a21ec41188e104863a5c31e48a98c2e17742f588d91fbe221c2368e708d87171c45487050d86240c47e882311c6090c31f8e9784fa19fc30448a98c16181413e867f2659214e45488529d27208c9904e8d837e4c1a745c1bf25fe4c722c9c59306493a1e3a4863e9d030b5c16e83c3057939f605180c69cf714a473d87bf0f4d06ae0d5854a9cf714a437a85209ce3028c30b84429ccf4c4c0df8901270e4c1a732c36904f1398639d8778902f205c1214e5b8fe6056a72bc697026a08b44638819103e228c4758e5389561b1c27d87050a4938de9c493209c431b643bc4e1d8e0254ba553c0a30c2e4b6c2214833807200cc7e44827826e0c942c9931c902f4b5440d465f8a7a4ee22cbc82110ee0e4602085c908110c76263840886230c9443683b50d910b9e1708f24815309c417380a9098e3bba173c0a9098e09c47d880ef1e6239a4747859706c20d8c4138833102e3dc4553803d1f623cc40998e69063a3bec98e8821270e05740ad8211103a211440f88eb103204b430c83b31c5603bc11783e107de0fa434c83250d920e441c9874f038e3c441738a43100209fc32f8310902f04cc07782d1069a3ddc34c95c7102d20ce2e38aa6904f0d742758f6a8b2f03bcae38133007a165c7bb823f0266206409683230d3e13847b240a9815220cc70e8e8e8b2f171c34c82430646164e096881884c7165c40c82430b26163c191882704c5165e412812d0b2d38761388e691c3a2a9c077831d1df608bc463881925c2212c22e8f589c3b03bc734831d2b71205e01e85c7102e090a553c34d1eed20ce05482711f6220cc72b8aa70b92010407795bb2baa090a553c4cf069a39f2419ceef10663a2c267834d1e79213ea16824290673bbc419884f099e04cc41985c900820fdc077822f154e090c40c834d1f765734729805b0f9602ac22e8f96954f03bc13f834d1e59213e077834d1d56213c13f8e88909f3a942648ea10b9201040778243109e20642ca85dd0bca21ec74985030842109c235801b097e14ac29e8e970156111a427c5c900820fdc077822f0d32090c40c88d70c3a117474b4833863a3a1c267834d1e15205e1f583e91042207c9c388eb02ba2a9c364474d9216218a18ec2c52ac90bae2e48041263902a613880a91e7e399c02085c905d6208443b831d1e9e241418e8f4f0082172474682eb103a238c26584cf1e923d44352874d1df25704308859f1d651d3602085c905d6206497080ef045e11747a195e110951a7677a88de863b01042e482eb103256dc77c92e101de08bc78782e11096117c7a142eb81de090c13f8f0e815309c47d881f904020bac7348e651cae077c02085c902664c7440c881f103a208c09688e306ba0c741928695015239ecac487211ced02a60968133064a1a549708e1d015239c497487491cee1c841dbc5cd0dbd0c7609983f707da0fbc1f4838b1cc20edc627831d18a90ede1c58e711cc204cc1fb83ed07de0fa41da92e91cf61dc46c28d5f063b0c7418fc0ef045e0fac1f7825b04b2205c3e5861101360af2175c2711f6220cc747803d1e6238ac1ae8e5b1c6e3dc42e1931d1032207c970812d01523becae0859f0b5e3a02054c869026603bc1f0838b0c32213c192831f05460a9c3a8874d0d3a0d8417682eb0152237c71081f104220eda71bd5b70ba63bec1c58f11026603bc1f583ef04fe0b845428c9510320e0c0968e370dbd396e74787491cb61dc47b84e5b807a170c98e881f103a21a4471884f1df6564cae0484f87160ee2419c0410b920d7498e8821103a4e1c4718e5b1d1620cc75484cb1e6a3cdc35287210b9a213c36f4ea99d1603bc1f583ef1d523adc79d85d30ee21b7c3528f351e1a04d4170815d1a9e0ed46b74eb7853a03bc1f786331e1a0b541708ce09d531c8479b48338082172498e882110ee20cc2044e5b8082172498e881d11c6206409692e11dde3adc72d8e872b6e570475486110b3e16bc7594e5b8716396c15182a10b323ae600583249cb7396c07743b7871621a41db4eb78082172498e881f10d220cc1c58e2102aa0eda419c0410b924c7440e88e3106656dcae086110b3e16bc7598fb70e425594ae085b10b5e167c2d382392ba53ace32087491d031c7c36f4833899617247818f050d4a1c842e686df0e921dc478486410c2e20ca72dc2e11d11213e3a487711e7620de30c86409067117477e42719f623af472d88371d723adc1388e8106a63b642e286991d8a20cc75995b72b823b5430895e490670d4c76c8ec50b8a3ae41c58833026e3b341f583e909c63642419c38b0d320c94427812d106623ec7604ec58096131cac54ec18d921d4c76a938f08be3b12138ceb7029a09c41ae4e23864a215440b427184e2)))) (q (q (ReplayFast.packedGroup 6 0x1832b46c0311fe95a26393968923295a2e11292eaad131a0c8c55687873e0aeab42c08719055a0e597830d178d5a0610a8f50acff4f942c254efa9de2dc2b3ecc8306123372b35d66b2cf70814091534da69a59e6095967781f219f2b3ac349049d516e108945a911733741858b64849f222c1274f519ea21612445c5cd111559be3f08e7cacdb0c345a2566b8b3e16743d281250246267407b867ca2d7131c2b3488b8f361e4c3bc85d122d659acb368d450ea6222c14d9001085e463ab36c79b0f261de42e8916b2cd61a0c340966f070a4dfc1f98379041e59b46a38d4119fa59ce0668584acdf1e6c3c987790ba245acb3796718ea63462781c6e90e19033646680c98dd23c0a000c0cd00020322b37c683231d59ae3c9966b1a8a323c3a98d1507e6088c5f58b6f0102025c800566b8f261a0cb35966d8ea6463a8b5c5d122d559a603593a4a2d7173c8b5966905363fcc217916cacd7591c9bb8d18acd31e4cb348c8f1a2a0fcc1118beb16de020404b8ff2acd31a0c8b65665acca2d92b33c3810c1959961868c82acc306a41d6564799260c345b950d3a1a61c32127d647049e0a6c7ff85cf2cc245eab31c6e90d0e1c3448588f0acc310bc8c6565f81ee0bf2b23c5d12c8d597646788f30d0d591e30687272329590eb219646acb708740ef565982ea51b2b2bc06b084959561b98d14aca74e7423456518d3204cc192564f8cf65832b26c37f1a290be62cf859d05f1592e19c83acac9304ccaed42f985f209dc00c82b8ac8f1e6c1d583ad05f2591605c82b8ac870da44954e218f361e4c7104e658b4216741b48e6500360cd2ab5c3fd2ad556ce2e195b2904f1a7c4134d8f9b2a363aa4fc219293d544e3cd9512a95308eca5455bd807e56f2745c0391d153aae3d58eaa9ccf16fc73354f7892253daa79c7af29e5528e10b94a2a8df125ca37492baa9e24aab20d6311295584e2f39612ac7f00e4121563d807a090a754c3eb1d513a3601b8e8cac7700ec20456398b824ba2562c3d11589503e245940e8b0315ac2c056378f664bb2419c04110651abe37c86ae872b0ed41ca53ad89ba4eb2b0fc21529054e461fb9390909708c442548c7845a231aaa8c0472c3d5436164950c89cf139caa8539f81f24e7ab1ac37f07bd58ce0f981ff025158c618389daac5f005400b93c0ac5b028430c82a4ac5719d415a5629889a03f424054f18e0253c2b13c5e70bd21e9ab12c7cb2c47206411f5543843e550a1b2c6e906c958862c294f508e9587e14c935cac3b3f9c2169124ac37021ca9556198f3e1e6c35993c0ac2f16ac2d18604a78701cc2115051a0a210bc2169266a0a3414421490469773006c0be93c297432e845dc848d093237925dccba1173e122c5dc56158c4e114ab09c61f0b9616ea5d0c497092a12245d056118536025ab07c5630aae130ab06c5ef0849582e3d2879f0aee060428a960980de0832b03c48d1b59580eb019605ac0a044408a9098ac0b3f440899024ac07486cb00d05d021e42caaffc21d01ea083297fc13325fd57f6077828104fe38e24cec57901f208324cdc99b133a16ea705c56b0ade382aafdc3d526f157e633985baabef1e6c96b55f581d6124c3308474abe71a9c36f55f181620aeaaf7c225025157b607c942584465092a62c21d298957ae3308eeaabd3067caf055e7923a5796a59857eabc708540e255e1842a071aaeec7b32a51576e34c8322a95b1ecc10c94ad2a7d07660ec80b1058a5362aeac30d02394bfe01e92ff0485574e4588906ab8f1ecca9955c19bb237e42488baaa6e308b44639371109556ee26385daab73011c04a55b7899a1b1a661cccd0912330a147c049051d5576aae8242ab2700f40ad558b84620b84425558981620ae2ab5c1370d3e388aa97c80b0f194f762768f08a71304dc192538183721d242b3532f8c4a0aea252c7f50325106625284190f950a3e1478ed8a65b01ac9d353138ae615dc29352db8c4a196a96ac70721a7242c46e50598ae615dc27485208f9f1f443e74fedaad623f27cbc2191ed71ecc9ea8f51a70a1c327a7d0d308113d2634c86c89e8705d410c87af27ca4f5279ec617114a1f444438875088a00044824f3b8aee15e47664f35817a18bc2294e5b807e396c9854f0b8032038a784c5730aee1482781c90b0e193bf69ee86c89cb7396c43c4ef9a702161277ac70f270a15f2775c7b509364e042c14ed980d2025276ac2e104c93b3603584229d8b1d140da83ae9d830ed45fc4eb78c2e3ace2e095da9d5715ac35e8581270a1c22754c7b9265d04960f98124881b102c2064ea180c6099274bc6090c1619bc9b54e578e4e182a724c5ed1cc938de99088a98146185c77546c382ba1fbc3ef440d881a1154024905901460154800802d08c2418483685c30c2e3bac990440d88c210322cdc22d1046231a206c8a9099a1a5c09a804900aa0ff420685dd1c6e3ffc2df86c3095622943e8888708aa3fec7fc86171ce2166c236822f1fee17dc7f646c3899a1a5c0248055001e13ec36188fb10f6115472446c38b7e012402a86c29c933fec7fc8e7108d611b42118ff68d8713ec36387050d8538de2ee84cd0d2e04d4024802d07fa08b42e38e371cae4c8440c8821103e228c46b938711d612ac25686130c2e185498386c90d8e15bc469874f0dce21ac72488de9c6f) (q (ReplayFast.packedGroup 6 0x172c03d56ed891636b2b75c0d702f55ba61d1820cacbb1ed4b2e8584adcf0674a6ed4dd031d5b960a2820c83131ba40b992f680f7062414d807aac9b1ed424a946c83130624b2656798b9a173c82551b78e96236a132c5290962149a0c4d1b700f60624b3c82650916125468e80f90256088c689566b89f6149a826c5e508350c7629484c30a250996148860104fa167c2ce967904ca19f407c812b041e088c68b87b11a263d44374837519dd0996b3c85cf0b9a041c2de82df0cf659ac18e8265274a003c00d904d20c2410c0208243104221dc98589051fc6131c0b5504d8066090c187c81d108a0c3a132c265209a410c8048041102e3a82132c03304862064410882510ee099421592950a52131c482431da0be49ec0198243255e20842948877063956b602095ad04855b8e3d996e183264bcc38456df904a3a82b59c041007242a2b4cc475111e21fab41c6172b655936b26807aac8f12545b656438f624bb2b1bc04104855716ae28818ac1f0e0c68b552f8d7a1c3a8dbc07b06fe46daa77c4970f664b2a94bd29720bd4dee30c863d11c223a4970882325be090a9a6c37516fd4a5e93d842b252d4b2e10d91e18b0a4b2c08c4ea18bca3a828dbcd1500f60e0c1ba8d1717be1ec467786e90e1a24443fe94a316c9466e24c848b16cd033e8eb91e10856404a03dc07b019e46dc8cd530d8fea1df4982c85706cd46de111937aa337062464180cf00f63454142967d0cf6342c07b95ef1a26123c3da85a117be1e943d1879f043251b42c2816d02ea233468788811dea10d461d8411043a145c0a1960e9deb527477784368fa71ae446b46d18072164cac04687807200042c9c7dd04850be60cf94e129f9072634c8592819f033c0e481cf833616320e4c0cf0312073c13f81c91a7a0e041b98beb1a8658dc67c41c9819e01eca8e859d031201ec06781cf0612036c3c9822307e60ecc13f859f05f2562461a8ceb19ca4d34a228495042a02fc0e4919b08ba17348db937123790be603d951b019f01ec06782250f264bac0cdc7270c19033e0c481cf050a01ec0cd8d152cfa344c17c80cf18761ed42b08d0d293a2f7a17cd67d0cf6342c24787b50f361e4c3bc86b50da23bd468b419b8312073c03d819b1a29033e2ce80ce83370a1413f80bf0b7a1974b3e8d131a3219ec3da8d0b091e036c61d961f042a232446588cf111e200c47986870c6a0be41d981c92bc257a401e81e903364c74239930d08890be632e967d0cf6342c24787b52c3e233c479868701ee167c3cd82f9076a1d4c67f87d302564c142e691bca60b1e6c3d187932c851f4e0f98121075a0cf483042f9ac3e232c40180bf2bc257a40ce8d1119fe3b1417c91a6839f01ec05f8c8301b6309c3c9822307e60ecc647865d2a3a0e041b983bb19262f1c6488c7f19021eb410881730dd20f940ce8731039e3234b3c8079260a071a0e7c56b2a5e5782067c0f7043a033c0e783c52d3219d203dc18929de2dbc673867b1a3e03ac2b8807b04fe599432e87d3188e084c1c0837317d6350c67c96b32c6e4dfc69e54ef80f6339c33d9665061a2d9c2b8827f0cba0e041b9968329de2d843d883e50dd258dca988b6d10b24dfc46e83bb07a22d8c3989646832b1c3c48887fd032306540f08190adbb079c0e247d3acca1e4c03ec3cf27bd01ee2de807b00fa1f4ab4bc561190d1f4eb32838106e60eec1e88c8f19ce19ec32e87d32cd954f6a3e87312a791f4e5a78c852c8e32045e38c9118fe084c2b880eb0f5a0f8c0ccc19d0e625aba03ec5bd00f60f3cb32407b99ce19ecb32879326fe4f7c6478c2707020dcc1168b4f190a2774b4b8c8d178e09046488c7f01d61ed441083e502e6549c8cf807d00f606640cd87d2ad331e6c3d187930f3e5a6417d41c9ac3e4d440e45697969e124c6424265ad2e1a0c82491b104ca49a2b6dc4cf1ddd5a5e93191ab2086099602e85e504c959b6b368c2699cf5a5c6478b6f060e339ab32d6651a295b6621280ff05f9593eb6380752c9d5b5e29485272dab135c28b567788d2154c05e8452a6f7167c2ce937b2cee04a2b69c3830a515b4637496cf8f663d42b66c4b500555b2e7fe918b085e45e2b64c1b507615b1e03a8276ad8b36bc2448dc8ad3301c4b4c56c38f361e8c3c9879f0c860bea8a4cffd05064522b60c6e925ea528a8bfcffb22fe45d2b5fc37f0c195af63748eaaad7701cc2848426ad731584294566b843a036cb354189831259340c496ad0c195ade0899084ad6b548c15c56b387760f441e783731a0a35146238cf907c6067439896b18f565abe374817311f15ab61c08d14ad57190c10656a980d2019c1b856a7a106043c7fd56a58f665a8e10c85849e17003c7855697ad2e0c241868b5ead432f641848bc6ad3f31fc646969d82e651b29a6c59f0b3a4d32b4dd4b1120d4c5698a8904906320c4132569986d609e2b4bcb4f061631f2b4ac083010e2d3ab49c22904195a4628c8420ad1f2d3c0438b2ea2ff10ac8bf568985c2451ab3ac8b110fd51d6a3a858483130624b31c37f2ccd093e66c951b16c1062612796752d1e0a6c1ba8bdf0cba0d2c2e796892cc61a0c863865d0b9e5a24b3186831ff61a0434196890312345c67780830dd22d947a88d132cf308942cf859d269659e2b31d17b1ffe10bc68b8cef0f62598ab47d6752d12) (ReplayFast.packedGroup 6 0x1cb42ae8d188e5b1cac68986e902e6156410887b11a1a1af40aa970e8e571cac68c872d0aca30ea396c7b102e64f94686872b0ac23462395c2190ad61ba40b983e50f625c8432e84952daa59fca9b88cd119208bc42c890b2962236c1b28cdd0e121cac396813304b61aec5098e22aecf0dfcba941a983520f14bb2c32707595d8e32e96f4aec318a4ac45385a70a1c2ab7ac6332de95b7610893d5119a232c3fc88032dba063a1eec79b0f260f743bc575fa9621cc41da975d92321d62badc56f280e1cbc492c8bd12495d662f38606aeaf0e541da819d29bd5d562f38604aea719fc3065751ae420dd433f83732cf9503e078940eabf319dcafc573d8a325cf2ba7c32f07595d363d586bd0e115d2e0aa857f27c60632892d11d224a10ac7f357418f4a1e8c09c816aae435c841c19740ae931e4c32e83bf07ae2f74a588beeaa53242c38786b52a515d1e1a8877883d31e6c32e81e9032e067c2398be7087212e42a557458f361e7c25986cf0d655d0e2028401144238745065741832219e43388604ac970d24b25573f809605aab9ec4b32e77144c287818108495ce620284010a1d5cde7818ceeae6b08ec20286b10b755cce05f84688a6315ac3cd865d17c22f6c5978be507ca05e4374821b01d61614a7b88cd119210e445a88db0fae13fc2988197093e152c5f357319302260c2dd572f946228cc2dd572d945228ac2dd572b80860252387c6ef02f21e6c3cf88b510b21c3ab39c2192ce54f9610c815527ca4972b94c07306e15c9e39981a50a6d5c9645889070e195c8e2598528ae4319c40c886790c115c7611c82372cbd539e96485148e1f13fca73849f06321aca385c70f0efa1c2ab89c6bd0eb15c262448d0aae075c2464656818f665a02b80d703184d5bee2448b66abc32da41838c8683c75c046494195abc215fa0c8c19103c606545f7951d17bd064603d85ff0321503628a96fb0a1d2b1605a82b883235c4c2ae807b281a19bc6898d0b091201eca0697130c961e6c3c985cd0ef215846898d0d2d0a08642bf88cd0ff206440aa8ac4ae2750340ca8d18a81b078ca8e807b03c60654b8994a50bfe15641d98c931a5a021c2af854f1896503469d571380f617f40f1951d2e255c668dc82e123cd5c4e0ca807b0cde5c4c6a084891a455c4e03d85ff032a351c6a08c93010e549c1b98cfcad37152c0fe8516a8a705ccb0d4cab843205ccb4f489382f2224a650c759185b514c0e2486190c2203a0ccc3e71982333c2b887ab2e160dcc1dd8c2d1942066465554bfa97e364ab44c6e92d363c0aa76c73111b9224e20986ef1125538e29397190a51065603d85ff00f60654a7694e32d1153b6a76807aa9c701ec2fe81e300f6538ca5283b3032a3244043855f0ab2153c6248d2b1a72503610881552819538e03d85ff032a01eca7196898bfa345aa71c19500f6538ca76c5fd17d9538e03d81950bfa19bc6488d211a7e021c3d7848928da4c9e0b9837319f534960b989098f5e51b2127c4d90a2d0656b898909049e1eac2af855917be3434b428c3b02aa1af40ca490980f6078c33894a5049e0ecc3d5855f0ab2153c99394e30e1e242447f87590e5e2f9c6928c43010e05540ca54e38f561af45f18ce106e65c6c67953278f562f1c6138c87191608440aa952f033e538c4884ef584ae1cc4a76424f80f619bc3d5824f17be344c68582192d0a4c9c2448d0f0b0a549ca908f51119a232467781e70f06220448588bb086a54bc2088d0d1c3a127c25885371a21093e03d866f049e1eac5f08be909125c2c1b98bc117b60854b39424f80f617442ce867103c6088c9f494a5020e1eac33786711dea093cb4483730912337cb8d8cf0ad131224642424f8ce21eac1278ef5991a33941b9971c849f1eac10c8585119a2324440890b10be3c0cb8f970b07760dcc1278c3719da021c77a968928f95c7e1b98c7eae3b33dcb8dc25725d95c662588e1ca7d351149f457179086206a0ccc0f104220662b8ac2191d561af43c194f283c7078cb89c5ff00f55c3eac78708adab1ecc2c2569fa7ca15fa0f1c07b0ce2078cb4acb6519060c1c66e562183060dc20f1c07b0ce20e04b82970b012e19bc2ce864d2e1e5a7cb8397032e02078c5b38b5f2d2a5884b84937f0ab20dcc1a5834d16d209d45b081550d7a095c86d56218912549c671c37316c1078e03d86710c9a5c3cb80970b2e0619bc183808119be12340f1970926fe15641a5971119c1078e32e848d03c6338c07587ab04221e7cb10841128da52740b68ce12daa1452b4fd70b012e19bc5e38b4f190a309c6499695091a5a7c9bf85590696321cb88c1551fc55a7e3378c85091a32343d783732d3d5c3e1e88e20ae1b03240ce880cae170f3ca4a51eba3d60b848de570996da0c1c6725707965e0c1c5ec570599222dc41838ce8ae072d141838c34ae032dcc1838ceaad430dfcb5056ff82f213fab7ec0812a4d4f2e9e58584abc34d44af056f5892a5972a8fc7fd12223c0aa76c3e50dde53b4a8f564d82e65932a15c21d285522de193835c9127224c23a41e388265bd499388b703c6225423a532782ea5bd49938192adf3123cb7c56fb82fa130ab7cc2192cb95bd60ba96f4adef05cc1b256f5882614063738500ade71ed42c256f182e6063ab77c14d06320d72445c88b1a2959f6b3e8d1480f7))) (q (ReplayFast.packedGroup 6 0x5cde600821118bd5b7635396dcae47313ca348c5aae4308e411a82d6ae3f0374093571585b20eb415e570f8b965d52a9bc7a50f361e8c3c996272eaa19f62cf867c96b31e943d1879f00ee145c2029538815f16aca9b40ad815e02b41064b5596b212245aa570d80de1092b82c62905715c0e05c820cae03122455254bd83e652f2b73c32f2e895b76b9a84f8ad4300840b5567f847208ec55796c9150559b60aa87af2db9199e0fa8666a5834b046c9564586ea35229f2d3e50fe958c60cf919eac3701e40c954c38c52530aaf0c8cb03ce200c0e15591803203fc33a558f8dce05d4a82d58f0e1953d63d5821102aa519635e8d32a7cb15c4a5853cd842251920f4c1e90a2d0f161e2832f2cc14c360aa93cc9d5708e411b823b2a0934b6b368c46833334b41c181989a5b4c349f28eab033234b468987270db94c360cc930d07022f7a986ceab0cde5c84a7a8d2d2e12320c0438cdd19de05cc12b946d261a586aa94d18b04fe46e2a7ac37703314f960cc972120130e04b4a4ef5a0120a148a34eabae420664696967e9a3712242098d1b0b0934b61c081989a57179c3044d1ba9ea51a2684c4972df534069e08cf3803a1092395c4b90d6514c610d84910b090d96142900a833306642ac836517be06642af819926fe0d945f1872b17d619bc5f0857117da5c840c8865d17820dcc1e8853117b62fbc5ee86e90f561af4baf4365833215641b28cf31a2d33d640088bb11a533ce1b2872b1a865c2c39583651a8634acb908ce90cde3484078857107ce0644624821102aa0dcc2988cfb19e6341a1b2c1990abe06642ac83650aba06621b2c36518765c841b2819919ea34241128d1b1a0205546864d019a3234343d582111a01346eb908d09042219b40c8879f14220dd468c93e90f56343435e8a1527820cac1b881552b22060c6874d0984225a541ba8d190f5634340aa8d018d7a34cc6774cf58e5634521b2c3650ab20662676d60d0a2d0d960cc855d03320d94336866f26fe0eccb9081910cba0dfc1b98531069a0d2c1a4827519da30f46258c3f186e30e42b887ab0d7a1ba439894b12eb933b61088ced19d6348c6968cfd1a120f9c2b880f102aa33ce0b996e699db08443d58cf30d7a05546998ced2e3d33ce1088ce11a3633cc68083e70ae233d2699c1730dd25c3a1b2c37f03225d620ccc19917be06641b28d168e5b07d428943658332344c1b285650e59288620284011c3a2882396c36503321cac0c88a110e5934c69aa8253008e049a396c7b31a2a28549e086cd0ac230ec3cd87931a1a0554b6e83b32ed90d960cc8d131a621cb40cc872b032234543d9821906ca52aa698c72d03321cac68a81910f6608643cd879f142228549e0832b0d9e4f54ba286b3119a343c24f88b52a7d349e1d59645075928aeb8a8d0c8e5b066410c8d191a1a078e35e93850b0106660f1951d03322fb45f487b30ad606444c1872b17d626049e0972117b21e4c0f1822307e619745f7837317b61ba4396837f0a620cdcba28bc717ba3bd45f2472d97da2fa43d9856b17c63aacba68215120e5d245e0419983c60664396951d1a8d1cb60cc837319f605cc69f856b032228cc3958d4314624f04b908ce90f26078c11183f30cba1ebc3968d2b06fe14c419b97451922341c77a8d328e5b1ebc9f2970b189106660f1872b2e4206443968d3d06e6547467b866f1a3a15c45158a29278233943c9822307e619746a087ab1a4e0dfc29883372e8a06646818ef51a6153b6102812a9a4f1eac67b86e90cba349cba6890729620eec6814ceda19a09fc86d472d8f26078c11183f307661cacb9081910cba0dccaf0970b2a3a14c419b8ced0e5933d60b980f12e1933b63d982192e420644a94866f186e33646788ced2c620f9c078819d2e8a33d48cf472d8f661cb4a769769189553b637483e50f6615acb8a80c929da3402b18ca0d14164f02af0c7b3043233e4a94c0c9295723349ea4667840a04a20f4d7230a29078e0f18d1717be078c5b281e31a261ecc10c872b1a2a19bc68584912daa233448581e92e6d0d9642c8a11142a33bc9e081732a520d9468783192e8907a6b9083752d29078eb9081e306fe5c120f1d72103c60dfcb8141e38f2601f4af0972103d20dfcb8082190f6615acb90819119ce19bc1b9853103c62d7c5b08b6316ce5a841f38173033a03c440641e383225c8467385310e561e6c3c994ab2c62199c9e081e30d9e0f44bb6c6510ef114c63c983bb0a625dae0f983f2ad4303245b046678f6608649ea88cd2d4232041da8666ad430c1c0648cd88ccf276464089dd0ccd58c6504830713bd52aeb188a068a6319ac3cd83ad075e08ec19782b9004a4f020f4c7b30ad61cacb90819117d62cbc5ec898113062f04b50866f043603a49e0837917c2124429884b329560f9c32e879f111e51a40f484110fae05b428b55e18f2601f41bf95e0aed333f4696817327c95786b9097052e025c0c3d982152d42578492e8155293a4f9446581e702e6200c0e1810f19c55786af08ce0aecf19b43055751ac2a11a2b50d707178d1cae3958bdf2e421cacb50567f870659f2a9bc5b10cf91caeb9095370cfe59f41c1872aa7c74f8c9ea553787021caa711c2191d551cb667b8cf32e2a33f2395d7512ece345c677872b1a26157cbb38d172ea233bc3958d131876) (q (ReplayFast.packedGroup 6 0xd7420886b50e16244440487fd112e5c8c5fd8bf1091a51a2b91c2172e6a52d4b919749891a316ab9ad4a31af55c3ea518d48aa1308e4602950915824f02a84c2170cde35943359583016206641978db12efa15c40cb8c631aba360c6dc808307ce05cc0aa9508928b08e41ba970f278225944aa8977128e25142ae94f512f55c3e1ba879b2eba5b9e5cb8b3716fe2e645c694f5168d4d060f4824b1a03156429241e9ac1619bc2ff824b0bce02fcbbb85290a4e5b9c19b970f2e8a07a42008d0083d3149c9a081e9134626849e041e99b9658bcb9a93c1004a07a2b9ac02303d14d069a0898d13224f029a0d73527824d045605735a6822af2b87c3372e8a256cb8756e7ac16092c29385290bfe1a3c14b80bf2eee066416a80b12dce100400b9735158226440f4d34103d15b9e3359583047217fcb7393c0ae6b19acac180b1047217fcba481fd2efa0cbcb87c95d278158763d88b94ac17066407091b6ab4f107c03b51b786fe0a5cbb7970f2b4e46dab03c7ab1ba1569ebbb93af03320dd4bb895392c0e0c2c6e8951f1b014d063d98083092e51bc0f692caa36f0dfc8db51c18f361e4c9a051b7aeee569ca9c424b833203841254b7b84424baa125c24b236e582c3c992eb03e611740cc829705220a6c5bd82c506960d348e0811520163ff482b906b1fce40549b8c2e126e1582e125858d2eee2cdc3c9824b236e4bac0f9820f0b1a5ddc0cc960b0cde19741ba8b7b07860f6c5c18b4716ee2e2c5bf8b9907c60674398857101e25ac25bdc66b0bfe1a3c14b829b05aa08e405895832efa0cbc9e0840116f5582e125858d2b5b5ddc5cb51b7849616348db551fa9461eaca8f51b7ae1e56b4bbb83752a72581c1f3830b2eee4ebc1ba8d810dd254e414d81990cba5dbcbb88dd10106528c3d58e4d20d241ac8db87f4ac0f5ddc9d78d5b0f625b046a455adaeee54e414b976f2b4f5ddc9d7819906ea5dc45bb8b950f622d1c5bf8b99042205ccb218f0305c2244448387fd10ae217c0c796f728fa053418c95ad1705092e12595378d1e5c3a6abcd57171d3706a9b8b929aaf355c1858dc0aa6f54dc6e453af972e4ebc6e755399806569c59b5537861635625c0c6e71701092e1bf824a932712245d2424d8aa6131427c424b84960a5c14d85e72eee066412685ff2a6e19ac3cf866f2e765cd4b9c827d01be035433f9719132608a421293c1003654e4ba286a502d656b61e1835caa6f179c14d824d0cde1084b8c51b5ac0e2e4a4c9c2391342264c4a184912f0509362f386052ede5db4a9b824b052e0a6c2de846b2eee066413e8c012ee65b2c23b95ad092a125c59f424b849646d412655398f3e5ce400e801b2c164f0425c81b6a36b066413e85e705360a5c2ff866f01be1e7cb9d867f2e720a44a9c8459259e12cc27293c104720074bc184252c3a46d440c8a852c0b3ff42169180aa730664335866f0f3e5cecb9a97390f365dcc212801d27825d1425c975d0acd09361bf824ca3c70b541f980b103e65df2126c24b2eee066411480d501be1e7cb9c85e70f4a1e8ca9b86050b4a4b24a738513083e11f4a9c424b853609341258655033146d69708825236a10b480a977b201546d68da928f2b16478ab00d6052c015e0e957918b23ce5dfe30c95b284970664124824d0cde5da433585272eee1e943cd87a30f3e5dfcb9082dd05ae17fc1e683c32ee608a412597752f220ffc9678019004202d49e0820d0d9e137c0c2832b0d655dfe126866f2ed2149cb8cc4632ee547068c5971923ce4a84899937125612dee3cd879f0bfe5dcc1ff804f259e4f04367832f06ba1394359424d96f606643d2879b0f461e4cb1397552a6e5c3c12682dd05ae0f0cabe9775003202d4bc54b7bae1e5db40cc97a1079a5e840cc83db07865ddc114953708d65d542de976f0596179c16283b3017e149c13e87a50f465dccb658427299e11dc23e80732b5a006400d820d06ea06dcbbf85532f06125424c868323822deabd0c1992eaa093416a80b12eea1e6c3c9976f0ef254dc3d287a32c4e149cbbb8389049a16842de827d0f4a1e8cbb996cb084e11f4120801b00e620641bf812d045208341d181b50ace13142638eef245e49fc94393898d324e22bcfc3d902be077ab4dc79b0f3e5a6a0cac19d032907a65598ab503d15e763d58dccaeef0a6cbbb579b88060ffc23441e9a59207a2bccd3e32a555b963d287a302825b92bcbc2492f2b0f6416e5793844a5082bc8c0b92ee95e3e2748528a8eb51d421a56e384325b8abc6c041007a4472bbfd77f1b9d5e2e2138480815f1004057578998be365c1da8dccaeff372c8f78dcb18c61ed4bbf8d9a815f100c057978781f21202bc2c7b31b915c9637397252a7d5e0e6e88c611b0253d46db578181ea01dabbfc19d28355df63cd82c5075a5dd2bbdc2e11d415de602e805b236956b682e9279255e4a8495880330c2e56b412180ab103a479c47182c523aa494abbbd71f033147be10a8219178547068e082e123dd5dd631482bcaee7414482e927908564a52bb8c3db1c425d52bb7c5cd2ea95db62e7975484970044125944aaed317bc210567b83ea59ea33ec59d0cf95d7e6e88c61076a3662baec3db0d9a3ed2a73d73929cd5d6635e91eaae9307a429354ed83ea53b20f4c79f0a2e07a420293c087930b5c16e83c90579) (ReplayFast.packedGroup 6 0x48248ab88a72b6556b62b0855d00f6173c2fe8529269947fe216842f23fd01eea61811f0bce1824306807b0b9e55ee393934caa7b40948d1828122bd01ee807807aa9871944a4dc11f26a7179c999c5cb0c1137266e483091ab138861b8838698c753b4a5e812b133a5c3262cc79b0f261de471086cd278120361c383372c41047e62c933318c606649a9811f04fa041c90d95512132489c8af85c300724c846e588a92392485c11c939d0806530c1e3880ca6a7049c08fcc592666318c1c181990ac209f406d80d726a6047c090974121ee0664913874908c6117490392170c2e526caa8915ea93700fc2e08db31042207443b88e3261618e4914867f2edd4d4e62c84632666318c0cc934da43640942179206a56b4ae426492b4a68308ecaf0533381ba1c3a8f7c617285d374e35893409b970284abd4dc5807a3f726d9c5c3048536c630c80a12936031a6cec5c126c9366e215920e901b1e6c3c987791c4220326c2d203243e456c90c8d7f89923bba0cac2150329093e294824f0a4d35f68f797369af31e7c2f7973b2ed135960cf95e29ac75b1424a96ec98cb2a944c88ab92df22ad2631c38318b71574b5c4c5988ce0a6c0934c2da6a643d2602c13d02d51a2e3da868a97f70844a5a4bf981a25baa5fac4ed0a512afe06e8468957714a425a85268293052427c4a658e620674530cc2d0eb5262e06e95ee90c70aa41e182d4901b1b349cb4781ac3e4ccca3e477d81ba0b721e2d759173107a635e93f0821b06641e28655033204340f49796821b0f140f48199021a194c387c24902df0f6c16e410d821a0dfc5e1819903d20f140868abf06fe301412483750caa301c3d5866f0cba0b5c14e8bfb17e22fd45fc857107ce1ba4a9e410d86fe04340b78c6306ea3194a8f8c5482df0434bbb8b46821b0f140f481990492263c387819903d20f140b7877d0f0217fc086866d0cd616ec4c583c5033219541ba83c503320f0c12481e905ae0a7433687ab0cde1e6c3cf834d066e1acc24f9725101a51f4b8788631afa1fe4485973d2a5e5cd2406d6c11af11c3e012865505ba0b5c1e19774821b17fc4c583b3078636746e5866f1b6603ac2b8819d0422357c1f3880d116a2b1c336866b158616ec3cf810d02aa36ec367973d1b8a54fc387849f1b0a0cacb0c498f8caa5c823c0c77d04220f1433781e92eee066432e82490f021eac5bb8b8b07ce03c42b891b707862e0c0ce87312d5e4d324c5c249236d1e06bbb8b988efb56b46e9819904920f143378d65157a36c42b88ac1042207a44c5898f078617fc9e0837514c21df43c08d5d1b36360c0ce817303e2216c432971106cd2986108865d1aba0f9c6cd8d83033a1cc40b981f1021a219446f8155072a1bbc6dc83192e8a370a4c7d1b70331262e0cc83b3236d05be1bf816e84cf018c133416f931630040b7898b1b9a0f143378d6315765e740cc81e9157e197410b8d9718be36b41f1819d0e6215c4b5783751afd262e0cc81e9078a05bc55f866f0cfe29846038bfb17862fe44c7898b0922521a530d1ef15761ecc0cc81e9078a05bc55f96f5078a19fc8f797230cde19741ba83e70f6615ac5308c5918aa316c39886e927a214c2530c7b32eba23344858f0314ca2984a428d78ae47313c51f8a432ef63532b7ac56b0cde36cc6ce8c6501d614c41f1819d11921f5c6e5c17306ea361255fc2492de905bebbb8b93157e2aec1e2866f2eee47bc59b87b30cfe09f45cc9759168e2ddc18b8b8b17065d741f3884101e2067439888c9233e04b49f8885f2e4605bcaed8394957f0664124976307892aee1e2867f1b9647bc6318dd30f5e5e0c9ea8abb157e52146cd578383320924bb1c1e92deb0f0c8dbc65505b90f168db8565236e157c0cc91b703d25ddc3c995431b824ebca9c97632dea0f1480b82172f060dd44a257838f6619749ea86e90f6615ac46494b11b310f160cc91b707b207a412482d304725e5cbbb87932a864af43cd83c52c255bd610b865d2dea5e5abb1c7932eee46dc0cc95432a7207a4bb1855f1b815d8e3c99543172a5e5c10c9762aef75214bae5771872a4cccbaec7ab27a95d665a383b517055c8e42b885f2a625c46170947ca5834b04a3e570f853a51f40648862adcf011409d816a928b25145bf4d6381d603a46b1558dab1a36dab05c211168d5786b72802aaa1308642bf95e12d3d516e3cd975d0ca6403c9e053e58f661b9c7a853418292130a8f5d27d253210ac8304945928a3602826c30b189d405e6e8830b1abd403e1ed8e209a93018c8264b59808602424a2c30b1a9107a61bf819901c207a2125c21b0f66125c7a841e9ac1619bc1258291053602fcbbb81990cba07a49a08519128a0ecc162837507860d2c1ed834d16b2516c8078bfb17e22ff4603848d2eb1403e9f295090d7a1c2c48887fd2e1e47ac08a901705c2403aa84cc651b66020c2469710a7cb35ec6c88dbb1b525cd437487ab27c9516e6028c631b0636e40aa817328b52d661ba83db2dcd25160f4824b26821464b0585ff0d1e0a5c148829b2eee06643cf82d504720dd44a2950916b258bc9e08405080200a42ae851702d61b7c0b6835d0632264410b808303261fd43fe885712225bdc3858a7f0d7a29ba5acc66b2b0602c411c866f017e19743cf8bb9065e5df40cb81f303fa07fc06f816b16b2))))) (q (q (q (ReplayFast.packedGroup 6 0xbac77788a9098e133c7be865f1d2909c6138890510de21ec756845d1ef909c626791ff1d2902b62e885a50b4616742b496691dbe5aec035850304e238b47678e5d098e133c751932d008a1804048852901f21624bc980ad26793976020859d1dbe140c035890510f221c441188991cba39d491288c704fa4e9c7514e5d808602442b8856b020e12743418f2284e301ac2d285a30b7a15b42b4856f09921a5c25387d11e7a21d4204930b272200b40208e831cba09c476380b308f202440158121027139462e885cb0b7a16742b6856f1f163b5c7288fb91dbe01042818faf09921a5c2048edba7ee129a756c5710ada185c21f4e558146110244ed7f31d5a22747bc803f085e10a472a8fbd1f1e17ac0358edf0a063ecc26584a90fa221d420485c91db639fe14c95b8913b5fcc7568571113a39540188fbd0b9e3cbc0278e7f0222118422a8fbf2f8a3e62797c4e9259d227644e84631cfd2276aa997f31d5a5fd444e84611f7e15c42b58f2eafeb131c3e884a909be3eca254c56d0ade04d425457f3afea5fca797cf2f2fee1272797c6831e5d5fde0898f2eafeb5fdcbfa8e54afef10a47c7829b26595fd621797f39ef24b447de57f18d3e0c8a9f5c2c32a151bde11893ea8c9f0fb437b87a68c93192432757ed80ea5fb22fcc5fd0bf216eabf7c191258d5fb62fb8424a9ff1bf428a43a1874253fabf5c67125de5f86bf082feafcf169c2cf860aaabf171caaf54df833a537ca3e57b38ce21f1c349864726fe19c43e386930eee15cc1f4837f07765f9c2a797b2afd3085c04092f8ad575aac97757e7a6fe19c41b9960b077603ec15d82ff25c603fc13c40fb803203ecbf2c27925dd5f8e35686a90f4d5f8607d82baafbf4e942f5970d00ea4bbabeec5ed04f1226e44d8872afb71a8c35087a6afb30a449e257d78d3204dcaed885309555f563978754afa7057c0b29138afa31efc99857cf8b961812be6c6f30de216eabe5c3b326fd5f26373870caf8f081424257c59cfa4bec738450182ea1402a80c2172a015f0e10d849b0b0914362868073084d5f0637a85149dfb171443686991df95efebb997bd809e559abddc5a70b5e130c00d8424af735ec465c558dab1a2e32bdbc5f30f4d5ed6b138604aa871f24aa157b3a706589abd8cc9706162d4abd7d4cf060619ecbb457ad9b2a00ac89c806906055eae11b83048127005400e8092907f1ec434642f58ae20f9c334883f05e956b6ad6920699e716b467957a98b525c32bd3c59d0b4e196abd2c09300ca01ac24257a3884e01bc96b579f83ee07fc06c965b2f3e0594aa34ef98f62125477c57a18f365e763c78692af0b17f42fc934eaea317ec2ff934eae831f0497557258bd61822b12c22d0502016cb1256ed8522066ab63c2852449593e3da82151df158be2f395a0ac170f349bf40af880202baa61cc2b197a0ed465454a18f6a1ebc6e84dc99b9232da733c0371ccd47fe0ed91fe9b3b18cc6ce549b842e582aa34c7b12f094d4e334946897731be45dc52258b8658fa74bc5f72d8d1abe0be86ae9207170c481441987f21062428c5791d2d1b6624c94a08d9b05cc42845f1807e3ada1eec5f12c9d05fe3479352823f145c29340af8bde16ea03dc0af00f6047c33891932e821e7c1ee86d90d9a1b4cb17817e87bb02bca61807b0cde047ca9183dd0ac21554aa997508cfb004c00d809487bb047c03d95230f361e4ca618779078e0f743d287a30086048404a85552f3905feb92817f070d156e0239746815f526cb7680af07b61df2057d7a10f2619f4057811f00f6526c33b87490f361de41e88609125616f433d967d08d6156c864d207243610a4908455b80d6489404a8043244e485c5539098815f047c03d977b0cfa19ec2ad86d90d9a02bcafc455ba93619f43cd87930ef2047c33d807b23261c9c1e8879f219220342ad85248cfb19f4bd0c6d32edd24ae2f385cf0c1119f6495867d023e34aabcec01b036e4eda495c11f00f61e6c3c9949b0ef20f1c07b87a32a4619d4495979186ee1832bc5c46305b95e0e57f8b0d09422bc21d1c0b9074605140db577b802a007404a577780d65492bb1c06b2c1948962f784772cad464e0348276a193203429345478176151c0db501da03a464c866501d8992133c8644c2da03a30b491257478bae094aba0c3d129493ed61ed8fb4ae7b5c24689573791d218fab9ac22526cd5c96b7a8386ae4717c413a53eb8c3a4fac425570f8bce174430456f5867a0dc2b76c79b0f260d24ba3569f842a0554b4f4cc39986122c24a8cc0aab702acaad407b80f6049ab75c239046a0b52b62c36906b909de2f88276ad7348ac26790f8abc31374ae75369a6d2171c2e4920aa0cf14342a54fe5a0ce3f747f284c91fd5419eaf084cf0996419aaf0d04b099a41128c9c4cb232556b691484cf21ed47fe02584e32b9d407691284cd099e4812807c6970d91366e8bb90c5099a45f2453c4a102aa44c203dc11f298601ec6cd819900f6047ca6188a71b37179c3cd83db201e3ed4369860a914f01ec338866f0cfe179ca61811f2ec2158406d80d726ba56b430592cf0da611744538d859b0a480c8ff901a9b0b36148ff8429203936166cd9020914f4d342f393a52c9e1084281801b1b0a05acaf0901b124e229aaf0c42f204e3fc4814901f1fae00f42678eb6914f) (ReplayFast.packedGroup 6 0x11fc96b8503083a07fc39e854a9ceb5a6c23f4e6b974e12646fa473d8e7a1d042dd489b8a3a153c44d4e318cde4b5a715c7b90f4d37de3c481e503de1dfca82489b8a3215b47158df7181e39d403c808328a22e9a43ec0871ce9180626385288a8703e424245058ad615b42b88ddf1c1e12645d880f9070a1824695850488f7103c9688e311d4610b42818e948837020c73a40b78ae215b42b7856b016e117422d841b1bb638042c3847b1c061264bc98bac88f715b42b7857125e2376a20dc5710ade15ac2a784491bb90cfe7b984c91f5d02de22a80b708b63dcc22e8e6b067e15b42b5854308f602b42b8856f0a3a181430685dd0bd617b413e8f551dce10b40318e3d08360a6443e8ebf104648922a1c0b708aa116c19f8ec3015a150c28e86010c16226c338810d1e25226e2c394c68c0317ac2fd8f55085a38f4a918097273e114a2a1c5710ada15ac6ef95151b8d14162f5848488f7180470740b7867e3b0c0568505016e07fc05d845308f614747a5856d113a0cfc23d85190a3a141405b842f0abe140c2a18c0f1cea37da2a1c4cf09923a8cb738e4688f710bc19f8ec30a0a02dc05d845303fe100c2a18503028e1214337856d0ad6383c58380ad085211ea2a1c56d0ad60cfc60e8ec30a0a02dc05d845303fe07f420180ad113a150c2428507083a226c28d8ece913715ac2b68b07040215a46f9889b099e13240e68ea28a0b0cfc20180ad113a15c42b685690ad607d40fb81f90b122c1c6ef85050a861214283841d1e7a37cc26784c91d46075444d4f3d8ad60cfc2c4856d085e146c60e8ecf9c2239d63c481e503de1dfc97b489b8ace4db429445438f3e11dc28b4505815a0cfc2b8856d0ad616246ef81f70a0612143378b07080657e43578e0f2c5210a4217847b893239045d8808b1a5502de19f8ec3113a15c42b685690ad6150c26b850508f6114c6ef8dd5002202dc2af84cf2b9e387c106447b8a86140c23d82090f4a121223dc33f0a86135c2828503080622742b685690ad608344ce80b708f6040444d8b071be6133c2b48429085e3a54720813f2981226e26b85030ad2161cbf184c300260244214842f1c81150e2a1833f1d86100c056889d0ae215b42b4856b08ba226c2648e2d1cea3cf45838ddf1db61134767851725920114b3d8e4702222ec279ec4ed080614742af8f2f1e7a114c76d8ecf0a2e08147a5c4851e4719bcbaa4ecf8a1211e4106489b89da05343c4856d03ca07bc3bf856b1be614746078df7085e4bd40c64543913a171422e8543099209143e888752616102401d8e588a873b0c19f889d0b8a02b42b6856b1d46133c01f930b10f2208c4638ecf0a8637cc28e8429085e3e0c72385eb0532182a2a1ce2b080608d422d85590ac6146c44d85430cde5e72715c5710ada15ac6ef85191ba90cfe76180ad113a0cfc7154ed79e7a3b6c964816b0a2e04f42f58f7891371814baa8edb0bd63b5a2a1cf231c5a15a42a1810711353c8e28384291f05226e3378ed71e461e9a2a1c67f0ae215ac204889b09390cfe2a1853d080615c42b4856b08b6153c2aa84490aa62b546eb8de9099e132435e8faf1c5a3a8c6f38edb0ea61c8c7a59627067e3de635985ba9c57150c29e8ec3080602b444e85710ad215ac22a845b0a9e155422485531c563d9c7b98ad51bae37a426687531db61af47488f411bce0cfc39186b32c4e16ea79ec015004e05aa797c0112d413c8e3e3850908f25a4a76dc5e90df216ea76bd7c72dad3b0e2278ec29d8f1ee43494ec3913a15c42b6856b0896377c28c851d0aba37546f1cde10d7a378a272c05309ca4b3a737c04f259d397631185ba888f15c42b680ab0c3a111a72ac06b1cfd02b62e780ac9ca306e434346398c2e3ab496c86389c6b1084b2b8e4d0a06391a32fc01b02d5166e23c970c815b02b444e450d8ae215b472a44a789c6197a122c56d0ade1a5c25340ad8b9602b47b982451eaa10b47b68e3d0a1a2064410887b113e3ab47ad859b08ba39aa2cdc5710ad6166c300849c8b37044c789450d8b963dcc2e88ebf0a1a4c84735450d8ba23afc2de88c71d22010c27681db02d619f413e8240848b02b42e88ebf0a1a3d9c1228e91099a12a42cd88aa848b02b42868f670b963dcc2e88ebf0b7a38d471e80331cba39ac72880751dce0a04122887b1d5a11747ad4e5d80661a5c2b6856f02224c8440c882111461f84257800b018d394601986970b7a012c72e94889c6b1a5c2e58f730ba23afc71585a50b4615b42b4856f2cd201ac0228e511cd639bc015812f095e22944438ead1eb611e471a81389cdf01ac0688b589cbb16942d1856d0ade21ec4518ead095e3d6c09780b30055394602286970ada15bc01c93211032208445187e1094e12bc263800b025e4c44065450d815a14347b64e3582422d62300c6831e2514362d0859d0c0102b62e885a50b4616842de859d0ad210bc2148e51015a39347c38e2f1da659a4035804104e23eb42868e3508124c2c2638ea72772011409f8541005603f410681d52b9d38d603585a50b4621bc43c887b10463ab47ca88c71d4e011409f844d005502b62e885a10b3a02b471a8e41008209c472386018a06109c00d84d7275109c62b6856f0c0102b62e8856d0ade02b4761804104e23e0c300c4c90d2e3b6c4824271808216842de82711cde)) (q (ReplayFast.packedGroup 6 0x181223dc08b011a02dc05685710ada15a42af847b25d607e425d84b31816319c5ce8dd502aa020c7538e4d008a573a259c66f096512ee04580b70ada141425d96111c99141605b858d0ada12645c844bb9766020c60f44b3880a5f8c24292d7097a130c20e844b004e16ea23dc08b0aba0234056889d0ad21e4c3cb87c10b161f140d38143090a12fc20dc41d0c09023605b889d0ada07dcba092eb0f8a1eec2ac81a701f2023424c8df51c2a1af470b41a78ae215b46f18dd4811b2e9c5da86bd176d022e20280b7015a22742b8856d0ade15ac7008ddf160e023420f841d0a16069c045820901f203f423c8bb10932383c23d84b3083616ec323846901be34da20dc56d0ad215ac20d97e30f7e3842259c56b0ada2c1c2b78e01080a15a401584bb096a16ec323873708d2159c0708d3688f715ac2b68b070ade3804202847b2d9a4b3a23dc56d0ad6012472680831839022e2b8856d0ad6377c0d392d70ade3804046850b083a107c5838405016e02b444e8569089611342dd86ad097600ac045841b1c221efc30187a70c9e332c1f780ef1b12095c6b8441b8ada15ac2b78e01096637cc2b486bd1c2638bc3dc97e2811715ac2b68e0f0c1212645d880d70ad615b4583808b024d069e2b6856b0ae2377c056866f2eaa14146e3408d8ad615b458385711bbe15bc7008405016e02b40d384850f3e19bc707849917623e1cb148d2b085a539c0468e4c834f15ac2b68b070ae2377c2b78e01016e02b410294ff0a2a1e7c37c847f031b112c2dd40b78ae215b42b7856b016e063423d8e011bbe069c281847f2f0e19bc5d884991c1d069e05b818d0ae215b42b5847b1bbe2c1c2b78e011612106c056889d0ad231dc283841d034e4b5c10480f917621264707850922d64d3c71545098ae215b42b58ddf0a12308c2b284611c261af47088c6d8f7e4bc2611cc231ece133c7514c238992308a284c56d0ad62ec426392d1183a14a40418603012e391c2648e3c834f15ac23d818d0ada02dc2b78e010ae2377c63b85090a0e2c1c584841b015a1e6c3d2866f2bf211f470786b309322ec46cf899d2dca31e463a81a718da531263cc56d0ad6063423d85711bbe19bc70784991762106c0dc8c789b3f087463cc07b22d531de23f84810f3e1c8e10285168a4307fc2a5447b88f6063405b80ad0ade15ac2908c77080a1c8c2aa8e0d163e31e2391c56f0ad611fc281872298ef148423d818d016e02b42b58baf1cea100463b92d71d2a07fc58f87390a9531de05b879b0a9611ec0c68521175e39d4337841f015a15ac6cf84990aaa2eec58f8c769b3f11ec337818d0a4215ac2aa8e1a984713347484baf8ade15ac391c5551c19148620d84c7031a148405b8723038a02b40c6841b08f6131c2b58e7508022ebc74a8015152e4b3c4d0807f0aae27325d7c0ad031a106c23d80b70e46071473a84010a0e1e6c0d58baf098e152c337841f0ad612646118c77002a2a5c4e692cf00fe268263bc1af036607cc200802b01ae4d9c636c08b2e492ebe337879b03ca15ac58c8da718f657e45d78c2498471e6c0f2856b12de2d2c5c395f9167a2ebe35981551d851c8e05680b7031a106c23d84c70ad610142908503097211fcbc3866f2bf225bc24c8b188d8311fcbc3866f175e1264704447b8ae215ac0c6856f1bba227420d85551bd21af46f38c0d15ae2b5426380b7015a15a436084b90a7e11ec2ab8c6900fe367c1f58c230e46589c30483851b59308e9e08e7a80ff055403f447b8d82127c2b8856b031a15bc6ee841b181a131c056855718d2055423d46c18ae215ac0c6889d083615546f48c0d0d82131c05b80ad03ca1dfc2ab8c6902aa07146cf83b514ca01fc23192cf00a6015472c802d1d3238dc74141c5836a519a03fc1eb03ca07bc3bf83b514ca071403f940a883706342b7856b1846106c636818d0ad637ec28d8c769bf715546fd4c77883606342a985288837063405b80ad0ae215b42b4856f0ad638046ef8df30a363074708841b25ae1e4c3cd87a50cde5ed2636c18d016e02b42b8856d0ad631dc6368ddf1be6146c60e8e1110fa332c20d84810a06381a20dc56b0ada15c46ef80f908362ec2703c56b0ada2c1c2b88ddf16121dfc24092d70a0e1e6cafc83750d66362418c80999e060264b7b4c6d831a15c42b58c6d0aa6375a636c0ad016e063463b856b18da11fc2008e951b43154c5754c6d8aa619bc3cd879f015a02dc0c68c770f0e1dfc2b58aeb15da37e4afc849909722ea4b4d81ab0a961acc07c841f18da07cc0d981b506324d046d0839501ae0ed442f93671232103c3ad863308d131e625c95f898ef06342b7856b184737c42b7856b031a18e23fbc56f0ad618e62b685531c0106362a7818c80ff10bc03f80871eb63a447a08ead06aa223475f88231b65063631c818d0ada15bc1c08dbc8c73063444e854f0ada15bc70285590aba37bc35e8e06831b18e444e80b70a3a226c2ae856d0a9e157c6f1848308fe1044281818d0d7a308c63c833f82aa37da0c6c89d0ada07ac0f281ef1c32308463b8bb502aa12640418e15031a1fdc3fd88031106509c21987531a72101c32a833e8c73227405680b70a3a18e444d4de38ae215b46f146398ae215b4baa95370bce19fc33786710c16043478d8f2b0b7e18e435e854f1bc13b0e18c97569d2b) (q (ReplayFast.packedGroup 6 0x153c03f84c70ada15bc7028c19088e2decb458c71175a055424c80831d4e380c7268603276901fe263808b0ada15a403f81f7040a082407c80af053e11f4975851d176a12642ae8e150cde5f6c1db447d811615b42b4856b1762384424c8e0f0cde5f6c38e833f8dea022c28984c3002651e433784bb0c065e9214fc0af00fe0a7c263808b0b9a08242b4808b0ada15ac07c8bb10932383c33797db0e0a506436f429f8e0a131c045829f067e176422a855d1dc631da19fc29f00fe1c1408080f90412081404586b50f121dfc3838911115e11dc19f84292c22390219fc5cd0d6a15a42688e3d093e024428b8c77002a1e6435086fd067e4bc4bda4477885e10b47aa429f80fe07dc97587050412131c045856908fa141cbed87a70ebe0eda0c6c7990a16069a057c0af00fe1554104856901165f6c26383b7015e112423f807f0aaa08242b4808b2fb61e1c0f581e50efe15ac37a93370f4e1d0420e84010a9e1ad42ab818d053d02be03f820501161e7c23e85150e3a1e7c03f820508fa145c04586a5098e15541db407f80fe02bc300844700fd063658f89a1139a063454b44478e42022a057c54f015d06361da8157a9b6509a057c07f02ae063496b84810cde02bc045851d2edd02be339808b0ada15ac58385cd015d063603f8447098e055c0c68477011512be0e6816a88ef17342ae86de888f131c03f81570a520636201808b0ada15ac28e8b07031a121420e844b053f1b542dd418d960e100c36a95f882af01fc045818d0d9615b404586a50d4e1a542b4856f088e2c3c5888c210a125f6c1f783ed07d603bcabf8e2d1c52389423b8d731b16369412c8137095e055c14f87ce8a1314240454447811615a422384772fb61426337976e88ef0d4c70f4447898e14a422385a10b5215b45ff837f0c15111e0aa808b0d6a1e242b681e503de1dfc38489110ffa064ca8080790abe2d2422e9734831b01fc96b866f01161684b17407f811615c42b6856f00fe06343cf86730cf6142434a86a70d4a0234289847703fa3e547d68f39026e12bc4528887088e11042868f07013639e4bbe95888a131e7cb9c8673098e022ca06841f0a1217649678015015d142604585110b9a57e20c6c07f098e022c2b492d7090a02b420e841f0a1214442e68403031914462b6856b002a2c1c25d968b0121142620185d9259e00540c6433f8806174c72e407f80fe4b0a056d7db0d4a1a84103851280ff088404580ad0d4a1e7cb9c86730cee01fc2dd42218b9a022a056c79f067e023203fc79b00fe07f42249067090101fe00a866f0f4a1e6c3cf84c70ad614542898477259e153c58c849912de01fc2a0899c80ff15ac2a78557139a08ec11c81f30aaa0ec44d08b1f00fe2a5a045c08b0a9e02b20d7c5a90b5a107421f40b7835e00aa056c08b016e02b4110850509ee154c20744f79f0e10b472644b1897212c2110c5eb044112c637c973a844315ac2b882210ade377404580b7015a2274212800f0962154c2b585711bae4b3c7d684c91ed912c6212800f011602dc056849f09624b3c71a842f1ed910feafc847f090a114410294ff0b750886110808b09ee12e42588405016e02b421f8505259e112400a95f908fd14167b684291f0d10fe045844909ee1074110808b097212c420280b7015a15c42b68505259e005401680550b7618442308f951da63ee4481843e8a0b4b9427b841d0442142c0458405016e02b42b48e2f1eda10bc726850525ae03e428485110b170a6c30545118f7e180c3d380930e7914262b586050c123c9c1c28dc08a0b19bc14d8d2a89ef022c05b84490a0a13dc2f58edf097513de04584490a0a02b42f584f68a0b15bc2b586c089ef109c00787f7259d08860458449044112ee7b6842f1c9908862b7856b0442022c056889d175e12ec2a581ff25ae19bc3fb8df10d7a382c1c18d2a8977022c2b7856b04422be457d80ad0f3650ec39e447b83fa0814afb854a8443022c05b808d04421e7c19fc79b08ee553428942218116088410292c2844302dc046808b0a261e6496181a783fe11e42a5408d8a22143c102879f0909022e05b889d015a022c046856d0ad6069c1108e1108f602dc04584f908aa0cfa23dc56d0ad605346fb8c1c867f02342b6856b0442384404580b70ade38049818d890ae2377c3bf833f0a261e7c96b80f917625b0460e433f844215ac046856d0ae2377c05682051e464b5a110c08d0ada15ac04580b70ade380437a85130e0a131c58385711bbe2c2444e8fad0d2e091445288a3110e23ec1108f6d0b8a1b1a110c5710ada102c964809b089a11047ca41a78ada15ac6f98fad099213347b695591d4d023605b856d0ade16346de855d011602dc056889d034e131c19f84010836378c20e808d0c0a13dc33781f504424b5c289844b089a11543cc8edb1846005476b441bae821bd439641a788f602dc045851303ea4bac3e297410a1e1574056889d0ab2106c0d3447b816e15c42b687910f3e4bac0fb847b25ae15646ea447b816e022c3c892eb03ea144420086fd0dea1be42ae80ad113a15642b681a715ce063219fc5710ada11ec0fa81f704421454be0879f090a37546f08c0b067e319a23dd74125d61e443c987bb0a2a5f1c0d3408b81161564045808d016e02b42b4847b2d161b7411287970f82050c26184b38b52) (ReplayFast.packedGroup 6 0x3dc412c82639d7a489401c966f104109660048f71024639a406982bf1e7e098c12c8f3084c70fac1f6956f068a0d0c7b28f771cce3a3a12cc26301a60afc79f83ef07d655f47ac80091ee2185c1fd80ef045e1e743cb83ed04b20d6c7bb87790d321d4c991824904b6329a12ccf3f07de0facabe8f59024639a4ace83fb01de08bc0fc820107da0fa474781df006e04cc0df8e7d04b21f6a131c0091ee216fc1a88f7682473c4407780d305823af413f80091ee20fbc1f5957d1eb2185cae195b281a70024069956507d6594a069c5691e21002678883ef07d20024aba84d119b900261688f1100120b0c1678efb09a2034c19c8f3081a739a41d983eb03f208041f7838b069e3a3c0ef81bf189900261688f1107d60fbc00484d10c4a0b2415e8e691d7a00e426880ef04fe08fc40c882110464e1c3f081231e62034c13181b9025a0fbc1f5957d1eb20fec797835309c63ddc7b285c70d3204dc18f97f084c73af401c83ef07d61344abe8e5f1eb1034e1f783eb09a255f47ac80a307f60ecc077822f03f20fb41f48e8f01a606fc09982598f96096462a412387d60fb4ab7833d06763d947bb8e8d1d1d002675e82d107d60fbc1508efb2afa18941648f59057a39a41fd80a300120ecc0fc83ef07d23a3c06981bf189d002673480391e2203bc13f833b1e62048c11f8263103200244128260824739a478880ef04fe048c077827f007208fc18d96251c760c3c083930e824739a478883eb041207e41f78c95053638ec091810f16e90a8678880ef1d7a09fc1d9829d05a602fc7d880a91e620e2c1a98f770b8e1a64120881925c204b475c82a085a33c4407782d11c760a0c02d8f3f0a12134477d83491d7a00cc1a5822101510b467888f3f0a12134407783ef05a2554475e827f053631f2168c50909a23bec07782d1059a39a475e8505007209fc7ac884b25c2588a2b4c4d107de0fa466e4511869602a2284c2c72ae91416abf80bf1d7a03bc10481f907de3c44268827f1ebe04a414d811316a113de3d2820925ad134607782e11df512ee2f582990ba2182430584b38f7e1a4a23ec71d282107863d982571e063d4448381e1260911ee105857303f615e423d4477825211da23dc129174111de3498ba0888f0b0cba34231846202843e5443f8aee15e40d7441d8b8e5574807433f867e441c2649102867f133c265923c8443028411085910b1e20c41524221848607bc40c859525c20a920f7d5c50485079674b81032fd9069e10a93f0811722f4459407f8ae2079403f856d034e022c2b78ddb0a3a3784605887d197e0dfc6d541ebaf3e4e6a0f2c54f011506ce24c8dd8835f17ac21041a78116153c045807f0ae215b42c68daa816f06cc05b408b811606bc0d384eb035e069c045871d0a5106be03f81af04420794967800f27490796279808a835f088404581af034e13dc279840e835f15ac03f857101161ad43c481e503de1dfc60684471bce14a427784772dc1069e03f84bb2cd21412057d4e10eb101fe110807f035e069c0578793011615ac22485570ed2154c96b86df083a07fc07c87c3067e07ac70d849917750cfe6fc8499175107ae2b581af00fe11ec3c7808b0d6a1e1c0f581e50efe0cfc0a6834706b232841d69788867f15ac0d7847b067e10fa23dcc7b09322d2a19fc33f02aa3a9a21fcc2509322cf220ec7bf0f721b7a19fc1af034e01fc3c9878f01161c6422484eb08fe02b42818522834f069c2b6856b1b8e01fc2b6856b0f8e383c24c8bb12bda34da0d3c07f0f760cfc38280af034e022a19fc1af00fe022c2b6856b0e3638420d7c0af00fe022c3e087bb034f08842ac86de815f01fc05787c50f8206362d084b2815f02bc04586a50b6e16d42d0807f0f2e1e4c3c8856d0ade15ac700818d0a2607f40fa820502fa307496b844d034e1b3c2b685690ad637cc7d68e4d081e53047b684cb1d4d069e2b6856b00f2020c25d8bb108b259ea0c6c07f01161c6404586cf0a5102be04586a500fe1e4c3c78449015b11fc0d392d6811b1c8c242407f811601fc05680af011a168435186a50d4206bc63b818d08f6069c28992d70cde58ba0c6c08b0ada15ac0c641af81160234056807f0ada15ac224818d8d9e37ca046c0af015a01fc045856b011a06bc0c684eb15d60884afc84491d29063611080af011a06bc056807f0ad215ac6d0818c835f101420184011ce90636afc81af087e1cf42dd845125ae08240c687a6811b02bc056807f011615b42b4856b161237cc58384e109d6023420e82212bf216ec23e87990f421bd419f97b488fb144c102820725ae18ac3d3433f8c8e4bc2057c0ad0ade15ac03f86391be102b62ac80ad00fe15b42b7854f1bdd02b603f889b0a9e02bc975855903ea041c03f808b0ada15a4735866f0aba02b42e6833f0dbd02be04580af09e613acb459611097502be03f856d08fa5a2c057447d80fe226a057c54f174d01fe03f855d08f901fe23e854f0116131c057870504421b7c03f856d0ad215bc26897db0cde380c24c8dbd175a57b469744d18ada15bc1f48dbc88fb022c2e680af0e0a131c045847d00fe15bc2b58e0d0ada380435a878703d607943bf86df0d4a11242ab81c518e6368c1da8157183511f62b6856b0ade01fc2aa8e00853f06d43a283ac815f01fc0578e0b0ade15ac1c08dbe815f)))) (q (q (ReplayFast.packedGroup 6 0xd1c7828625057a026c06581b91e5d0d1e02088c310324b840ae8f37014a3edc1c5938f0683116c7c9425b9f76096c77742eb9da2101c73b80a905d60d2c7a642eb814a3edc1f7950d1e0a057479b804111860e2c40c92e1271e117c7c9415daae23eac0ae8d7f1f750a8e19b8f4c82bb55c47d584071f62172435a83471d4a567c26583411d163d32052c0a51f76057479b83452ae20d1c7688fab1d4a132c777415d814a3eec0ae825d86a23b420aec15d25c22064175415d82ba3c140528fbb04ba3b4415183571e990a8e30c80ef07160b9c151425d82ba3c142e0804104ba02fc203823d015202947dd83591e9a0e2c413938f1f563e4c29e84e684bb05747828e7707c23b442ef825d1e99177eab492e110324c821f0ce770076057478280a51f760f841ab8f4d037e0d6c75243e181de55b43ed92e105ce58b20aec0a51f76170420383eb03f208041f7957d1f2609747a683e102ba178c73b85df03bd178e05f95d703b602a21f0c03b008239dcaeb8ed082bb09747a683ef07d655f47c980a51f7617040ae83e11cee177e20c835b1da110660518617264250bc40c882110f61f8422280cb0a560ed427388271f550f861f783eb2afa3e4c30b80ef2bae3b44792827f2b661a0c7cf415d84ba3d341f783eb2afa3e4c2038ea50266057405f8321abae02a20aec6170b820fdc077822f041239dc05181bf01961f6c3ef87e30fc221ec3e587ef11d22084222805900b60574b1c931d0a56392c26387491da2011c2b395ef0121097605281a1869a3eea052c1a11e9a029412dc4cf06963a920d0c1a11da2010405284c91f5655c479b86990d6a170431983f701de08bc3ce83eb0f2e0fbc1d98753048e1de440c881d025a238cb1c8f932afe3c1430c838b0642235c12d8d5083430294267834f1d4902962e083f707d60fbc0528f052afa3e4c30b825d1cee00ec9c880a310de21e443a887b0fe623ac2228e7108d6068475288a30c2e03bc1178e2f07c2097c79b95711f561a5c09a84ab201e14b420c88d70d8e056c37385010e9e177cab9425f825a08bc34c813311ae1f2c12f95da8343208c077822f1c5e0f849908ed106863cdc34c88d70bca178c2ef8f852cd2392c02d800d026e068436386c90f561d2ca3b88de84bb575c7778ed0814b20c430c85c11c5e03bc1f08ea510da4e4477780a51da2097479b486d9d4a18642e084071c5e03bc1f08fb11e6e4c2c052c1330d3200fc1fb822f10de21e443a812d11ae1fcc05288eb2bb60c942ef886d02b61b1c364819d07260844b5848738b5e130a418ceef1da21704077887308123c9417092df25c22384418487390e6238c418c61923aa0d547a6425d8c32170420383f701de08bc1a195711f623a947d5803b01424e4409a869710de1f2c97088d704ba58b23fbd0ad0852429a3eec577292d1eee2d485a10c151e2607097968f0f03dca1547418d560cd2396c7c50e471954349471b81ee57bc38cc7c50e0f119c34946d581ee262a367c24910c51b2e1f2817310211b060778e3305063ad2303c1fd07590cae37d832b06e114e62c294b30a71163e3038be3079a163c9bf8c108b1f0dfc5e787050b1e2ce42bd80970a52125c042905c8d4f1244b0f46778e7e5d3a2c7c37f17c6163c31c8c128b1f2f3ca8d8bf317c60c242c7960b1821163ea8d8bf30cc62f8c2c78bc52c9e123caf68c088ce75fb4a78464f8446510a179c65d03320bca31cc3cd2949163e2c78607870230522c7cbe307a64dfc10f83d30b1e2ce406c899713325e7c094458f9822087c1e9949318260f5c60b858f0f560334be1458f86e62fda2b4c2b5016a5c0a190c69907160c82288c30b0cc63baa282c7ab2e350c7e2e1831e89c704dcbf844d18916198444940c580724c743ee80c4863f00e471b431b8b4e167c303430fa562132495442cf8b5a169430342bf8b4e167c302429984725eaa091c3ef0f8a19c43d340d381de0fac1f68c2904ae314a004c0ef07d60fbc78880d302463bec26882bf1cd23ec479882991c760a0c00482cb1e7e0e2c14b8c9485330a64004c0d30012048c16a82bf0a210a6616782bf1f623cc47348f110246134477d80d307d60fbc16582991e7e0e2c64a42cf857e3ec47988e691e22048c2688efb01a600247b880ef0f3a0fac3cb83ef04fe3af41658f3f06a20e2c7bb87790ea6354215fc12301a6002405f8263ab560b5a12cc10f018d048e0698259059e048c1878ebc82473c440918e6904c6043c71d82cf04b20fbc1f5957d1eb200247b880ef244a2064412887b1d4239c47a9846b2cd1098e16781231cd20fbc1f5957d1eb2034c0048f7106363cfc15f826286370b3c12c812301a600241d982dd061f0fbc1f48249192d0b3e12c81231cd2034c0048f711e2203bc3ce879703f208041f7827f1d7a0afc1a78f3f1d1e077c1a881bf1eee1de43a98c5084b3002478880ef0f4a1e5c1f683e904b20c2412b86931b0109661f783eb2afa3d640048f71024639a4ace861701a63c443ce879707d20964185810f1c760a8475e82bf1e7e0b3c47387e105a23a3c1ad8f770ef21d4caef42d1806e06fc06542cf80123dc40918e6901a60fbc1f5957d1eb2185c1508ebd057e3cfc0fc820107d2475431f8f770e920d6c14c81df29850a862e195b1244909660918e6907de0facabe8f590012) (q (ReplayFast.packedGroup 6 0x19fc16f8840841f2e7457c8b4b2fda05741f78f3b258a2c3c18e88470f4e1f1c3d481231052095403c80972842083c68993d5119a20ac1434b7596ea344a423caf9174e18b457c8ba71b2a10044234ba7a672079497148478bee548ca8982ba905301acb95431d973a195418e815d173a2d2c0f293ff053a2be4a2e8255174e19fc0358079012e041c38d939b163252bc47a8095278a1ea401685bd05be21046be8829050d210698e8315903a211418a4829905a20a4468885f27aa317c6e6947d1b2d15d62cc863c863b05745ce8af9174e2c640ae8b9d169607949ff92c5161e2eb45d3867f05be01ac04b80952e56041c0228049008e0c4c42088471086228c43b881b236e079401697ed258a060c16393c50f76173411f85bd0aea131c18e457589f615d42818409218a45f4a2491768aeb45e48ca939121090c7600987c50aea0c725d7d3d7012d2eb6a6794e91d992e9e32a97d0973b0574b3494e92f224fea3b5c76b0ec21e9a2a2c545036d2dee1bb92c496eb086c24b94749697057403594e92c1a0c0c07b80969693153c261415d82ba025a58fd7e309852c6634985eb279d2c461938370961f17cc3808ede83c31ba40f04689a4f24ac42679132897744dc26592ac82bb1a2474b806b0c1a17acb3497e7279e2be476f860b09764b1c3d487c50f721f1cb9580f90252083c10e809502ba346458782db06320c9c68b8c3b1a265dc467f4b0f9906345c5ef8cdd2e3633ba583c215288102ee05d845295d714fc3a346898e4e1a241c08aea8d1301ac20087bf15f21a4c2f596691dbe03e41ab86230d112be633797628d131efcb95977b0cce04a42fc868903f21ab43ee4aeb80d659f45758121012a011cb92859f0b9605760ae83c305b92bae575812901f259a2575c0dd2cf92a5e11297408c3f187c31087a6934305cca9549978bbe0fca481c1f5040a52441f948ef83320d62459cbcb061a2cda457d6b723150dbe1b796e8913b44cc089907891371e3c35948938a7a159a1f8c61f0c4a507a1d0c3a107e21e9a417d31b105e212a448c7c116f505f60be868890fb1a94261486d9976373c1868b9690630c3465947f3896a13e23efcc9f06162d723edc7bd1cc11d5689e84cf25711d2e9c8803b29991a2637a85128c3b35541848db68bc735541838b8c87c318941f04509922a14246ad45df83ee0c0a284c3071729139e34c8324821b19c4086441f85ba02c416a44198b1e2ff2153c38b1d720a9a1f0d32f056e02d4181435981ee0c0a1abc0f91c610d1e21c86ef260213fc208852d090e197446d42c98c4a0b24af84345892a5bcc4668881092a10d21a0c21b2da90bb63aa82eb91de1a22173d68f010a020c5e342db8e025882168c53d1ba50a8e2fe97cc84d309e49d0806d25c5097e29e84c284bb09a4181425b82e6565cb7b41c7833a0ed40e341a18cde107c242415d8022010c023944a81a732f41868b98814b170c13f82e10d064dea02fc0a51e6e0a8c02f800908c6017c0048e7701a605747dd80a51e6e55c47d5805f00121d4c2df8e671d4a0d0c768845523de3e4a0aec0a51e6e017c0048463068a39dc768846108aa3edc0ae8f9281a711847db40a581a63b441a7805f0012118c75280d31da202947a6805f001208240fc82011cee077c0df81a104b646fc14a8f252af2392a12dc0d31da202947a680ef07d60fbc124825b2b323c14792838b05c2313212dcfbb1e9a03bc3ce879707da0fbc7db87790ea630cc62b825718a1068612e80d3814a034c0d0823d00be0024230846305b5068602f8009034200e42318e7683430fbc1f5957d1f26096c7db86170341096e02f8461001106860528f4d0b864c74410881d0fc2238c0d091d51f7506862e1805f0012118c73b80a305a2106475240d387d60fbc0698f052aea55f4ab28fb71f2639dc0aec31f1f3d034e0528f4d01de0fac1f7838b05ce336a052c34b00be00240698fb7014a0fec0ae40a5814a39dc1a48ed101a63edc2848f050142017c0048ea5007a03bc1a68fbb118e171c40c825f0c3a0572069c0d3014a39dc1a48ed11d4a00f407783eb07de4c842e1881904b63c14abe82b7056a3e4c308809b07f6097c0d0425b86923b440528e7701de0b9c9b940d386923b44752803d00be002407780d30a123c14792827f05c208fc40c92e11096057622b8f9281a7029473b83491da23a9401e8fb72642170c40c82d701de0fac1f7957d069a3e4c7dd83fb0c2e028c12f40a580be118c004405f80be0d241758f3704b63a940ae80bf014a3edc02f95991e0a0fac0fc820107de3d340ef81bf071630e4626824901a50bae19c805e84b70d3c02f415d814a3edc02f8e77052e4eea02fc40704b60bac02f83590151017e76880a51f6e0bac2848f050b92010498e882110ee1f8440c887b25c2028412d815d1e6e0fdc077822f06b23a9409987cb00c6017c1a0861d271e212caad95bd088a5604ab6839305da123423a889129a10bae12d8ed102ba3cdc02085c9014a3edc1f583ef1e9a0bac98e88210fc20d1c7828625057a026c79280c702263e7a1a3d31d103204b497080a107160a9c413938f0b323eac7c983250d4a138429e812f09850bae12d840706a602a212dced102ba3eec175825b1e9a0d7402088c3104221dc2e4963b0082230c41087e1014a3edc1f583ef098e) (ReplayFast.packedGroup 6 0x273c4e880eb0102302c3da810b0b09177e10b8ae5137229ac53f821f07020f3c53d87ab06fe279c04085df292629e22efc0eb0926198418687ea8b1f261c1b985e085f70db413c411b87ae26e2084c5e1077e0bec08d81090b1e0dcc53f458f95ca163c1b98a6a8b1f163cb0583cd0bbe0dcc53a45df876a1cc41098491160e587c3c0863311960a7440182d9017e071a2c7d47f06e6297a085c30d27d904262c7811b28fe0efc1098ae5003e16ac201840506be0f940b983cd2c161a9c0848a8b153215c407584912c3e23243eb8197033e2a542a5878f0f360dfc1f982790bbd04260b983e504262b940ce83b510ce2b5c3d7919f2836042408591fa90cf0ed40ce817307ca0d7c109801f0b5615c407586cb0fae07c4491880110ca071ca3e80bf053a0b4c16c82490c6609e46c993390f5a1ebc58d46a784262b845508b210ae203ac0ce84910d962354b5283811651163e1df8ae50b1e03ac4ca458f82360efc2c78373130d163e57286a728fe163c0ce89888d4f15c44ca458f95ca163c46a89951352582c35389a28b1f0f941af947f042616d400f85a30b6216ac200840510ce20440b6817906fe09e44d48989133651f428b829d0f3e0bfa08dc37f077e2b9450c80eb146e084c2da85a30b6216ac4ef811b128e163c4ef8ae5143203ac10984912c3e233c3f39436928f0efc4ef8ae5143203ac2b882130b6a168c2d885ab021e0c340898a2f2f665cb43d7961f11aa5cc4a4e8a1d0aa628940cf86cb141a5964510411b93be2b9450c80eb146e084c2da85a30b6216ac08d830d145e5eccb9684910f5e4784040898282372b9450c80eb146e084c2da85a30b6216ac08d858fae5a5ecc51786610f5a1b62290c3bb26fd0bee2f0858f077e15740dc82fb15ca0dfc2d585b10b4616d4b968a2f0426277c1868c0b0b6a168c2d885ab143228bcb9889df01d6535c2c142fb86fe1ef401285b1080610144a383f307821d9415d82fb0a424ffa4a3c67107de07dc0fd8bff25de1e9c1b685b88b1f17843de83d507e607dc2c792ef052216e41bd8c0c8b1f17843de83d507e607d4a3f855d077e084c57285b50b4616c42d58401080a307c05f85550ac230842b58c0b128e03ac611899f134a163c4c495e70e661ed4330858307c625d2611cc2315d22bc4547884d033e1ed41f1919e98470554a844c2184262b5c54c89a315da15c407583e3033a3074a2c94b4983f0ffc201865908d13076200840502e605d460cca75182f387457d49759336232428b86e111b5251e200840515162b5c56989951596579c0aa8acf1956387453543bf929a0efcb058970877f0efc4ba894d0f8e4d1a1dfc3bf070225da1dfc7b5077e251c10a8ae512c2123c2c288d10cc215c42008405182e25641f1894d1832237c37486e71837255470e89689833100c20287290e621ccc4bd896d0f7a0f54bb5854a982f51fc4a643bf95ca25842b88403080a0dcc4aa83e5070225dc3d986e9077e25d4330848f182a232446d8729035625b4397856512f530563d9857c877f1f1c1df93df0b620dfc1e685b92fd530466088b1d0f6a2c8a608c7b10f662c6a4fcc9f9163a268cbf48afa976b146c5da4c0d8b4616ac3054c0b8922126c56d4c098f1e0fca5ffc0250b621e6c39d82bb25c50bee014801f004a16c42d597eb057606dc13c93ff03ee082c102836d05f52fdea42961e97c723144058bc4976b1bd4b9c4bb38802101437486e71697299c70e8aac8bc3178435c8b4a975f155c2b18ab115521af4bea4b4b96960ffc201846916eb038450a4b4b95ca2a944ae85e116962ad4248821b0b4616ac4df8a15266252bcbe887a9158e1614465880317ee182a5a5c7c526621ae632a8a148bc325745a589ef0d722eba057c3b5033a1cc41f187ad0cc2124c0758571038e515405788010c6e178235ccb75157228545728aa50cc2124c075857105be0fd41ff8403176611a42a7855f0aba156405f8ab1137e2b1c554819f0e5e1eb45da86370492218c54383e3038e0ed440080af0bc3217c44788db0d7251f4a1c95f50bc21bda5dacab90f5a2854a2a8be29767119c55c8a150cb22b1c3d6863316ea153c2af8559156226fc554819f0e5e2ed4530815513212ebe55c895d142a2d2c4f78ae5154a19842498ab504362ecc4df8bff158e587c4658803175e2fde1ff840317ee11a25ffcab90f6a086c50a8ae5154a124c1ff84030cb211a42aa8561017e16145588aa91196067c5fec803296a26425fbc0bf038e2f8e3678a86978b509c4c84bb5942a0ecc1da8a8704920aa41694bb395ca2a9455c8a1501c2086c330849307fe100c2348baf8c6659725d6c6f50a3a5ce25a5cae5154a2ae4330895d01d60c345a58ac70f5a2dd436c4ba7876a364a5a5c95d010a2ae45728aa5092603ac5a58b9d8aba2ad25bac21713212d2e186821b27dd2b9633d8ae4961f2a1c39781c515612b9620084030206121a42ec66f08fd2136200840502e605d418e484782062132420c319064e5bdc537431d94de3874572420f84325d7442e96f682bb3cec0ae83ef173a2be418e8841041e1efc3d38847175d083e1078b9d15f20c7458c87c7190521062f98b0f2cae0a1e96294e8841f05745a58b9d15f2083c1f78f3b258a2c3c18e88470f4e1efc208807902461ea43e393c50b7a2dd40358095005a))) (q (ReplayFast.packedGroup 6 0x4f5408c88cd12160dcc78189868d6f1adc2b1897c8d6f1adc2b189d28d6f08644c187af27c6260c20084050d6e38742b1857b139205d4a9580790a4e163a35bc2190f5e4f54466890b0f5e3c0c2b189b88d371a6c35b8708937f3c0c53949839352086459487b327aa23344858983080210144d2814d236626fc70e8f0314fd26fe2bd8526934b08643d993d5119a1fe40c78159880210140ba817302b1267e3d98401080a1c24aee89918dd2056234ec6690d39262657b8e1d14e5260e275871a92ff069c9f8821912f925d613f900692bb0f9c4a3c109149d24de58481c51531248e330866312372b5c5728a4e9207157c4e948c1ac16046245ecaff294a25a244ac66315b5219e214929c8407080c3d3483b8b9258da408c1091495200605f979a8fd71c1430547c3af0612644b4471b8b1e007c00b829b01291b5611680390146522a35cc5c92b7d1a9e3e19376844300e411046758066170cad882428bc317940f745b98f5e506a2c7c3ff08025dca1b2d14904fe0d92133c5e504cd11d61ff840508e7435c943913f09964ada21ec7990ef10efe70e8b0082b329fc70e8b0482370f941f38a3a8233056455a84010232100cbc38aa50912042452280f10cd215ac08d8ac707ce10141df8565137e08542bf88c9111e1f5c23a84130d722ab21dfc11b158e1554558819f0aca26fa08cc11b158e04645ce415982361574563411992ba046455c8109148a198c95e8eea8233046c56383ff08061944234895d02362b1c2dc8aa90ca219fc05f810b154a046c563855d156a163c2aa8ab10ada15944df819f04260efc0848a4501d20f9c49b83f507fe10042bf88c91196233c44787d710061f9c23a84730386046420b843d0262056403c800d2e6e4a5a2dcc11b0ac22b1a2c7c49b09222ae40858aa48237046c4df8b750b1e18ccbcd458f877e163c55a87af0ad6046c4df86a7021229141f38401080a17845d78ac10b72233446487f911b619d45568e1d14ce2644a29838313dd19d6377837714cd16e62c78ab50f5e16e42be45e18b72163c55a87af124223442be45b98b722ae42c78ab502165c022dcc67f0806163c55a85b908025e1c0848a450cc631922dcc109148a198c33f895d257a086c24d868a8b1f046c2af89be82371a9c0848a4507ce0ffc201811b15822ecc3d583bf0b1e2ad42f083b50cea236c48c8a150b72084c4ae8abf0c661d6a2dcc5e102362b043d586a7077e042452283e71766163c55a86750f1a06742dc46758ada153c55845e18bc21a9c2028403150e0714558819f02362b043d58bb3021229141f383bf0ada1e342dcc5b910221b5433a8aac8dab100420286b99c3a299c0b989908d4f100c2028731161d163e1df811b15821eac5d98109148a0f9c20184050ad608549ea88c911a2237ca588b0e877f0424522840108061974334847f1549046e2dc811b156a1ebc1df858f15622ed45568109148a0f9cb18867582ea26422dcc109148a100420180e901e22574bc38aa48b1f154c1dfc11b156a08543d78403080a2aa41df81c5150e06741da93d51196200c5e243bfa702046e0848a450802100c08d8ab9175a2ab42ac8aa90a9e2ac41df940712ba230444a9787281e2a921dfc19f0ada084c0848a4501d2198c3d683e70802100c202940709425d6c46088bd17c6203c41d8895076a13f49be95f512364a3208dc109148a0f9c1ff8401080610140858aa5132215c407882110a9e1ae42ac8ab108d22aa40cf80bf02aa070c40088bb0fae501c0b98b4a82171004201885c8213046c084810b2a362b1c2dc8a870e6226fc2c783bf15722b9455286750daa037455a848f0f022c1c14e863304c519d6084951b142916e6084951b0b7228522f0c211132116e6084810b0236546c2c78ac7077e2ae44df8ae5154a101420181c515620aa41e186d501ba2ad416c8215091e18cca96458f8212042c08d951b158e26fc07b83b3076a2a1c50a945f05520bf43cd83ab064e16e4124852f81ba0b4a1dfc11b0212042ca8d8ac7137e0efc1da8a87280228521dfc10b0212046ca8d89bf04f22ad410a9417053a2b1c1ff8403080a0efcb0f878111962a1c40181c5156254b4af486332e650efe084951b04f22ad4572970084f319c438d411b8216042408d855526f20f0401285b12bf60aeca0f80f70cea088c01481b72d85046e08589bf0aba2ad410a811b0c662b9455284890ca22ae4330965c8237157408d85611551046ebcd80bf156a042c4df85551562067c10a8ae5154a12242bf8bfd1195042e3c381098bc2042408d835f077e2b9408582792f665c2c4e089d7139e086c24887af0b0a23343fc837f1356514c4be427986be042c1df8ae50b1e09e44e089d713a21eb41bf86a7135509e61df83cf070205cc10b83e506be2b9400f85ab0802100c202937f27be30441bf87910f1e1e4c13c81ab12060c0c28b80e513f215ac60585851192233c44787d70fce14bc4ff96fd164514be2ef89f113e627d450294390a5e52b22efc217010257522c7c3bf15ca25f41e78995134a19849bf89a306fe25fc1868eea8217163c1eb810b12f9163e1e887bd003e16ac1f9837f03ee5f92085c3bf15ca0f443de83f306fe042a08dc1090bc20efc2c785df06e6046a2efc3730bbd1a9e10b830d01d6198436c410b842e087c11389c11356) (q (ReplayFast.packedGroup 6 0x1eac39883e301ce054c18e8aed0ad6128c0848acb12c2292a0a9c557071a0fd41a381710f561cc41f18401080a1af40a9856b0212046410f85370dc21ba44be8517147606940b68923043253cc9ea83b3141a233446494930ff21f5c53c80e913be24ba29bc5370ad6186a29bc1090802100c202853718ee260c44a8a468a6f046410f87310a6e0ecca4945378d7a1eac3ac8537123d054e0b883470d7a1cc42da85a301ce261c36f8401077e2c242b681a50afa50d40a98b1b02162b5c30d847108de4a6230dc7ab0e620f8c29b88dc82a71af43d581528afb0efc45f853792165d32045c95101162472251cae5030e042c525896515e2160c33193d087eb10042028e1d071b039c291871a82e3261c0ac89d702e2069e2af8b2082e3261c0ac89d7034e0d1c49a80e715ea0f8c2b587b3071a2c5c0d281ab119222ec46d944d0a6e0fd45708ae502e10fd6251861b03562334485894107ea0ffc20086610cca11c45938a37133e195435f84c9264649a21c6c98702b2155c4eb417182e2296a0d5c7b3123615f20d3c403080a1ca439981ab162d05662da85a301ce261c36f8389068e00a401285b1033a069c57a815916421ecc10a93d511921e3408482bd13920cd41c6930d13510e361ff8405071e0e348e591cf099247323c6c7b30ad624d41f188db02e2042452d41718cd2198c570810b164d05661a383e3130e069c0738af5033a1e340b8877f0f622c9c084810b14b62b8407889a902b208440aa94dc8f1b1ccc2a78b1682e30d1c1f18987034e039c57a89350802100c202878d15c22b94085854f14b62c9c63b8171162e198c4928b048f1b0d1c4c381a701ce2bd449a87ff164e153c58b878d14b619c43968a368f1b15c40ce83e30802101433480f10f1a237c435891d160a387453f89a904221b2a3ffc571068e0f8c4c381a701ce2bd449a86610f1a1ffc4d481592799069e0d380e71332069c18e83470f561cc40ce83e301ce0844426810914962644565899b030e03a44b2499b8802100c202919f15da153c63b847f02e2197447c49918ae21a720d3c3b5068e1eac39881b90b6a168c07389870dbe0e2401485b107fe005c20286bd0eb2069c48f890b02d63abc88a899b07be0fa44c8854f0f921d1c3848c2d0dc206643d3499b879a04624c8c5b50b4616c42d5972c924b249448e49898f625b0218ec34701ce1004202831c9183429446090b0930f15744bb49618cd2236c46484890af9254625096fe863b1b9c374831c925f1ccc2b683e3068e039c2008403080a2594497896913ce1ba44a888db119230542478c7712c12546330866312c22b944a849838cc219a4529497d8802101437386e9131125de07385290e350d1e1a3871a92ab11b44aa4347868e039c2944971a26e132488d434781ce16d42d1855d0dbe0d1c2af89d302162b740738af300520ffc00b8403134e05ac0aa890312aa25c488d846d223125c62648429226d25561ff84012252132488b49038802100c202912d226211b489148c1899242da1a3ca3302322304481854f1626067c2ae8b290e5e0d1c1ff8403157e255410889a69183240c2a78b13033e1574594872f068e0ffc201897704262304234811912ab18cc0738af32f9629840aa89a69183157c01280171182038a4a6c7b92971251e244849515b5039e2b080e6926f1ecc92e49358802101437389909237246c24a8b269267100c20288db29621cbc49b49238b6a168c2d885ab0802101437386e9133638744c3425d81ee097248dc48902162b82400c6691a351b6624494088d6f12549a2469b861a1b620a9c3bf12ba248c96a40e781ce15640a98563139d0efe20084050dce1ba460c43478f5a1eac59141718ade15b457b415381ce054c2ac8b2082a7039c2ac89a3163a054c4b88109149e061c56b80f10cd205c20c3c40108065e1a0a9c15302e2248c58d810b15ae19a44a3417182e2154c58441718f56084460e895d080210142b6872f033e07c4b5788df14ea1b9c60b415381d603a448d414f8f8a1a4a073c97d13061adc07381190aa62c4c3d7821527aa23344858373137d046e1da93d281cf046407383b30f5e08549ea88cb11fe1cbc3ad8633033e2004a0d40e7821225540a9814f0e5e1ebc10a93d5119222ec0cf8537271a233445a856b098e0fd41df894d06e6046c0b880e503da029c07480eb01ce24cc51d8a47001a083c1a388ab2ac105c610a87af27aa23542b586cb02a6053c466890b098e0fd408d8935233e05d40b881870d3612ac45594ef014600324a6c1090f5e08549ea88cd0ff2234446a856b129a27444a889df0d960dcc51d49d18f5e08549ea88cd0ff223542b58401080a0f9c4e8919f0d9605b40ba89e726ee1e4428b837314e127be200840514d6387456749e78802101460d49d181e2279a4a6c109129a2744a528a2e93cf0394200840313be12044b049df83da039406e961b26690efe08485b50b4616c42d58a572e5e0f9c1df80f101d22b74af68976877f08549ea88d50ad61004202919f0d9605d41df8a7a92ab1ebc10a93d51196200c6b283b3023255244aa49c986e604624aac7af27aa23343fc89c906e65bc44aa49d194120f9c33188df0dce1ba4ba149c98f5e4f5446687f9080210149bb879106e6063c7a1816d02e6145c538497d93061adc4d387af042a) (ReplayFast.packedGroup 6 0x26cc10f9493059d062e4c2817314aa278c1d9831d147a007411a8239002a0e344a7808f0102062c3fa88572dee54c41c58fef04fe40421c6c235047214ba0c5c2170102062a1a3c3d714b10c7611d823907760ea40f98c09075507ae00b81ea84f71ba40b987f910b2242c0c796f70e120534a9d41c58bda0a4c9d941ab8a06533a0d3c51b2f81061ebe495d30a0105c600b873f0e8617e208cc21504262e4a085c5092f7104260c187012dae53c2073c349294900966db88311719007e4598c02802f00941c1801f002e02542c78727004900a632a82d4804b25dc2ae80250212275c0858187023216d42d180e70dbe00a41ff8017135205ac0aa89711205042618e81a7004b00940c383470d7a06aa012c109030e0d1c35e87ab063a042c2b881190b6a168c07386df004a10042018405153225741df81c516125f5494c8919126611c49524109830e0d1c35e871b071a007c2d5810904f616d42d180e70dbe04640b88617030e00941ff8401080a49f494c92ad26be46f4265822f0bca44dc19d956b24750e3620084051c3a039c292431d81ce1c6c2bd852882170c740859616863b0c740c38119004a0d1c201840515c22a2c56b81c5182a2b4c46688c9116a242c45d838d13de1b9c25084ff03ce4fd21c6c6e92e990c762008403080a0e3463b831c871b061c08c85b50b46039c36f8025068e100c2028ae115161af40e292ad15a61284567855f0af90c760c38119004a0d1c0738029002e100c20281ab0d7a2a8458289a9038a157c58b816b114e275a0d5c187023216d42d180e70dbe00a41ff8017080a49f495684cb12e2157c0b54187823200941a380e70806101418e8a8f15ea07143d58ae90ada1cbc0d5838d15962b940c3810b14962594578830b0cc623b21c6c38d0232100c2d185ab08020fd4945842b0b1641521fac119068e039c57a87ab080a100c0128a8f038a2ba439783f5082a19a4408441581ce06ac2028403004a2a3c0e28ae90e5e15b41a387ab063a237c44b935310210fd607381ab080a100c0128a8f038a2ba42b6831d068e11c4869438d82320d1c0738af50f5610142018025151e0714574872f035615b418e85b50b461b7c1ff8401071a10ec931847111ba216420a899927460ffc202811924ee039c57a8025151e24ec1a386bb2ad62104916438d87fe100c93641ab87ce204208cc025068e039c201840500fe046418e8a8f15ea07143d58ae90e5e06ac57683f515960e342b343f595ca128c1f38a4a871b100c1ff8491091e259457880db08d2195450e41ab81ce046457a8401080610141c68e1d18ee29bc565899902e606ac2af89c48357039c2028403004a2a3c0e28ae90e5e0d1c3d5831d00fe067c10881ab091612345258af104f225921c6c0e702321004201838d1596042cbc38af1093225921c6c0e70916123457889650a4a1b720d5c3e70d3904662da85a301ce1b7c2918119071a06ac21484cb01ce00a400b840102d644a20d5c52308020e342da85a301ce1b7c0d5438d8232148c0738029002e100420284c9099e10a40b591228233148c1a3855f02321af42678474835710140d541198a4610042da85a301ce1b7c2028119035710a494d41198aae157c291838d0b6a168c07386df068e132c08c861b09420fd208cc55f07fe1004201846d1f1a44a40ed81dd08d218cc08c8b09091e2c3432a8a24823311bc03f852d0942046449a8b210f664f440d5411980fe100420287ab2faa246446d86e9077e124424789e70232529445e8e1d14f1148e29b85570a6e0e341a383ff080210142d886bd0abe2c84291926508da2b840c3810b12f6126c59345238d7a133429145b18b6a168c07386df07fe10149418537080610049d1861b09420d1c2af83f58b62042c57089ef15ae0fd44ca45b181ce16c44a38ad68b6310042018405030e31dc4b485b115f5186e073840108061014569855f030e042c63b8b0912da16c624d97828a6f0e342da85a301ce1b7c1a383ff0802101429b928324ca1af42368ae1030e042c4bd8499164d14de2da85a301ce1b7c01283ff0802100c2028537274616c42b381c515162a640c3810b12b2126c54e45b187fe16d42d180e70dbe14dc201840127460d1c2a7857d0c3612845698187021616c44b6461b87fe100c20093a3159e061c08587c28b631264bc1457d8802100c20284fb18ee27bc57089c129ea265229bc38d0b6a168c07386df004a0d1c01480170802100c20286bd099a2a840e28b1709422c1463b8ae102d625521c6c5b50b46039c36f834700520ffc00b8403080a0e3493792750d7a133488c816b0a47157c23acb21134a26a21fac6e91c450e362008403080a0e34264842925190e362da85a301ce1b7c200840308524a420b8c4032549056603d869282a74a943a9924e804b054c2af802482a704640738029002e05ac0ac8109136a039c4e285b50b46261c36f801f07fe16ac2028153137209ec7bd825706fe26aa0a9c1590b6a168c07389870dbe271423a8401080a3874292402582a605641a3817101ce27140848025071216c415e86bd0b6a168c4c386df00520ffc00b8405071a47b48ef84cb02d643a21c6c159068e05c44e780e7138a1af439885b50b46261c36f838900520ffc00b8401080a1c6c0b5852312fe38741c58335067e48ca0a9c34702e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28441a3c3470e59257e4ac89571422257613e8235047219548e3915b2efe48724acc957046a08dc0498959234227aa4acc08b060e27aa4abc38106fe24ea4aac0732c11254e0da874507865d924a8c3bb2949253e05e862f0571251e080802a92870ec410682f727cd250606d965a927f3a5c97297ec927b067c10a8538895b04d4256493b8b5a16943054935a0d24a1421792ae926746e4805842f235d24be2d685ed0bd601dc015492da2f23ff401a91951d6e461a492c7390ef1248e39788db11924d8a2f7c5ef2f6d24863d98219010e51d200bc01729d50a8e00b82a28e7b005c39e491d802e3b6a05bc017016d246e00b97ac9233005cba84915802e5e12481c0172f9923e600b97d28bf3005c2fc4649802e192247bc01718b123b600b8bf891bb005ca2d48c5802e57e2461c0172c3122fe00b9612917b005c6c748b5802e551a459c017267d229e00b9396912f005ca894895802e52a242dc0172981213600b93da9083005c9e04831802e24b2409c01726d9204600b934e82f7005c0bd480b802e4b22015c017005516ee00b85ba8fff1ab429f84c48fd300f43e1c6992abd1e3601183cd12b51d661e88a34880b101423442038402080a280c2150a0113fe2d084fe8b7308542dc47438f6659ca125c6e904950e361c689ea8c9f1f1c32744b18b5212c238dc5cd2c5d1bbe48a97b088e302c423846c1abfa1b020d0c10103411b3601c88c2824715cc091441b8a3a106a35fd64101151aee03f8e9c8d3f01fc78f469d80fe3d82346c07f1c891a0603f8eec8cd301fc799466580fe3c0230dc07f1d95177e03f8e728b6b01fc7d245b180fe3e422d5c07f1f35168e03f8fa68b1f01fc7c0458b80fe3e822bec01705be022c89c453787ca5aba297c3b514c9148e10a93ca8a031ebca5f44ff8b525b7227ec2112e95128e11986cc88eb00e46e54471aefa5d82237c6612df110ee3d5952e882b0844bae44058aae114a1fac3cf00450e3e045895b06162ada014c2572005008e0118565005109eeb52827b11990e360458309156d008e011855d0051096e541819d1379008e01180290cb25bac011c023005208dc1fa8a2904b646741c78a0b14224de41bc838d13b50e3e045825705df0f5c4ed425b8ad626bc10a823b047200a49df8a0f033a022c1f3823507160e3c5088381130228c43d9837314161ba413d825b05de23721fac02907ea252c9bc8a1087eb022c083964107af0dfc50840238052022c011801507ea4de41eb80e3080a0dfcb204405935e00a40138239002a470c84581bf21ba15840b544038e521cbc398967e88030e0c55e43ff86ea298a1b3c07f1e8d0ba6374817307ce15b40d281f12d5e216c1748366805300a41fac3d7142105e60458ab7155e198c0bc43d7846a08e4b75846705a505e63d6817885d700ecab642cf8d3e4b34413402980520dfca5282ce80530dfc014417985d653f2014c02902f107060ba87af2f3105e60e08179077f02144ed417982f225220e0d37f077e28d43d7808b2c82022c4a580e90436125c0e043bf945200a601482cf87020b3a1c6c01d046a08dc00a9155233a023c1409018805308d411c802883171a3447b89810fd2177a057c0e12e41022e0c5808b077e5c741c680af09220f5c4b943bf877e062c11b82391b2a0bf43c981f707ea27ac1f983cd13b50fd60c58d950f3e3aac11c82370f361e8c3c9933907de16941fa8a63070a5ed21fac18b011608e411b933906fe2adc3da8383131a59cc55e40af815e08dc11c933915b1022e04583bf13ee0dfc559439387260d841b188f887af08dc11c9338877f062c11b8239267216942d6827d0c110e36045818b015e0efc1c6896e877f022c0c580af0936124c56a438d891e257a14cc2db0a4905e60428087128502be081867b0531022e2af818b2e3a365411b94e904724ce417e80e50f3e3aac2ac823b03fe1e6c1d882050cba16dc013801d046a008c00a855d0a9e130c1c683d708020efc05f80e308ce0b541d9808b15c62c0c548893d138e02bc57e408b8316365411b823926720bf43cf8eab0ab208ec0ff879b076219740458a9307fe26ea045c5710316365411b823926720bf4072879f1d56156432e83e3011627545928a7d162a084c0ce849307ea1bbc0bc873310261a0447c408b87c615c40c58d950f3e3aac11c823705fa039432e93390e62022c5738aef138629b40d287ad04265392045c18b1b2a1e7c755823704724ce4045893f13962c2c057c213015d022e48e808b034a23144db880b150110064a9895712d6258c045896687af29a45648acd1512022c56843bf877e0f5c4db89bb1396022c4e143d787ae2a4c1ffca5d151a2a6c54f83e50dde1eb4bad43d78b4a16cc1eb86330cb60fd453b8b0b01162bba1fac3f52c162b0a1fac19d07c6084c2b887310f5a2e9c4908919112e07c446d84fd2be90f5eb908a231416286c045c6ef01150efe1df9721143d0efe2d285b30cb6582c555438d8f3e33b21a3c6030219062e0c58a40863b0f6c18e418b940e062c52c83d5063b08d411c865905a9062e50383cd063a28f43988a07031608d411c838d05aa4dfc4a78633149a4fcc32a8a5083170ecc11d823507020dfc1b9898514720efc52c83471366281c0c5814d02aa0d7436d8a48868f0d1c1dfc37f07020ecc18e8a3d076a) (ReplayFast.packedGroup 6 0x25e623697c492ef0fa43e3880892e325c48fe4973866e0ce416e4971a3a6494c8b791a9014a497a4b7d1a32452457c9089099242e171c1fc80630da906c60d881ad835a00aa4b0c5cf12da01244b0496d8cde34aa219c41328c659d42194959a9fe5f044ac496b96aa123424b8cc092d31584aa94259805e09624b3cc631b090d5e978845f06ad25967628dd2868b0864043834492c71ecc10d808528e925862a197a492bf10842588f3492bb4ef4312846892b753f4a1993f492b3173c30549578b965c924aac07100da08324a5c1cb041925263d98f0325e6268242dc3e9044603dc42d9417294a19c41f4839f01720e8415d87152fcd250e1f4836d06d60e8405c820c9273170c12041fb83f6250a498c1fb12a917be0fd85ee8c3f07ec30f491783f62c7a3b5c1fb0ed50e860fd83a086df07ec1b7471383f61c4a2b4c1fb0ad11d060fd8740916707ecbda485b83f65aaa42ac1fb2fc520f60fd97da902707ecaff480983f6589a403c1fb1d511e9e0fd8e7a8d5707ec35547a383f6545a3cac1fb1165050e0fd81428f1b07ec42d475983f64eda39bc1fb25b91c460fd87368d7f07ec9d8469b83f64daa32fc1fb102519360fd87108af307ec984457783f64cea09cc1fb027115ce0fd87a6841b07ec106456b8f565c4a201c1551a650e3e1838b8e86c707ec4aa8424863b1a0c1c540038016000c06341fb83f60e3c1b185770af210a4766831d1f110e3e2b58fa30aee07ec2b98e9f071e00fc7d485c5099e193426b8f9d0d2e100c293464d9e123e8a2b5d3dd1f4511eea65930a88ef01a4149943e83f707ec23087a30f2a1a4c0fd847708c611ea23bcfa320b207ea105d329263d03160df80c483f715ac23381fb08f63d8a0fdc4771eba3d8c3268e6d0ad60d8c79d8f5708da082c2b981fb0af204a478a8113173e1954684464d88ce15ae3d187950d263d8c7ba856b0d063c522b5cf630af20d8c79d8f5708ee3d742b98ba108da2afc68f447788ba116c7b187a304161e542b981fb0af211da29bd321007255da249c5a90b4218221b1c31d06c510fe10c86e71ed50d8e21f836288071c147a744018c8e1a4a1ffc7272fb10fd627485da87af01a41dfc2911c910e4e01082ba871f1c74989436386c63e221c5c2850ce90df62f68608859f0e2c16743639c9e10b47d143478b8e3d2218ec5730aee1c9c29342ef8482207c40e88eb11c61b242cc91d484b7003c32f417782ee375a115cde9091a2eea0f5c7af28dd06567608bc28317191c32685ba82f300449cc41778922124c6fc41178f72045a098c3d903d5045e32988dd0d25030e74b94f0815f1a642df87530c321b2447d92e1025a0a9a049c297237d023e09a84cb0955018619a83371d890036011800d126200340118759141d0036006840104fa01841df808b001a1004183801504fa007411b809304ae023a049c0af00c206e4011809307120f7c1b98a0a815f01841be89ae811f023c801406180460f341ec89bd0802008c1e683d9015e0034045830701d2018406180bf038e201c3f3811701022632061d7210c66008c1e68061080600340458401060e0ecc32a8ab727e62acc2a781788127008c1ed874907e90036006809307e902be10989bc81270034030c023079a0f6c561400d8a6e00341eb808b08020df41858093004608ac1e683c3071e24e44de8a830cde1cb45598497290d0036200809300460ecc177831d001a19bc32a872d015e5c8405f89bd15660f0c24b81951505003618e8ab700460bbc18e83c31506008c17780930a6e0c741e183d908d6062c3d6808b01d2008c1d983e7047608d41158237127226f412d8aaf042615b41a3880910d607c40e3811b271a4fd409880c101860d8c44688551046003411f806102ee138c8a14363aab639c496043478e621eb4045866307ce20f443288df122e0e541b183fe83171eb4045866300460f642a7818b072620f4432937d122e2acc24d83468727153c468858315650c7618e82ee868f15ac04580e907ce008c1ec83cd078626f42018a8304b60d1c1ca839314c514de4ed8023079a27aa0c5c21b04262732049c4010126255c2468aa28127024c29b869b0d7e062c045830b2bd51afe0118adf15460f5450b469b8a6e008c4bc83d112b514de200818b0a6e024a345c6630d1514de045830b0cc61ed4a14821b11a2520a0c5c537031626f401183d9142214de049867f0b4a16b430485a50b5a0e14302418b831610063c6894a831714dc04986bf0802022c074830b0cc628d43d6869b0316276a34dc1b92c6a008a29bc4010aba28a2200c02307b6008c1e68213011603a404986bf0372198c5418ac31546096c3d684010d3627aa200c7ad0e62084c4c68571011603a4331837514c614dc20046bf8d7e008c3acc3bb1421024e0498759004624c61e6802307862a0a3acca110126008c1dd8a0e8d7f0f0c011431d879a008a049c6bf06fa024c0118759063a0f34559475980460f344de431d8d7e008c1e686bf045624e418e8bf715851afe1be809312960fd4514822b135e24c4a4343f594221d64011437d80460fd41ec8a10868f022c1f3823b046e0b6c1be8aab157a1b9c9e883408127024c55b8023079a28b2049c235046e25641a38093129246843c686be868f25644ae8347129525764ac895d129525664ac895712be)) (q (ReplayFast.packedGroup 6 0x313c6ac966d17e129a609c816a94cf20f436f4a65807e41ba531c1091c3a15645a44a5f9a02149a52ec6712325240e481897c94b7249c80d4a598212149a52bc17b070d292676c8a4894ab16742d486de94a758148c54a51a0da13248324a4f885a409a526d015085e476a525c22327d127561ef833713a92926a91817b1399291652280048a374e94210800f0a364b3a4f1c9e32539291e31682b690cf219c9424a45a7f22582520d7e72d6919ce33982da8fff1ffc27c4a3d80324e9207dc0fb056d28ee9d28d8494731ee43bc4a379fe210bc8ab4a33a3f628cc80c4a35a04e48742169212946710bc8fc4a31874a1d024e8c6450c9620444e849dfa1f643ac4ef90f4945f00fc8604a29898e1e9cad64a2589f6481c90591f10a06277c9024a23a2a645744ef916294434094216921082b31ee40ac4a1fae76081496b4a1d8e4e4f3a37fc6ab0dfd190e10286430605286e05c968694330574a7881c487430fbc1d0801100320084bee8016942f0aecbf585ed01f528560418b5c941f540c9774a0d8a9e515a505c4d90bb5282637d8370940f133c72d4a058f8a4cc2318c6310b7527fe9e29544896756242cf84b293f317449aa49f78f621c324fac5c50b9236748cc49f3a97a53b409589d701ae22d23b6c83d10aa13e23b1c5cb2f9e5e9c3b68763116527c619b834b029527be893842b1fd127ae2f594fe93870fac2b985771385279e0b1802a93c710b483449dfa712214e429956093af2aec0a54569a2f210a48c0439f873e15a24eac7452d9116ce1bf888a8b4b16cc2d2865a830b00640c249d3889a4b5a3b7c3df066e0ec23b2c7650edd274637d85728f2b00643ca49cf81062d6a4e6c33706e1272e2d493a8939319c416f808b07de1efc4818572938f08a41c3836b0419271631089c38e7e16ea3cac00f0f291bf63ee86fd0b75270610c8b368e7b2e6c2478ba88e571cf439549bf8a7a3cd23b7c76f0ae526f6a878f349127224c23446ff90aa052a2f7c5ef08491bee37f86fb0b751d563aa928487c30f8417f49bb8c4a16ea0c2c02103090e7e1cf820c84a71d8c3b685728323011c1298191002e0c0c00d93e0936b5c3418146778cee26d48198429206126d6216842f2485267e9e28377278d266e0118811100126660fc8209025526365dc8526930f202c9e1411f9576047a4b4c1252cb517d62fa90a092b31cec40045f58226043c81b42fb8bea0bea400c6d30f6e1de23cac01b123502c68da8489171501c6058807129b11cde41e86ab06b901c6058873703a601c43ca4677a49640dc21592448cbf240c32f45938ece20f2094c223025110ce2e88d30851f25a4400418b8bf6062a062c7910f3e1a4a002c4610536549403280c52c220374147898d0032173c4da8004803b0d244cc40058b9e0a3c14d952500ce584403280c5284a25bc06e96331316554c00e8563020e59a44ac898d0032164c0a684c700f2101c16e845509be00142d397e7133e1822002c2dd06720b6415e899b0cee1e643c7879b0b760dc434985dd070e1c146b18987253e48e421992ad0d3200124dac349133226d430449b9a3fa426491492271cce48824dbc2d7073e0b72062c29b018a025a4b4cd09091a3472400d6fb16d90316aa984e90b9e0a3c14d952500ce01942318129044607e4af795530ac6041c4c6801909665544b34895900f211844b484df0aa611544008725018a1824b3e880927060e2490891c9242e56a490d40c58e4a173c147829b2a4a019c4b7801d0d26230c0cc85cf051e0a6ca92806712de5544b348593066e0312400c8010c1925be38f860b070e17a4b7a40c5a13225bc914915f23fa002c2e380c49003182c2f385e90d2623d43d487b9070e35f41b88327066e25c468b9789136e33ac69188011a6926de0ca92f91a1d26d62d38e809367171cb1e49ab8b861a1a4cac5c3263e4ca41214593853626522c8c5930b2226aa4d7c5c30b8e45022c9c1130072164c4d349ab8226028cad789a693531a0cb4149a7807239f237ac6f52e75269630b82a0934710042dd4995812e118c4ca44b3857212ccbf349a183321a4a4cac9952a4a041cb34806712b20194034898d0b9e04a4af7822313461c9c2e7952500320194034898d132a59a40338959020e57bc0948223134612cc4d044018cd61002259d50b05725c142d384b30c112686aa9952500d2041c4ca955109ea26824d1d55100d2006430597e70a4e17a415c89a106765aa41c349a1a19643dc86c907921ce09fc23a4995aa4a26540328069131a006406e9425131658cc6b186550b9e26644cf860b2fce179c349878f1335267e32a87bf0d261e6c335899b92e60d24b8a49998caa266474087bf13352566aa985cf034e256430584d90bd2145a4cdc66b0d252666bf3860d0caa3a024cad553132a13a4899499589ea554a4c9d52924352636977892b0605261e4c68995132642bc85a8987216d265689a912b130e44da4c9c135037e1b0a4c6d24f24ae49544c3c69700091b0e01b86c3000110ce955913b2172496c0df8c6b0866122c63444339c1237942198d8c930b00e43e149838c56114a2a4c549040508ae1158497132526061d382bc92ff182cbf3880907d60af24bec3eb02e215ca002c61707f616fc36388fb120223f446b87e111c6001411791d51cfa421a4bdc0a30a6d) (q (ReplayFast.packedGroup 6 0x141c00d8545040511de4208630803b007421fc29b065510ce48a8a3887e302e415e43a1808603744c743658caa010a00ec043003a18e41c3435785ba0b5c1e1829d197a32a4a3e8c2a8287050c48b4333858e0b0c1ae401d80860074b8f432bae3e010a00ed523038a4f5c195879b0cd61a3c02180dd003a58cc4b9971486571efc391804285f7192c3dc884d10221f7211bd3a52cd251820b6c6fd0ae5048648a869a808705b40218223046e0a44090423784aa03bc03494bd12a905b6021829102d905661899717047d048611194a5008608dca1f82fb282e19c407b8943074103d61f687b913a21a4a021c15902424f5c02185fb0536049ca5e89992a2203d4112846312ce066438c40f587060dfc6be8d1306565cf407a432b81a202fc07c8357282652ec3d4878f0ede0ebc68c8c3b1a2233fc1da953281eb33bcb688d168087010c63e80f50702320a17ac3b50a010786233812682db010c641412186ea010c1b98c8281eb010c1c380f50c9e321207ac043178e31fc0b983e719220e1c37489512a3a5c2c6408c93184e1cc43d58211033a2642073c6712e45010e0ac80f507da048433681990086039c112812708c6259a073c04302da048433786710cda03d41f6827d297a07841118a4b01ce0d8c52c827883c3010ca76816d0242066407a827d05ea0784194c3dd1b09078602181210332049c13e89f90cde5cf48d0404381ea0dcc13e977b0cfa548c0908af90ce2464c0b680f503c21b74195804302f60ca2195c1e10dba09f433e80f502da0484338919315f2199c194c32b14f507860b681210ce209f4a91977b0cfa03d48c98af903c2010c0bd832b14c610fa0f0c1210ce209f433e80f502da1e7c8c98af900f2199cb19837106562c444e6833d0676596c52281e0824305b407a827d024210cc09394bd29da034406b871906e65f9c49d82f506ca5e84194941727ae09bcaf8802b066622541d9834b13e2275cbb994cf096a28aa194c0f502da048413e94ed024e1c6417a83291d2e0f5e52c9772865309f409081270e3203d40b6837301a212cc21994ed06ca031449d80d701b609e44e68b1106e2149c19e833b065200ac0d097810822117468c83d71a2e344c0ca970912410f5eb9e83f086cb09f449d97e70f760fb42e58691279e4f1437d8b19101209e458894e30e8d0bd613e91bf0b9e4fe49e28a7504f30d94a9e4121824211dc13c941700d2095413e816d00f203d43c382f511ea1a4cbd08d7d0f52548c33e87bb2fce4f1476c972b05760114b1983d714b20574144882d11a24f5468943d78b9a554452283d7075a0ecc51584c7049a286424442f5824217b413e816d279d07068b78eef248d04869eb955100f205b407a83ed04fa548c33e977b14820bd406288f5029e216c02181212e56036c4768a4900d61d6458881b729c653c40e0897090b705b417a88f52f42053c062827d0f7619f4aa88a4500f203d41f686672c6627341b88b11067a0cec4a0885b02ba078652c81e090b728a42828829950e3462282d1551dde47e2244d2071dde457a1f8d1fb23a2493c8d3916d24ae4dc488742f584fa05b407a869116320dcc2e5846701ea09f4bbd816d2fce1bec3dd867d148a01e43339633139a0dc4588896f0676250453d81e182da03d436e94f1049a28ac0e0cd7d2f122f7c68c81c11a1d05b61bb80f584fa0fc407a81990f765f9c0b6814f279e17a450b83e912ee1dac2a789510e8d05b613e83f101ea29bca52885b06920f449d0816d06ca14a44a8899282db0fc413e8a6f10b6088ca5283d1091220a407a807902ba0bd453f850503c21ecc60a88cd12163c0c3868bdb0dc254840b696d683c3078467d49938f8e5fbc30589770aa64e0a282c27d07e229bc42d8223294a0f44244882900f20bd49d083491325122669f8be919ee35042828ce485eb122454640f59512088c32782f5024e04ac23180f514750bd617a827d07e25f9c3dd8a890f8e52941e7895104460f4432783e92a4619f4522854f08a61d1c0db88090eb24f3cb95846885eb0fc4544827d12a2546c11194a507a2193c49d93a1066e0d2c1a6834905ea2a2c54889f3024d2a461f8827d151252941a483d10c9e0d341a583372a364e844a882f5151614a42638079148a2a342448a8fa2b63bbc9014a8d9a422f844a48cf0951709f48d1915f245243dc8fa82810b8e231c34c8133204a2064410881f148a59a4096938711d656b490392110646564caaa84292a4d2a2613e83f1070d29be13e8bdf19de345c6898a6f129107860f08bed1a4a351a53fcceb0f5e2a2250bc27d070d0bd669f8cf71a8234746728d030dd21eac07882570e620bd21f8c38104fa17f469883f127ae3374677825714de285c393827d0dba264c8058d1302ba122453f4a178e4e468a0acc65102b10fc63df82372742505c33897d107e24b1c4818a169513339466c8bd9010e5a72414d421273e20a4a274a8798762a0e1da8cfe95031ce42b94a7fa73e342a53ec15f02ca00aa536ca6d17bd29ee5318a5e94f3494c81d842d249929de216917094eb149c380824e94e7011433e816a8d7f03bc35f4a719d2e17acb94842694df5a145ef40c381860b6a515cd131a2e2f7c5158d1894db055461d443f9a26343c68b843f17bd197e32f93ce912b0eb41588894830b06141064a6b9abe) (ReplayFast.packedGroup 6 0x5e5454b8892832303cc48b88ed0ed5018e079815d1056018c02388ed122e0e04079838d02ba025c33e8e7f1db2019cbe0819104a25c3c30483590b52093430e4191832259f2031c0f302ba20ac03141bd91da012404ad67d0f2a0252031c0f302ba245c1bb8705026223b404b876b12e60b7416b83b3053a07142978063037a0874969803720fd06f6777803b14c9018e6ce81070a6e150c8a292d320fe3aec8b8917d22ca3afc117806302661b0c0dd83f90bca1a64aaa81bd11f6240409687cb11ae4e1cb2484e7013a18540ad817310c20e5a2a1d31d103e23ac9439555245d14de777890510ea23ac8cb955522cd14be297917b251248c4b5987c28a5f3bbc8ca421d807200f483a40f3922e1c9c10e80f304a223b4b92882b219103ce48b8727043a04c416e834d122e1c14079977710550876476891706ee0e0404b821d00925dec33e88b500f257bc297421d812e041c33e95232ef6245c1bb870502625544393871f038a4da40798537008a0cec04a88b50baa019c263816b043a1e8c0e6962b0f1a398c7968ef71e523ad478780390ea636c229bc0f326d256b428288f7241242448ab90ef0a8614da079d369066e0d2cad680f31dde41f48b0916322a6561c9c845d58a0a23dc848915723e22614905454380163a2a297cd1519de2f7cb268d1286670cccabe447ba26642cc0df925286af0664b3e96652a1e11a41ab941e874f1d4c99540438086224a1abd39d06670a7c79a430186ae0b5a166c9bf08d104c648b871f08c2245c1c082cd02ba025c33e95232ef61bcc4768131008a0d2c1a78095116a568c16980670c4a172c3938d2b0d36246c15e95ef074e204c5398543098e358c8c58eef24f104c648b83770cfa548c37988ed08f61bcc1998130834f0b1c1ae4131922e0b34476809706ee0c04b2f977b0cfa01e431986f3034e19642978047116a57bc48b838106ee0b3404b86f311da58cc098452f87020d7429787c1044a1c9c975452f87b2250a23dc339066e568c16985cb0e4a34ac518869a834f245c166815d0cfa025c37988ed0cae574433381a70e4e34ac3ff869a859b245c38f8917059a39fc03584610e4e4322166c52f059a175420742cd8a5e0b3404b81070cfa548cbbd86f3122e1c1447685cb0c121c9c3928d2b06b211ecad182d32b3620241d283a706ba29cc10e878c88f70cdc1a582c72b5a11ec079452f88c214bc2638097020e245c38293690a0a23dc905915721221b3441087e1134e116c90048f79dde41f48b1803b081221e443a87e311d60004aaa81bf22a60cec860452f898e245c04b81070de61c1419b834b058e11ec23080f288f73bbc83e91632296430401d847b2b010b3648b8377038904c63198079046a0b3419c82c302620ea418086592cbe372430e94a111ee3724a50861d0a5e5d7c184892f293a2fc24a1c61d1b9252841d983c30a5e23de47b8c2a8a5f18746e494a114d60c24297461d8c3a32ca379c6f3122d1dae0cc8377070207144a196648de723b42e580971a561824ae886f30ed65e9a4a8c5a10cb5250e1ac967c8fbf1f7c4a18309061a2df24a1cd77060e2ef23efc7df19a525064538302927751ac45e492f98560c24627452f980631846e88d99042205542974921864e0eb43cc8b108603553c03494d501ee0c0248bc8ed0c1923dea4e8bca91db007404b48a1869a0b7244cc3cd070d22562d4895e80e33bc4038487180665762433c7bf12f9100e108840290b71eaca32484d892e258a1d0ccf3130d062e1d0818a802f365400b4831899e3bf227fc5af09fd1cfe3fb88308c631cfc318482f842a4d8a415c96100090e861d0800c8fef5c7400646bf84aa1afa174c73305d10bb63d682ec82af08440ab46d587f61b523f4c3e713210fb62e0882e86df0fb41b746f787f61bda3c3c3b529bd1b7601188f68b7b136c771450783ea524a057d1fd244e47d491480af239110fe21f928488ef00740068476896f0b14234443fa2f246bc93c80a523b50d962f18cb286af141c16e432b8b5e2572079d20b23e2455c3f490ee808711a42a98452805b1ae493c401d80861954195801d0f8a4bc4021800501ba010c00e87c525e2053caf780f3157e153cb0a401d805a0ddc00e4315850a4172016c04301ba00b4195428993fe182a016c3650cce10fc5228787003a010cb9097a1018a0dc4b5485ed14ba51144a686dd288e00b42e8804706a216ec45e86b3096e224a016c43f0cfa1e1c333801d018a10fc1b885ed0086297416e834b069a5114a0b82ab288e0b7c522891b005a182c2de82892cd20c541ab92790d123bbc8c54315820e19fc1ab90c910ce1fdc2b4831526410d5e52c801c85131e1c333801d018a10fc021837114ba23d416e834b069a1a4c3d4894d04aa5e8403c83ed06be041c33f846b273e533c0ae84fb14520d5c2448503051212748f9921f2fae4862144cd7d087e0a240214357914222644118871263a5322144d3d5119a2324415885f05120d5a416c2d710020af23c3c04301ba1e1a400c2d707360b723c3c36512e6010a3b7c01b27491d6642a85128e470f6c400471987960af237ec5e90bd614a4293880b0a2e12d449746fb828a083236ec043055a505a327ce7d29324c7a31cc023116918c619783aa8a8b5d144204507878655f423445019016144a259d3a506c6)))) (q (q (ReplayFast.packedGroup 6 0x260205bc0b7270527d64fa9364923b247428b4631a5ce18c253bc42b224129d680a884b20ad29ce8a7914705c2456a167c619059d18c631885ba94cb299410b8b9294df1ba45c04a6b840a052c4a3486184222182530cb6116e21ba45308b2e94cb27046004a63a7aa232445d8d111a324e3461d4a6196da3e5c5b84a5ba90a1052493ca5b124e3fd413f90048143477405090a89497008425a8500949333bc5ef8d1710b634624e0c21b1381291661a8307184d28b607480f116cd26ee6758c3519b60bd4672494196d22d145b08b7316e253d459749178ba6299a1f8d061216e043c90f41858caa063a05ac2bd07e202d40c241399e5e04e40b5473d8bfa1cf2177c75305dd12be48b917e827704ec25747f78fee25023edc5c710e11ade3da86b68ec318843b0438d87d20e321e0c3c10fb525be1ba80468dfb08e44dd465f801a007451644b3896610822d6c5ad0df905fe0bf865e924717344b741fb87d607ea481c56d1245146e2f5851a8e7b1efc48142ef8b7e0bba2b4c569231505deae081770e792906070973e8fbf51fc3ef4177893605da1c9c3930ae528e60cc82ff111520ae10c882a946313248074a2986162e0a423d75f09320f12243d2c5108e121a240d2e51d2e120250ccbab09162e6a50bca17006e00f48414a17a18e00e483b40d381a637424ffd7ed25ca25c24e9c461031f063c4e6c29b008d25969338ea1235d22ce4a3848490af480c35c915a805b00b48c542c78056251c4e942538706011a0c7d71f031d02260198088831f063c6c2934d0bd61c9cbe7418f92ca0e0cb31818f2a6e172c30285e90bd6279c12982c7116625949d783c307b20dd4a9c89450dd2273448889070ffa215c42f94a32a622e645bb8b472e222e0a4fcd0c11dde43ba4f8c29106f922ce2e595372fb20bfa0c7c965070619644b282970b9618142d485eb1b0a27c49bf855f11660dd40c78559076d22ce2e586050cb225944f885eb13ce5dcca9b829105fe0aa430285870a9e4e0c45949f1acc627c42e586050bd636144b28dc1275e0dd4a9c894513e71ba47cb49f18b9618142f597730bd254dc32196d693cf00244f38429085e38fa4b2c9650c19279e0048f7f1c85063e9d79539128a1ba4a4d8173139a244448387fd10ae063cb7796f693a3405c5cc42fda7fa0bf2211d7af01fe040c21142fd85fa5fb42ce96d8939b3c0c4fb9606939704540898fc882c3074c0b0493b852e18322fac5f5127526fe141827f1ff51d9e3ae87671165264e83584c920c5264617e8e96931f12f4239498782da14924c2c035007e3f4a4bec1752d3d25de0e6825a92e3533c9818ef28903120423f810104ed0c36baf94c301a60c34bac42fda7fa5fb439f97a905f9259e0ff81f703bd15f62be92e292cb1c9c4b1c9572ee5121e74b82732e4601b424348df8cc6237a4a3c0fd128d07568c884c9232d07360ea81cd041925861bd85288ec31d843568aea92bf45d48d5828120850a6614c838686e30fdc1fe927682f705ec1b8479f901606dc015851700de08322a3c7910a8d0c1601186310752229c18245478f321e7c0b64147828e151a4aec03b21051d064b2956e872718b41d283930e812556a998d10902320443bc4951926208341b180fd005517d62fa8113022a3f1a4a1c7b90dba1a4a49dd08f23f6044480c493980123c742178e38925f4c5431f491b8c7e4ca449c4917922e29dc7fa4917885210bc7fb46f38de611a21cfcac5073d24065dc8363084a00640db48fb91f6132482d8429209d23ee46b9060916b10a47ef4181830222d247bd4c3010e0652477c6170715235e2149052918b18643ff48b79fce133c8354545803a00342a2427b843209ea45ac1012b4d21ce01d8eb283971864759416182c2072c498802a90c3084c59e482b8436085459548138ab24b3a3acc9eb0b7624743ac47ff8b8656c498e47c38b9e4f123e0c67112751e8e9309247099249623cac0df00ad1e362e795588ed7185c33a46fbaf4606ba379c4490acd04e60828138832b0654603440d9f8a103481146cda90a20ba361c485020250fa345c8090b7509a62f682688cfb173c1be430583fe0c12333c19f14c1195e0b489e68c572554a1f4627892a1a2a303c5cf2e4912be27684ae8bab231423f42b1999e126c5ae41ad87560eb415881ac8a9716bc4a8454998ba36ec1da8d90808710140214327899e463a126c3c3116d075e80e8d9a83a30c9c3038b1080c7075c0e8820c808f011c2318047012e037448b8381122e1c9c0238097003a5cac12680628a8700743064537816e152a297c01d11de59f20a0c1410df5139eb3292ef2d29114e1ea82dc828715240a143cb8d36183218dc6270c561a6c18d43978cb20b5c16e83cb2af90e363de8a8086af253c1de957c865721cc22942878a7a12fa126c1990f2a59f2110c2e10441052609e8148843b010410e41c583ee121a0dec2872a1d06463c08ca882634ff49ce884681e7169c2cf832a812b169c2cf860880d70f3416e406380d64322023c9170e4e245c1c080f30262011c1a8834d067a0b740cc81bd11da05741ab404781e6245c1c0813111da011c022834b069e0b740cc8094808f03cc0ae882b00c6131c4768917070203cc1c6815d026211cc0c880972a4619f438a81c5008e0944a7389cb0c11071623984c702de) (q (ReplayFast.packedGroup 6 0x1f568fb86f7234a1a2c8b4827f0faa1ae491947d5a20e273437b91a50d1645a413f923b205e045422a92370f7a427c23292410c2e0c723dec9a70fc22084542475d808a578237bc6f72466173c1ff923e8def1bdc385c293008d1bde817842f24750b0e00882c28dc710bc91942c385864faa370c5d1052e17ac72b468ba4760a5c32e902f085e48cc2169235247e1c9c9fc4679852a25bc139465d852a011a322c52f2d29164e3de87b92cc9154639883b5160d14ee2e6871d09d60fcc1db44a1814658e4a4c948c8907229cbba4443a70a5a9221ec79108790fce3b4875f107a1a2a1d8d40d131d075e7f281d705023dea1ccc0390fda58fa1c6d56d293220da1a2c771122d0c263dc85cd0eba191434785930d150c162e685731232299a179d4e92fbd0bb6493828b085e10a425789751b090a2e4c091a08253067ca02411d823a175c145899e823b53a408e83e12b22066433c8461052e10942ad8d84823b0d242eb833905860c12084c29329d101fe5e081090252311403f8c4b0f5e00745a282f3023a31241768c2701025a7452442ed823a180c624411d82520bcc00e8b45188a01fc625811d18821ebc10c858505da2332132c0811211079e0b981ea823b30ec0948c45130600745a283f30252311403f8c4b0f5e08642c288c911760204b7e8909186e079c382807f189604a4622884d08223874a78849f04ca4fd4621407f8252311410c807f0e92298c6138983010e042400e8b45187629b462483b10f66213418496cf2d4a51b4a4f841118821b843c186e50dc6233446488cf03da079c70e838d100e2204485885f11761f9c08e849f188630e421b870b060e14ec41885c50dee0e62084ca63184e04a462289830432311cb7988cd0ff2514c61b8c3b02120dec62441098252311410c8a63184e260cb7988cd0ff2514c61b834508221c14184810918810c260948c4504320c249f243f386fe309a184c12905e7260c62242ed8ff205d4a804197986a309c522830913a904a60948a63184d04a60948c410ab230fc5368c49032e2d1410b86e7010250f43fa87fd11622444a9f974d0942312c2a88c42832f29b46248559187e04a4620801d188e1ec4be48911117254fc250854f188504a60948c490a3a163461d4129987616340cb81291876311c176837f184e0c24a8d8c3485db311c5a28d2d13120de461b4129803a2d1404187c50a3230fc094807f0d2630ec11383f308c258441a6834b2086089683084cf1fc5065e0cb8129987629ec61e807f044a311c24c8b4501f2120c22e8128844b163428c8c3f003a2d1404182170aba312c11286e91455089635e87ab2dc205cc5154197832e08945a28083042e30ec1768c472f6630d4074811d0fca1fe4a518a2a85db2d144c48a2a844b00746238663186a546c61d4197844a2d1400e8c47107e23c44858c3b003a065c62342258106085c61d82ed186e2624a518c470ff65ecc3f393c9186901fe0cc807f044a311c00e866f168a30f45e08083042e4e2c3f287f9294630dc176c3731875089661d807f033229b4624865d107e23c448581978f623c0c515407f94da31240cc87a50f2619744d889ad00fe260c53d8c45187a19bc33d8c47186a12643d883e7168a0894b4585590aba297c2a78c3f1896310c35e872f25aa0bb437286e90dc618d431b8c37102a060c3ea899d032e29fc488890710d620e4a1a955b088603b41794a7f94da31244c18c450ab230fc2ae843b189529ee246848b13a929b61c08c3a94c70dfc61d4a4986ee30da4c1ca7b092e260a515c373186d27566238983803a2d124aac7b30f5e351a44dc047024d1df6023812a8ecb0e049bf8bf48d4f0d2c00e86a70c191d8e26786b88e7b482c35c916287971ee4bd0877885ef27349a6407185ee01c2161c2c30c4a0a5cba38011265e0f2c2eb83390ce2008c39e86910c165f644cb86432a8a0e1a1e5c2c3052e5d1c008932f0bae0fbc96d873b1a560f2a3b0c68900591aa6a518639a9f65bda285c76109f10ec65e08c45186e3124041952686db0db413a427b8f6609ea1cfc4250842146412d41919856064465e4237ad72482203dc38300f60a441a7837506960dfc11b42b58f22226a11bd71f046e5c7c35442378046049c06d80d129da0534112855d28a208dcbc082b4819f1ecc06742b58cae078661d8bdf1a1a0844524416585720ad4316966082bf057c0b2863880f70e0c0f08127052e01ec1bf8375073e1df4354439f852e0dd43be937f0aba036c2ac8c3b17be34341088a6d1491033e3da8d4280f70dfc1c1971f003a1d8c09380cf08c6316c2b0971f06ea01ec3b297730a1629fa067d71f019e036c6be83b3052e09f400e8463073e24d4b65934d1456344c26385532942298c4d4802c873f036c05f85290aa626fc68987b512aa30ea067d71f052e09f49a59451044a53b4a5e80db07be0e2419b80d1003a0afc11b839f076227544c1855908c627d40678d150916342a067c4af019e09045ef8c3b1a1a20640aa92e1271e44aa53fc4731a1929ee24a8c468d53344c00e86a9092a3452381c4e908d11aa600e8cef17be345ca34827b1a2517ce79a83a88a17142c2f986a90e0526fe00e8d148c73077431c81cc8f371e4c3cd877883ab07548bc4981937e3bd2101c5c3285a489205cc4212ed217cc05c82030c5a) (ReplayFast.packedGroup 6 0x10e506804282c3012c0b0414383e6050a383c7af12051bfe3338b1885f316a417c46fb8bd61bea37cc023102106b601181ac8a67125c10d948329661cbc299466783161a4a312c21104262cda311c4ed1e5d17de4e6812682ff189411c85cb0ca6062c347957502fe0a8c2f6873b07c2291a20bc5eb0316105a259c37f008d10d6019803d1fc50f7e1e284972f110e7e16e871905ad0cfea7485f72a1d016602c9136851b1744146405980b20e7c88f4059a27e44dc4e68feb0b9e016439386050bd610b4894432584fa011a02cc9cd1fd6016421a911e80b327347f590fb07be41ec087802f00b2450433f84b3219a0a144d796c71032208440e812d0fc2211418982df07161b4400180c70b321844874809b057a0ae41c48801064a0cfa259c9cd1fd643ec1ef907b021e00bc02c9141096617ac2ed80c508aa137c1fa912f2f8a11ac27bd73b035d12ce4e68feb225210b489b43df88c612cc86685d100b245041ef912f21f627347f5867f223e0a5c2e0931f26ae238487492e110f610acaad91292b1611acbf690da896727347f590fb050a01644d780330486207447191410cfe0f7c98f912e87bf0f7c22c911e886b10bc89b4059a1f6016413e89cd1fd60a0c86d84298bda105e50e815880b3016483d846507be447a02cc655017e007402c90fb226e044c5a743dfa26e0e7e21789cd1fd50bee74082b883c31474be041dd8cde1e9a0c5c46700b3056423086030bf6172c00e800d00b213b40c587a10f3a2fd4292833b2c220d4c4f385030d6616ec31184f70abe0e7a0c5c18b0c06056402c84ed0a4a0774347860302b20164276814d0bf6007400682fb17ea4dfc1ef865506ea07821efc1590c0601642af8bf483bb16bc32a877700b205640ee86030d1e1a442fd85cb003a0034b1a89c502da297a17cc6f90e55088674484cb1e41016614b8461003a0164b08805680b3062c22d868f0d220074006805925ae13dc0ff82050dfe251a02cc6510caa0a5c23085fb003a01642af82210d1e062c348855f0ab219443238655052e056430185fb0b960074006873706fe0f7c4e2898684430fa41f5800901520f7c03f8221085210bc17c8e392cae3c5a17cc11316c9088674d81bf1e8901660c586510caa0a5c0ac84610c061a3c348827d003a0be402c841701de55d4054828f1d923c741108efe882f00740ac86910d1e17ec30182970caa19440c582f90032191c2e5800d10aa149c29486f90e0e158c4e184b306e30dfc11442f984fa003417c898d00550be623086330a52154c2b1828f142e135c1b884c7274a215c03f82f907661cdcb0889e685f3131c04d82f91a8e35045b98d3b0682571c466810f110210dc35c930f1ff50be634a82f91a6e34e458387832d010be60cf872f160e34fc5138b6d1a3a1eac109875b12b6199c17c891f026a043c4409409086a10dc04784170f9d1c1e405891c8dfb08ccaca46bf9e5e536228bcc61209a2d1a103c20704a60e0c23186bf041207e41f783e90256042c49c4207a3fe017c10387a504121e840ed84ed0a4a096c22e8ee10a2d1b0613e80470d811afe3d287970e0d199e6a086671a6d06960d294d28d570384bca43098ba60c243b3464989de5ef230fd76f0b9a1a94420457981ee1df2202c0e10809151e211950e86db1e643c886bf06d9142e34b95b688bf02fc16e443380461b4c21943458da624547da40cba64220843f0881910f600e430b80a3088a50c4065852b270105660ac82c3053617ec347845b08c21becbb9415985860a6c02f86910d1e172c00e800d0316191c42a86f902b20d1222bc42d2049111e1e88386868b151c28742c3803a025c23082c32ee50a8e34885cb003a00342bc88090546182a164c655237d0b0e02f85eb0b96182c38a86910d1e0074006869b0c3e17e43568159834e115c0ac41a78bd61bec50f875882b305641a7805f2ee617ac348868f0b96007400681a70dfa215441e86ab05860bcc21189ff0fba271432a939c85875b2cbb9950d12e209e449987d5058610bc4c986b8858720cc93f922f208e4a1c853823f026e016c2e388190daa04b49389389071255f20d3d6cb00be4d34bb985eb0d221a3c00e800d0cfe0bf43f2827912661f5452682e1034e0c4c5af88430c92206c41e883b208e1f6c94341a7a69a580c08a904710762064970845f14e9056602f934d2ee61a4434782c32d96069c17e87e504f224cc3ea8159022a411c7f386b92db6131c835871f0689069ebb9934d0586017c2f586910d1e172c00e800d0dfa069cb01950d0592108c44b87dc85870a5c285844706920b0a285c2970bd6172c305805f0d221a3c00e800d05fa1c7c38a869b10ce187c2fc850b10aa11cc1c0836482b3017c348868f003a4d342e597730bd608f4bc681a7149a1f9413c893305c205623f2c5cb052226420acc67f02b1069e37e88550eda20f43558473034e2da23ead6cb269a49e441d881925c219fc3ea96032a1a479c170884b08be4a823eac83b103a0df64228316851b0a341be47bd852219f237bc5eb0dc71734ad046c7837e01fa345c697026a1fbc475900f02b61b1c3d58186867f2734817923b0dc60cfc968923e867f48ec3ea84c70d1640bcaa99233067e48fc772842924691a2e91d86e30dee469434591690502441c91d8455246e118c84f81110f79))) (q (ReplayFast.packedGroup 6 0x182c05787bf0dc20ce41a88235134616bc2f5860b0e2a1efc02f845509be230c0d3404d80aa0a5c2e885eb0c160ddc9628381015e1b841a48351069e4444026807682f717ac9d281af0032006c37a82f9065501de00e91fd05e60d92026c04d00aa0a5c2e885eb0c1602bc3df86e101560d441a784f900ee4bc41664077809a015414b85d10bd6182c1bb92c5015e1b8400e80ab069247f416c9339201101361a7834906a201543709111052e17442f5860b06ee4b1405787bf070200740558339046a01349ab935501aa47f403b92f1267218c41d093a506ca017c00d85530ab206dc1148950829f1a649b740af80aa17ac2e882970c1101de070826280ab0a5c03b966700ee0a5c2e8805526aa03749ab80ab06920ce41a8834f0c1a5c3c146872705fe042c05784c70bb656b203bc2970ba201549aa80d5009a19741a48339046a01dc39387bb0c164f1442085e902f61cb41c38727292607dc2d6407780aa0a5c2e8935501564d5c19c83492f420eac4a183510cba0ea406e80e100ee111453c40e78586428a05bd03b20d61d4c8344093832a05542a44077a07640b48359069054e405202ac14f0ba20a5c32e83490672176c2b08563012607cc0fe80b729260a941a481f30cba02dca49801d03fe07f402a85d1052e08d41bb88130e4e1c5453c844f0362219c0738076816f08040ff81fd00aa174414b82350cfa1834304970f00ee1a6c0d880b687530e04bb388f481270d240a785db0ac60d4405585610126174414b865d005e0ce42a9855907ea137c283860d0c125c3c1c0855b07520aa4093810b1371156e9c1805f0d35113e47b844e8a0f024c05583510ba20ce411a88c311ea00741a4865d14f21a4c3c7964b088a113e1ef905c829f174414b865d015608d42ad84bd0f7621040a782970ba20ce41a4865d0ab612f430585e9278a175c29382db070e141cb6b42f9889e0be42dd45d78cba5dca1d6c1710759156e32e893b097b1c9cbb943118ea64a1a10fc21f03bd0b2636589131e050b0e85e875321750a961448386852b357c65e83071731065e2e281330d320c4208ec12f005502ae055811d052a156a08ec461052e02ac2eb8d31023a0a940558349023a4eec164802f032e0b0c7e281bf20310b0e2eb80ab1a620d24804969505864f3c9bf94930dc217a40fa96d6832f175c0558d31023a0b0c3708d85032e5c2cb4a40ab849202ac0c244838e4e0562222c483010a0f12164c2c9003a11840c2829705cd0b261648467052e226a164c461030a118414b8079023a0a9667389571b0908be0df8f0e815746fc16489d2805f02ac0178159052e011c117815912c508be4e98092805f0d3c017913d015702ac3708727139a0a5c017834f045d08ce393893a845f18341178233085a3fa41648fdc8467449c1649116845f44d4164911a81571b844e6834f07ed00be1a8834f00b216fc0178753045e02ac20382a50c7e239447586c50e0a0a5c2e8860b046617ac00e809707ef0fdc2178a7687ef22d47f142a58cfe0d3c0558407052e1744119c60d0c121c9c4e685eb224902ae0558455069e08cc4e68fdd0dc2445c216911a84bf4e744a7829f137908ce1a7911d08aa02aa117c0ab054a0d441a78059005e1d4c2df83390b321a64838864111ce21dc117939108aa43f2117c351069e016419c8699098e08bc2ed90fc845f131c1a8834f00b20ce434c869722061a5405591052b0a097c281801b21fe39fc11940ab854a0d441a78059005e1d4c2df8339015608bc2cc86950d321a5c3209071220243f488188e111ce028c01d887b10ee1114482852b098e12f488285030cba1d9a119c42b1fb108be1a78233045e44ac21789cd1fc108be11983f7069e0d4402c802f0ea616fc30b963911ca238c47586c50e0a08ba119c34f06a201640178753054a02ac2df90752232446c55392e908da239c88b87e11d6239547ee422f86720d3c14b85d10c164f142ee88d9045e08cc86742c1852e529a055c351069e0164017875301561a64160861700b216fc2ed84c71fda1b22160c351069e016401780ab0d321d4c2df90f1058223f4471863f0d0644aa055c2a506a20d3c02c802f0ea616fc19c90712202185c051864111ce1f84875825901550b06add86c8854b118c22e8351069e0164017875306720a5c2e882a50582440487e90df21d658e447092e11096562c16f90cf0cf23a5c3b3cfd9085643fa160c7530b7e08cc34c82a721ca438c1fd86172c724c8c47285dd11d61fac36242a78ea616fc30c883711c20946970812d04a10a9614b935884a31a6415340ab8cba3f62017c02f06920d3c055845d221902ae1a78349005e0d4402c85bf0c2e1d9c1248251058243b487080ab221e1a0c31e88e125c221ec152955b05c211b4868899122151d9e017804d052e4d72017c65d06920d3c7ed802f22120d3c1a4875b885e443a017c351069e01641a48fdb20e600bc876810f0eb61154886475b8b7e193c341910e891f123cb524435886a431c0188ffa8df317fc1f986f88dfb16fc32744838492530a167c5c3059d050e1008142834b1ccc0d243fd87fa1bf211cc23909051d662e0931e8b6f004c52542f98b6e0be2273c52f09cd146e2e7851a8e771f14978467980d219e239bc9c114c91cae10a886083a7012c07181d3040e252a38cc5a91201) (q (ReplayFast.packedGroup 6 0xde46a5898917e510661ba8d4a841318cc104416f803a273403d860c81ef03dc28383811aaa34341c1804701ba4d0a07cc04d02dd03de20c80f72a360dfc00e8d6b0f62088c023951d1ade11bc07c8d6926fe51441b983bb1ac2352c6a785710cc25a22237d51b0c6633841e680dd05a503e600e8d6b08de03e46b040f78e0a106400e8d551b6e03dc3d8854306ea35ec78196431222095446894e91b52123c6da898b1a19141e6dc951b1ad90c263b9802306110ade2e1884e84db09b415b41b383662862256cd1717be34544c48cee83bb18e4a9540098012077222fc00914d10c26004830887e700241f9444f801214ea151c00905450c16004830480f7002403d415f8012057a222c009122d04e60048138872700241c940b5801202d20b0c00902c110760048976839b00240e643fd80121e7a1f7c0090e310fae004862a828300240a040638012018a18dc00906350486004812082db00240b643e980121db21f2c009138d0f1600485ee86c700241b143ad801224c21d5c0090e250ea6004883c87430024404439980121e9a1b2c0090e210d76004864c86b700242b9420d801208321a8c0090f721ce44044343803a180c3df97d125e20d0c058832b0e4e011c38f889106a22cdc5a380870aba15645cc8b8d02aa02dc1a58fe686a312340428d53060e40921a1c603008e0d44be8860306b6325c042834286b70d44301835b1796020c1a1435b860e02148104351803a180c5a98047166e021c1a1c72720b90ce6023977286572d4c2468cb0816302c424b91b486431eec1db431d8ace117429b42f986321ad40a6820085d7011c353896885a7013416e42c9842a587c9a881c68587085ca0142b7afc21fda152c0090d3508c6374822f25e627da117c2112de103e607c877c8413232c40188c910be08240e3422182ea1fa2104ce8528f9081e00485fb0316007400687b90e221be2016c77109d6116c27984c708ce156436b85f702b21734306827d057e5f3cbaa865b0bd6092423f8ba100590806026835c83f319bca8786c2805f0804889802f2186443c0fc8209221a185c3858fdb063a43b20fcd0d121da00bc861827f040e44240fc910f0402444c01790c308b226a488641f9a0e607e401790c30402444c11096c721d908861009113221e00bc86185c3007222a48868209840e115488442078eb607e2100d10f08c244244e682008407591c5b74201885e3f6a0fcc9cd1fb5047634c811d064506ce24681b283bf19bc37d885c834f19bc3e292f10cce4b1c37f845b0f7617520d1c697099a04d4729412b87ce237a076c08316ad02a606087ca80bf1894a4d8bc2801302a400484e900bd02a602f812b01521c9c29440a9803a03b43d287970e5a02a44d0412b8012554c2e7804d01da08240fc83ef07d24b3c0958e6f0022222c02f8727057e274c74040ed809a017c0768f2d001256943248011069a398c0d3800907d607e410083ef0c76566c11740ef89d21492076ceb5034e3a242e3803d01de1b044d98819103e209445188eb01da3c34ab88f210d2e04d4266841d0a1612ac97e87ab0d16026413340ed9d6a069c74486c11366207c4758821270e2064451812d104a03bc02f95cd1c72016c2e3803d1c4e04cc34c964903be3c84266841d07fa12b4ab093070a164bf43d581a30d16084416480ed1d41077e077805f2b9a38e402d8eb5034e3a2436089b3103200242e785c7007a0fac1f784d92f7a4b3c731800f0daa558c78c8f172afa0fe41188ef6834f0024968805e832f061416b40a981de09541f783e90c8a062c4454009844200240548197034e02fc1038320834f013416e82a5031d065e0548197009a0b4a0cbc0bf034d02a616189cd133100260cb822100120fac0fc820107de3c3c77b957d1e3202a4a3d9565056e3ca473186110b82080c0ef822f845e01fa101c3eb07d20d3c3608eb507322a0c10140a98152081c1a782d9830a0b72054c04d030a117c0544197809a065c14e822101de07e410083ef07d202a405f81df05a601fc175822e832f065c14e822100120fa4103804d0d820b4c17c8eb51cc63ca415285c90da2345424c8f1c832f0a7411086330656081c16c819706b60d0c17c8f0f1e5a0a9c78641978c66088414e832b040e0b640a686c105f2002475a81971cc50cae319829d044207e4100804d05aa02a405f81df00fe0be4117c22f1d110be607783ef07d20bae1708cdc84430d2c110804d05d6061417580a9017e0fac1f782d72afa5ccc05442eb815202fcae882c381de09543d2879707de0fa43228667111508861a58e890012013475a96db1dde3cb426382211dd2017a0cbc5c90076090c410881d11c61f8440c92e10da2065c17542a58316572c0ac41a7840e0134054419784264c6cb16939505d620dc3d6811b2a6a1e2a0cad09b022248720bdc29d05b102e60878115216902be1f286e921a502ae02e85e505063b52049c68b095501de22a903480ab133c0cb404d809a0d2405780ab052e174402a85eb0c1610cc38a87bf07020074370865d005e0ce41a8834f046a01dc04985630ab2113c1f58171075a219c3188577139221442a280b8812717442f5860b0866007411a8195274a05ec007846926ba4d5c07086310a920f1404997490d1106562e88c6d0c15013602680778bb60a5c2e880550bd6) (ReplayFast.packedGroup 6 0x5a42047c007052e0a6c2ff8603031617ec00e800d0a6e1f1439d85890116199c06297a10cd621042a7855f0aba023c0568195274a1084281836307de3c2c359839d87460e7416a41958c060a6c00385070a6d0446238832f2ee902b623480bb06c63612004c66f089202b4281885c800f00240ca92d1053617fc13e867f08c613a422a83f5259e003c9d2853b000e044408a810f2d4e23bc85741118a8a044490a876b22b5151684a876b20f9001e2a286170a92001c7e282a11fe115267e782a11ff5001e08980071f8515167e690550226407a29dc29b1f8209f433f853b0a92185c2a28ff705423f2a2a4c29b0c06152480f4545932a3f0c4bc8ffa8a770a6c7e0860304fa19fc2a4853a8717185c1c590810dfa460a29dc53b22b2424c90685c30c9d14ee29d842d242914ee30b842d212e0a848ad43058bfe180c00e800d060a1ee47714195a5a20a6c301818b08c615140ca855b0a761364294852509c2140c51a455b89d214a405c84e1204d06560ca90f88a9313842944545a5a2180c0c584e9052e14a42ae84e124560b3c8b0453b86fe062c00e853b244613a42668b8c8a77180c0cac4e12f1d02e605c81948a6f180c294420b841658f2286c1350d2e59ac255400983161cecbd084e90011142e4a793bd0c5e20b435945079b0a13863e2808a894313b435f445793c64aba1e2c4592ee50d9e82b8759208d0b3e30183b70d420074006808f060a1f1416786030a5243da167c603003a00341db86a1011e0c143e282cf05365b4c9a642cf807a09f411f8603076e1a8400e800d011e0c143e2818b0cfe0b3c2949226859f170c40e88e3263e11542949216811f180c1db86a30d2a173477195f303160a5c13e801d0f260434337867108ae0dd414d834d06a65b4c1bf852509f612841b38a331b0a0f1400c84a9059e20ec27088192432023c87942cfa41247c490285c3059e209c8e283892ee9138641d842f1032408c7eb808f9146023a254ca3722b512861db86a32b6a1734af9864905ba157c6938941105217d222bc66f0c0604342e68ee31af2484490d829b08ad123e2e697d888df1c7438d82bf031a113a22dc285050642fa095c01d001a2102034c069025502be03480ae888b01a4a6e444180d21b2a20cc069101d07c603481f0875301a43eb438d80d2236a1b3c367145e455a1b3c041007a43ba103c79b087a081a101c203092e126469e435d937243da1aac06729f10c264f98b2e854f546c5ef42878b9a0ea42dd423596e6020c5f7421f99fa35045b98d4717de2554b60406980d20a1c10f858b0c921a7210fc58b054e01a42e685eb0e3a181423e818b0cfe0a1c2da821f04690a9e153858e84e322fc2e697cf04e216ea153c58b050e0a9c02795a500d10a9e34e89cd08561a32143c2870d760d4c034428780d20d542d584e10bbe0a1c15385b50b821a9401d85cd0b161c7477187490ebe1da43ba83a100460d9c2dd81bf071a1284332862f0b610a9e03485d306aa16ac15383091dc6136c2c543558bbe0a1c26584a9114a1f44443887527220d542da402d8ee200b40ac86910d1e1c7422243558a1a116a143c69d08aa0a1a153c71f00d10a1e34e85df0b6201a434f82872aae141a143c4f300d109c6310835c848b09f435c406980d2168c2ef824504e216ac143869d099e47fc35d428780d2118c2ef4271899209c2122c0690bbe0914138c4630d3909162d184410b6a16fc03485df04e2186c0208245081109c603485df0b4611042da834f0d764c2c122c86f10f63ab411ac45d0b6101a62d184410b6a09142d580bf0b16135c11a861b054e1a7413886bb027e14dc2d882870a06163c990881908561f34346846f0bee53e40348680854f115429b85b0846b168c22085b5048a16ac2c584d7046a09c42ed869c84e309142d5858b09ae16fc05f856d0ade101c98584cf0a1621bc43a853d05a21f3409688eb1bde19a428196492aaa163c29d8c0e846b08d42d184410b6a09142d5858b09ae16fc05f85710ada1aec09f835500a20d9c3a98aa70b62115429e82d1050e19a428182a70cca0b3412f88b32a1e19bc3cd8d750d3e106470b830b176d0916138869d048a11542d8424584e21a742b88e7111121f4412284c7091e176c30d4271807609c229dc77f08de4bb229bc571091f39c4749888c88df15c42b78d488883118434e85370d7615c42b6845b0a76028c220888d0fc6168c2e2846f099200ec2c585ab0d3e123c72f868d03721d7229dc4670bbd116e22d85b08a6f118422d84670b46142e2ef85b10d3a1714267846e8a0f1a34247c0a30a1a4bec12c446f8a1a2214b1d446d83160a8a20cc24911350de665b83071ab1087e75692d90eb1057e142824281ef0f3c0af821e800f170c341811502263f347e5861708da18f447088e910f6208c0038242804b187401282df01ed064e0418217119a233c3fc87e7032607b416140859aaa0e04042421b831e0b72045c10d0ccd02160428d5504364dfa042cd6d17e603dc5bc8083011635842468d69010a549c20c8c9a8117022c2378d6b1aaa0de40428c9a84370f3467040859ada35a407b8b79109a10441258d4b010a086c3d98bf30a524be4a788d6688df022c6b480f716f235b46aa87c70496352c978896102b1022e2378d6b0116069a237cd552ea60de66b680f716f2))))) (q (q (q (ReplayFast.packedGroup 6 0xec23597c508aa461a01dc1ff0c06022c3d48043098e17fc2fd8007031619fc13e829701aa154c23480a500f222bc8429179272200ec7598879039618444249151062602f416f82fa80f3131c00e800d0cfe087435c85c324f2429c7b4911d00f2044c15086d11032208434385990c22476c09687e1113e06ec2dd8f350006031c27f846b013a48bc24e919f25fa05cc19140d5852e07fc0c58043000e09f4263867f08ba02940fe80d524f226a493840d583fa45e2052d1950d724a12046d0cb099e465a03cd0a7244a45e2021c2970c0607fc08685ff0bf6001c0c5801d0cfe09f4062804300f239bc05292d703be0234080830516b227d43b096cb126a5e34121881d11c60d9c98f842f24e1029622e8079808607fc301808b0f8e1ee414b84e10bfe001c0c5801d00f22274b00840f261e0a4c23494e908721124225856707920ae46898d0d1a2210fc68c84cb0a6501e60ff860301161f1c00e8b8d008607fc301808b0f8e1ee414b84e1021a17fc003818b003a01e423492d7081e029203cc73704fa1134224844b00f2059414994e90ace0f2468b8d1303c62dca03cc0fd00f2035207ed2af231603f485941659fa23ff483480fd8b8639442b340d5885e035422a8567126a429c0dc89aa81ab11548bc40a5800e180c0ff810d0316031402180a501aa0a5c7e0846b01161f1c3dc84e10bfe17ec00e867f04fa081407e859b0206144c0b28611041a082c15a9085232a5f148c342b58cea42ec2c892a682cb00342dd84b90ace0f245b240d5890a081428a40a5808607fc301808b0f720a5c27085ff0bf6001c0c581df089a11242258547014a1154bb940a584fa109ca67800f00364b3c25f96cb126a24cc15a84730ace029452695f3069a0f240b24043859e07fc13e80070c0604342fd804308420a5c0028a530316115c2e1867f01aa3f04121881d11c64c7c22a8144859f17ec0218421000e2734bb942b5a26649e495484cb0d71035600389cd2f7d010e0ff860301161f1c3dc818b018a0a5c270810d0bfe17ec003801d001a09f4b9d8305008639bc15a85bb0ec20a3c07080d501be08a4a7397bb0a820d8a15ac4b1056a0a3c3b042b581c2159a021c0c52e76007415a85af09621ac433982cf00860b3498782d72c022982167c01d000a580453082dd07b2159a15ac01d001a19fc2dd8611041a0a3c16b80f3277a00149678fc12c02082c007842d084a4a3c1c589e2855f0074006973b0a021134046420da55e462c15090b284173f447fe82a120d107fe14b81ff000e062c913867f04fa457c10590990542185c22a92168417489c8af85c321ee19fc22c820b242d07fe00390f70316489c14b920722be1724003867f04fa58f435c881d098e56b44718e87059d07f635c9187232a17c48654195925a1ae4938928511de411a0a2d2a103be1bec002928f085a415a058c01d001a0b1a046c50f011a144a056c00705ee023e27a878c811b07f40fa82051c620d8a003c18b000e0a5c04784eb13ea135c27684c70cfe02c404690c522ee45f48bd8697026a051427d84ab114a238c056931f22e502b6056867f000e0a5c058829b011a3fd48ba811504fa023c27690c509ae45dc09a84c709d645f434b814509f612ac455884906260b7c45288e3031645ec2fd97a1018a27d42ff931b08ba06548a64145815a180c04587c50a4d0236058808f09da001c14d808d012700cc6e2408d8162180c056808b0f8a062c0038297011e13ac4fa84d709da131c13e867f0486206440e88a311c602349448059250604d429384fb0aea12aa046c6030536001c04784c709da135c27580ad01161f14058827d03160a5c4fa82431032228c0a2881d108a17ec04684110bfe19fc049911b022a0c5a049c27d0486207442288191146207c0499277250204544d4831324de0b7c14891ad05c247649de957d065e0ad2049c697026a024a0a2cfdd208a143482540b1811e131c13e86b9016202b40c597a1018a023c27584d709da131c14b829b0bfe17ec33f8145085e40047e98fff007e4c2c75b88791ff21f8c22e81fe828b023c2b185fb011a5aec30180ad01161f143e3810d09d6135c2768007052e0a6c2ff801d001a5f7c2118103034208a40a241ff885e3ffc7e181cb0226031c7f7809b0a1502c62fd80ad0316001cbd080c5052e023c27589f509ae13b4263829b0bfe09f433f8435231a3adc8c281cb016211748a782df032b02f428540b18812117443c96a710920c4a046c603015a022c3e287c70316001c14b808f09d627d426b84ed098e0a6c13e808d003a19fc25786b901c602c421a9043223649dc121890d103a020c1be40e3a4fa49ac216904a811b022c3e2810d018a0232056c007053602b46c2408d811a149a056c08f0ac217ec0c58007011e02b414b829b0bfe180c0ca85270ac6007426b96bb015a19bc97887c7034213ac27684c704fa00341148857028a11e438180e30f2a344c1ba849714c1038eaa581ff04fa215c00e92f10f8e19bcbd0800d058e29ac07183310b7611dc16282af07be14120a2d2d7041a117422580570b760b1c0a282b4832b17ec0c58007011e02b406284eb09ae13b42638297003a4e942b1855300360064007827d001a215c1b8828f08420ff41c484fb0e7a06544ef8a232db628920cac42106c60e741fe40ad8e76) (q (ReplayFast.packedGroup 6 0x46fc00382e72052409c7f890191f8a0e9c9904021824a118c2e7976d0c1a181401080610bda17ac2f489cd00a653a418182ff04020dd41028967072601fc0828587049d0416b01847b23362dba030c463024a00142e78605139a00ec010837f00a60dd41008013002217ac0c682bf2eda0ae4445806100a60dd4009840b08aa130c23f840d06ba5b4c2ae855f046a250405c85f502421d4c1f8403b8492274c16e4021800a5db42e786050bda118c09282bf031a17ac2f489cd0042005c00688b3080e041496884e50a1e580c5b38b5f16de2dac33080f1233600ea082c0052eda173c30285ed08c6049415f818d0bd6008400688b3259e15649678563174201fc274847a80434b3c010801b02c608040a18145026204140a0856306fe1564114414593a625ca0a1c45508fd04c6136801702c60cb4100412588c617da090d19b091a347a080c5cf2eda50ec30240fd90a6138a07bd1631dde482a06dc04d2f29031e0ac97d0818317ac03ec6e3000a11f2021c5c310e1001e02183812ea6010c060807d26fe001c0638446800f001c0608c7f191e2f1c00e8b4f1926036ca8f8c9081b7010c03e87270b1901f60038c8f178e030463f8173003a2d3c646807d018e07ac64940c7800e323c32f8199024101f60038c8d191e2f1c0608c7f02e600745a78c910f6651ba003c65f000e01f4b33804281830dcc021407d80861484021801d070201f45f68b2f17d20dcc1258bda80fb010c3e3801d0702066403e8b711a7e0c1c0408373077633a467d8997018205cc2f6826905664f3c143946d0782255203ec043003a050c0218307010201f467283731292336203ec043070201f4060c0430f8e00744d08101279d01f602180470f8e0e04bf7804d2fb20a2a003c043000e01fcb858043000e01fc0608b6f018e0e046a1837300fa2fac67c87c901021ba40b996e31a79031e2b28d450702350c35a86bd1a52059c1b9807d079e2fac67c87c9040202040b98d3d06320772060c0db008e010c092967b01ed02ce2ac8d28800f02cc02183810cbe03f4063800717da2cbc5ee8be92e0e1ecc0608be10a622334464888111762fa45978bed05ce213412586d908222f6c5f294f11c3a538c24f972717cd03060a28130800f197c05980fd018e001c02187c70372030418392f128e218cc32889ba8183010c1c0814316e1001e32f80b301fa031c02180c1000e050e5b6830919c5001e06380c1060e010c1b980430702066414797e7000e5fac672874319b1001e2f6800704d10306021872b07022dc46838d21010203ac0ce83e3264e0302063c04307025ecc0d3970700861f1c9bf83492f66089c0a78b5f16c628b40ce855916be0f9c108804703322da41a58155088a031c0ba943f07d64e841b68e9716d601b40a18e1c829f084402197b3060e020466f8cdb01d60f8c0ce80c102e60dcc66c40fd81fa2faa0a2c411109903f60598b6f042634140ce804319ce0204a388d1f01d634141f180fd01830ea425240b3808e049c00e80c11a7a02fc021937f076600745f582111a0a06741f182230efa039405980fd82e603ee1b98cf881830074682819d0086226c05f951d1a8a0ed42dc40b1878e2562021c0b10e4e010c023801d0a5e02c433e8b7b2ee502c6021801d0a5e17b49a4816e80875a54b3280c101fa26843e281010b265e8406280fb14220664305828f0f76010c2e885cf2a1e06f4a3894e927fa040c972854700ea112405881a90acd02c622e8563021a4c0c2db84a700ae02c2086c18309da08a402b836f036207ea080c33f051d03f6b4a80fd067e030414780fd0b4e1674b329695142206643e281590bda0e8499c83e10c860e9450495c881fb4f3c07dd66501c65a52060d6652d2a0304071c4832fa10306b3296950182038c99840c1990659943e285930f520e1c1af8047009a0a2c1b487371a2e34645098b651a262f7c0f182650102110c0f68ffb2056527c34c92cb007a053c06084a281ab03541e540e7862a462a071c483003a5a5432385cb03324f3c15193c50bd2139c99c83e1040a0e9471040d58c9605fc9e287bb0e7d031e22d8fd304fe3f5205bc0e3085e235a059d4b7083102b648a83aa814b0de45c940678c2e0fec12182b70fa62062032c06500ce1072021c15d2d2a543c147403b88265a64218400781f60aea002c297014a010c003818b00760014301801d05360bdc1a5837506a61384103821f016e039c0878a60814b00ec002818b01170d2c16e4043811e001201dc005015a00ec301810d129a273401d8005000e062c13e8043098e13d41a7867f014a5b2c1a9834b0d720704188891a8087001402580e12b9e096c30184e1003a062c00697a1063900ee002801d000e062c13e803b015a010c03cc1db0d7d010e00e834f001a19fc26384f5032a02cc1e2816129b100ee987835529f201940e94005852e17ec0ff827d0316001c301810d008600ec03c8463000a031420584550115001606280051f82031c22b84df09ed031e20580c50cfe170c121881d11c64c7c22a814509be0aba045c01d001a4b5c0ef85b7128d01e601d8463000e432c8c5803b0086180c0ff84e10bfe17ec0c5801d0cfe22bc842803700f20a3c00282d701164ef444a9604811742148ca918709e6193c2df919680f3001c8659085006e07fc457818b232a) (ReplayFast.packedGroup 6 0x67c646821501d603b45e3857f1192232c45d880302525344af18c89093e0ecc1c080d90f66070c36e816c83871c0421e8c7f0d6a100a0b6cc8d0afe233444087b9020e0d6c3af8c8705ce14a404b8993086d03b607482150ef61ccc2968585190223341e088ad0d6a134a075c0e90ca21ee40cf821513b603ac05f80ed0b0a24f429188cd11921ca43c283b3115a22ec3bc85350d6a3224a7b84d5190a101c33785cd08d2112c0b640ed842a1decaf288d281d7067c10a892903861dec67a40e982aa2f1a053c56100d3322c03f8c93191a1ebc0cf821501d22d3c5e3801d191e01a424a96a311aa110463f8219190501a600e8c8f0e5e32343d7819f042a27644ee8007092a5a8c29c88d1014e320c10c820518fe31f4076806901e218d431b86eb0dda523a074c72f191a1ebc10f80e901d631f464292e50872125c49e421f991a041c3d78215000e125c2c288cf05ce505210ccc8d003a323c5e3820518fa198c10c837b01b1086610c80071df10876998943e841b264c8234017805609ac00b420b91f2128205dc0bb0be507e600281f8840f170c98d415f8066057a049c04101250816111857883ff131c1d8413984b604e20f3c5cd07e505ee224848081b3081c64880d91862081466b81ff195e32ec0f38cd302f604bc5ae417b8e6206741da941d27e6126c05f86330f020f340bd41e79976036461881ff195e081466b8a03140219fc3e3865503ce2fda0ffccbb040a082c64f812f16ba1444669865517aa1f1c66b87af03ce2854b4e81fe841751fc65d4205840a0834648820b043a15ec66982b1004d08763ef886c8417082c648420d992232ec06c8c310ac23324657820519a6082c5ae85831196200c32c819d17aa2fec05f804d08a5082eafd8cba8413121ca74420599761ee4648865303ce03645ea801d16ba30c410a82050afd079e00e8b5d09224bc466240d99922159466b8cbb01b22d741b98bd503ce329206cc3d301b20baa06dc0e101b5081e6678cbb2c163242102c8cd0ff2528c0ffc373194907f64e78bd283f7171c2e192b283d746ec8f4958b2545078e8d5826724c5077e1b2839e83bb2e8401340d38c5218b4152405380be034c65487871855005600a805180a2014c025834b05b10336066888a802b074c00380150022003c0a6837514fa0e0c03f80051a2e2f7c67781a91e064bcc11741d386fe001a0ddc1bb008200e485241bb92ba45d20d8c7532656091a0c9c9bf16c905d624b81932a810336003960f035205d4689800706ea1cdc67783091a2a126c06696f282eb546c0d882a7033206ec1ac8255003a05d468b41bbaa360664003825d19dd06c61c1800683531ec468a4175ac8634520b2cbc926a62f320adc79323c504d6104882e825f0e0400e96be81db00746468bc718fa323c10c862681973a5cb9184848153001c01340a38b9a00ea013c027243501be03a83be804f01bc4e6802701234b446c2406f826a009c02ec4d7275a16a4b5d956300de1072013c05d009a04d422a921522b6135c01380052f7a1c9c2309567031a425c90e80131692032a02ed0f3009a456c013827d240620ec410887701220592018c005069a008c2374027939a408409a8031098e0194907805d07f2009c076921f025e4b44bde8a0b21e6118484b8a1708aa456c90e88c7242a08b44bd88191042028c05482e2825f04d401884c700ca05d2076c71d00fa0c8443e83510c19009e09a80ed0062131c0328013004e04fc35790f30e4e0504ab39203099e487c30f844e81db00c426387270a4901962f585032ac6108400d93a90b421ab43dd896d075500c64e6803121e64b4409a87271b0a1eec9d64031826a1c9c01885eb0a061084293860d02c21cea018c04d139a40840188727026a361426c97bd0f86049c14580ec806306a409a89cd204200c403287ef009a056c09991f30d6208ec09781b103762f3c358823b051617b41b483370b760cd49d082b30e8106ee09a89cd09b236120d8c5eb0a065c942dd84c5035e11440ef41a9939a408401880650fde056c09991f3026a06a428184d7098106a64e685cf1b09019602681350352487c26d86a500ca176438e95a50c1a1b7c009807d06a221f20d4d15b103e273409a89b305161c9c3e181ab1b0904d60d48135243e13bc0324135835227340d8804d22b604d427890f3136609f414581b98e4e1f0a09ac6b5035213b409a90f2836306a4274882110ee06a426389cd2042480c01a85c5081106a690c8091243e01348ad85c7035243cc0d88819103e228c47581a2836306a4879804d22b6024490f89cd136609f414587270f8604d20d4c04d0122486490f92d12406132454741958b960ffa048c7210122480cad2807d028200542d485e7089d02462038065939a03046c24045808a0244276806482ff17acb5d4175939a361209ad219243e013490189cd026a480c2658856826b04d48108087140d05be2f5803a82cb4c2c90f4163a6660e0cbe741618b9600ea056c1590d1e02b20a8c0bd1d01053e44a93bc828b01044c24143807e00f4b4641418b4e167c01d40b7816e47aa098d383074104961d0803a815300dc0a880a882430b1400341059cca0802030c01b275100ee30580050c090086231802105a600ec32a802080770084231803b0c190086230812508c6008433f8005139a))) (q (ReplayFast.packedGroup 6 0xd3401185cd0076179c0a081e709e6295204bc04d02525e5203ec005019a009a034c143218900c6018871d00fa0504034800d0bce1eec227409198560c1c5a340858216009a040c129012101a61a6802306a60cf400e86f7139a1c742e6807d13e217a42fb94ed297a035c06897810056047c0a5855d0b7900b601685ed01023b1c01685ed010201a400e800d11b9020600e800d015a0582034c005000e00b43dc8081278a173c034869281030014003802d003a00342fe8915054a19c413b8069001e15849674069800a2974194402d805a1c9c62d402d803a0034002802d0f7601a409585cf11da4d3408b800680d30564763402d803a00340168005012e118cabd8345000d00b600e87b9000a159409492f126621a4c2ae85610aaa00b42349615003205e402693a5072e0bb4034402d8f72031499892f1003a559c2ed801103be2684016406d899e0fda014cc1302d203b40978bab010202146fe8163005237fc3d5806d18de084c0c441639b0e0dcc6db4029810a304c6db83d106e6361c0148db71bfa1d0c9bf8df8810b0e046db406d9b6e15946ff80850f5601b2042cc13025e2eac1c083731bfa5b046c3406d870237f2014c167070a073c076812f1756304c0408163008e05dc1bd8d87037a0214036802882cf04bc5d581750aba059a0bacdff1bfa1eac0978bab1826085c1bf837301da361c0408188825f04bc6db4135826a0bd20b6c12904c505a61bf8db682cf125c6fc4163870200920adce971b09053e245955a825304a40c5814e8253274c0b1816702b60334094416788ce17da0b1c4610aba063cbd3816282b70dfc0a7c461030a001c0a78957033643220a7c047082e36120a3c5cf02dd032eb05838681470a1c38b80a280db09cc03680ca8253080c01341258a0602da086c5eb029d041e16b8a3882074acc85b918f134a4a92076c0b31972040c617810701da2d6c5e98217021a331c1c080d906e6328cb5e95431999040e0838bd3021a331c0818cb8820f32e41c080d919aa1594617810d198e041c6668bd301da1ecc0fe949c821b2f4c2ac8ccd0ac23354086882f119a242c3fc8cb9024a03643d789fd13f61b3465683730776328c374820f045e0be43844125870232e2086c563185d041e2ac8cc70aba2f4c66a810387020364a7a8373194503b60978cb881bf1bc435940d5a33602ca030c50300c2558a048c2d5001101fe0028e9703f101c616e815b11e900f601e80e30ce20024002807f2f4202442a394e927fa06f419f81a105560b0403896c5003a003432b839880e30244a74807f0012038c19f82c105ba001499894810a8e120408180c500e219c4321801d0a2603840a383e4812301fc002803d05be0074bef8091139a0354026827912d64ac48c5905d23724a5495785bf00665de42f040d581222734bef80e32fb2173cbb94091afbe002403f933129020314038803d0ce2190c071800501225f64732811f040201443e095c881235f7c004807f018a038c338864325de03fc02682dd01be047c45e407f8caa002201ec33d0b9a19c432180e3000a5f6414492ef03ee524c1c3402d851e009a004c02d000a001c4e6807f003a0b9c813872702820354004867f007a4b44250801d001a188c5fa81a7141900f680c804d1fe23f5c363803d1f8a2314ac4901080ff1c9c0748005139a001c03f84651b0901fe39380e9000a001c4e680d5003a01fc17390191f8a06fc0488fd681ab0014003802d004e157c00e828f139a1c9ca4a8009009a14a41c3852705ce059c0c181a11fe23f5ca1f8923004240a4b6d901a805b27340028007003a0b9c8124009805a00240ac8005000e04a2016c6710012056434987b92f420314091802d01c60014a8794e928e24fe49ad8075257e06b43798169024900b6004815901c600140038141025200b49fe400981c619c40028007028201c4004802d05fe4ff4214812880e319c400287c72a3210a44cb400981c60014003800927f2543c23081288013038c002800701da035407189cd0ce2013400e800d000a01c42f580e905e64d6c37f97ed258a01d421381e505fa5e843e2947100124afc086856680e300140038d84805b007400695f100e200b40ac846d020e0e94977820b040101c6002800700e253a4094c01d004e0314bd08123051d041e0ca815880e3007403880e3000a041c1df81258402038c2474107803a09bc7859495070d03ee069814081db173438f80ed0f721d7c09240ed8e3e00143dd871f009a0edc26384eb091100b62308771030a00b4bd385a50a9609c2075c0eb092e126461240eb967e125459e40e98bd60582067c1b7075902ce5f580eb16de02cc69e96ad019e03a40ba40b38abe345407d80ed1a8a01fc1b9838119f2350ca7a80b281f703b46a2807f1a7a1ebc1c08d43082a233448583731e0633e2076d6ad01da157469e40ed9a8601fc06780ed02aa24dc46687f91a2a08bc07d40ed9a5203b4b2a8cf881db1b6c10880e902ea52ac3fc8859045e5bdc0a6831904020f440c940eb825e3452074c1d31a29029e01382d7000d01a603f8c8b00d2029c5a78bc72d2e323400e8c8f0f6a067c92e88cb10062fec05f889a814f323403f80a701d2323c24d8583119e1f9c6438107000e2f1c17382c303da13f2074cc83191a125c03f8069014e321c07486511916) (q (ReplayFast.packedGroup 6 0x1849564043880e2734026800b025219fc0088085000a02b483092b3016e008c74b91bd0502010c15080d9103220742ca86150c262094471834b2a0e18fc92b8751015d02160028407009a008c3dd85c9080e004401c89cd025219fc777931d098e132440e88e30696021498c9297126a01849554085a4a619dc9d6925080cf1af448d400b809a2734033806f080e002a039c1292661019e0948a05000a19c40949519004e001c06880a7129a0a741548cb7000a001c1ec819080ab04a4502400b809a04a405494af26625e543e28051015a001401187bb00aa009c2158011021e04a49b081bb0cfe019c7778409095e5b2c8c6886f05e606aca6788730e96228c8c484fb0b32002c25540678252014405684c711261bccbef810880ab06ec02881290cfe417c7fd90610ffe3bbcb6d861709923f8c82a84a720b5008e39385fd0f7e2734002812925e2029c234810d2ee500460088067216d00464e68fcf00220134841802300aa165c008804d2106172404440558022133c1a590768047008c09490b50cfe0044203804d0376420c0d890a0804704a402a827d00ce42dc0269083002242cc011834b0ec641da02ac067216e0154008804d2106101c0dd8129216a01cc1238753103e207443488e32c7242bc09483b9071255f405340738252011c02a804d0022101c8508127010a425c00380ab014d019e01890b280ab42cc39382df0022013484185c9080e06ec02a90ab0c1a09f41218819104a3a8484490ab002210aca3940558c1a108c281827d009a420c00884070062230435c4023a16a42843a98011080e06ec8418247103a238cb1c90af0b92207c4758a31216220849c38819025a008c01382dd0332135c168909d00aa01cc83b908d002a04fc4a780bd002d00468598031002201348414011a14a42dc2e3823d045a01bc9688a17025242d4393803b0bba004422a8067215d00460479077216e01bc4d988190b8e207c475812d025242d4008909d02664bfcb289649068e555497e8211038e1d3c0648804802301bc04790771366206445190a502ba171c40f88eb034642c485a82ef2142559c0079563002600442e7887b1ba6058429586b11dba42342a7853f07360cd411c83ab14b1058622a90ae82bb13a4852415982521a4a0a5c7310ad5050ea7481dc815300140544137880e023a046c325011a04d414295ac826b22dc823412f898e09f419281d700ca01b603680b6811b02348bc411d89f20092084d29309924a62082c12901f103fe026827881f73ffc81393a104fe4032073d4e91d01032e0d48d16811f023c02840c18ab2559a05fc5cf2fb100ee2e7803a8113057c0134083821e009a039c61904a101be028804d004e09f44e6828b0372039a02dcfe3218e0a0486a4051a4f2020c028842300b60304281927700e606f4a74835f00de45d42e88129051a5f440b7406fa4fa009c028805b02ba410c01982850b8e090c40c812d00de49f434b922d026e0c8a039c0510106016cbef819a80b7020c16f80510bd603fc013827d000a02248218129052e02b4148917524fa4d848d594e902be016c40c8825114609841af80bf09f6109417e970d003601cc15492790e4e140c0c69277066a48b4ab084c7099a107488d40bf81060a4402894e9035d02260849668810701348ba8051082204bc0138129015a4d84044827d000a0a6c14890432356057c40c882524f21c9c1bf9539275e020c218961d1106243c781870d0dca541a044c089009a45d40138129015a4d84028815d2086057c40e88451d2e257c93c819b0cfe020c18b4089809a45d40138129015a4d84028815d2086057c41087d91d2e46ac02d895f0822022493c843103361c9c43f888301b2223c467834102ca1cec5e840ab86ae12da028c027025e014405580bf2cce042a05fc0bf01560ce205fc0ad24fa04a493d80ab00a203fc01389cd0e4e410c05f88f5238203ec44c93a1019649148d5804d0ea60a0c5eb8ca719a209ec06c40fb86e602fe4e690430e4e04a4056936124fa02ac02880ff004e01341c3917506be0a140af8819104a04b40f1943f02960da488d922d0d56096c26e813481570a6c07f82490252014407f80ab017e0c02055c27d025249ec8ba85c3004e410c01982431032209493180ff214a03ec16291d70156041207dc27d025249ec8ba85c3208600cc121881f10d2014407f924505aa107c056927d0ea603ec15e838907710146026805122ea0b7c13e9263004e04a493d85c3139a410c0af8819104a3a84082c2912355014607f8105223601440239043025249ec931802722ea170c0af80ad24fa0b7c1428819104a3a848d5812d025e00340a184bd070e0d7c1b4826f069648b420f811c828704a4a8c9666820b011c821812924f6498c01391750b86057c056927d05be0a1440c88251d4246ac09680ff029a5dcc3938143029604141c3414b86be0da4b24922c820b02b40949519079a041492441438252218a09ac4e324ed04be4e6971f01ff009c0038291004e001c13e819923560a5c8ba812f05be53a418180ff025202b414d93612086016c01981ef0bca4e94931412f804e001c00285b300f72734056807a823f085409a41179a9a28a46cc40d781264c72068c12905ba0022066d6791dde4002056c0ad139a1c7c2e6803b0bd600c4bb940ad8e3e) (ReplayFast.packedGroup 6 0xe0407c806f0e4e055401284f90e4a04740aa872700de04a4102800708d20c6c29e81450cf64ff415283e905521d1a0a2c129059a098a07cc11d025203e4003411d82aa05140b5820507020134003812910c60ddc393806f015a04720b5c2530e4e01bc00382c505fa5dca08ec201222255bc08e4145809a001c094886306ee05541c0872700de08141d981cb0f6e1b4c391843d0f36249439a820103ee07fc0a293d882ab0e04393806f025208140038015008e01341bb886306a60d2c00f821b03820094ae7816b041a07543d1817d08ba0a140e582090aba05520e0c04d00de001c102834b0252218c1c08727098e15840e581c083ef4b142f594e9136905566158cb5198625f465b406f8b9e01bc1028d2a80df08142e789f10e4a081416f8129080e01340aa819b015a2734a87830303ee4bac0c58a5300de023c21a81fb0486206494a96df2371082e09480da82ab0814303405380a60554615401180220142103c085060e2fc2102c12907020d0a101c00b0252123499892f11931052697881b8828b05240124093869e024c1a580d081271c9c00281db0096080c2768529180a1f14b058299000a096c10e4069828a024c034405ba40a30b4a24403980b600e203cc05b00f103ae02d80ea8287016c0a1407d80b601f2048c05b0121045e02d8116808b016c02240a380b608aa006c00d0145041e02d81068407016c2504017801a005a06ac05b01a9014e02d805283fb016c42341d980b60762052c05b014906ce02d81b283f3016c19541ef80b6080a02fc05b00bd07b602d829483d7016c31241e780b6145a0f1c00d1239077e02d872a83bb016c537413980b604e20ebc05b13a1074e00682c6839f003432b41cb80b60c320e3c05b1055070e02d8f0a81eb003407a41bf801a295a0dec05b051d06ee00688668373016c4b541b780b60e3a0b8c00d02e1046602d81188363016c44541ad80b614220d5c05b0bc5007e02d801e8353016c17341a780b61bba085c05b0215068e02d89448343016cac6419f80b658720cac05b1aad064e02d95388323016c6e0418f80b64eba0c5c05b1741062602d8dea830b016c114418380b62ce20bcc05b167d00ae006802a82ef016c5a8417580b62d4a0b7c05b165d05a602d8b6482cf016c5c4416580b62e1a0b1c05b1705058602d8b3482bf016c5bb415d80b62e120abc05b1749054e02d8ba282a3016c5c5413f80b62d0a09bc05b1719049e02d8b94821b016c596410380b62cc206ec05b1679034e02d8b328193016c5a040b980b62dfa057c05b168d02ae02d8b4c8153016c59540a780b62ef2044c05b177d021602d8b368107016c5c7407f80b62e5a03dc05b173101de02d8bb080cf016c59d406580b62e42006c00d00b701ec2a185f701ba001c2fb89cd0e4e0166231934c80831af40ab4039967e05545a6402f805e01347f9402f807240c4056903f2db600bc77784c90cee40ec02e903880730104056903f08c63f1c81b85c30072016401788c7115201da02cd2d120750106094903c807f04a4978403582522282008c4bb0992133c898400b939a0134056801100de101c00581290152001433f97a1018a0b7414582d5004617b4a1f827500fe006c1b483330402290426384ed1dde24b2011c1230079007600e800d01a617e2008c011015a014401186b9098e01040028689139a00d4b6d84bb00ca02da01ac129000a014402080230d721a2439380d90cfe44d40338058804704a4011804d2319008e05680510082001433f805b010602143a9892f007e00d40114085801601348b64083809a463a02dc0510082013419390c68083002c054812905a6016c09b8129008200c49b08005139a01441a7800b010623a4472882311d620ec8b6918f09da1d4c51884af00ca4622041c00b0cfe1d6431f845d02a5016e094800500822734018813700a20d3c8c692b309da1ae494b84c900ca4aaa020c13702520104021c9cd1269010609b805108ba0d3c33f92a10eb223a4411883b139a5b2a008c4630021008e0238fe2802304a4054804d05ba002e00580110152002c01382c500b627342e4802302be206440e92e111c611742e484070252001433f8043252e24fc0f5402380b6010400580a9058a2734094867f0105004623180508017016c00581290cfe00440568023007207ec028806f0696090c89a881d11c64c7c22a912a80b7002c026834b218d002e4e6814d025202a4002867f00160b2c1628435004e118c22e805100b646348c2914f07da0b7c5398e97095d016e02881290cfe5b6c02d8083a0be2314809405b80a21724094867f02be20744718043256600c449a400b8252004402680ad0016417c8c692b30046231c028882108aa1f8495180b9134d002e02692bb015a002c0088129015219fc02d805100de11540818083054248943088617104241543f0802704b2026c74040838b7e013495d80110cfe3fec8c280830c9d016e056804d0016004409480a90cfe101c0118469231e133c43981cb0c2205448a74043a63e081c8f24023810a001402189cd009a002c01196db07ee3a5c02d4023800a021402684070046010c094867f0022036404496db226902262e4963f103a238c35c86bd0c7d021605680050086101c4e6804d0016016483080b700461eec74b92b1237a0a0435c84c70996)))) (q (q (ReplayFast.packedGroup 6 0xae002860c8033033c0154017800a03aa005c04d002e4b4400584a8802f0134094801701160d2c00c4023800a36ba00cc005003a1d940ed84ed009a005c094841f05aa0054968803123fe096cb7696d30b12157400c8139274a0aa433b81fd00810066002805f29d2075c00c81e6803b00140174019800a064c0a687270676063c3d5958f032a0b6c0c081a3039e08c442d8028802f005c2768078802f0134094834b000a4b442348199000e00543b281b1003204f42be80bd002d006600292d10eca11a400a80192dda041a00cc13b09da4b4412f80f3273a17ac0bf859b01764eac0e6845f0b1201fa005c04502520064018902925a2002c9054019a5a2002400e901b0046424499088210fc20064900823d004e4dd48e2808b000a253c06a96ed29d1008e01980090b7e117401392010c2e4c743ff8819103a21ec47191d523f207640a791c4803b009c77784c91b0a10bc02e902280330c7c01340098012273481340098012002c90492d1244d002e2178026801300140049209015a013411b9161244e09140cd4009a44e009c3938147242627345274005800a081400e83870f8e00fc0048019037a002a004c0090045007600e896f06e60134102801900120014005808f01a20cdc4068a0f0a4e29c40128a20803b25bc1b9835f009a081400c8009000a04a41b4836b028203442f680bf015a0ecc1a58057005a3a5c1ee97ed00ea533c0f282fd090205ec0e984fb00c60a7400580f50872159c25a87f313ae131c50d89b700a6007402a89cb02263bbc7e1405580aa025403d811f02c501560b281a500ed007608a801c80a700f421791f101fa4812016c205017e081400c8005005900f680d8ff1204a1804777402d808e0f5a00cc7c5007e0014023801902821f14004812900e60564012866d0076283451e8d8480331c9c0058019001e00b42168005003e4e949084019800a011c0058019035e0304828402d800a011c00f902480331f1497581f50a9e1564004812903c2106c9d297bb001e00640608a0c80470134035401d82ea021c042400d8bd605040064009800a011c231803d009a00740498727028202b40028089011e002404080232b060934016866f014a0e1a016c01d0e4e0504044803d011e008c02680812b06024c0568009049a001402980250252002c016838726fe14a40dc80a3098e249c7778058807b001400e8727007a22641c380070f8e0f3c01f81c3147500f600e8727000a00f402a845d127e296202ac005011e0224091802502b500f6047801d0e4e0dcc002880d14bd007600e8055011a00f4bb9408d818e02fa01ec055007a0074002893f2fda11649fe81212699015600e800500a900f600e8005007a015674b9718807b015401e4059a2c245543a99162803b001400e808d004a016200ec01d08c64d340028025262e001a00ec0ad003a17f438a80b5037605c4095832f01be47fc10040b5803a1efc20080b4803b0074026800502820e1c044808f007a02040e89582803b00143e292eb03e607d400e8141070e248405ac04d010201ccac1401d8f8a4bac0f9804d0252038c004808102b2107c088801c816307243ed4095815e125c62f406587061c9c094801f00ca173c17b4065809a094c1bb86d3087a02c43db89250186025424983810ac2159400f899b13e217aca06855d0286061405a902505aa06a2024c04900c9032e1da814a818b19fc06540bb853e02ea061c129086501ae094806a812704a404940b98a36051a052c12911e902464e6906c811f04a4062408d82525462044c1292f4101fe09486f280e312b40b44065809e1032020c08f00ca0102037c06f011212346f6406f8932122c0ab406d939a01b40284065821210ac47d4041a5a2023c77784ae804b0094017c01f0c1900960038129004a007c026802f0676107c0238015008203140388093037e5dcc74b8e20805f002c00f8025009a01040328007015a04a416a82dd2b0601bc2598053040209341d2937f0f8e01fc493841f12fe00b421792f101fe00bc07d80a3025e1d4c066407f82520524005406f80ca001c056801f004a04a402682d505ba560c126838680cb007c0a04053ad8a4e82020c00702520094026978a804b001c012804102ee0f340858053193a1f141014053804a001c02083cd07b632f40d389e513c2019436680528083001c1e6805300ca010400383db03d901960128007079a0f646154053800e0f340128007078632a2020c007079a010400f802501b20c2c076812913da27a45e58a5b014a1cec0fc800a8083009400383cd02e9009600383cd000e06b40d3812907b20f0c1ed804100a6313c0f68d4d00ca029439d80251aa501965218a3f0d99014e0af8041800e0f6c1e183d9003e0c1c0f6809102c601fc3d58731033a01040db86e7006a232402981190b020292029c307035a04a439d815103d608841034041800e0f6404883c3060e058c0ce83db03da1cc400f807f0f5606b409483b303d6081c02081ab00a6029439d85190a9a054403280f105d202e419b80c280a7001c1e18163009a047a020c7ab008100d639883e710be0e34172947c804b1234005401f840a007c1c0810a803f001c09480db000e047400f804d0069007e08e815507021c9c0378129040a001c07c8025009a218c131808d003e0a740294025840a) (q (ReplayFast.packedGroup 6 0x2b4100401b869a001c1c1827d003600c401a803b139a5b6c35c84c71fca04942924035939a3f9c35c84c71fca149428183f680630d3413e801b000e00c421786890d7100c61a6801b006209f44e68007070610bc35c84c7099e022c0088061016d00c613e8007047a010413e89cd000e0e0c21786b9098e022c008806107ed006e4e6800706fe00d400d8031203500d6003837f0062481a00dc27d047a273400380691b6600d441087e10522001c1ba838306fe08f402893250136006a01ac00706fe4244018c9cd00a2272c013c6830099006e00c8070800b001c002827d00b9001602e831907060dd41bf8005014e03146778bdf0132345a002c005067a08f409489f5008e0a441ba83830676218cab784730482208443b804729d20b7c045833500364e941c88026800b011c14894e9139a0dfc19e8337009200142f5970d006a00a2002c29129d20dfc09489cd000a00c405b8677252e1574b38404986ea011c094823d10c655bc148833d07060cec045833529d2006c9d289cd0092003c00886b900a10126a7489cd047a015a023c05d07060dfc1ba8319139a00a4022c07700d6020404c86a900f101062178760807f27347f496db012100ee4e681350d7100de170801c806b0664024402f86fe01c2016c05f003a01dc040806b011e022405581730dd21eac01a84a4805701dc040806b011e0224a7a807e803304a423482d70c5e039c00c8a0d2da5009ebc6881712c9009603a8089011e047c055401d804a2fc40138d5d02be014c00e89892c89009e1c1801c804b0dfc00ec025008d00660799676800f0064003801d005a1634010c383006d001e00e8019005a001c01580950166009cba0800508aa071200ec0190126009c018801c803302b400c801f8706007a00cc0210b9e018c01d802b004600b42318097020a05b41ba829d007200bc4f5864300d60224055808f00320202017c023007e00bc03d804d03ba27dc0b1860f015d00fe04680230b9e018c0358d8329d20c0c0728dc3005e01042688152805f00b44e6960280430f0c010402d8e4e00b42318105025202d416e83c3007613a42948587005d00e64e68028803351f43a68018805b00b4393837f006f0dd4038403181260dfc03e402f8a9e04c2011c37f006d00663748f0313ee1eac01f400b939a002a009d6cb061e1ae2007c0290aba003c23181290032001401780130d0a1a0c24584990046016427480a30bb61af416b82dd05520ecc0ae87310eae247c485843a80470e040a840138aba00640178005001e04a423180130702147c2af80a30bb6017c01182d7091a0a741548055008a00e43c34013802603bc007401380320014007812908c614642ed82d7055a02e42e7956700de022c32181e300262d2200cc00f08aa4b92007c00f00ca0012007c0650062108c17e851d05560aa415693a501d2003c00d84050b12153c00c403180ca156401880b70aba00bc05186bd0706013a032c29129d1011e023802880bb00ac00fc047003e00a200bc2130422005a02bc05d00a201b435c84ae809f543c02c4037870200aa00bc08502de005c01b960b01b900de01b80670306013c09f8057014a071c032816128fe0dcc08180d307ce198c1c0808701910196027813f006e019c39780a50152071c1da81e90175013e05280a900ae157402780dd019224dc466890b00ca0dcc069401782de02fc1de8561027e005c9bf80dc802f05bc05f803700ce1cbc05280570f6a15eca3f81030cc60f9c054801728462324467838d11e61adc086838501921ba41ba80d2817f0294054855901ba077c0b78161014a02a42b0813f00ae15ec00b80c0806f05bc01b854f002d00de05f80370aaa04fc04280a50152587c464883900ae071c0608161077a1d140da83af053a254c069837f00ae040c331810d004a095c17840c1ac3e232c47f88031192217c39883b5072a046c9c98319029a1ad41e68200806f00dc2aa813e806f00dc05fc54f01b900de2bd8017010a0294054961f119623fc40188c910be071c16f947f02c20b242a8878102360e54b168835017e00dc09987f0817f029405480cb01770e0406440a5841605ba043c6e90e0d019637489f6809f0f5403240498606021a01ec0310ad100a601380bb004e00a402e80b50e4e00f422a80a4805304a400480ad004e02fc00580b50e4e00b404580491b0a013c0308c2d005212641bf8136809f146452f40498116051c02484e92acd0126009804f081603042168b49009103068ac9093063e115490640bf804e02ee9a68a21028e4d340138a210706025201ec027025200249a68d850952002c2e180d71032228c01e405ba0523f5c985901a807b00c4393802d2da600f429384c7085e13ec28189f900b603da002c00501a902d600282328073001401c40b3800a24aa055c005022d00a60028028814f001405940a5800a0402038c00500e1028e00281b2812b00143034093800a07ba047c00503cd023600287bc811700140c64089800a075a043c0050361020600281a280ff00140d04079800a067a03bc005032501d6002819080e70014bb7406f800a5db2035c005031d018e002975480bb00140c54059800a062202bc00502f10156002816680a700146ad404d800a049a022c0050155010600280a6807f00146e8402f800a01ba016c0050335) (ReplayFast.packedGroup 4 0x46a74801c801f0b7c03b400985be01aa002c0012d95000e257800180ba09f4000800f06ea0e0c1bf8129139a1ae42638003001201c43c480ad14a200fc00a95ce8007000413e86b9098e003c0038383025210bc056808b0012000c3aa92b5002a4ee42ab95ce8007022c26389cd0016004495980612db627ba000c129000e003c000800b008500060038051000a02b41008129000e27340079049052246c4000800906ea0e0c1bf842d24d201c416291dd05fa00da000c00f0252002400389cd209242a4087803304fa08fc41087e1103204b47b7800524620dfc12c89a70006000423a809f014202749398017015a0a4494491b10162576c1c48361273a07c4387886528fa01ea007c27d139a003c1a98013004e006c02581db00161ae426395cf1325009e0078013000e273400590468027003c1a9801b03b6012c013827d000e273411e86b9085e131cae7800b0025006e003823d001e0d2c16c8375070600ba007c031139a09f411e800700d236cc4108877003602b4003837507060dfc13e8005139a080435c84c7026a14a42ae805b00e20f64015800f0449006e0038051000e00c44e6801b04fa117482089a9203500c601380ad000e0e0c13e86b9085e131c344801100da022c0304027800e0dfc0288039022a009a00dc0050036))) (q (ReplayFast.packedGroup 2 0xc0048201063200ac00980110ede0cd2004c411003e038416283c307b6005c01380250012005400e801b001e1eac0c38519022a020a00cc00702520a440cb8469017a0062015c2df0089009e16f802c804b0b7c015401d85be0092000c0010079006e0008a72802f0bf400e401585be0222009c6cf0039) (q (ReplayFast.packedGroup 1 0x8402e8249000e000400589cd00090006124801f000e000c039800d0001000e001800705360012001c01f0116001c1bf801902520a6c14883750052) (ReplayFast.packedGroup 0 0x2300ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38226 : (runProg 6 (evenMask 217) (s38226,get4 s38226 0) p38226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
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
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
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
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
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
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h76 h88 h90 h92 h100 h102 h104 h110 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38226 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,Z6763,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z4245,(R Z7523 u88 88),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5008 u32 32) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2688 116),Z5853,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z158,Z3654,Z6908,Z158⟩,⟨Z973,(R Z4469 u32 32),Z7757,Z973⟩,⟨(R Z2025 u104 104),(R Z5196 u22 22),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2874,Z6102,Z2874,Z2874⟩⟩,⟨⟨(R u79 Z344 79),Z3848,Z7099,(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),Z4688,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2214 u44 44),(R Z5356 u22 22),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3063 127),(R Z6323 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4058 u22 22) u76 76),(R Z7260 u44 44),(R u79 Z556 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4832,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5605 u32 32),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3236 63),(R Z6575 u104 104),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R (R Z6799 u88 88) u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R Z4292 u22 22),(R (R Z7552 u44 44) u88 88),(R u79 Z788 79)⟩,⟨(R Z1812 u100 100),(R Z5049 u76 76),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2731 113),Z5887,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3696,(R Z6985 u104 104),(R u1 Z200 1)⟩,⟨(R Z1044 u22 22),Z4512,(R (R Z7798 u44 44) u104 104),(R Z1044 u22 22)⟩,⟨Z2084,Z5243,Z2084,Z2084⟩,⟨(R u113 Z2940 113),Z6146,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z390,Z3878,(R Z7138 u104 104),Z390⟩,⟨(R Z1257 u26 26),Z4720,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5395 u22 22),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u92 Z3113 92),(R Z6378 u88 88),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4106 u76 76),(R (R Z7313 u88 88) u104 104),(R u15 Z631 15)⟩,⟨Z1482,Z4880,Z1482,Z1482⟩,⟨(R u113 Z2527 113),Z5689,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R (R Z6635 u44 44) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,Z6840,(R u1 Z45 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4326 u32 32),Z7632,(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1893 u38 38),(R Z5082 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z5995,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z249,Z3738,(R Z7039 u88 88),Z249⟩,⟨Z1108,(R Z4548 u32 32),Z1108,Z1108⟩,⟨Z2133,Z5288,Z2133,Z2133⟩,⟨Z2982,Z6198,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z446 65),Z3970,Z7172,(R u65 Z446 65)⟩,⟨(R u90 Z1321 90),(R Z4749 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u110 Z2328 110),(R Z5414 u22 22),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3164 127),Z6495,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z692,Z4160,(R Z7390 u44 44),Z692⟩,⟨Z1530,(R (R Z4905 u22 22) u76 76),Z1530,Z1530⟩,⟨(R u49 Z2547 49),(R Z5740 u32 32),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),Z6713,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R Z6868 u104 104),(R u1 Z102 1)⟩,⟨Z938,(R Z4425 u32 32),(R Z7726 u44 44),Z938⟩,⟨(R u110 (R u102 Z1967 102) 110),(R Z5145 u32 32),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u63 Z2814 63),Z6042,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3810,Z7071,(R u102 Z293 102)⟩,⟨Z1130,Z4648,Z1130,Z1130⟩,⟨(R u110 Z2168 110),(R Z5320 u22 22),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3018,Z6242,Z3018,Z3018⟩⟩,⟨⟨Z492,Z4020,(R Z7213 u88 88),Z492⟩,⟨Z1355,(R Z4786 u22 22),Z1355,Z1355⟩,⟨(R u110 (R u102 Z2391 102) 110),Z5481,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u110 Z3211 110),(R Z6543 u104 104),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u15 Z727 15),Z4193,(R Z7454 u104 104),(R u15 Z727 15)⟩,⟨Z1553,(R (R Z4944 u22 22) u76 76),Z1553,Z1553⟩,⟨(R u49 Z2608 49),Z5830,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3378,Z6740,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R Z6772 u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),(R Z4256 u22 22),(R Z7529 u88 88),(R u79 Z754 79)⟩,⟨(R Z1737 u38 38),(R Z5029 u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z5857,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z162,Z3666,(R Z6925 u104 104),Z162⟩,⟨(R (R Z995 u28 28) u52 52),Z4482,Z7768,(R (R Z995 u28 28) u52 52)⟩,⟨(R u36 Z2035 36),(R Z5202 u22 22),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2881 u52 52),(R Z6114 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z356,Z3859,Z7118,Z356⟩,⟨Z1189,Z4696,Z1189,Z1189⟩,⟨Z2224,(R Z5362 u22 22),Z2224,Z2224⟩,⟨(R (R Z3094 u28 28) u44 44),Z6342,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z576,(R Z4076 u76 76),(R Z7272 u104 104),Z576⟩,⟨Z1447,Z4846,Z1447,Z1447⟩,⟨(R u110 Z2493 110),Z5643,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u63 Z3242 63),(R Z6584 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3508,(R Z6805 u88 88),(R u65 Z32 65)⟩,⟨(R Z810 u76 76),(R Z4298 u22 22),(R (R Z7560 u44 44) u88 88),(R Z810 u76 76)⟩,⟨(R u36 Z1819 36),Z5061,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2739 113),Z5903,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3704,Z6999,(R u1 Z211 1)⟩,⟨Z1051,(R Z4528 u32 32),(R (R Z7818 u44 44) u104 104),Z1051⟩,⟨Z2105,(R Z5247 u32 32),Z2105,Z2105⟩,⟨(R u113 Z2952 113),Z6162,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3882,Z7144,(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1264 90),Z4732,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5400 u22 22),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3124,(R Z6394 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),(R Z4120 u76 76),(R Z7348 u44 44),(R u79 Z647 79)⟩,⟨Z1494,Z4885,Z1494,Z1494⟩,⟨(R u113 Z2531 113),(R Z5725 u32 32),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z6652 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,Z6846,(R u65 Z65 65)⟩,⟨(R u90 Z901 90),Z4342,Z7696,(R u90 Z901 90)⟩,⟨(R u102 Z1899 102),(R Z5086 u22 22),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2783,(R Z6009 u44 44),Z2783,Z2783⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3758,Z7047,(R (R Z271 u22 22) u38 38)⟩,⟨Z1112,Z4622,Z1112,Z1112⟩,⟨Z2144,Z5296,Z2144,Z2144⟩,⟨(R Z2990 u26 26),(R Z6206 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z3982,(R Z7183 u44 44),(R u65 Z452 65)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z4763,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2340,(R Z5432 u32 32),Z2340,Z2340⟩,⟨Z3177,Z6510,Z3177,Z3177⟩⟩,⟨⟨(R Z697 u46 46),Z4168,(R (R Z7406 u44 44) u88 88),(R Z697 u46 46)⟩,⟨Z1534,(R Z4922 u76 76),Z1534,Z1534⟩,⟨(R u49 Z2551 49),(R Z5747 u32 32),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3300 127),Z6721,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3602,(R Z6876 u44 44),(R u65 Z117 65)⟩,⟨Z948,Z4438,Z7739,Z948⟩,⟨(R (R u102 Z1973 102) u104 104),Z5168,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2826 63),Z6062,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3817,Z7081,(R u15 Z308 15)⟩,⟨Z1136,Z4656,Z1136,Z1136⟩,⟨(R u110 Z2173 110),(R Z5325 u22 22),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u63 Z3025 63),Z6262,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4028,Z7226,(R u90 Z505 90)⟩,⟨(R u92 Z1369 92),(R Z4792 u22 22),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2401,Z5490,Z2401,Z2401⟩,⟨(R u110 Z3215 110),(R Z6549 u44 44),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4209 u32 32),(R Z7472 u104 104),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4948 u22 22) u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5834,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3397,Z6746,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R Z6779 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R (R Z4270 u22 22) u32 32),(R (R Z7534 u44 44) u88 88),(R u15 Z759 15)⟩,⟨Z1765,(R Z5038 u76 76),Z1765,Z1765⟩,⟨Z2700,Z5864,Z2700,Z2700⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3682,(R Z6949 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R u116 (R u92 Z1005 92) 116),Z4490,Z7775,(R u116 (R u92 Z1005 92) 116)⟩,⟨Z2039,(R Z5206 u22 22),Z2039,Z2039⟩,⟨(R u116 Z2896 116),Z6131,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z366,Z3863,(R Z7123 u44 44),Z366⟩,⟨(R (R Z1204 u22 22) u32 32),Z4703,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2237,(R (R Z5368 u22 22) u32 32),Z2237,Z2237⟩,⟨(R u116 Z3099 116),(R Z6362 u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4080 u32 32) u76 76),(R Z7278 u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1464,(R Z4854 u32 32),Z1464,Z1464⟩,⟨(R u49 Z2510 49),(R Z5656 u32 32),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R Z6603 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,Z6829,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4306 u22 22),Z7595,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5071,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2750,Z5959,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R Z7016 u104 104),(R u65 Z226 65)⟩,⟨Z1063,(R Z4536 u32 32),(R (R Z7826 u44 44) u104 104),Z1063⟩,⟨Z2110,(R Z5260 u32 32),Z2110,Z2110⟩,⟨(R u113 Z2958 113),Z6170,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3911 u22 22),(R Z7152 u104 104),(R u1 Z408 1)⟩,⟨(R u90 Z1271 90),(R Z4736 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2315,(R Z5404 u22 22),Z2315,Z2315⟩,⟨(R u63 Z3128 63),Z6410,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4127 u22 22),Z7360,(R u79 Z658 79)⟩,⟨Z1499,Z4894,Z1499,Z1499⟩,⟨(R u113 Z2535 113),(R Z5730 u32 32),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),Z6670,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R Z6851 u44 44),(R u65 Z69 65)⟩,⟨(R u90 Z908 90),Z4358,(R Z7712 u104 104),(R u90 Z908 90)⟩,⟨Z1911,Z5101,Z1911,Z1911⟩,⟨(R u102 Z2793 102),Z6023,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3762,Z7057,(R u102 Z277 102)⟩,⟨Z1122,Z4630,Z1122,Z1122⟩,⟨(R (R Z2157 u44 44) u46 46),Z5309,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3002,(R Z6214 u44 44),Z3002,Z3002⟩⟩,⟨⟨Z466,Z3992,(R Z7197 u44 44),Z466⟩,⟨(R u92 (R u90 Z1329 90) 92),Z4769,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u110 Z2377 110),Z5453,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3192,Z6530,Z3192,Z3192⟩⟩,⟨⟨(R u110 Z707 110),Z4180,(R Z7437 u104 104),(R u110 Z707 110)⟩,⟨(R u90 Z1539 90),(R Z4933 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z5751 u32 32),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3324,(R Z6726 u44 44),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z6888,(R u65 Z128 65)⟩,⟨Z961,Z4448,(R Z7743 u44 44),Z961⟩,⟨Z1989,Z5178,Z1989,Z1989⟩,⟨(R u127 Z2841 127),Z6070,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3828,(R Z7087 u88 88),(R u15 Z320 15)⟩,⟨Z1151,Z4664,Z1151,Z1151⟩,⟨Z2177,(R Z5344 u22 22),Z2177,Z2177⟩,⟨(R u127 Z3045 127),(R Z6274 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4036,Z7248,(R u15 Z517 15)⟩,⟨Z1393,(R Z4797 u22 22),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5499,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3220 110),Z6562,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z741 15),Z4224,(R Z7491 u88 88),(R u15 Z741 15)⟩,⟨(R u92 Z1645 92),(R (R Z4955 u32 32) u76 76),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2633 113),Z5839,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,(R Z6750 u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z6795 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R Z4284 u22 22),(R (R Z7546 u88 88) u104 104),(R u15 Z765 15)⟩,⟨Z1783,(R Z5042 u76 76),Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z5868,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3690,(R (R Z6954 u44 44) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R u116 Z1012 116),Z4500,(R Z7781 u104 104),(R u116 Z1012 116)⟩,⟨(R u36 Z2049 36),Z5214,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2921 49),Z6139,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z375,Z3873,Z7129,Z375⟩,⟨Z1235,Z4710,Z1235,Z1235⟩,⟨Z2269,(R (R Z5372 u22 22) u32 32),Z2269,Z2269⟩,⟨Z3109,(R Z6370 u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z619 15),(R Z4096 u76 76),Z7292,(R u15 Z619 15)⟩,⟨Z1473,(R Z4858 u32 32),Z1473,Z1473⟩,⟨(R u49 Z2518 49),(R Z5660 u32 32),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),Z6627,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,Z6833,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4318,(R Z7612 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z5076 u22 22),Z1871,Z1871⟩,⟨(R Z2774 u38 38),(R Z5974 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3722,Z7025,(R u65 Z237 65)⟩,⟨Z1072,(R Z4544 u32 32),(R Z7848 u44 44),Z1072⟩,⟨Z2121,(R Z5265 u32 32),Z2121,Z2121⟩,⟨Z2971,Z6190,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z434 65),(R Z3931 u32 32),(R Z7158 u44 44),(R u65 Z434 65)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z4744 u76 76),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R Z2319 u46 46),(R Z5410 u22 22),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3153 127),(R Z6431 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4140,(R (R Z7378 u44 44) u104 104),Z671⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),Z4898,(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2539 113),(R Z5736 u32 32),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3292 127),(R Z6683 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z6862,Z88⟩,⟨Z934,Z4366,(R Z7718 u44 44),Z934⟩,⟨(R u102 Z1957 102),(R Z5127 u32 32),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2799 102),Z6031,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z287,Z3769,(R Z7063 u44 44),Z287⟩,⟨(R Z1126 u88 88),Z4638,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2164,(R Z5314 u22 22),Z2164,Z2164⟩,⟨(R u90 Z3009 90),Z6230,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z477,Z4004,(R Z7206 u88 88),Z477⟩,⟨(R u90 Z1333 90),Z4780,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u110 (R u102 Z2385 102) 110),(R Z5460 u32 32),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R Z3200 u46 46),Z6538,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z714,(R Z4189 u22 22),Z7447,Z714⟩,⟨(R u90 Z1543 90),(R (R Z4937 u22 22) u76 76),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2575 113),Z5820,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z6735,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3641,(R Z6896 u44 44),Z141⟩,⟨Z967,Z4460,(R (R Z7749 u44 44) u104 104),Z967⟩,⟨Z2016,Z5186,Z2016,Z2016⟩,⟨(R u127 Z2850 127),(R Z6083 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3832,(R Z7093 u88 88),(R u79 Z335 79)⟩,⟨Z1168,Z4678,Z1168,Z1168⟩,⟨Z2186,(R Z5349 u22 22),Z2186,Z2186⟩,⟨(R u127 Z3056 127),Z6306,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4046,(R Z7252 u44 44),(R u15 Z531 15)⟩,⟨(R u92 Z1425 92),Z4806,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5587 u32 32),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3225,Z6567,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z745 79),Z4240,(R Z7512 u88 88),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4991 u32 32) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2678 116),Z5847,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3434,Z6756,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R Z6765 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),Z4247,(R (R Z7524 u88 88) u104 104),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5009 u32 32) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2691 116),Z5854,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u36 Z159 36),Z3656,(R Z6910 u104 104),(R u36 Z159 36)⟩,⟨Z976,(R Z4470 u32 32),Z7758,Z976⟩,⟨(R Z2027 u104 104),(R (R Z5197 u22 22) u32 32),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2875,Z6103,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z346 79),Z3849,Z7101,(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),Z4690,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2217,(R Z5359 u22 22),Z2217,Z2217⟩,⟨Z3068,Z6326,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4060 u22 22) u76 76),Z7264,(R u79 Z557 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z4838 u32 32),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R Z2478 u46 46),(R Z5606 u32 32),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3237 63),Z6579,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R Z6800 u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z792 79),(R Z4294 u22 22),(R Z7555 u88 88),(R u79 Z792 79)⟩,⟨(R Z1813 u100 100),(R Z5050 u76 76),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2732 113),Z5891,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3697,(R Z6987 u44 44),(R u1 Z201 1)⟩,⟨(R Z1045 u22 22),(R Z4522 u32 32),(R Z7801 u104 104),(R Z1045 u22 22)⟩,⟨Z2089,Z5244,Z2089,Z2089⟩,⟨(R u113 Z2943 113),Z6147,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3879,Z7139,(R Z400 u88 88)⟩,⟨(R Z1259 u26 26),Z4724,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2291 u76 76),(R Z5396 u22 22),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u116 Z3114 116),(R Z6379 u88 88),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4108 u76 76),(R (R Z7315 u44 44) u88 88),(R u15 Z633 15)⟩,⟨Z1490,Z4881,Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z5694,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R (R Z6636 u44 44) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,(R Z6841 u104 104),(R u65 Z62 65)⟩,⟨(R Z887 u22 22),(R Z4327 u32 32),Z7688,(R Z887 u22 22)⟩,⟨(R Z1894 u38 38),(R Z5083 u22 22),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6002 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z258,Z3739,Z7042,Z258⟩,⟨Z1109,(R Z4550 u32 32),Z1109,Z1109⟩,⟨Z2134,Z5289,Z2134,Z2134⟩,⟨Z2986,Z6199,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z447 65),(R Z3974 u76 76),Z7175,(R u65 Z447 65)⟩,⟨(R u90 Z1322 90),(R Z4750 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u110 Z2329 110),(R Z5415 u22 22),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3165 127),Z6502,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4162,(R Z7400 u88 88),(R Z693 u46 46)⟩,⟨(R u90 Z1531 90),(R (R Z4910 u32 32) u76 76),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2548 49),(R Z5741 u32 32),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3297 127),Z6714,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R Z6869 u44 44),(R u1 Z104 1)⟩,⟨Z939,(R Z4426 u32 32),(R Z7734 u104 104),Z939⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z5146 u32 32),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u63 Z2815 63),(R Z6046 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z294,Z3813,Z7072,Z294⟩,⟨Z1132,Z4650,Z1132,Z1132⟩,⟨(R u110 Z2169 110),(R Z5321 u22 22),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u63 Z3019 63),Z6250,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4022,(R Z7214 u88 88),(R u90 Z495 90)⟩,⟨Z1356,(R Z4787 u22 22),Z1356,Z1356⟩,⟨(R u110 (R u102 Z2392 102) 110),Z5484,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3212,(R Z6544 u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z728 15),Z4194,(R Z7456 u44 44),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4945 u22 22) u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),Z5831,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3380,(R Z6741 u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R Z6774 u44 44),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),(R Z4262 u22 22),(R Z7530 u88 88),(R u79 Z755 79)⟩,⟨(R u102 Z1756 102),(R Z5031 u76 76),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z5858,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z173,Z3668,(R Z6932 u88 88),Z173⟩,⟨(R u92 Z998 92),Z4484,(R Z7769 u104 104),(R u92 Z998 92)⟩,⟨(R u36 Z2036 36),(R Z5203 u22 22),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2883,Z6118,Z2883,Z2883⟩⟩,⟨⟨Z357,Z3860,Z7119,Z357⟩,⟨Z1192,Z4698,Z1192,Z1192⟩,⟨Z2229,(R (R Z5365 u22 22) u32 32),Z2229,Z2229⟩,⟨(R (R (R Z3095 u28 28) u44 44) u52 52),Z6346,(R (R (R Z3095 u28 28) u44 44) u52 52),(R (R (R Z3095 u28 28) u44 44) u52 52)⟩⟩,⟨⟨(R Z586 u28 28),(R (R Z4077 u32 32) u76 76),(R (R Z7273 u44 44) u104 104),(R Z586 u28 28)⟩,⟨Z1452,(R Z4851 u32 32),Z1452,Z1452⟩,⟨(R u110 Z2496 110),Z5645,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨(R u63 Z3243 63),Z6595,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R Z6811 u104 104),(R u65 Z34 65)⟩,⟨Z811,(R Z4300 u22 22),(R Z7566 u88 88),Z811⟩,⟨(R u36 Z1822 36),(R Z5062 u32 32),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2743 113),Z5915,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3706,(R Z7002 u104 104),(R u1 Z213 1)⟩,⟨Z1052,(R Z4530 u32 32),(R Z7821 u104 104),Z1052⟩,⟨Z2107,Z5254,Z2107,Z2107⟩,⟨(R u113 Z2953 113),Z6166,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3883,(R Z7145 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),(R Z4733 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2295,(R Z5401 u22 22),Z2295,Z2295⟩,⟨(R u63 Z3125 63),(R Z6395 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4124,(R Z7355 u104 104),(R u79 Z648 79)⟩,⟨Z1495,Z4886,Z1495,Z1495⟩,⟨(R u113 Z2532 113),(R Z5727 u32 32),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R Z6654 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,Z6847,(R u65 Z66 65)⟩,⟨Z902,Z4344,(R Z7698 u104 104),Z902⟩,⟨(R u102 Z1900 102),(R Z5087 u22 22),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2790,(R Z6010 u44 44),Z2790,Z2790⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3759,(R Z7048 u44 44),(R (R Z272 u22 22) u38 38)⟩,⟨Z1119,Z4624,Z1119,Z1119⟩,⟨Z2145,Z5303,Z2145,Z2145⟩,⟨(R u90 Z2995 90),(R Z6207 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z455,(R Z3986 u22 22),(R Z7188 u88 88),Z455⟩,⟨(R u92 (R u90 Z1326 90) 92),Z4764,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2347,Z5436,Z2347,Z2347⟩,⟨Z3182,Z6511,Z3182,Z3182⟩⟩,⟨⟨Z702,Z4170,Z7413,Z702⟩,⟨Z1535,(R (R Z4926 u32 32) u76 76),Z1535,Z1535⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z5748 u32 32),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3317,Z6722,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R Z6877 u44 44),(R u65 Z118 65)⟩,⟨Z949,Z4440,Z7740,Z949⟩,⟨Z1977,Z5169,Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6063,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R Z7082 u88 88),(R u15 Z309 15)⟩,⟨Z1141,Z4658,Z1141,Z1141⟩,⟨(R u110 Z2174 110),(R Z5326 u22 22),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u63 Z3031 63),(R Z6266 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4030,Z7238,(R Z507 u76 76)⟩,⟨(R u92 Z1375 92),(R Z4793 u22 22),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5491,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u110 Z3217 110),(R Z6550 u44 44),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4210 u32 32),(R Z7473 u104 104),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4949 u22 22) u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5835,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3399,Z6747,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z6786 u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R (R Z4271 u22 22) u32 32),(R Z7537 u88 88),(R u15 Z760 15)⟩,⟨(R u36 Z1770 36),(R Z5039 u76 76),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2701 49),Z5865,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3683,(R Z6950 u88 88),(R Z190 u100 100)⟩,⟨(R u116 Z1006 116),Z4494,(R Z7776 u104 104),(R u116 Z1006 116)⟩,⟨Z2040,(R Z5207 u22 22),Z2040,Z2040⟩,⟨(R (R Z2909 u88 88) u104 104),Z6134,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z369,Z3864,Z7126,Z369⟩,⟨(R Z1205 u22 22),Z4704,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2238,(R (R Z5369 u22 22) u32 32),Z2238,Z2238⟩,⟨(R u116 Z3105 116),(R Z6363 u88 88),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4090 u76 76),Z7282,(R (R Z590 u28 28) u44 44)⟩,⟨Z1465,(R Z4855 u32 32),Z1465,Z1465⟩,⟨(R u49 Z2511 49),(R Z5657 u32 32),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R Z6610 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,Z6830,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4308 u22 22),Z7596,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z5072,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨Z2753,Z5962,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3718,(R (R Z7017 u44 44) u104 104),(R u65 Z227 65)⟩,⟨Z1064,(R Z4538 u32 32),(R Z7832 u104 104),Z1064⟩,⟨Z2112,(R Z5261 u32 32),Z2112,Z2112⟩,⟨Z2961,Z6174,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z3914,(R (R Z7153 u44 44) u104 104),(R u1 Z414 1)⟩,⟨Z1273,(R Z4738 u76 76),Z1273,Z1273⟩,⟨(R Z2316 u46 46),(R Z5406 u22 22),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3140 63),(R Z6423 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4130,Z7361,(R u79 Z659 79)⟩,⟨Z1500,Z4895,Z1500,Z1500⟩,⟨(R u113 Z2536 113),(R Z5731 u32 32),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),Z6671,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,Z6855,(R u65 Z70 65)⟩,⟨Z913,Z4360,(R (R Z7713 u44 44) u104 104),Z913⟩,⟨Z1923,Z5115,Z1923,Z1923⟩,⟨Z2794,Z6026,Z2794,Z2794⟩⟩,⟨⟨Z281,Z3763,Z7058,Z281⟩,⟨(R Z1123 u88 88),Z4632,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5310,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u90 Z3004 90),(R Z6215 u44 44),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z470,Z3998,(R Z7202 u88 88),Z470⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4773 u32 32),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u110 (R u102 Z2379 102) 110),(R Z5456 u32 32),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨Z3195,Z6534,Z3195,Z3195⟩⟩,⟨⟨Z708,Z4184,(R Z7439 u44 44),Z708⟩,⟨Z1540,(R Z4934 u76 76),Z1540,Z1540⟩,⟨(R u113 Z2572 113),(R Z5752 u32 32),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,Z6731,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,Z6890,(R u65 Z129 65)⟩,⟨Z964,Z4452,Z7746,Z964⟩,⟨Z2001,Z5179,Z2001,Z2001⟩,⟨(R u127 Z2846 127),(R Z6075 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3829,(R (R Z7088 u88 88) u104 104),(R u79 Z328 79)⟩,⟨Z1153,Z4668,Z1153,Z1153⟩,⟨(R u110 Z2179 110),(R Z5345 u22 22),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u127 Z3049 127),Z6286,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4038,Z7249,(R u15 Z518 15)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z4798 u22 22),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5501,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3221,Z6563,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z742 79),Z4232,(R (R Z7494 u88 88) u104 104),(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),(R Z4959 u76 76),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2634 113),Z5843,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,Z6753,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z6796 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z4286 u22 22),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u15 Z767 15)⟩,⟨Z1791,(R Z5043 u76 76),Z1791,Z1791⟩,⟨(R u49 Z2712 49),Z5870,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z194,Z3691,(R Z6957 u88 88),Z194⟩,⟨(R u116 (R u92 Z1016 92) 116),Z4502,Z7786,(R u116 (R u92 Z1016 92) 116)⟩,⟨Z2050,Z5215,Z2050,Z2050⟩,⟨(R u49 Z2926 49),(R Z6142 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z377,Z3874,(R Z7130 u104 104),Z377⟩,⟨Z1247,Z4712,Z1247,Z1247⟩,⟨Z2271,(R Z5390 u22 22),Z2271,Z2271⟩,⟨(R u92 Z3110 92),(R Z6371 u88 88),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4098 u76 76),(R Z7300 u104 104),(R u15 Z620 15)⟩,⟨Z1478,Z4876,Z1478,Z1478⟩,⟨(R u49 Z2524 49),(R Z5661 u32 32),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z6631 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,(R Z6834 u44 44),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4320,(R Z7617 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R (R Z5077 u22 22) u32 32),Z1885,Z1885⟩,⟨(R Z2775 u22 22),Z5990,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3733,(R Z7029 u44 44),(R u65 Z238 65)⟩,⟨Z1074,(R Z4545 u32 32),Z1074,Z1074⟩,⟨Z2125,(R Z5266 u32 32),Z2125,Z2125⟩,⟨Z2976,Z6193,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z437 65),Z3946,Z7161,(R u65 Z437 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z4746 u76 76),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2321,(R Z5411 u22 22),Z2321,Z2321⟩,⟨(R u127 Z3154 127),Z6442,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z676,Z4142,(R Z7381 u104 104),Z676⟩,⟨(R u90 Z1527 90),Z4900,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2540 113),(R Z5737 u32 32),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),(R Z6686 u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R Z6863 u104 104),(R u1 Z91 1)⟩,⟨Z935,Z4368,Z7721,Z935⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z5140 u32 32),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2801,Z6034,Z2801,Z2801⟩⟩,⟨⟨(R u102 Z288 102),Z3771,Z7067,(R u102 Z288 102)⟩,⟨Z1127,Z4640,Z1127,Z1127⟩,⟨Z2165,(R Z5315 u22 22),Z2165,Z2165⟩,⟨(R u90 Z3010 90),Z6231,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4006 u32 32),(R (R Z7208 u88 88) u104 104),(R Z483 u26 26)⟩,⟨(R u90 Z1334 90),Z4781,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u110 Z2386 110),(R Z5461 u32 32),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R Z3201 u46 46),Z6539,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4190 u22 22),(R Z7448 u44 44),(R u110 Z715 110)⟩,⟨(R u90 Z1544 90),(R (R Z4939 u22 22) u76 76),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2577 113),Z5823,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3372,Z6737,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z146,Z3642,Z6900,Z146⟩,⟨Z969,Z4464,(R Z7752 u104 104),Z969⟩,⟨Z2019,Z5187,Z2019,Z2019⟩,⟨(R u127 Z2852 127),Z6094,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3842,(R Z7094 u88 88),(R u79 Z340 79)⟩,⟨Z1174,Z4680,Z1174,Z1174⟩,⟨Z2189,(R Z5350 u22 22),Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6310,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4048,Z7255,(R u79 Z550 79)⟩,⟨(R u92 Z1427 92),Z4809,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2454,(R Z5601 u32 32),Z2454,Z2454⟩,⟨(R u63 Z3232 63),Z6568,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4241,(R (R Z7515 u88 88) u104 104),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5004 u32 32) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 Z2680 116),Z5849,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3436,(R Z6757 u104 104),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,Z6769,(R u1 Z6 1)⟩,⟨(R u79 Z751 79),Z4248,(R Z7525 u88 88),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5010 u32 32) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z5855,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u36 Z160 36),Z3661,(R Z6912 u44 44),(R u36 Z160 36)⟩,⟨Z982,(R Z4471 u32 32),(R Z7761 u44 44),Z982⟩,⟨(R Z2028 u104 104),(R Z5200 u22 22),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2879,Z6106,Z2879,Z2879⟩⟩,⟨⟨Z349,Z3854,(R Z7102 u44 44),Z349⟩,⟨Z1181,Z4692,Z1181,Z1181⟩,⟨Z2219,(R Z5360 u22 22),Z2219,Z2219⟩,⟨Z3071,(R Z6330 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R Z562 u76 76),(R Z4062 u76 76),(R Z7265 u104 104),(R Z562 u76 76)⟩,⟨(R u92 Z1438 92),Z4841,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R Z2479 u44 44),(R Z5607 u32 32),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3238 63),(R Z6582 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R (R Z6801 u44 44) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),(R Z4296 u22 22),(R Z7556 u88 88),(R u79 Z793 79)⟩,⟨(R Z1814 u100 100),(R Z5051 u76 76),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2733 113),Z5895,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3701,(R Z6994 u104 104),(R u1 Z206 1)⟩,⟨(R Z1046 u22 22),(R Z4524 u32 32),(R Z7802 u104 104),(R Z1046 u22 22)⟩,⟨Z2096,Z5245,Z2096,Z2096⟩,⟨(R u113 Z2946 113),(R Z6150 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3880,(R Z7140 u44 44),(R Z401 u104 104)⟩,⟨(R Z1260 u26 26),Z4726,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5398 u22 22),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u116 (R u92 Z3115 92) 116),(R (R Z6382 u44 44) u88 88),(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4112 u76 76),Z7331,(R u15 Z634 15)⟩,⟨Z1491,Z4882,Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z5700,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R Z6647 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,Z6842,(R u65 Z63 65)⟩,⟨(R Z888 u26 26),(R Z4328 u32 32),(R Z7690 u104 104),(R Z888 u26 26)⟩,⟨(R Z1896 u38 38),(R Z5084 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2781,(R Z6003 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z268 u22 22),Z3741,Z7043,(R Z268 u22 22)⟩,⟨Z1110,(R Z4551 u32 32),Z1110,Z1110⟩,⟨Z2135,Z5290,Z2135,Z2135⟩,⟨(R Z2987 u26 26),Z6202,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3976 u76 76),Z7178,(R u65 Z449 65)⟩,⟨(R u90 Z1323 90),(R Z4752 u22 22),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u110 Z2331 110),(R Z5416 u22 22),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3166 127),(R Z6506 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4164,(R Z7401 u88 88),(R Z694 u46 46)⟩,⟨(R u90 Z1532 90),(R Z4914 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2549 49),(R Z5742 u32 32),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3298 127),(R Z6717 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z6872,(R u65 Z115 65)⟩,⟨Z940,(R Z4427 u32 32),Z7735,Z940⟩,⟨(R u102 Z1969 102),(R Z5147 u32 32),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2823 63),Z6050,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z300,Z3814,Z7074,Z300⟩,⟨Z1133,Z4652,Z1133,Z1133⟩,⟨Z2171,(R Z5323 u22 22),Z2171,Z2171⟩,⟨(R u63 Z3023 63),Z6254,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4024,Z7217,(R u90 Z502 90)⟩,⟨(R Z1364 u28 28),(R (R Z4788 u22 22) u32 32),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5486,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u110 Z3213 110),Z6546,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z730 15),Z4195,(R Z7461 u104 104),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4946 u22 22) u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z5832,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,Z6742,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,Z6777,(R u1 Z18 1)⟩,⟨(R u79 Z757 79),(R Z4264 u22 22),(R Z7531 u88 88),(R u79 Z757 79)⟩,⟨(R u102 Z1757 102),(R Z5032 u76 76),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z5859,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨Z179,Z3670,(R Z6939 u104 104),Z179⟩,⟨(R u116 Z1000 116),Z4486,Z7770,(R u116 Z1000 116)⟩,⟨(R u36 Z2037 36),(R Z5204 u22 22),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2884 u52 52),Z6126,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z359,Z3861,Z7120,Z359⟩,⟨Z1201,Z4700,Z1201,Z1201⟩,⟨Z2230,(R (R Z5366 u22 22) u32 32),Z2230,Z2230⟩,⟨(R (R (R Z3096 u28 28) u44 44) u52 52),(R Z6350 u88 88),(R (R (R Z3096 u28 28) u44 44) u52 52),(R (R (R Z3096 u28 28) u44 44) u52 52)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4078 u32 32) u76 76),(R Z7276 u104 104),(R Z587 u44 44)⟩,⟨Z1454,(R Z4852 u32 32),Z1454,Z1454⟩,⟨(R Z2505 u104 104),Z5647,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3247 63),Z6597,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3514,(R Z6813 u44 44),Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4302 u22 22),(R Z7590 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1825 36),Z5069,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2744 113),Z5931,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R Z7004 u44 44),(R u65 Z221 65)⟩,⟨Z1053,(R Z4532 u32 32),(R Z7822 u104 104),Z1053⟩,⟨Z2108,Z5255,Z2108,Z2108⟩,⟨(R u113 Z2955 113),Z6167,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3885,Z7146,(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1267 90),(R Z4734 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2312,(R Z5402 u22 22),Z2312,Z2312⟩,⟨(R u63 Z3126 63),(R Z6398 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4125 u22 22),Z7356,(R u79 Z656 79)⟩,⟨Z1496,Z4889,Z1496,Z1496⟩,⟨(R u113 Z2533 113),(R Z5728 u32 32),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R Z6655 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,(R Z6849 u104 104),(R u65 Z67 65)⟩,⟨Z903,Z4354,(R Z7700 u44 44),Z903⟩,⟨(R u102 Z1901 102),Z5090,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2791 102),(R Z6011 u44 44),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3760,Z7052,(R (R Z273 u22 22) u38 38)⟩,⟨Z1120,Z4626,Z1120,Z1120⟩,⟨Z2146,Z5307,Z2146,Z2146⟩,⟨(R u90 Z2998 90),Z6210,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z459,(R Z3988 u22 22),Z7192,Z459⟩,⟨(R u92 (R u90 Z1327 90) 92),Z4765,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u110 Z2375 110),(R Z5443 u32 32),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3186,(R Z6514 u44 44),Z3186,Z3186⟩⟩,⟨⟨(R u110 Z704 110),Z4174,Z7417,(R u110 Z704 110)⟩,⟨(R u90 Z1537 90),(R Z4929 u76 76),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z5749 u32 32),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3318,Z6723,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z6883,(R u65 Z126 65)⟩,⟨Z950,Z4442,(R Z7741 u104 104),Z950⟩,⟨Z1978,Z5174,Z1978,Z1978⟩,⟨(R u127 Z2837 127),Z6064,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3826,(R Z7084 u88 88),(R u15 Z314 15)⟩,⟨Z1142,Z4660,Z1142,Z1142⟩,⟨(R u110 Z2175 110),(R Z5340 u22 22),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u63 Z3036 63),(R Z6267 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,Z4032,(R Z7241 u104 104),Z512⟩,⟨(R u92 Z1376 92),(R Z4795 u22 22),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5492,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3218,(R Z6551 u44 44),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z735 15),(R Z4211 u32 32),Z7478,(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4950 u22 22) u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z5836,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3412,Z6748,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R Z6788 u44 44),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),(R (R Z4272 u22 22) u32 32),(R (R Z7539 u88 88) u104 104),(R u15 Z762 15)⟩,⟨(R u36 Z1771 36),(R Z5040 u76 76),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2705 49),Z5866,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3684,(R Z6951 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R u92 Z1010 92),Z4496,(R (R Z7777 u44 44) u104 104),(R u92 Z1010 92)⟩,⟨(R u36 Z2047 36),Z5210,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2912,Z6135,Z2912,Z2912⟩⟩,⟨⟨Z372,Z3866,Z7127,Z372⟩,⟨(R (R Z1206 u22 22) u32 32),Z4706,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2240,(R (R Z5370 u22 22) u32 32),Z2240,Z2240⟩,⟨(R u116 (R u92 Z3106 92) 116),(R Z6364 u88 88),(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4092 u76 76),(R Z7285 u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1470,(R Z4856 u32 32),Z1470,Z1470⟩,⟨(R u49 Z2514 49),(R Z5658 u32 32),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),(R Z6611 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,Z6831,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4310 u22 22),Z7604,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5073 u22 22),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨Z2755,Z5963,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R Z7020 u104 104),(R u65 Z232 65)⟩,⟨Z1070,(R Z4540 u32 32),(R Z7835 u44 44),Z1070⟩,⟨Z2113,(R Z5262 u32 32),Z2113,Z2113⟩,⟨Z2965,(R Z6178 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z3922,(R Z7156 u104 104),(R u1 Z415 1)⟩,⟨Z1287,(R Z4739 u76 76),Z1287,Z1287⟩,⟨(R Z2317 u46 46),(R Z5407 u22 22),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3151 127),Z6426,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4132,(R Z7365 u44 44),(R u79 Z660 79)⟩,⟨Z1510,Z4896,Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z5734 u32 32),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z6672,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3561,(R Z6856 u104 104),(R u65 Z71 65)⟩,⟨Z917,Z4362,(R Z7716 u104 104),Z917⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z5116 u32 32),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u102 Z2795 102),Z6027,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3764,(R Z7061 u104 104),(R u102 Z283 102)⟩,⟨(R Z1124 u88 88),Z4634,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5311,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u90 Z3006 90),Z6226,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z472,Z4000,(R Z7204 u88 88),Z472⟩,⟨(R u90 Z1331 90),Z4776,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z5457 u32 32),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R Z3198 u46 46),Z6535,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u110 Z710 110),Z4186,Z7445,(R u110 Z710 110)⟩,⟨Z1541,(R Z4935 u76 76),Z1541,Z1541⟩,⟨(R u113 Z2573 113),Z5818,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3326,Z6732,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,Z6891,(R u65 Z130 65)⟩,⟨Z965,Z4456,Z7747,Z965⟩,⟨Z2002,Z5183,Z2002,Z2002⟩,⟨(R u127 Z2847 127),Z6079,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,(R Z7089 u88 88),(R u79 Z331 79)⟩,⟨Z1154,Z4672,Z1154,Z1154⟩,⟨(R u110 Z2180 110),(R Z5346 u22 22),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 Z3050 127),Z6290,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4040,(R Z7250 u104 104),(R u15 Z519 15)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4801,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5502,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3222 110),Z6564,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z743 79),Z4236,(R (R Z7496 u44 44) u88 88),(R u79 Z743 79)⟩,⟨Z1659,(R (R Z4980 u32 32) u76 76),Z1659,Z1659⟩,⟨(R u113 Z2635 113),Z5844,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,Z6754,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R Z6797 u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R Z4288 u22 22),(R (R Z7550 u88 88) u104 104),(R u79 Z786 79)⟩,⟨Z1808,(R Z5047 u76 76),Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z5879,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3692,(R Z6964 u104 104),(R u1 Z195 1)⟩,⟨Z1023,Z4504,(R Z7789 u44 44),Z1023⟩,⟨(R Z2054 u38 38),Z5218,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2927 49),(R Z6143 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z378,Z3875,(R Z7132 u44 44),Z378⟩,⟨Z1248,Z4716,Z1248,Z1248⟩,⟨Z2274,(R Z5393 u22 22),Z2274,Z2274⟩,⟨(R u116 Z3111 116),(R (R Z6374 u88 88) u104 104),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4100 u76 76),(R Z7309 u88 88),(R u15 Z621 15)⟩,⟨Z1479,Z4878,Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R Z5662 u32 32),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R Z6632 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,Z6837,(R u1 Z43 1)⟩,⟨Z864,Z4322,Z7622,Z864⟩,⟨Z1886,(R Z5080 u22 22),Z1886,Z1886⟩,⟨(R (R Z2776 u22 22) u38 38),Z5991,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R Z7030 u44 44),(R u65 Z239 65)⟩,⟨Z1075,(R Z4546 u32 32),Z1075,Z1075⟩,⟨Z2130,(R Z5267 u32 32),Z2130,Z2130⟩,⟨Z2977,Z6194,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),Z3951,(R Z7165 u44 44),(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z4747 u76 76),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u110 Z2326 110),(R Z5412 u22 22),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3162 127),Z6446,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z682,(R Z4146 u32 32),(R Z7382 u104 104),Z682⟩,⟨Z1528,Z4901,Z1528,Z1528⟩,⟨Z2541,(R Z5738 u32 32),Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z6687 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3579,(R (R Z6864 u44 44) u104 104),(R u1 Z92 1)⟩,⟨Z936,Z4422,Z7722,Z936⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5141 u32 32),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z2806,Z6035,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z289 102),Z3773,(R Z7068 u88 88),(R u102 Z289 102)⟩,⟨(R Z1128 u88 88),Z4644,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2166,(R (R Z5316 u22 22) u32 32),Z2166,Z2166⟩,⟨(R u90 Z3011 90),Z6234,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4008 u32 32),(R Z7209 u88 88),(R Z484 u26 26)⟩,⟨(R u90 Z1339 90),Z4782,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z5462 u32 32),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3208,Z6540,Z3208,Z3208⟩⟩,⟨⟨(R u110 Z716 110),(R Z4191 u22 22),Z7451,(R u110 Z716 110)⟩,⟨(R u90 Z1545 90),(R (R Z4940 u22 22) u76 76),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2594,Z5824,Z2594,Z2594⟩,⟨Z3375,Z6738,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z152,Z3651,(R Z6903 u88 88),Z152⟩,⟨Z970,Z4466,(R Z7753 u104 104),Z970⟩,⟨Z2022,(R Z5193 u22 22),Z2022,Z2022⟩,⟨Z2855,Z6098,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3845,Z7097,(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),Z4682,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2209,(R Z5351 u22 22),Z2209,Z2209⟩,⟨(R u127 Z3061 127),Z6318,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4052 u76 76),Z7256,(R u79 Z551 79)⟩,⟨(R u92 Z1429 92),Z4811,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R (R Z2475 u44 44) u46 46),(R Z5602 u32 32),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u63 Z3233 63),Z6571,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4243,(R (R Z7517 u44 44) u88 88),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5005 u32 32) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 Z2684 116),Z5850,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3437,(R Z6759 u44 44),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3455,Z6770,(R u1 Z7 1)⟩,⟨(R u79 Z752 79),(R Z4254 u22 22),(R (R Z7526 u44 44) u88 88),(R u79 Z752 79)⟩,⟨Z1712,(R (R Z5011 u32 32) u76 76),Z1712,Z1712⟩,⟨(R u116 Z2695 116),Z5856,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u36 Z161 36),Z3665,Z6921,(R u36 Z161 36)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4472 u32 32),(R Z7762 u44 44),(R (R Z994 u28 28) u52 52)⟩,⟨Z2029,(R Z5201 u22 22),Z2029,Z2029⟩,⟨(R Z2880 u52 52),Z6110,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z353,Z3858,Z7106,Z353⟩,⟨Z1188,Z4694,Z1188,Z1188⟩,⟨Z2223,(R Z5361 u22 22),Z2223,Z2223⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6331 u44 44),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z567,(R Z4072 u76 76),(R Z7267 u44 44),Z567⟩,⟨(R u92 (R Z1445 u76 76) 92),Z4845,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u110 Z2492 110),Z5635,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R u63 Z3239 63),(R Z6583 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R Z6804 u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z794 79),(R Z4297 u22 22),(R (R Z7559 u44 44) u88 88),(R u79 Z794 79)⟩,⟨(R Z1815 u100 100),(R Z5057 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2738 113),(R Z5899 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3703,(R Z6996 u44 44),(R u1 Z207 1)⟩,⟨(R Z1048 u22 22),(R Z4527 u32 32),(R Z7810 u44 44),(R Z1048 u22 22)⟩,⟨Z2104,Z5246,Z2104,Z2104⟩,⟨(R u113 Z2947 113),(R Z6151 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3881,Z7143,(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1262 90),Z4728,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5399 u22 22),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u116 (R u92 Z3117 92) 116),(R (R Z6383 u44 44) u88 88),(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4116 u76 76),(R Z7346 u104 104),(R u79 Z646 79)⟩,⟨Z1493,Z4884,Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z5702,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R Z6651 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,(R Z6843 u44 44),(R u65 Z64 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4340,(R Z7692 u44 44),(R (R Z889 u22 22) u26 26)⟩,⟨Z1897,(R Z5085 u22 22),Z1897,Z1897⟩,⟨(R u102 Z2782 102),Z6007,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3756,(R Z7046 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1111,(R Z4552 u32 32),Z1111,Z1111⟩,⟨Z2136,Z5295,Z2136,Z2136⟩,⟨(R Z2989 u26 26),Z6203,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z3980,(R Z7181 u104 104),(R u65 Z450 65)⟩,⟨(R u90 Z1324 90),(R Z4757 u32 32),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2339,(R Z5417 u22 22),Z2339,Z2339⟩,⟨Z3175,(R Z6507 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R Z695 u46 46),Z4166,(R (R Z7404 u88 88) u104 104),(R Z695 u46 46)⟩,⟨(R u90 Z1533 90),(R (R Z4921 u22 22) u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2550 49),(R Z5743 u32 32),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3299 127),Z6720,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z6873,(R u65 Z116 65)⟩,⟨Z941,(R Z4428 u32 32),(R Z7736 u44 44),Z941⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5167,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u63 Z2824 63),Z6058,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3816,(R Z7077 u44 44),(R u15 Z305 15)⟩,⟨Z1135,Z4654,Z1135,Z1135⟩,⟨Z2172,(R Z5324 u22 22),Z2172,Z2172⟩,⟨(R u63 Z3024 63),Z6255,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4026,(R Z7222 u44 44),(R u90 Z504 90)⟩,⟨(R Z1366 u28 28),(R Z4791 u22 22),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u110 Z2397 110),Z5488,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3214,Z6547,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z731 15),Z4204,(R (R Z7469 u44 44) u104 104),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4947 u22 22) u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5833,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3395,(R Z6743 u44 44),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,Z6778,(R u65 Z19 65)⟩,⟨Z758,(R Z4266 u22 22),(R (R Z7532 u88 88) u104 104),Z758⟩,⟨(R Z1762 u100 100),(R Z5037 u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z5863,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R Z188 u76 76),Z3680,(R Z6948 u88 88),(R Z188 u76 76)⟩,⟨(R u92 Z1004 92),Z4488,(R Z7771 u44 44),(R u92 Z1004 92)⟩,⟨Z2038,(R Z5205 u22 22),Z2038,Z2038⟩,⟨(R u116 Z2886 116),Z6130,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z365,Z3862,(R Z7121 u104 104),Z365⟩,⟨(R (R Z1203 u22 22) u32 32),Z4701,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2236,(R (R Z5367 u22 22) u32 32),Z2236,Z2236⟩,⟨(R (R (R Z3097 u28 28) u44 44) u52 52),(R Z6358 u88 88),(R (R (R Z3097 u28 28) u44 44) u52 52),(R (R (R Z3097 u28 28) u44 44) u52 52)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4079 u32 32) u76 76),(R Z7277 u104 104),(R (R Z588 u28 28) u44 44)⟩,⟨Z1456,(R Z4853 u32 32),Z1456,Z1456⟩,⟨(R u49 Z2509 49),(R Z5655 u32 32),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),Z6599,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,Z6817,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4304 u22 22),(R Z7592 u44 44),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1831 36),Z5070,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2745 113),(R Z5935 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3713,(R Z7009 u104 104),(R u65 Z225 65)⟩,⟨Z1058,(R Z4534 u32 32),(R (R Z7825 u44 44) u104 104),Z1058⟩,⟨Z2109,Z5256,Z2109,Z2109⟩,⟨(R u113 Z2956 113),Z6168,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,Z3886,Z7151,Z406⟩,⟨(R u90 Z1268 90),(R (R Z4735 u22 22) u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2313,(R Z5403 u22 22),Z2313,Z2313⟩,⟨(R u63 Z3127 63),(R Z6399 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4126 u22 22),(R Z7357 u44 44),(R u79 Z657 79)⟩,⟨Z1497,Z4890,Z1497,Z1497⟩,⟨(R u113 Z2534 113),(R Z5729 u32 32),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),Z6667,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,Z6850,(R u65 Z68 65)⟩,⟨(R u90 Z905 90),Z4356,(R Z7705 u104 104),(R u90 Z905 90)⟩,⟨(R u102 Z1905 102),(R Z5091 u32 32),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2792,(R Z6012 u44 44),Z2792,Z2792⟩⟩,⟨⟨Z275,Z3761,Z7055,Z275⟩,⟨Z1121,Z4628,Z1121,Z1121⟩,⟨Z2156,Z5308,Z2156,Z2156⟩,⟨(R u90 Z3001 90),Z6211,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z460,Z3990,(R Z7195 u104 104),Z460⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z4768 u22 22),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u110 (R u102 Z2376 102) 110),Z5447,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨Z3188,Z6526,Z3188,Z3188⟩⟩,⟨⟨Z705,Z4176,Z7422,Z705⟩,⟨(R u90 Z1538 90),(R Z4930 u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z5750 u32 32),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3323,(R Z6724 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,Z6884,(R u65 Z127 65)⟩,⟨Z960,Z4444,Z7742,Z960⟩,⟨Z1980,Z5175,Z1980,Z1980⟩,⟨(R u127 Z2840 127),Z6067,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3827,(R Z7085 u88 88),(R u15 Z317 15)⟩,⟨Z1145,Z4662,Z1145,Z1145⟩,⟨Z2176,(R (R Z5341 u22 22) u32 32),Z2176,Z2176⟩,⟨(R u63 Z3037 63),Z6270,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4034,(R Z7243 u44 44),(R u15 Z513 15)⟩,⟨Z1381,(R Z4796 u22 22),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5493,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u110 Z3219 110),Z6561,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4212 u32 32),(R Z7481 u44 44),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z4951 u22 22) u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z5838,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,Z6749,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z6792,(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R Z4282 u22 22),(R (R Z7541 u44 44) u88 88),(R u15 Z763 15)⟩,⟨(R u36 Z1772 36),(R Z5041 u76 76),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2706 49),Z5867,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3686,(R (R Z6952 u88 88) u104 104),(R (R Z192 u76 76) u100 100)⟩,⟨(R u116 (R u92 Z1011 92) 116),Z4498,(R Z7780 u104 104),(R u116 (R u92 Z1011 92) 116)⟩,⟨(R u36 Z2048 36),(R Z5211 u32 32),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2920 49),Z6138,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z374,Z3868,Z7128,Z374⟩,⟨(R (R Z1208 u22 22) u32 32),Z4708,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2241,(R (R Z5371 u22 22) u32 32),Z2241,Z2241⟩,⟨(R u116 Z3108 116),(R Z6366 u88 88),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z618,(R Z4094 u76 76),(R Z7286 u44 44),Z618⟩,⟨Z1471,(R Z4857 u32 32),Z1471,Z1471⟩,⟨(R u49 Z2515 49),(R Z5659 u32 32),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),Z6626,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3525,(R Z6832 u104 104),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4312 u22 22),Z7611,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5075 u22 22),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2764,Z5966,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z3721,(R Z7021 u104 104),(R u65 Z233 65)⟩,⟨Z1071,(R Z4542 u32 32),(R Z7836 u44 44),Z1071⟩,⟨Z2119,(R Z5264 u32 32),Z2119,Z2119⟩,⟨Z2966,Z6182,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z426 1),(R Z3930 u32 32),(R Z7157 u104 104),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z4740 u32 32) u76 76),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R Z2318 u46 46),(R Z5408 u22 22),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3152 127),(R Z6430 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,Z4138,(R Z7370 u104 104),Z669⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),Z4897,(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2538 113),(R Z5735 u32 32),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),(R Z6682 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z87,Z3572,(R Z6858 u44 44),Z87⟩,⟨Z922,Z4364,(R Z7717 u104 104),Z922⟩,⟨(R u102 Z1956 102),Z5126,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2798 102),Z6030,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3765,Z7062,(R u102 Z286 102)⟩,⟨(R Z1125 u88 88),Z4636,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u110 Z2163 110),Z5312,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u90 Z3007 90),Z6227,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z474,Z4002,(R Z7205 u88 88),Z474⟩,⟨(R u90 Z1332 90),Z4777,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z5458 u32 32),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3199,Z6536,Z3199,Z3199⟩⟩,⟨⟨(R u110 Z713 110),Z4188,(R Z7446 u104 104),(R u110 Z713 110)⟩,⟨Z1542,(R Z4936 u76 76),Z1542,Z1542⟩,⟨(R u113 Z2574 113),Z5819,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3327,(R Z6734 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3639,(R Z6894 u104 104),Z139⟩,⟨Z966,Z4458,(R Z7748 u104 104),Z966⟩,⟨Z2015,Z5185,Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R Z6082 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3831,(R (R Z7090 u44 44) u88 88),(R u79 Z334 79)⟩,⟨Z1167,Z4676,Z1167,Z1167⟩,⟨(R u110 Z2181 110),(R Z5348 u22 22),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3051 127),(R Z6294 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4044,Z7251,(R u15 Z529 15)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z4802 u32 32),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5506,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3223 110),Z6566,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z744 79),Z4238,(R Z7500 u88 88),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4984 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z5845,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3433,Z6755,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R Z6798 u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R Z4290 u22 22),(R (R Z7551 u88 88) u104 104),(R u79 Z787 79)⟩,⟨Z1809,(R Z5048 u76 76),Z1809,Z1809⟩,⟨(R u113 Z2727 113),Z5883,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3694,Z6970,(R u1 Z199 1)⟩,⟨Z1037,Z4510,(R Z7797 u104 104),Z1037⟩,⟨Z2083,Z5220,Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R Z6144 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z380,Z3876,Z7136,Z380⟩,⟨(R Z1256 u26 26),Z4718,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2280,(R Z5394 u22 22),Z2280,Z2280⟩,⟨(R u116 (R u92 Z3112 92) 116),(R (R Z6375 u88 88) u104 104),(R u116 (R u92 Z3112 92) 116),(R u116 (R u92 Z3112 92) 116)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4104 u76 76),(R Z7310 u88 88),(R u15 Z622 15)⟩,⟨Z1481,Z4879,Z1481,Z1481⟩,⟨(R u113 Z2526 113),Z5683,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R (R Z6634 u44 44) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,Z6838,(R u1 Z44 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4325 u32 32),(R Z7626 u44 44),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1892 u38 38),(R Z5081 u22 22),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z5994,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z247,Z3737,Z7037,Z247⟩,⟨Z1107,(R Z4547 u32 32),Z1107,Z1107⟩,⟨Z2131,Z5287,Z2131,Z2131⟩,⟨Z2979,Z6195,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z441 65),Z3955,(R Z7166 u44 44),(R u65 Z441 65)⟩,⟨(R u90 Z1320 90),(R Z4748 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u110 Z2327 110),(R Z5413 u22 22),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3163 127),Z6494,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z688,(R Z4148 u32 32),Z7387,Z688⟩,⟨Z1529,Z4902,Z1529,Z1529⟩,⟨(R u49 Z2546 49),(R Z5739 u32 32),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),Z6711,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R Z6867 u104 104),(R u1 Z100 1)⟩,⟨Z937,Z4424,(R Z7725 u44 44),Z937⟩,⟨(R u102 Z1960 102),(R Z5144 u32 32),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2811 63),Z6038,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3774,Z7069,(R u102 Z292 102)⟩,⟨Z1129,Z4646,Z1129,Z1129⟩,⟨(R u110 Z2167 110),(R Z5319 u22 22),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3012,(R Z6238 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u90 Z491 90),Z4018,(R (R Z7210 u44 44) u88 88),(R u90 Z491 90)⟩,⟨Z1341,(R Z4784 u22 22),Z1341,Z1341⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z5463 u32 32),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u110 Z3209 110),(R Z6542 u104 104),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z718,(R Z4192 u22 22),Z7452,Z718⟩,⟨Z1550,(R (R (R Z4941 u22 22) u32 32) u76 76),Z1550,Z1550⟩,⟨(R u49 Z2607 49),Z5828,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3376,Z6739,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3652,Z6907,(R u36 Z156 36)⟩,⟨Z971,Z4468,(R Z7754 u44 44),Z971⟩,⟨(R Z2024 u104 104),(R Z5195 u22 22),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2859,Z6099,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3847,Z7098,(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),Z4684,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z5352 u22 22) u32 32),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3062 127),(R Z6322 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4056 u76 76),(R Z7258 u104 104),(R u79 Z555 79)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z4827 u32 32),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z5604 u32 32),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u63 Z3235 63),(R Z6574 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4244,(R Z7522 u88 88),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5007 u32 32) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2686 116),Z5851,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3439,Z6762,Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38226 ok38226)
