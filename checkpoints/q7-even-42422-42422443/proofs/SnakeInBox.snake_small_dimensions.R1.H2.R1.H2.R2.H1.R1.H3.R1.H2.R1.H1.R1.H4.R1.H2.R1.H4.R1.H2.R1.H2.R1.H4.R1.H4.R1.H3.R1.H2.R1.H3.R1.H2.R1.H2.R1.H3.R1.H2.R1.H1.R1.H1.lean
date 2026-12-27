import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s35629 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 118754504335448) (lf 57349)) (node (lf 1368103) (lf 981883680853491747) (lf 9002920936257845018680) (lf 1368103)) (node (lf 15638012101) (lf 15034024032) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425608) (lf 122604942032908) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1138699) (lf 3260743) (lf 7748515291257270468616) (lf 1138699)) (node (lf 11745468561) (lf 1008926174237950042) (lf 1098989367538319434) (lf 11745468561)) (node (lf 63227757764691) (lf 837765193840148526) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577896691) (lf 118760074313764) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187981) (lf 3228021) (lf 828755793682972708) (lf 1187981)) (node (lf 93696104730989123407757334) (lf 117658213859356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 1135009369000771642) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 909832140035276850) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8043618171440365453450) (lf 1080971123422527516) (lf 990883183661121574) (lf 8043618171440365453450)) (node (lf 95509714830349899919687724) (lf 9298167905236374257692) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 942183) (lf 1080983764853276756) (lf 942183) (lf 942183)) (node (lf 974959) (lf 1004421477313478724) (lf 974959) (lf 974959)))) (node (node (node (lf 1138823) (lf 3309863) (lf 127550597431391) (lf 1138823)) (node (lf 1400875) (lf 927843788759089210) (lf 990899676335603772) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 131955757547606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126030764498567338) (lf 1004410478438940684) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1155085) (lf 3277139) (lf 76969840771084) (lf 1155085)) (node (lf 63225878437907) (lf 702640711002193936) (lf 1099005860212736104) (lf 63225878437907)) (node (lf 48933972369477) (lf 9297996781644673400884) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306045013) (lf 860285396503117862) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161240211) (lf 3359103) (lf 909828284765110308) (lf 14161240211)) (node (lf 1405158271937331252) (lf 6862999529118679597084) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9224371956933029609626) (lf 1008919572671742016) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812229816) (lf 1004411580903374904) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270363) (lf 1335360) (lf 8117450191423830261802) (lf 270363)) (node (lf 96718788228421268288241696) (lf 11677466670) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 107764958093380) (lf 1990851) (lf 1990851)) (node (lf 1958111) (lf 1004418178912763974) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1122437) (lf 3424565) (lf 74770817515528) (lf 1122437)) (node (lf 8633913991695816810658) (lf 138549404860480) (lf 1098999263142838332) (lf 8633913991695816810658)) (node (lf 120959836651660) (lf 810742495222071340) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449960527) (lf 1044940126306500620) (lf 7449960527) (lf 7449960527))) (node (node (lf 95117487743109) (lf 3318163) (lf 7231925394598193938444) (lf 95117487743109)) (node (lf 8929061900174174208146) (lf 774698305040252944) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 47834326425623) (lf 981883680853753908) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863540) (lf 972868785353195558) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1499287) (lf 837759150552727568) (lf 945863679390810148) (lf 1499287)) (node (lf 94905178124558541550665754) (lf 7896044218846057807900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 119860189937748) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315739) (lf 107764957872188) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564827) (lf 16644595832) (lf 1098976173398392882) (lf 1564827)) (node (lf 11953940565910645915652) (lf 138550545711156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 134155989721284) (lf 860288693024784392) (lf 134155989721284) (lf 134155989721284)) (node (lf 17249050865) (lf 1004421477716131914) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 7453313342881852227592) (lf 13355835527)) (node (lf 11611226252) (lf 117653516222531) (lf 972885278900027460) (lf 11611226252)) (node (lf 15101190345) (lf 1135001672419377196) (lf 15101190345) (lf 15101190345)) (node (lf 70926084186217) (lf 122607894986788) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706443) (lf 3309929) (lf 7748515293456293724172) (lf 13892706443)) (node (lf 11363716799950966136868) (lf 963849490866536464) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 66526426882133) (lf 1008906378532094006) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880247) (lf 1004418177033715754) (lf 16577880247) (lf 16577880247))) (node (node (lf 14563942537) (lf 878296495806578716) (lf 1098997064119549988) (lf 14563942537)) (node (lf 33539064504349) (lf 1117002669220626460) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827031) (lf 1135020364117213262) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672121417788) (lf 127558314950716) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15100813469) (lf 878301994572759086) (lf 972878680487854136) (lf 15100813469)) (node (lf 127007083520135) (lf 131953878499386) (lf 127007083520135) (lf 127007083520135)) (node (lf 1908841) (lf 1004418174752014344) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 990907373118521426) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548869) (lf 3440927) (lf 1099000919121363032) (lf 548869)) (node (lf 10847144907794593103878) (lf 1135006070465912884) (lf 9002956965054864048184) (lf 10847144907794593103878)) (node (lf 15638143177) (lf 13825114190) (lf 15638143177) (lf 15638143177)) (node (lf 8255283307) (lf 860280996711710732) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033271307) (lf 3195211) (lf 882780301003620360) (lf 5033271307)) (node (lf 11678351504) (lf 1080987066810892384) (lf 9002984000946279481426) (lf 11678351504)) (node (lf 63228026183699) (lf 6863008549512073887796) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880275) (lf 120952655151140) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422740499) (lf 3252619) (lf 1044928579017981988) (lf 3422740499)) (node (lf 135802102669479) (lf 136349911810076) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 8265069188806141919290) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 990896933328093234) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478020867438799962124) (lf 13087637548) (lf 7969876236634862157862) (lf 10478020867438799962124)) (node (lf 1564735) (lf 100067101294636) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1135030259721961556) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 1044942872669577284) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204363) (lf 3309867) (lf 134153237332076) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 981886984287633466) (lf 1044943972181000252) (lf 90068884478223274941366282)) (node (lf 14698504331) (lf 136354072559706) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930605) (lf 909832137485139980) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887580933094851559428) (lf 3424599) (lf 1044912086343516172) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 9297861653864642740240) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158341) (lf 981883680853590068) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389300) (lf 105014501015590) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12147990675) (lf 3506559) (lf 1044936275599491108) (lf 12147990675)) (node (lf 136901614297269) (lf 7896017197248293535772) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057755) (lf 138546787287104) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 972882535221231672) (lf 2056315) (lf 2056315))) (node (node (lf 221207) (lf 1638467) (lf 828760191998033970) (lf 221207)) (node (lf 565315) (lf 138550143057966) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 860264503768612872) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 990900776048754758) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1613957) (lf 3506487) (lf 1098953083654012936) (lf 1613957)) (node (lf 1417261) (lf 119860190797914) (lf 8117459212916736180292) (lf 1417261)) (node (lf 12322920488879339945998) (lf 819749694476828716) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 76973062479884) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049477) (lf 3473761) (lf 7231952416195958210572) (lf 95118293049477)) (node (lf 31339638579237) (lf 9297969740255699828752) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415315) (lf 8265105214304626065460) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 1044940128051331110) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 927848735286345744) (lf 107759387836452) (lf 12282159239)) (node (lf 138001260109979) (lf 109961632284700) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980386013) (lf 138551887888468) (lf 16980386013) (lf 16980386013)) (node (lf 16846119099) (lf 122608834625596) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826967) (lf 16913031292) (lf 8560172053591711318066) (lf 1826967)) (node (lf 1026930679425286276) (lf 12214501430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 74773166522376) (lf 7986798631) (lf 7986798631)) (node (lf 1157563659344281824) (lf 1044946177043005514) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 8560117987306438590472) (lf 7305658333200028598407)) (node (lf 11142328850567594852390) (lf 119859854393428) (lf 1044942872938086468) (lf 11142328850567594852390)) (node (lf 1843401) (lf 1008916279237279788) (lf 1843401) (lf 1843401)) (node (lf 1657395039200706664) (lf 107764957872164) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 7969939272735994298380) (lf 7600842263877932630150)) (node (lf 16443187381) (lf 1134986279256752144) (lf 16443187381) (lf 16443187381)) (node (lf 1549291054346977364) (lf 8265069186607118663734) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2039929) (lf 105014769844266) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 109964250284060) (lf 1099005860212703268) (lf 3959660571)) (node (lf 68723570860061) (lf 8265069172313467502620) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738600517664) (lf 9298122896727891165262) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1153060609606975708) (lf 134155384815676) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 303139) (lf 963877534318641198) (lf 1098979471933276216) (lf 303139)) (node (lf 8486430125394151096454) (lf 13825065024) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044900) (lf 990896930509520904) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326217) (lf 115461539594322) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 120959097733212) (lf 155659)) (node (lf 127005875364007) (lf 107214598209590) (lf 9002983986652628320312) (lf 127005875364007)) (node (lf 8560262138234951729288) (lf 138552290541646) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8255266891) (lf 860288693293219852) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476770955) (lf 3342667) (lf 8117513223126915891208) (lf 11476770955)) (node (lf 16107552912) (lf 1135030264486920288) (lf 1098993765584830546) (lf 16107552912)) (node (lf 102158438020455122562727954) (lf 9297978767246163886132) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 127558314950692) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 3187075) (lf 882803388063301668) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 6862963500321660567580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 9298167921729048674362) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238745) (lf 122607492759602) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164998020038606860) (lf 12080930868) (lf 7231952432688632627242) (lf 10478164998020038606860)) (node (lf 516143) (lf 11543412780) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 9298167937122211463254) (lf 1876131) (lf 1876131)) (node (lf 2105535) (lf 122608700719172) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 6789032397843495747592) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 1080966176089964602) (lf 1044950569250865212) (lf 129204361732267)) (node (lf 1663117) (lf 136355548954736) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314407980) (lf 945832893937762316) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9887652997286160605188) (lf 3277145) (lf 747674511205515276) (lf 9887652997286160605188)) (node (lf 102816485367955) (lf 102264245534736) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327672045637) (lf 109963243061300) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320629) (lf 1004410480183771174) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147990661) (lf 13086916643) (lf 108856349261860) (lf 12147990661)) (node (lf 1531963) (lf 9297969746852769595420) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 1117015860944044096) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332411) (lf 1004423675531460664) (lf 8255332411) (lf 8255332411))) (node (node (lf 86441664369572614215221262) (lf 1597524) (lf 8117396152626348228658) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 13423247412) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 74773166325768) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 108864469827654) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 8117333079141820743688) (lf 2617319431)) (node (lf 33538124898317) (lf 138551888470140) (lf 8117477227315245695044) (lf 33538124898317)) (node (lf 16040714439) (lf 8043618180232095678508) (lf 16040714439) (lf 16040714439)) (node (lf 16040943823) (lf 91265840758820) (lf 16040943823) (lf 16040943823))) (node (node (lf 6346382602072256233604) (lf 3162467) (lf 828739304498331660) (lf 6346382602072256233604)) (node (lf 64324987412517) (lf 79170474868752) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 9298140896832749518900) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 1098983323579875366) (lf 7986798679) (lf 7986798679))) (node (node (lf 1515671) (lf 981891930814890000) (lf 1098987168514752548) (lf 1515671)) (node (lf 1126004372998078618) (lf 1008892084880932892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520860) (lf 1117012567778066522) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732019261) (lf 122609640030268) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 2214830097) (lf 878304193461829676) (lf 9002983983354093436978) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 131953610063926) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257863) (lf 1004410478170505224) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 111057922941002) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188959098322862084) (lf 3195205) (lf 909801896486076424) (lf 1188959098322862084)) (node (lf 11745452175) (lf 136347495596067) (lf 8117513257211776352326) (lf 11745452175)) (node (lf 1843345) (lf 1008900880974118956) (lf 1843345) (lf 1843345)) (node (lf 1974505) (lf 108858027065380) (lf 1974505) (lf 1974505))) (node (node (lf 1224996691971784716) (lf 3375473) (lf 972854492574449676) (lf 1224996691971784716)) (node (lf 31339772796951) (lf 95667980976156) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101272279) (lf 9150593966940080570422) (lf 15101272279) (lf 15101272279)) (node (lf 66528306077753) (lf 105015306321970) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361547) (lf 85767544659996) (lf 828753594928267302) (lf 10537361547)) (node (lf 35738221912093) (lf 1008892084881096732) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101305049) (lf 9150593980134220103758) (lf 15101305049) (lf 15101305049)) (node (lf 139105000128732) (lf 909834889686761540) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1368227) (lf 878301994975412276) (lf 7969876246530466807864) (lf 1368227)) (node (lf 119310502125765) (lf 15033172032) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803303) (lf 1044909887320743944) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326221) (lf 1099000918718709842) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1098999268176199772) (lf 1138821)) (node (lf 1035927981531652258) (lf 1080971125167358006) (lf 1098979471933669432) (lf 1035927981531652258)) (node (lf 12175328519692063694914) (lf 16643981396) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 76972189777932) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3539279) (lf 9003001974662858768392) (lf 11476885643)) (node (lf 30240126951443) (lf 1135043458626453624) (lf 1044953868054364248) (lf 30240126951443)) (node (lf 1089988771729391762) (lf 7896044232040197341236) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329415253) (lf 134153237332004) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1728659) (lf 3416479) (lf 1098976173398310948) (lf 1728659)) (node (lf 35737953558581) (lf 8264916049926136627228) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407790235) (lf 136352864600128) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956185273) (lf 882810542673657912) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805813389) (lf 13087719478) (lf 990885382684377130) (lf 10805813389)) (node (lf 35738222010401) (lf 131952938975276) (lf 35738222010401) (lf 35738222010401)) (node (lf 1892515) (lf 9298276029010826690656) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 909835989198389318) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 630578721870413832) (lf 2483134469)) (node (lf 102816082649227) (lf 5637693504) (lf 118754504278076) (lf 102816082649227)) (node (lf 1810629) (lf 6715398563727063498796) (lf 1810629) (lf 1810629)) (node (lf 7584211051) (lf 1004421473555382284) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293049483) (lf 3539291) (lf 8117333081340843999244) (lf 95118293049483)) (node (lf 133603213598867) (lf 123154966773776) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 1135017069340753972) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641205941) (lf 1004413778718703654) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838659603) (lf 878287698908119056) (lf 120952453562404) (lf 5838659603)) (node (lf 67624059232299) (lf 9150404801462079504412) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718556701) (lf 963883583377424462) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 101162318291000) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564833) (lf 14631329882) (lf 972875381952970802) (lf 1564833)) (node (lf 1613893) (lf 119858847760436) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1004393985495842824) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 945866978798223434) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 8117369107938839773192) (lf 10134560903)) (node (lf 59927477723173) (lf 1008919577168183374) (lf 945863681135755332) (lf 59927477723173)) (node (lf 1695945) (lf 94563637657644) (lf 1695945) (lf 1695945)) (node (lf 16040714415) (lf 122606955348004) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 3309923) (lf 990868890009960460) (lf 5301985295)) (node (lf 64325524299813) (lf 1008916277358231568) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798002144061472918) (lf 9150422830154240180278) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 882798991828877354) (lf 16712130791) (lf 16712130791))) (node (node (lf 1777825) (lf 10940022812) (lf 1098993765584617508) (lf 1777825)) (node (lf 35738222026797) (lf 109961632448540) (lf 35738222026797) (lf 35738222026797)) (node (lf 778327) (lf 963883575726997582) (lf 778327) (lf 778327)) (node (lf 68727329235005) (lf 120959097602108) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6509830161) (lf 963877534184423468) (lf 882806686598266936) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 13423296570) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 909801897895477256) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 1099000918181838922) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13490004103) (lf 3342661) (lf 1044909887320457224) (lf 13490004103)) (node (lf 16040452239) (lf 1008923975214694486) (lf 1098987168515063878) (lf 16040452239)) (node (lf 16175079569) (lf 9298140892434703007788) (lf 16175079569) (lf 16175079569)) (node (lf 7852679219) (lf 122609103093796) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187983) (lf 3506545) (lf 9003056020057410568204) (lf 1187983)) (node (lf 30239992635415) (lf 10469507100) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 963872580610555962) (lf 15101272265) (lf 15101272265)) (node (lf 66527500640313) (lf 1004410480989077554) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 981891931620196380) (lf 882796790993616934) (lf 14698111123)) (node (lf 68723570810925) (lf 8265123215508996046876) (lf 68723570810925) (lf 68723570810925)) (node (lf 843877) (lf 1080981565829988436) (lf 843877) (lf 843877)) (node (lf 1056879) (lf 945863680263340100) (lf 1056879) (lf 1056879))) (node (node (lf 10773348927599370608674) (lf 98961684070435) (lf 9002893914660080746552) (lf 10773348927599370608674)) (node (lf 13490512009) (lf 13826064462) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803273) (lf 1098983321566609416) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522833) (lf 1044953873624399960) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 122610042896472) (lf 90117)) (node (lf 30239724199943) (lf 981891933230809140) (lf 7969939296925250109496) (lf 30239724199943)) (node (lf 13490495625) (lf 16107765872) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664621465800) (lf 860278797688422412) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1006739467) (lf 3293511) (lf 7969876220142187741192) (lf 1006739467)) (node (lf 16174669997) (lf 1008926176385433690) (lf 8117540285406610391122) (lf 16174669997)) (node (lf 47834460741651) (lf 9297996778346138517550) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846332147) (lf 118753631862820) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715081) (lf 3277173) (lf 93462515236900) (lf 10805715081)) (node (lf 101717107957927) (lf 119857237147676) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 109963645714490) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554777) (lf 1004418177570586674) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1286173) (lf 1134996726765027356) (lf 1044926379994873894) (lf 1286173)) (node (lf 95509714830349899919622172) (lf 9298239962830412316700) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 942187) (lf 1117012562409111636) (lf 942187) (lf 942187)) (node (lf 974943) (lf 990899676537126980) (lf 974943) (lf 974943)))) (node (node (node (lf 1204359) (lf 3326247) (lf 127558314983528) (lf 1204359)) (node (lf 32438747504683) (lf 102265520816186) (lf 1044942872669356092) (lf 32438747504683)) (node (lf 14698537163) (lf 136353804124246) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930667) (lf 891817738975625228) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 15944059559941) (lf 3391829) (lf 882782497342259212) (lf 15944059559941)) (node (lf 92484965266054652776169490) (lf 702640712344371216) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327403610195) (lf 109963242897460) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305913909) (lf 1004400584578973734) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 3383707) (lf 945857082320945188) (lf 14161436819)) (node (lf 11511308769138242404404) (lf 810733699129049116) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9224371956382669815962) (lf 1135020364117164096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9187586568371679461560) (lf 1004413779926663224) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 270359) (lf 548928) (lf 8117540263416377835562) (lf 270359)) (node (lf 11806492703664705601568) (lf 113261375242286) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 122608834625599) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958079) (lf 972886377539240006) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 882780298319003656) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 113263121031246) (lf 127550597431356) (lf 8633859947400709554314)) (node (lf 1695823) (lf 810742496564248620) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 1044912086343999500) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293082253) (lf 3375457) (lf 8560090967907697573900) (lf 95118293082253)) (node (lf 8929061901273685835922) (lf 810727102059282448) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151174) (lf 1008905279020630068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1117027414004498612) (lf 1004421475300212774) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1761431) (lf 878304191582781456) (lf 972885277557686308) (lf 1761431)) (node (lf 94905178124558541550600218) (lf 8264979100320919928860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353243) (lf 123158724870228) (lf 16980353243) (lf 16980353243)) (node (lf 16846315707) (lf 107758515421244) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826971) (lf 16912449571) (lf 7305793456577180106802) (lf 1826971)) (node (lf 11953940565910645915652) (lf 102266795671606) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 828737104602660872) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 990902981514461258) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 7748461248061741924360) (lf 11208417415)) (node (lf 1433647) (lf 117660831105108) (lf 9002983993249698086980) (lf 1433647)) (node (lf 16174932169) (lf 927851485944463404) (lf 16174932169) (lf 16174932169)) (node (lf 1657386792662171752) (lf 12818284580) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222791) (lf 3342697) (lf 7969876222341210996748) (lf 11745222791)) (node (lf 12416622771) (lf 981863889644453904) (lf 12416622771) (lf 12416622771)) (node (lf 66526963769431) (lf 1116992771199598646) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 972882534281707562) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139145) (lf 878301993364799516) (lf 120953527566372) (lf 14564139145)) (node (lf 68723570860085) (lf 1135017067730141212) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827023) (lf 8043744299713359953998) (lf 1827023) (lf 1827023)) (node (lf 114852675792886373586534460) (lf 12818677820) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319057) (lf 109964250431534) (lf 990893079265771576) (lf 1319057)) (node (lf 118211393151111) (lf 136351925076026) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642343) (lf 972882532000006152) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211529) (lf 1004423677276291154) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 90119) (lf 3473695) (lf 1044956072647655516) (lf 90119)) (node (lf 10847144912192639614982) (lf 1135014320561684532) (lf 8117540271112959230008) (lf 10847144912192639614982)) (node (lf 14564270217) (lf 123159127523406) (lf 14564270217) (lf 14564270217)) (node (lf 7315742795) (lf 860285394758287372) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3244363) (lf 9002893888271801679880) (lf 5033517067)) (node (lf 16107552940) (lf 1080987068958376032) (lf 8560280157574954451026) (lf 16107552940)) (node (lf 102158438020456222141603906) (lf 819754092523339828) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 122610311200804) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570224147) (lf 3424633) (lf 93465736462372) (lf 5570224147)) (node (lf 135801968418983) (lf 138548935098396) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 981886979388637242) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 990889780932476978) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10478164982626875817996) (lf 11678277678) (lf 9002893904764476096550) (lf 10478164982626875817996)) (node (lf 532543) (lf 102266124582956) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1135043453861691476) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 1044957722250641476) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335435) (lf 3359023) (lf 134148204101727) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 981891933633462330) (lf 1044946171204288572) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 131956428636256) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 909804096918732812) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652990688889487364) (lf 3490135) (lf 76973061996556) (lf 9887652990688889487364)) (node (lf 102816619602099) (lf 94567664025616) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076869) (lf 1008905279020466228) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434528969722038816768052) (lf 122606687060006) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1286277) (lf 3539327) (lf 101162317971492) (lf 1286277)) (node (lf 16711622839) (lf 8043591149838238384156) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 1008926169741606976) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 972878680957845560) (lf 8389615707) (lf 8389615707))) (node (node (lf 221199) (lf 1638595) (lf 7231952437086679138354) (lf 221199)) (node (lf 581699) (lf 100067638165556) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 630578720997998600) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 1004423676470984774) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1105927) (lf 3277113) (lf 747672308961034248) (lf 1105927)) (node (lf 33538124898341) (lf 123158725681248) (lf 891820485607211076) (lf 33538124898341)) (node (lf 12322920488879339913230) (lf 900819992575393836) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 1098983321835044876) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246853) (lf 3490145) (lf 7748461250260765179916) (lf 10537246853)) (node (lf 64325255864371) (lf 837748699823554576) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441649815) (lf 8855401024664405458996) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 1044926379995160614) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 89619862028304) (lf 1098986069003108388) (lf 14429642887)) (node (lf 138001260044443) (lf 927827290380304412) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101304989) (lf 981902379933450326) (lf 15101304989) (lf 15101304989)) (node (lf 9298289549712696230074) (lf 111063492804668) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564815) (lf 810742495423397932) (lf 9002893911361545863218) (lf 1564815)) (node (lf 1630279) (lf 117659958689846) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 122604673794056) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 1044946171204460618) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3522881) (lf 828737105475076104) (lf 1122313)) (node (lf 11142328850567594852366) (lf 123156241842260) (lf 9003056050843736145988) (lf 11142328850567594852366)) (node (lf 1974473) (lf 1117002670294368300) (lf 1974473) (lf 1974473)) (node (lf 16175194345) (lf 107758515421220) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187857) (lf 3309933) (lf 8560235083095773691916) (lf 1187857)) (node (lf 134152768102578) (lf 8265123208911926280208) (lf 134152768102578) (lf 134152768102578)) (node (lf 1549304248486510676) (lf 963870381587464246) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 66528440295513) (lf 122606955888682) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6107144219) (lf 927831143905607708) (lf 134148204101668) (lf 6107144219)) (node (lf 35738221977645) (lf 9298086840443081441308) (lf 35738221977645) (lf 35738221977645)) (node (lf 106390194929471084095537184) (lf 8265123242996786741326) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 140754468946164) (lf 891820491177246788) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 319523) (lf 981891932828155950) (lf 7305793459875714990136) (lf 319523)) (node (lf 8486466154191170060422) (lf 688192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621357445551800420) (lf 990866691188293640) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178765) (lf 115455969452114) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 120953527591004) (lf 548883)) (node (lf 127005338427527) (lf 963877534855512118) (lf 8560280143281303289912) (lf 127005338427527)) (node (lf 1663051) (lf 14362001492) (lf 1663051) (lf 1663051)) (node (lf 8255266859) (lf 828739303625916428) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624254603) (lf 3359055) (lf 8560235080896750436360) (lf 13624254603)) (node (lf 16107536528) (lf 1117024662070427760) (lf 8560280160873489334360) (lf 16107536528)) (node (lf 102158438020456222074355730) (lf 837768491032854580) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 12818677796) (lf 2007157) (lf 2007157))) (node (node (lf 1237139) (lf 3219847) (lf 945853783786012708) (lf 1237139)) (node (lf 9076653869361651826838) (lf 774704902110019612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139035) (lf 9298239979323086733370) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905641238713) (lf 1099000916571226162) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478164998020239958028) (lf 12080144436) (lf 7969822195638356869162) (lf 10478164998020239958028)) (node (lf 1564859) (lf 117659287601196) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 9150593986731289870426) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 1098986074036666436) (lf 2056439) (lf 2056439)))) (node (node (node (lf 872488965) (lf 3522863) (lf 630578718649188360) (lf 872488965)) (node (lf 102815948431499) (lf 1135009371618508858) (lf 1098993765584617532) (lf 102815948431499)) (node (lf 14832722117) (lf 138554572243056) (lf 14832722117) (lf 14832722117)) (node (lf 13429788191944845590572) (lf 1004418175020449804) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 86321394720907) (lf 3359067) (lf 6789167508031340363788) (lf 86321394720907)) (node (lf 133603213615283) (lf 9664200720) (lf 133603213615283) (lf 133603213615283)) (node (lf 12544308438262711230546) (lf 963880283500363828) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664576181) (lf 1004411579695415334) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 98966516678788) (lf 119859854393379) (lf 111055640952868) (lf 98966516678788)) (node (lf 33539064487979) (lf 6863008536317934354460) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 1135030259721961536) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255266907) (lf 1044940129259290680) (lf 8255266907) (lf 8255266907))) (node (node (lf 1319067) (lf 14362632278) (lf 9002839868166017318962) (lf 1319067)) (node (lf 1630403) (lf 113261777895476) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 122604673597448) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 108858899685446) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 6789203534629336137736) (lf 4764803079)) (node (lf 59927477723179) (lf 113262784577614) (lf 7969939303522319876164) (lf 59927477723179)) (node (lf 13893165199) (lf 8264979109117012951084) (lf 13893165199) (lf 13893165199)) (node (lf 16040943791) (lf 122606686879780) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 3195235) (lf 9002839847275296391180) (lf 1171471)) (node (lf 33538930286629) (lf 1008885487811166224) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 9298167918430513791028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 1099000915765919782) (lf 7986798647) (lf 7986798647))) (node (node (lf 1777815) (lf 1008895936393117712) (lf 972888576092618788) (lf 1777815)) (node (lf 1126004372998013082) (lf 1080949679992602652) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 1117015866312949856) (lf 1826911) (lf 1826911)) (node (lf 70926889558077) (lf 118760074313788) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 4362346525) (lf 94568939257900) (lf 9003001997752602951730) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 136351656640566) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257831) (lf 891787499385962504) (lf 15638257831) (lf 15638257831)) (node (lf 3252619) (lf 122609103372362) (lf 3252619) (lf 3252619)))) (node (node (node (lf 145136138895364) (lf 3227973) (lf 945830694041911304) (lf 145136138895364)) (node (lf 16040452267) (lf 136352529055828) (lf 9002956972751445442630) (lf 16040452267)) (node (lf 1974417) (lf 1135001672419541036) (lf 1974417) (lf 1974417)) (node (lf 2105585) (lf 122608834625572) (lf 2105585) (lf 2105585))) (node (node (lf 1224996691971784712) (lf 3408241) (lf 9002983962463372509196) (lf 1224996691971784712)) (node (lf 65424767508531) (lf 98966515908636) (lf 65424767508531) (lf 65424767508531)) (node (lf 136903762043081) (lf 109963645550650) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528305946681) (lf 122607492366386) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550643867) (lf 107212853379100) (lf 7231952430489609371686) (lf 12550643867)) (node (lf 68723839311917) (lf 1116978477548601372) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821465) (lf 9298167932724164952142) (lf 17248821465) (lf 17248821465)) (node (lf 140754468896988) (lf 909834883244310596) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1400995) (lf 878304193998700596) (lf 8117450199120411656248) (lf 1400995)) (node (lf 110514274869385) (lf 16107044928) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 105012488142856) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375377) (lf 990910678095855704) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1098999263142862940) (lf 1204357)) (node (lf 1035923583015338118) (lf 1135014320695902262) (lf 891820483057057852) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 16912449620) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 122604942229516) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3162451) (lf 765688905285795852) (lf 13624369291)) (node (lf 63225610018867) (lf 85771570872336) (lf 1098997064119713880) (lf 63225610018867)) (node (lf 1089990970752647314) (lf 8043618184630142189620) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329415221) (lf 134148203995172) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013723795) (lf 3441021) (lf 101159096746020) (lf 12013723795)) (node (lf 66524279136309) (lf 9297933718055750565916) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 138551887888448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136904835801273) (lf 882806688410271800) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14832378013) (lf 12483584058) (lf 1044928579018129450) (lf 14832378013)) (node (lf 70922862567481) (lf 136350985551916) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990891) (lf 14965792804) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 909835982755938374) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 765686706262540296) (lf 4630618117)) (node (lf 129205167055019) (lf 123156241842240) (lf 1098997064119550012) (lf 129205167055019)) (node (lf 1613965) (lf 783720897457799212) (lf 1613965) (lf 1613965)) (node (lf 7584211047) (lf 990896930777956364) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537246859) (lf 3178845) (lf 765688909715030028) (lf 10537246859)) (node (lf 6863008549520194945170) (lf 131951059927056) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426915254355) (lf 7896134304032744914996) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664461493) (lf 945860936248999974) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838921751) (lf 13087408144) (lf 127550328635428) (lf 5838921751)) (node (lf 32439015923739) (lf 837755296893321244) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839492374438441861204) (lf 981897981886939214) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599019) (lf 122607895412792) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826977) (lf 15033720928) (lf 990889780730888242) (lf 1826977)) (node (lf 1459221260487139394) (lf 123157382692916) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16443580645) (lf 860280996443275272) (lf 16443580645) (lf 16443580645)) (node (lf 8657969217) (lf 1004418179181199434) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208302727) (lf 3178813) (lf 9002812823478508863496) (lf 11208302727)) (node (lf 59926403915789) (lf 1008919579315667022) (lf 9002956971651933814852) (lf 59926403915789)) (node (lf 1843407) (lf 963864884029161516) (lf 1843407) (lf 1843407)) (node (lf 8855513644349823500462) (lf 105015306240036) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 3342691) (lf 1044912086343712780) (lf 9731956875)) (node (lf 93091568025198314593337380) (lf 1135017066924834832) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 9297996782744185028662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 1004410480452206634) (lf 16712130775) (lf 16712130775))) (node (node (lf 1515657) (lf 10469531676) (lf 990910671452045348) (lf 1515657)) (node (lf 35738222026781) (lf 963880281889751068) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 981897974504915022) (lf 778319) (lf 778319)) (node (lf 68726792364093) (lf 120952655151164) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6510092321) (lf 981891932693938220) (lf 891813885987225656) (lf 6510092321)) (node (lf 118211393167559) (lf 12482936890) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781927) (lf 1004413776705437704) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 972892981051457618) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490004101) (lf 3162439) (lf 74774038937608) (lf 13490004101)) (node (lf 96218744414351) (lf 1008923977362178134) (lf 9002956974950468698186) (lf 96218744414351)) (node (lf 1080987069697294480) (lf 9298167914032467279916) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986896947) (lf 115461539381284) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940489) (lf 3539313) (lf 828753594659684388) (lf 9731940489)) (node (lf 65424633258023) (lf 13423050780) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711950553) (lf 981886979388473402) (lf 16711950553) (lf 16711950553)) (node (lf 113643749955258445950943320) (lf 891817741525762098) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550627467) (lf 1008895937198424092) (lf 909818389160493094) (lf 12550627467)) (node (lf 68723570810909) (lf 9298140883638609985564) (lf 68723570810909) (lf 68723570810909)) (node (lf 876645) (lf 1117010363385823316) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 1004418178778546244) (lf 1056863) (lf 1056863))) (node (node (lf 10773348923200854310916) (lf 98961684193332) (lf 7969885253729721565240) (lf 10773348923200854310916)) (node (lf 128107668906183) (lf 1638484) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063176) (lf 1099000913752653832) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375389) (lf 1044953867785855064) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 1098997064119550015) (lf 155653)) (node (lf 56628540203047) (lf 1008913530995081268) (lf 8117513249515194957880) (lf 56628540203047)) (node (lf 128107668906181) (lf 16644636792) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621449416) (lf 747674510333100044) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1812045835) (lf 3342663) (lf 8117450172732132589576) (lf 1812045835)) (node (lf 16174669969) (lf 1117012567442522202) (lf 8560262143176444936274) (lf 16174669969)) (node (lf 63228026200147) (lf 7896134300734210031662) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662547) (lf 122610042732580) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187977) (lf 3309941) (lf 972870983906312228) (lf 1187977)) (node (lf 101717107957911) (lf 123155772080156) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 1135017069743407162) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775554745) (lf 972882534818578482) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 33537319477261) (lf 1135014318951071772) (lf 91266713354278) (lf 33537319477261)) (node (lf 95509714816837451367415836) (lf 9298275991627431346204) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 942115) (lf 1135026961187029076) (lf 942115) (lf 942115)) (node (lf 909407) (lf 1004423676336767044) (lf 909407) (lf 909407)))) (node (node (node (lf 1335431) (lf 3162411) (lf 1099005865245966440) (lf 1335431)) (node (lf 58827831894059) (lf 107214866645050) (lf 1098986069003108412) (lf 58827831894059)) (node (lf 13893197963) (lf 123159932829786) (lf 13893197963) (lf 13893197963)) (node (lf 62129722712109) (lf 891789698409218060) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 24740957921293) (lf 3424597) (lf 972854491231846412) (lf 24740957921293)) (node (lf 92487031319406406334308386) (lf 8264843985735028801552) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51132995625029) (lf 98961684168756) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329169461) (lf 860288695038050342) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286291) (lf 3408255) (lf 972878680487821348) (lf 1286291)) (node (lf 1405189058732695606) (lf 900818891990007836) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1810525) (lf 119852807913536) (lf 1810525) (lf 1810525)) (node (lf 9445854497302006923448) (lf 945857083193573432) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270351) (lf 1597504) (lf 972870985248866346) (lf 270351)) (node (lf 11806492703664705568800) (lf 11677630510) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 122610042732607) (lf 1876069) (lf 1876069)) (node (lf 1827007) (lf 1004421477447696454) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1155205) (lf 3424567) (lf 972852292208590856) (lf 1155205)) (node (lf 8633913990596238000266) (lf 13423370324) (lf 1099005860212703292) (lf 8633913990596238000266)) (node (lf 61028197556295) (lf 7896017206044386557996) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927727) (lf 1044957718492545036) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537279629) (lf 3408225) (lf 9002812825677532119052) (lf 10537279629)) (node (lf 1482805) (lf 810727103401459728) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1135006070466052148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 990896932522786854) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159251) (lf 89619861864464) (lf 990899676335603748) (lf 12282159251)) (node (lf 102816351084699) (lf 8855274910680699322396) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 131954818023508) (lf 14832853149) (lf 14832853149)) (node (lf 16846250203) (lf 122608700391484) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237135) (lf 16912769148) (lf 7969876243231931924530) (lf 1237135)) (node (lf 15369576645) (lf 12214337590) (lf 15369576645) (lf 15369576645)) (node (lf 7047274567) (lf 1004403881100640264) (lf 7047274567) (lf 7047274567)) (node (lf 17249018097) (lf 990902975072010314) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 7969822176946659196936) (lf 13355901063)) (node (lf 25841409253391) (lf 119852807913507) (lf 8560280149878373056580) (lf 25841409253391)) (node (lf 15101190289) (lf 109962706190380) (lf 15101190289) (lf 15101190289)) (node (lf 1657395039200723052) (lf 6375833636) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706439) (lf 3178861) (lf 9002893890470824935436) (lf 13892706439)) (node (lf 134702591025331) (lf 1008885487811330064) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526963769429) (lf 1135007169977516086) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781943) (lf 1004423674591936554) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878685320429704) (lf 837759151358033948) (lf 1098999263142838308) (lf 972878685320429704)) (node (lf 33539064438813) (lf 927827290783072284) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 8265105228598277226574) (lf 1843297) (lf 1843297)) (node (lf 139105067245789) (lf 7248535612) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1843361) (lf 927848737299611694) (lf 1044936275599523896) (lf 1843361)) (node (lf 8486466157489772093634) (lf 138550948364346) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642341) (lf 972852292678778888) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227913) (lf 1044950569250971730) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 1044956066809110620) (lf 155655)) (node (lf 88859811120685952352403462) (lf 109964250497078) (lf 8560262128882793775160) (lf 88859811120685952352403462)) (node (lf 15638012041) (lf 131955220676686) (lf 15638012041) (lf 15638012041)) (node (lf 7315742763) (lf 801717705861644300) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3260747) (lf 8117477194329896861704) (lf 9597722763)) (node (lf 131953073684624) (lf 1117015863829921888) (lf 9003002015344788996178) (lf 131953073684624)) (node (lf 102157552558725185994768402) (lf 819754093865517108) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 127556167467044) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422773267) (lf 3449251) (lf 828760191729549348) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 6641602571436743295004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 1008908577555513402) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283609) (lf 1044940128856637490) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10478164998020239958042) (lf 13087653934) (lf 9002983976757023670310) (lf 10478164998020239958042)) (node (lf 516155) (lf 11543248940) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 8265123247394833252438) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 107764958199876) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597579) (lf 3408175) (lf 134155384815724) (lf 1597579)) (node (lf 102816082665643) (lf 1008908582051905594) (lf 972892974139195452) (lf 102816082665643)) (node (lf 1663173) (lf 136354475212896) (lf 1663173) (lf 1663173)) (node (lf 110016824881924623630630956) (lf 1004413776973873164) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887652997286160605194) (lf 3178841) (lf 1098955282677268492) (lf 9887652997286160605194)) (node (lf 100617462112403) (lf 98965710602256) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672078421) (lf 1080962874132135988) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676543674628493180980) (lf 882810541465698342) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1482909) (lf 89620667195420) (lf 1098979471933243428) (lf 1482909)) (node (lf 16711622837) (lf 8264952078723155656732) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605909) (lf 1135026961187029056) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615675) (lf 1004421476508172344) (lf 8389615675) (lf 8389615675))) (node (node (lf 778267) (lf 13825761358) (lf 7748461271151486107698) (lf 778267)) (node (lf 614467) (lf 102266661453876) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1004379691844468744) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 1044943972181205062) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1006706695) (lf 3326265) (lf 765686707470549000) (lf 1006706695)) (node (lf 24741897609229) (lf 131954818703472) (lf 9002902928456405270596) (lf 24741897609229)) (node (lf 13893198023) (lf 837764092986343468) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 1098955282677751820) (lf 16175194319) (lf 16175194319))) (node (node (lf 11610988677) (lf 3514795) (lf 7969822179145682452492) (lf 11610988677)) (node (lf 33538661834789) (lf 837748701165731856) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 9298122882434240004148) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 105014501408806) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 107212048072720) (lf 972886377069330468) (lf 14429905047)) (node (lf 855786745484361882) (lf 85767544635420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103322218653) (lf 1008923977697722454) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 111057050353724) (lf 2072701) (lf 2072701))) (node (node (lf 1826959) (lf 878300894926897196) (lf 9002920932959310135346) (lf 1826959)) (node (lf 56630687948871) (lf 119858981978166) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040927463) (lf 882810539452432392) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 1044957722653294666) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188959098322862084) (lf 3547567) (lf 9002839845076273135624) (lf 1188959098322862084)) (node (lf 11142328850567594819598) (lf 123158389325908) (lf 1098986069003436100) (lf 11142328850567594819598)) (node (lf 1646737) (lf 8043708252224643252268) (lf 1646737) (lf 1646737)) (node (lf 1974511) (lf 122608700391460) (lf 1974511) (lf 1974511))) (node (node (lf 10035172900632860393480) (lf 3342701) (lf 9002956940865608237068) (lf 10035172900632860393480)) (node (lf 1499191) (lf 9298140877041540218896) (lf 1499191) (lf 1499191)) (node (lf 1549304248956297302) (lf 981884780365381686) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528440295481) (lf 860288695843356722) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107389979) (lf 85767544397852) (lf 801731997163995174) (lf 6107389979)) (node (lf 35738221977629) (lf 963856087936303132) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450695200) (lf 9298140911126400680014) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975708) (lf 891820484734795844) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 352291) (lf 1008913530592428078) (lf 7453367412465659838520) (lf 352291)) (node (lf 8486466157489704943750) (lf 14362001472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361843598311524) (lf 1004423672310235144) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3244301) (lf 122609640243282) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 122610311331932) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 981891933365026870) (lf 9003002001051137835064) (lf 127005875298439)) (node (lf 58829979639883) (lf 15033172052) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 1004403881369075724) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3457359) (lf 9002956938666584981512) (lf 11476787339)) (node (lf 1466419) (lf 1135039058432458864) (lf 990910672525819992) (lf 1466419)) (node (lf 1089990970954113218) (lf 900822192135553076) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867123) (lf 7248535588) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269907) (lf 3375485) (lf 972875381952888868) (lf 1269907)) (node (lf 9076653868811560468630) (lf 774704903452196892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 13422460992) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641107641) (lf 105015708975160) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537361549) (lf 13087703092) (lf 828755797172748330) (lf 10537361549)) (node (lf 1564855) (lf 119858310889516) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 9298167939321234718810) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 1098986069003329604) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 7231754255613330292744) (lf 2483101701)) (node (lf 129205167038635) (lf 113260637044800) (lf 990910671452045372) (lf 129205167038635)) (node (lf 13624713357) (lf 138555109113976) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314358828) (lf 972882532268441612) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 95117487743115) (lf 3391835) (lf 765688906493804556) (lf 95117487743115)) (node (lf 102816619585683) (lf 13422952464) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262711230532) (lf 981894682009878580) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104933028069) (lf 909832139229970470) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 138551552344099) (lf 115454224334884) (lf 1237015)) (node (lf 67624059232307) (lf 819740898383806492) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555767837) (lf 1135039055815114816) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255266875) (lf 1044957721445335096) (lf 8255266875) (lf 8255266875))) (node (node (lf 1319063) (lf 14362894422) (lf 882803388063383602) (lf 1319063)) (node (lf 1663171) (lf 12080283700) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 860278797419986952) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 122608834936902) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 801715504489578504) (lf 4765048839)) (node (lf 59926403964941) (lf 963883583041880142) (lf 8117513256112264724548) (lf 59926403964941)) (node (lf 16040714383) (lf 9297996777246626889772) (lf 16040714383) (lf 16040714383)) (node (lf 16040911055) (lf 105014769303588) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 3228003) (lf 882782497342455820) (lf 3154255887)) (node (lf 64325524332597) (lf 1134986279256588304) (lf 64325524332597) (lf 64325524332597)) (node (lf 8191327264458147414166) (lf 837769590544482358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 860285396771553322) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319049) (lf 1008913528579162128) (lf 972892974139195428) (lf 1319049)) (node (lf 9224227823600260169882) (lf 1134992876326354972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1135030264822464608) (lf 794719) (lf 794719)) (node (lf 68727329366109) (lf 118753631862844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830173) (lf 107213926957100) (lf 1044932977333436466) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 138550679928886) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 1004411577682149384) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 1098989372571549770) (lf 3260675) (lf 3260675)))) (node (node (node (lf 145136608681988) (lf 3260741) (lf 972852292208787464) (lf 145136608681988)) (node (lf 11745419407) (lf 138551552344148) (lf 9002983994349209714758) (lf 11745419407)) (node (lf 16175079625) (lf 8265105209906579554348) (lf 16175079625) (lf 16175079625)) (node (lf 1990771) (lf 111063492804644) (lf 1990771) (lf 1990771))) (node (node (lf 1224996691971768328) (lf 3457393) (lf 8560280119092047478796) (lf 1224996691971768328)) (node (lf 31339772698647) (lf 100066027552796) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 927843783054721082) (lf 14564384969) (lf 14564384969)) (node (lf 70926621024345) (lf 882810542271004722) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14698127515) (lf 963877533110681628) (lf 7969822193439333613606) (lf 14698127515)) (node (lf 68723839311901) (lf 1134992876326518812) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101272225) (lf 981902372551442516) (lf 15101272225) (lf 15101272225)) (node (lf 1056891) (lf 1004413780731969604) (lf 1056891) (lf 1056891))) (node (node (lf 1466531) (lf 98966985769012) (lf 8560172056890246201400) (lf 1466531)) (node (lf 14564270279) (lf 16643981376) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803301) (lf 74774039224328) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457297) (lf 990910671653404760) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1099000919389798492) (lf 1335429)) (node (lf 1035927981061849222) (lf 102265520652346) (lf 945863679390810172) (lf 1035927981061849222)) (node (lf 12175328513094792527882) (lf 119861129461846) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 882810539720867852) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3195219) (lf 801717702841630732) (lf 13624500363)) (node (lf 32439284424723) (lf 6641530507245635469328) (lf 9003056064037875679324) (lf 32439284424723)) (node (lf 8929206034056095482002) (lf 8264979113515059462196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 134155384815652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 3506557) (lf 882806686598234148) (lf 14161207443)) (node (lf 66524816023607) (lf 7600842270470639566876) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 113255335444544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360920) (lf 1004410481391730744) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14832345229) (lf 13087752250) (lf 93465736609834) (lf 14832345229)) (node (lf 11806208975238779568160) (lf 138550008840236) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925315) (lf 12818571300) (lf 1925315) (lf 1925315)) (node (lf 2023647) (lf 1004413780866187334) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630814725) (lf 3326259) (lf 801715503818375176) (lf 4630814725)) (node (lf 129204361715851) (lf 131952334995520) (lf 1044956066809086012) (lf 129204361715851)) (node (lf 1810573) (lf 6715425585324827770924) (lf 1810573) (lf 1810573)) (node (lf 7584211023) (lf 990868890211549196) (lf 7584211023) (lf 7584211023))) (node (node (lf 11610988683) (lf 3244381) (lf 6789203536828359393292) (lf 11610988683)) (node (lf 8929061901273753084066) (lf 136349106503696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106587159) (lf 8265069185507607035956) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135043461982863588) (lf 1004418176765280294) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237139) (lf 878297594512916496) (lf 7248248868) (lf 1237139)) (node (lf 67623924949035) (lf 900822190524940316) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101305051) (lf 1008919579651211342) (lf 15101305051) (lf 15101305051)) (node (lf 16980599003) (lf 1098983324787834936) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269911) (lf 15033983072) (lf 1044932977064640562) (lf 1269911)) (node (lf 1459212463387459588) (lf 131953475846196) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638241477) (lf 860285394489851912) (lf 15638241477) (lf 15638241477)) (node (lf 8657838145) (lf 972888583004946506) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355786375) (lf 3277117) (lf 828737102253850632) (lf 13355786375)) (node (lf 59927477723149) (lf 1135020368882270286) (lf 8117540277710028996676) (lf 59927477723149)) (node (lf 1974479) (lf 981879282807078956) (lf 1974479) (lf 1974479)) (node (lf 1974385) (lf 122607492284452) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 3178857) (lf 76973062193164) (lf 9731956871)) (node (lf 11363716799950966136882) (lf 7896134284241535614992) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1777753) (lf 109963377115190) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 891817740988891178) (lf 16712130743) (lf 16712130743))) (node (node (lf 1777801) (lf 13087506460) (lf 1044953867785797668) (lf 1777801)) (node (lf 68723839311931) (lf 981894680399265820) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 1008919572671791182) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658419804) (lf 122610311200828) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319069) (lf 1080958479508570156) (lf 909828284765143096) (lf 1319069)) (node (lf 127008023060679) (lf 119859250413626) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 945860934235734024) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 972892974609006674) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13490069641) (lf 3211591) (lf 1098953083654209544) (lf 13490069641)) (node (lf 131403384971407) (lf 1117010368419266646) (lf 9002983996548232970314) (lf 131403384971407)) (node (lf 1728595) (lf 9297969756748374245422) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 115455096930340) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731940489) (lf 3178869) (lf 91263491948580) (lf 9731940489)) (node (lf 65424633258007) (lf 113260167282716) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885001) (lf 1008908577555349562) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950812216) (lf 891810589130145842) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111115) (lf 1008913529384468508) (lf 945847186716327974) (lf 14698111115)) (node (lf 68723570745373) (lf 8855446047466539712540) (lf 68723570745373) (lf 68723570745373)) (node (lf 942181) (lf 1135024762163740756) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 972885277557686335) (lf 1007727) (lf 1007727))) (node (node (lf 10773348927598900822020) (lf 107214463991860) (lf 7969903268128231079992) (lf 10773348927598900822020)) (node (lf 128106595147913) (lf 14362935382) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465828) (lf 105012755988492) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391773) (lf 1044957723592818776) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 1098997069152944216) (lf 286725)) (node (lf 10846928735012479320070) (lf 1135006070465789987) (lf 945857084065988664) (lf 10846928735012479320070)) (node (lf 128106595131529) (lf 16913072252) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 1004393985764278284) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3162443) (lf 8560172030501967134728) (lf 2885787659)) (node (lf 16174653585) (lf 1135026965952036954) (lf 972892975481421906) (lf 16174653585)) (node (lf 50033618214931) (lf 9298086850338686091310) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 120959097602084) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 3342709) (lf 990885382684229668) (lf 1204243)) (node (lf 135802102669491) (lf 131951865233436) (lf 135802102669491) (lf 135802102669491)) (node (lf 104575551798932480008470554) (lf 7896134307331279798330) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775456473) (lf 1004421476105519154) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51131384569869) (lf 11544059948) (lf 1098969576328626214) (lf 51131384569869)) (node (lf 95509714830349899516968988) (lf 98967589650476) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 106994141370981130044981282) (lf 1117015860944044116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138689183988937637950) (lf 1044942878508122180) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597575) (lf 3244331) (lf 1099005867393450088) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 963877535123947578) (lf 990900775847247932) (lf 90067113590792198824411146)) (node (lf 15772377291) (lf 131956025983066) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930661) (lf 1004411577950584844) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 80999653353768227677749252) (lf 3408215) (lf 990868890009763852) (lf 80999653353768227677749252)) (node (lf 92487031301390908245950482) (lf 8855139796094808195088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045651) (lf 963869282075672628) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 1004403883113906214) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1482899) (lf 3473791) (lf 990893079265738788) (lf 1482899)) (node (lf 12416639157) (lf 810733700471226396) (lf 12416639157) (lf 12416639157)) (node (lf 53332555817045) (lf 123151745450048) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854496202495295672) (lf 1004418177973239864) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 778273) (lf 1638563) (lf 990885383758381098) (lf 778273)) (node (lf 1597507) (lf 136351119769646) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 120959097626716) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 990900782491205702) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221601413) (lf 3473719) (lf 74774038741000) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 117661167542358) (lf 7969885260326791331908) (lf 8633913991695749628042)) (node (lf 43435743043599) (lf 9297969755648862617644) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 105012756578316) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611021453) (lf 3440993) (lf 828739301277106188) (lf 11611021453)) (node (lf 33538930286643) (lf 7896017190651223769104) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441748167) (lf 8043744285419708792884) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982748852) (lf 1004423674323501094) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429642899) (lf 109964250185744) (lf 1044942872669356068) (lf 14429642899)) (node (lf 138001260109995) (lf 9297996768450533867548) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 136352864600148) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 108858027065404) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564823) (lf 16912449603) (lf 8117450195821876772914) (lf 1564823)) (node (lf 13490495621) (lf 13423263798) (lf 13490495621) (lf 13490495621)) (node (lf 7047274535) (lf 105012487749640) (lf 7047274535) (lf 7047274535)) (node (lf 17249018081) (lf 1004423676739420234) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 8117396129536604045320) (lf 13356032135)) (node (lf 61026049810471) (lf 119857706909780) (lf 9003002007648207601732) (lf 61026049810471)) (node (lf 16174932113) (lf 963880282963492908) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200723048) (lf 14965768228) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 3195245) (lf 8117459182130410602508) (lf 13892968591)) (node (lf 16443154611) (lf 1116971880478834704) (lf 16443154611) (lf 16443154611)) (node (lf 12691900407449987498068) (lf 109963377279030) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577650871) (lf 1044940128319766570) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 89620667170844) (lf 127550597431332) (lf 1269787)) (node (lf 68723570860077) (lf 7896134290838605381660) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695256) (lf 9150548944137946316878) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304224719069) (lf 14966161468) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1335331) (lf 107214061338670) (lf 101162318004280) (lf 1335331)) (node (lf 7896134315035445444742) (lf 1638464) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605860044900) (lf 1004421473286946824) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293449) (lf 1044957723190165586) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286727) (lf 3522847) (lf 1044957723861254236) (lf 286727)) (node (lf 100617059360903) (lf 927848737836482614) (lf 972878681830260792) (lf 100617059360903)) (node (lf 128107668906121) (lf 136353267253326) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960523) (lf 1004400582834143244) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403029131) (lf 3293515) (lf 7969939270536971042824) (lf 10403029131)) (node (lf 131953073684624) (lf 1117015865977405536) (lf 1044950569519480914) (lf 131953073684624)) (node (lf 102158438002440724053245970) (lf 8264961099116549947444) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 127550328922148) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 3539321) (lf 97860561813540) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 6715389547731715719196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 1135009369000935482) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283577) (lf 105015306715186) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663781805736280076) (lf 12080021539) (lf 828755793951522858) (lf 85837127663781805736280076)) (node (lf 516151) (lf 13423181868) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 9298140915524447191126) (lf 1876163) (lf 1876163)) (node (lf 2105567) (lf 107759388057668) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3457327) (lf 630578717038575624) (lf 1597587)) (node (lf 96218878664843) (lf 1008913531397734458) (lf 990907372917112892) (lf 96218878664843)) (node (lf 1810635) (lf 138553498501216) (lf 1810635) (lf 1810635)) (node (lf 13429734148749317144620) (lf 945860934504169484) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652997285959254020) (lf 3211609) (lf 747674507984289804) (lf 9887652997285959254020)) (node (lf 133602945179827) (lf 100065222246416) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610181) (lf 1135006070465888308) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028083) (lf 882796792805621798) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1482885) (lf 1335363) (lf 107756703416356) (lf 1482885)) (node (lf 136351858475188) (lf 8855247889082935050268) (lf 136351858475188) (lf 136351858475188)) (node (lf 51133398294557) (lf 1080987063388209216) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255332443) (lf 990896933730746424) (lf 8255332443) (lf 8255332443))) (node (node (lf 778263) (lf 13826023502) (lf 7969822200036403380274) (lf 778263)) (node (lf 680003) (lf 12080119860) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 105012487553032) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 1044957722384859206) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 7231889363602151653384) (lf 1543577607)) (node (lf 59926403964965) (lf 136352865214584) (lf 7969903274725300846660) (lf 59926403964965)) (node (lf 13893197967) (lf 837764094328520748) (lf 13893197967) (lf 13893197967)) (node (lf 16175194287) (lf 105014500835364) (lf 16175194287) (lf 16175194287))) (node (node (lf 11611119757) (lf 3539297) (lf 8560117989505461846028) (lf 11611119757)) (node (lf 64325524299827) (lf 9297996761853464100880) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211661586583) (lf 8265123228703135580212) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896951) (lf 122606687453222) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237129) (lf 963877532305375248) (lf 990900775847247908) (lf 1237129)) (node (lf 1126004372998078634) (lf 963856087936139292) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353181) (lf 1008926176720978010) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084845) (lf 122609103093820) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8191210140627507527822) (lf 837764099630121004) (lf 8117540267814424346674) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 123157516910646) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577798375) (lf 882780300131205128) (lf 16577798375) (lf 16577798375)) (node (lf 3195139) (lf 111063493083210) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188959098322862084) (lf 3178821) (lf 882780298319200264) (lf 1188959098322862084)) (node (lf 11745452199) (lf 131954482479188) (lf 7969939304621831503942) (lf 11745452199)) (node (lf 1974497) (lf 981879282807242796) (lf 1974497) (lf 1974497)) (node (lf 17248952553) (lf 108864469516324) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224988445433233416) (lf 3285391) (lf 8560262104693537964044) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 94568469331996) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930391) (lf 1008906378532257846) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528306077785) (lf 1004403883919212594) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361555) (lf 89620667334684) (lf 7231925408891845099558) (lf 10537361555)) (node (lf 68723839311925) (lf 981870486714220572) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450662432) (lf 8855446074954330406990) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 140754468946140) (lf 1004411581708681284) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 417827) (lf 1135014320159031342) (lf 7748515317645549535288) (lf 417827)) (node (lf 13490512069) (lf 14630469696) (lf 13490512069) (lf 13490512069)) (node (lf 1621361844068098148) (lf 1044940126038065160) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293453) (lf 1098993770618060882) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 1098999263142838335) (lf 1106053)) (node (lf 819750800901554310) (lf 1008913531129298998) (lf 1044936275868319800) (lf 819750800901554310)) (node (lf 50033081278475) (lf 16107044948) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 105012756185100) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3490127) (lf 9002983960264349253640) (lf 13624270987)) (node (lf 32439284441139) (lf 1135039060579942512) (lf 9003002018643323879512) (lf 32439284441139)) (node (lf 981902380672499858) (lf 837768492375031860) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306159701) (lf 14966161444) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1466515) (lf 3391869) (lf 990889780730806308) (lf 1466515)) (node (lf 1515577) (lf 8043555121041219354652) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 123158724870208) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185305) (lf 122607895019576) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14832345243) (lf 12215148598) (lf 972870983906459690) (lf 14832345243)) (node (lf 1564847) (lf 123156845821996) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 9150666047623862812768) (lf 1892547) (lf 1892547)) (node (lf 2056415) (lf 1099000917779185732) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630585349) (lf 3227955) (lf 8117197971152999383048) (lf 4630585349)) (node (lf 129204227498123) (lf 5637668899) (lf 1044953867785797692) (lf 129204227498123)) (node (lf 14832722061) (lf 6641611587432091074604) (lf 14832722061) (lf 14832722061)) (node (lf 1957999) (lf 972854491702034444) (lf 1957999) (lf 1957999))) (node (node (lf 9731940491) (lf 3490139) (lf 7969759128750899150860) (lf 9731940491)) (node (lf 133603213631667) (lf 9664364560) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 1008916279774150708) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 909818390569893926) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691175955) (lf 734172510832263184) (lf 118753161871396) (lf 3691175955)) (node (lf 33539064422427) (lf 819740899725983772) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057693) (lf 113263120121934) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 105015709368376) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319055) (lf 14631067738) (lf 945853783786094642) (lf 1319055)) (node (lf 1728707) (lf 117659824472116) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 747672311309844488) (lf 7852564517) (lf 7852564517)) (node (lf 8658034753) (lf 1099000917913403462) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 7231925392399170682888) (lf 9597689991)) (node (lf 33538124849165) (lf 981897981551394894) (lf 8560235113882099269700) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 109962706026540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 93464864047140) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3260771) (lf 972854491232043020) (lf 5301739535)) (node (lf 64325255864357) (lf 109960827142160) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 837769591886659638) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130803) (lf 882810541734133802) (lf 16712130803) (lf 16712130803))) (node (node (lf 1515681) (lf 10469269532) (lf 990907372917112868) (lf 1515681)) (node (lf 35738222026805) (lf 927851484870721564) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 1135043458961997944) (lf 778331) (lf 778331)) (node (lf 68727329366077) (lf 122610042732604) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4362346513) (lf 927836092177694764) (lf 1098976173398786098) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 12482773050) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 909832137216704520) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 1098989367538212938) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907719) (lf 3293509) (lf 990866690986704904) (lf 9731907719)) (node (lf 16040452263) (lf 981902379597906006) (lf 9003002008747719229510) (lf 16040452263)) (node (lf 16174882961) (lf 8265123224305089069100) (lf 16174882961) (lf 16174882961)) (node (lf 7852679251) (lf 111057050353700) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956877) (lf 3482023) (lf 1044912086612508684) (lf 9731956877)) (node (lf 65424767508519) (lf 102265050841116) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885015) (lf 102260219052090) (lf 16711885015) (lf 16711885015)) (node (lf 70926621024313) (lf 882803389875388466) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12550627475) (lf 981874339434151964) (lf 9002839861568947552294) (lf 12550627475)) (node (lf 33538661785629) (lf 8265105201110486532124) (lf 33538661785629) (lf 33538661785629)) (node (lf 9445746397716005191840) (lf 1008923970718318676) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056887) (lf 945863686705791044) (lf 1056887) (lf 1056887))) (node (node (lf 10773132750418740527108) (lf 109964250480692) (lf 882806689282687032) (lf 10773132750418740527108)) (node (lf 15638012103) (lf 16912449600) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 122604674187272) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490065) (lf 1004423677678944344) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 127556167499880) (lf 1597573)) (node (lf 8486322024707295297670) (lf 109964250529850) (lf 972885277557686332) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 123159664394326) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 882782499154460684) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 3227987) (lf 828739301008506892) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 6862891436130552741904) (lf 1098999263142969436) (lf 63225878470707)) (node (lf 51133264076883) (lf 8855274923874838855732) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867061) (lf 860280998456541222) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013756563) (lf 3539325) (lf 891813885987192868) (lf 12013756563)) (node (lf 66524816023605) (lf 6715425576528734748700) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675162) (lf 963883575726948416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 891813887665029176) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990879889489084556) (lf 524323) (lf 7969876238833885413418) (lf 990879889489084556)) (node (lf 11806492703664705601592) (lf 98967723868206) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925283) (lf 105014501302310) (lf 1925283) (lf 1925283)) (node (lf 2023615) (lf 945864779774967878) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9463472261) (lf 3375413) (lf 828737101985251336) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 136350381572160) (lf 120953527566396) (lf 6862972516324592599178)) (node (lf 14832672909) (lf 6862999537914772619308) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 1004423672578670604) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720901) (lf 3277149) (lf 801717703512834060) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 138548129792016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003847) (lf 963869282075836468) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513076) (lf 972882534013272102) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237127) (lf 878301992559493136) (lf 134148203708452) (lf 1237127)) (node (lf 67623924883483) (lf 837755298235498524) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103322218715) (lf 117661166649428) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 1099000916973879352) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269903) (lf 16107724912) (lf 97863783120946) (lf 1269903)) (node (lf 1459221259480481796) (lf 136351522422836) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443547845) (lf 1004400582565707784) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 972888576562495562) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 7231952413996934955016) (lf 11208351879)) (node (lf 11611234445) (lf 117653516222499) (lf 8560262135479863541828) (lf 11611234445)) (node (lf 1695889) (lf 1008900880973955116) (lf 1695889) (lf 1695889)) (node (lf 62129856946281) (lf 105015708942372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 3211625) (lf 1098955282677465100) (lf 11745222795)) (node (lf 11363716797751741530148) (lf 8265069165716397735952) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287348821) (lf 100061195796534) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880279) (lf 909832139498405930) (lf 16577880279) (lf 16577880279))) (node (node (lf 1777849) (lf 774708756574732316) (lf 118754504278052) (lf 1777849)) (node (lf 33539064504365) (lf 1008916278163537948) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827035) (lf 1117005965339295822) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658288700) (lf 127556167467068) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805813393) (lf 1135014320024813612) (lf 945857082320977976) (lf 10805813393)) (node (lf 118210990497927) (lf 123157785346106) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 945830694914506760) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 1004421478253002834) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900799099506311300) (lf 3227975) (lf 7453367386077380771848) (lf 900799099506311300)) (node (lf 8781505959233624260750) (lf 1135024766928781398) (lf 9003002010946742485066) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 7600896323561772761134) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 122609640030244) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715085) (lf 3195253) (lf 972868784883023908) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 10469670940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454570696) (lf 1080966172667019322) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113643749955258445145505848) (lf 1004411580500721714) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698373275) (lf 1080953531236483100) (lf 972868784883204134) (lf 14698373275)) (node (lf 95507501207548606221221916) (lf 9150593952646429409308) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 876647) (lf 1008926169741606996) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 972885278027612228) (lf 1007711) (lf 1007711))) (node (node (lf 88255274414894044026257412) (lf 963877534721294388) (lf 8560199078488010473528) (lf 88255274414894044026257412)) (node (lf 14564270277) (lf 14631370842) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110461640) (lf 76972189581324) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473693) (lf 118760074477656) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p35629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204413187cd103a082297ac05300e546be0039065224a20942d2920f235e4aac40a87d311d21f5c8fe932924224c5497c51af8b22162c124824f26264bd48c947278e7e1e9a391c7270f161c8a412c03522491f5e9a0842d23e1161699b8814899f012c03944b7896212a4905920302324c6a1f9c7550c65001e99492110b22163c2c685891e52001c0108029010212dc2c085830b0a19dc33c9203235e4d048f89125241e4c4c98891fd013a024c8c990cd00724c9440887cd103a209411587d7066245d416182ed041601548fd83f307d6133c2668312a623001c9a0931123e14d0e971886ea6830ee499485e10b814c6e2c7858d09524c6a25bd20f224a001c99485e10b824c4425b53338b0e4cbe472891111a112de9948007262648448fe8093219a00e425b91750fae20943e6881126491f5e00391fd013a464c306931303d2020401085910b1208a4131821a896f001c04990cd007202748c9860d0bc24ca42e0931303d200842d2858f0b12171c95588110f9a23442c383ab23f60fcc21283e8800f001c2c8858f265248448929333096e47c40218031020e483c0f485a50b16045c8d78679265e20443e6883505520cc49a09193048e1f5c13791748faf4ca49088007224a4ccc2c8858f096e47c40218031022e46bc0f486790b4a483c99788110f9a046490187d7094e482c46883af0b8e161c305843323f94d0689281e92652484400385910b1e4ccc25b91f1008600c408b91af0cf2041c2d2920f265e20443e68835054e0bb408c920311a20ebc2c4860d0b0e171c10e9174a65f07a499781f8a66b07a401c825b03fd1f5e40b87d712064cd48f0533f8c1618ba999c5910b1e0b448d78041022e00c225bc041224a00f40f48007265248442d285910b1e00c425b88770fb620640fe82d126654cf60f482d9049607fa999c117235d12de1d483c3095204649014007a41e47849999193096e01748fd85c500b645d40258023224a094c306800303d64ca490885a50b22163416c81f910221f3440e8825106a082c115800705da0cc416191aea667016c8ba81eb265248442d2912505b2483c999825903f121ee06881950332073a25bc4b710f6449299dc3bf0c664ce64399337921223a243dc05b22ea07ac99492110b4a4c8c0fe41fb83d6169489281fb241d12de8928023009601748fd84b723e2483c40887cd11a2209440e805b22ea07ac2e283ab265248442d285910b1a082c17693372326183412785870cf246bc16183310456021c04590cd086a47f225bc8190fb621dc40887cd10f617141d59329242216942c7858d07ae0f0425b84a90932480a99bd20f2667162c2c8805d23f6171402d917510221f3440e804b03d608241318243265248442f085a52666170299ac2d90eae1ab2999c249102a1f4c47491e1085a1d5c97c91fca6334c644125331a65e483a994d1250b7e47c401e81e9241e169499481fb83f64cbe12c91e0a65b093c955532b90ee1f6c40c92aaa65320643ed8877224a16fc8f8803d075216941df53278fae240c356532583d216940ff932385b24782990c6e7029a0c4298fc10500fd4c2e047930aa63b2044955531ba406143424d4887910e4c66488886ea62f1f4c4748633262b1d5c8f05313849e096c8c9809121994c46907860b075a44942df92110b4a1634040802d005210ec866825b0872482c3aa92f911ca1f34443841f0a02140c24d9202a61f008400c807ea61b221c4888810a6170234984c155029e073a983c6e7029a135a982c1d5036215ac402892311854c0e0579301910e24443f552ff8e021c2c3d352fd8e7a147a383c09101a118d638387170f4d18c631a857b0c614bee0ab8151039d4be63058632a5ef0ec420283c8a5eb09bc1214113822a044c0e752f38ac6196422b477384a6441a3b8c7710f121dca95cc1f505ce4ae2411c45915f91f7e3ef88229107230444152d7a5ae2092978c92311e14bbe4888886a5c71f3443d4007800e001416792e2a5db244441252eb858a04ca974c02902654b9e0a181ce909b1f7c42648a18fae228246fc5c507a91f463e888dea5cb1d5c31952e3866619e415448398fae20e243ec7d110f94b864458909113d4b7e1d883c8a5bb0ec420083c8a5b718cc96cc88725af244447252d58f5a199a969c6710bfd4b4608b8132911f1f6c44752cf87620fd41e452cd92222072965c8371212209a964c11902654b1e46492c591ee1fd2961c147029600c2960c149028a00c295fc13f027a00c295ec73d02ea147a67dc0670439317e427892312290e8e1c583a298a7025413882468d8f0b8c08b82be8d831b1c2c686c097a7314c18f831917a5314e5fa831b1789314662f836b06ae31446298527189d317e95e8cfb06be31742938c5e99f733f42938cfaa57b3164573c35f19ed2b865738ae509c62b8295dd2bb093e12ac8f752bba3e2129490152b9822e1a1c15f52b7836a06f40cf52b583ba05040b252b38f221e3c0cb819b039d4abe0db81bf033d4aae0f481faa36746cc95792aaa56342fc85082d121bd4abe957913f059247028d9d1b305aa0b1c1699118a55f0b2c16b910ea55746cc95552ad822e00c42d082c0a36746cc16782d9221946ce89682cd23654aae88d91a905a247a2954c05f00c6073a953c78f0f1205fc28f52a5808a04ca951c1db0741) (ReplayFast.packedGroup 6 0x23642c341b1901a06c2405c80b0361202640781b0900b20240d847dd900a06c200ac7dd00291f663ec80148fab1f5400a47cf8f9e00523e5c7cb00294fee0ea87fd8aaa15b446289190ffa4f529fcc44d08551f360f485af0f990d061c6834086870e341a145098aae1422261c559098513162ac84c48897156c225441b875a106a20fc3ad083d10661d6841889230ebc248456b8aaa15aa2b3c5550acd15a62aa8568a7d307cc9f453df83b64f7a9e5c39327950f261d883c8a5fb157c97e53ab8aba4eaa9d0c1f127414de62b09378a72f0e4c9cb53a9876e4ea29fbc1d926cd4fd63de9322a6eb18549ba482781c6209a9abc69126ad4cd62d99334a62f0e3498b4825875620929f9c5bd25ed4af62a392bc84ff0e5c13f44578ac6115a11fc1f3047d090e0f98242848307cc120451b8abe146a215c3b508551b1e0fa86c6861f0e541874313872a0c4a18ac395062912561db849486ab0e4c1aa434f87260d3a1a6c393069908760f8821c843307c410c421f83e2087a122c1f30489314e0f98c52857707d415d42bf83ea0afa24ec3b70939125e1db8496842f07c410b43eb87660faa26dc56109b513662b084d889af158426b430d872a0c32188c39506210b0e0fa82c2857b07d415e42c183ea0b02123c1f3048d0fb61d983ec87d30ecc1f443e587660f921f3c3b307cd126e1db849a89a7158426944d58ac213522bbc55d0aed148e2af85228a3f157c28f451d8abe1472290c55f0a41165e1d98596a7c30cac9f053d789ea4f5a9cfc3b7273d4e1e0f99386a60f158498351af83ea46ba990c39526414fc602f821a88ef0a2423b828a900f201c0d853ef8232044c9bc934e915723344554845921a21129f6c22d06994fae35583c1120b21dc48253e984e2025412153e780be037c10d53e58bb6174c38f53e383ca13e40b2459780ce17741f640df81c6037c01843c187520f02013c597004e086a9f0c3950dba050418853df8aaa1ef42b553dd86b64f6224cc3b709314f6e1b893d98a6a4ec29ebc14327654f560b4818ca7a31ed42ac93cd08fe22cc45a89231232230c45393d1103d4f4e0b48559279a11fc45988b5124624643fd88a7031a4f460d184c4a79f0754467818d100721b440153b183b64ec29e6c16d0e6e11fc28453cb8e7e0d3a2b7c5550add4f2627284e1183d0f2602183c8a78f15842ae84fea78b174c30053c38c9619242d153c1872a0504186490b921a242a9dfc55503aa14d42b553bd8ba617f29ddc26f04814ee613b866b05154ede3c587930ed112663488498a76b1f043b553b38ac21b8c1ee84d88933048c24c53b18aaa1ef42b5932507454ebe022825f0e0d4eb62ae84f903ca1f0c2bb435187260d429d5c4f903ca15da9d4c11909354e9e9d384a5093e450a9d3d155095645029d2ce8b1cfe127c74253a382f60d4a9d0c05b04394e7e2af856109294e762ed85d70f4d4e6e116834e854f07bc1535399876e046424c53978e7e0d429cac60d03da094c8c953138f824c4a9c9c3b709314e462e28053271f17b403988e10fcf23043f3538d83c60592978c141062520ae0f885d304311f7e33392f1105519ee06a826c8b93172433d82fb0b0e082c3ef88da86a70e4c1a9538b87261cfc1a9538982e6067a9c3c61f013a09129c2c5ab0bd9195e32b86530b454e0e25c84ea877b0ea41de538183da021c115537384aa4dca9bfc5ab07814df63c987890e494dee3d6875ea6f3050c26b537780760f0a9bac1ed011608aa1e1c5b107854dce2d8860d075207b4043803b04564c641e14877918221da9b8c1b3037a05929b7c66f0cd61e9a84cd091213212a4842536d8b2616543a54cfb8bba33ea413c7990f2a084c13f481f89ca15aa3fac1d90f72155431f839101aa0cc446188c9124623dc402882b12421fd447a936b04da03c407986650cce08842e38051010e00cc30685a7045620a441388c112121f6446a881f002a161c10581370d9e06c43c381670e520d4a9b5c63f0722035413548f3922e246447953698f620e829b3c5550f7215b23e9c5af006a1f4a972c5af25c94d962d9860d03da021c99a822926c74bb44085361a6821efc3d3535f8766158c2b083eca6bb1c2438c87a6a6b7022c1144835922220d29acd3590b6e16cc9365359a29216bc8a553578246127217fc38f05fd4d5603793538fae21c2991c38b26454d4601b83bea69f0ecc03080e707d94d36491882aa69715542b6818b269323149a3c9190ff94d160a18164a6831cec39c85a2843707c410d4cfb83e233ea997c73d0a8e1dba994c55503b64c8c2b6932590d2232e46688caa647076c1d2531b808a044c01853178e6e05b41a0531587261d1c989c6490f4d4c462af83930e921e9a8d7c69102460afa8c9c587265e18ca474c5ad03f920962e5805507ad20760f1840902c91f8e95580710fb7204c3ebc9130fc512de07e840d00fd001e2d28007241a449490785bb242216f48f8803d096e47843e9c1e90f9b0b6412c81fe896f478440c87db10ee20543e988e9000e48342de91f10752449401e85bb2422483c2d2875704b20f0c31984b70c1647f20fdd12526464842003c00720ca449441287d723fa4ca490885a5241e182c0fd92ab262e20520fdd20f000e41948d7917500a2171c89281e9104a16442c58249049e4c4c8c981fb0486)) (q (ReplayFast.packedGroup 6 0x912a81c40d0c055406298841ea6f71cac296937aa9ff0e4c0b981cea9fb05cc1a954fb89f24b7a482c9050d4d532e09d94caa9f30b14a6991b2a9ef0d0c431c85110c552f6a5e83bea837076ca0d54f58e6e50eaa2bc54328ad53ce0b993968c0b1a1c36146038c06162430254f188561102a36c0d703a251b4a77d2c701e153b60b9949ca9d708b41a954e991421242953c789254d539e01f80d0a9c353840bc82baa9cb014410554e1a35e538415e54e383aa51b2a62d4c503195386347851ea9bf051418644498892537644a88c8a9b7033c9c454d9861a1b8416054d7852e4c5aa6ac2970681534e08b82baa9a3053426c54cf828613629f6c56b27da1d7aa66c3b7076a1472a65c6d505fd5326214817d0a41531ea0180f2a98b200442b4707808a1c1aa61c04501a153060a19364a8f305ac2845461889611242e29479083d4a9e0bf9461254d52fe3f88878a97b17b4a5dc7d110e152e60d08508a96f1d1c11a8352a96b01049dd8030a96717641f5542d8e7a50b22a0c1750a82067aa58c58b0b361b0a15ac233056952be2dd86c2a95b07740cf54ab916a2312a54c3a3031e529e4008868a94b035c07854a38cba0a42a50d4530781527e0a184da856b0ad4018549d845a4e2aa31c16928c5526e0b781710061518e1b49462a9331a149cc549782e64e2aa4ac5bf0d85520e31f80d51132224c3fc883311e2520aa49c63f01aa230c464934d258a23d4a41d36b290603c2a48c78b0f261dbaa47c7f111d952360679389033e1dbc0b8948b8e76091c13054898dbe1e9aa43c68b0f4d5216323826aa907095433254818bda51fe3e88812a8fb4fe4220547b90d2232c2b75479911e2032a3bc03b015d51d630e8246a8e71cf429f876ea8e320440ff543386ea50caa37c79b04fd51b629b87af0ad951ae39f87c328d315243b7546786ea511aa32c16928c71cb41a15461a35e0d42a2fc5bf25bd4b9e2b092e6a8bb0e8c3b0890310c5516e0958125006151662789344a8af1cf40ba942ca8ab076c9f3540da81a1992473c7d111cd514e40d8878a8a34b1c2b7544fa69a1fcaa26c1e50aed512e1188620a8934b04189544783a614dc9f353498e92148a060c1d5014a4fdc9a488c903564b1407840b5818202d4018544582820c42a21c413282f18f4a0b544187465074078543f9006247aa1ec16d0e6e0d0a85bd0b704b64692a1dc16d0a1550e62e9943780b6086aa1ac5d3043550ce3d883a2a86305d4290542f8bba0faaa16c4230a4150ae2d9942984b64cd4a13c5850c654d260ea93488ef305fc3a485208cd31e6c26c46638cd21de4331542583a6508e3dd83a2a843035c1d1941f81e650763fb8868a8371ef41d15349a7ee4d240c75419919620c29f3c7bd27cd505e06b8448a82b16ec300541391ea199aa08c73d0a41503e43588faa81b23e42b7540ba77601faa04c16b0e56501e23f8508a80b15b447cc8cb11f1500e44987f2a803174c9d0537f81e64dfc33353ff914221d2479c8f30ec14ff646388a909894fbe0e28164a7db240c46253eba7ee4b1c07953e787464f4e43488cb0ad94f461df93cd90ee20329ddc05700b2073a9cdc1b111b14dfe3fc88faa6d316d49f5536587b613629adc0d701e54d4642c88cea697048c34882c0a67b005c0118132a6771d7c2d787608feb0e4c3fa5329872e4fba989c52f27a521ee022887aa60b155498252f187524cea956c6cb27a14a8e1ca92f08b9307ac2e4492b83aa4d2a40ec07d10391f8e01a87e2925307c49f3481f8f6a207a1f9c5af07e5249e1c59328924b07d4956492387264fb248cc5572799245e01b937e92271cec989491183e24eea33dc3910cf524361cb939a92130e2c9b443c387520f0a47bc25b26c923a61d4935091bf18549ad48cd8756237a460c5b7267922de0f488e8896f00fc25b42a383de0a8a0fbc1e903ed0e961c583a484d70e44135422b83da08aa114c1ed045110861d684208adb15542b643d187560f421ebc3ab07ad0c061c78300841707ac105420983d60822103c1eb040d08360f5820c84db0e44136441d875a1072134c39104d107f60f481fc83f307a40fc422783da089a0ffc1e903fd0aa60f782a8854b07bc152486d87164a8a1d0c38b07410e7e1c5839e873b0e2c1ce43bf87520efa1ddc3a90775123e1d7848e87a70eac1e943d587560f521ecc3ab07b1122e1d7848a89270ebc249448d875e1232283c5570a0d142e2ab850a8893156c224480990da2022435c86d10d521664368858906721b441947f990da1fe20d8c8cd036120064668800912f233444b485f919a22da3fbc8cd0fed005642f80149037217c40d47f190be1fc23f4c85f0fd120f642f883c8fb323043ec47ef91821fba47ac8f711e9225647b8894905f23dc41748a5921a2292420c90d108122a648688a89207246448b48b5923222d2451c9191145214648c885091af248c46b47dd92461f72459c9231165224e4918892909f248c42748439246210a477c8ef120522fe47788be916323bc458485d91de2172425c8ef109522f648488bc9117242444547ed92121fb2457c913115d234648888d08f9724443e5489b9222226a3c3c9270f0d2486495878691b724943c348d992521e1a46bc9210f0d161e46b858691ab23542c348d391a6161a468c8d10b0d203e46d8586901b) (q (ReplayFast.packedGroup 6 0xb0c2ca82189df756440fe4ed59d3e0e541cb8ef51df6396c78782172b3e164c01e8393072e008402d82471b7a3b54ac8932cab3f0e541cb8218ab3b0e4c1ca8397057a0aec2ca8023043d55c61c983951f2655c477a559b8122091aaccc0870155565eaa08dccab2b04041485593ab020efaac8c0372b15563e1668f40ab1b00d42e28053072e21e443887e910361f4403892ab0bd603ac124865d051d562e0298ec4ab1322dc1668f62ab0f014c3f08072ab0b0e4c1cb95838c3e0274123558190f21fa4039557f9d8a4aaa812c7e700e5380e70182689ff3185420e4f338b5a520445b4ecd8b6e0b440fe4ec58fb601ca75ac7db25553ab62db90249d531f6440c4e9f872a0e5c2ee8067043d393e7278e9f200e1bc47fc4e9f8df21bcc8124e4f9e523ccc3778f3c9c070e541cb882a9b6b164c010821e88ef16cc0ff858525f109a66da8ead04d23b147278ea91c0600e423b88111032205497787ef266e10b47668eb50b663a7c12d92f92a030224a8080ae88ef393c7548e0308ee0b1499a8ecc9d5336d421d8eac9b6b393c01e85b908ee0b147548db52afb07fcabdc8192aef21dc1df4269aaf614941348e4f08ee0b1421c843d085e3ab47668e031d6a16e401e8e9f266a02244088819102a4bbc3f79337083e02bc319816b03a60dd4a1994a7a94e0632768c5bb25a53b2604488191d7f1fbc0574ea5897235ea750c5c507a1367e02e83ea8def022c30a841e886f022405743c986b60dd468743358b7e100c1e442f3902e23bc3544269886e3b2413482f308ee0cb45fa42f388ee0ba476886ef02be3afa134d57b1c9e10dc76485ad08ee0b141c983971d4a07e440a93372afa0b9c7548ea105e61bdc3768bd717420cd4199812d15f20da4abd8e4f086e3b242d68d9f071209a47668e9f0c590bce1cb9577174211dcabe82e71d423a941628e4f086e3b24abd85ad03f2205c425832305e63aa419a833308ee393c162957b086e3b242d681f9102a4cdc6cf83891d9a3a7c317866104d155f621b8ec91d4a1e443cf8ed10e3e1bc45fa557b9b6a3aa2abcc393072a55ae091869105854fce02493f2886f10dc7508393072a045c161858d0cea1654727847705ce3b442db8ea91b6a0b147668e9f0eae55ac40b881511de4cdc354862d0dd219742fe556b9c9e3b442db8ea91b6a11dc16281f89d3f1834ab58e9eaaeb07dcaaad567015510de7548db52aaa10daaa6c003000a08ac96582a89b6b393c12c8ecc886f393c6da80351d5211dc16295752a9a097c74f8ecd066616cc0ff8811102e4bb442e937507023ad43ad84371d8955d66da8e032aea55de1c98bd6aaeb393c01a8ea906663a7caba80eb1d9a393c23b82c50b664cd4ab58819102a1fbc99b80b106d218caabac3972aa109a631f826910662482aa6c393189a5534ab9c393072e5582ab8c687057955be1ad8ca0aadb021c057556b87260e5c303860b048e027475a5569866618349c055678fda20522f7c5ef03f955960ce92a4aac72c8c590835d16615586048823eaabf171402983d6aabb16fc1e45557898e4e62a51c5d107d53aee33f8111091d11de1c9839508ee534c75044779c9e3aec1ca84771da20b445d54b1f83fe17be35588ef102d11de72794a31d760e541cb8b1f05923a94197815b0dd21c4c6da8ec9006a2f1c2f792ab049211da2f7c3970bdd2c7e75d8ea9072a322c1c98c890f321e441ae835b19222c7caa7c54f0edd55361998e9eaa8f552419754a39c9e16cc7664407880e555a75dcebb02b6553c75f83951d76393caa686e92a8e0e4c1cb8db5006a534c75094a31d921c4c76885b70cf255743558907103607fc12486710515557625784ad1d5a10e476254a39c9e00d4aa686e92a8e0e5c2d688b70bdf206440987e70fa201d42f793fd81d6528a75dd54d0f221e7c75d87210e3e13f49fe8ead2ab716f4aacc04925bd4ff6aa38ea52a9a1e443cf8ebb0e422ed427d84f709ba3b441c98395095212c4a698ea105e20bcc5d78bb727fa2eeaaabc5bd079155561cb81052aa319c41484ebbaa8e55340e3879103721e7caa78ebf0e4a05942dd9551177615dc20683c9176a3ab42508ebb0a7a554e34293a8aaa33afcaa381c70f3e2ed426f8bb1176e0ff426c554faa8e553427e8bb0a7fb4ff49ef554daa8e0e545df832f1d4a552e18e8baeaa931e443cf95450e3d551eaa18ea11c9e0b34754554582be1c72aa1c393072a534aaa0c395072e54fe02d8216aa7b18fc332553b86de2422a9cc38d0e5a235aa9bd53719460d7464a553786c60dbc67955358f7651060eb9440a90f1a3ca4347618e5a1d82a99c1e5028615dc3c584d8aa6322842c3444983b2035c224856e83bf03140ef819eaa5f00d42db82d72a5b01cca95c7db03f954a6028803700e64d4e9a983bcaa4f05fc3a4851ea7db1ebc9f655258f8e1c82a91c0db01ba00c2a90c7c72a2d547ea0e83a4aa3b05a43968340aa371b9418a55198f5e14a42b6551783c215daa52c1d9294954560ec856ea8cb0df41119464aa27211442955119036203aa87c537183554362dc83c0aa174b0401882ad06214c6e31e86648fff23d43ff5219812207cc98d43018d9a0c0290bd219242e1bcc95052198dde1be490c4b178a5214dc58b5509829a136aa83c6cb0df90476090811d039d54160cf938902e2) (ReplayFast.packedGroup 6 0x12bc0af8e8099b71ab43ab8e92907b0aa441e880e99af1edc37e8c8d921e21ac1d24c89843e0e2417c81b110d20e4c5eb8be30f6e0e9261ec37518a920de6fe8c8d106e396c10f82ef07260e5473187df1caa0ccc66d8cd5033a3a1c3ad8e92906f20dc72d821f05de0c5c1c983951cc630f41758cd70d6e39ec66c8ce3094a0d6c743819d167130f6163821f05de0e4c1ca8c8919160ccc1ac8e5504be30f266bce5b1b6a0baa41bce5b2b4e1ba40228e5b043e0bbc18b8cd71d2636d473d867f022212941538e87106e067499b8f871cc633541998e551c5e3e662c5859b0d7933561c9839519aa336c1ba8b329f0f16c43a68e631f0e395430682530c653e1e2d895731c5e092430386329b6b3a4c3cc879103820464342849b087a3a1c29095851caa1dbc1c983951cc61d6c1998cda99af3a6425484b11cf63a1c0ce82eb2591323672d95a7043e0bbc1c98395191a337c66b812d1cc60d6c59b42a18542550c6da82e71d313dae1b48cf69b6b0a846da8dfd2a8639a4ad58e930b3638bc72a860d2af239ec2548677058a398c3ab825312031ab4480933725c93c3e96682089b6b0a846da85b51cd136d61508393072a3a6434382e705790a8614a8db50b7216dc15095709e0318343174ee98b2a16343004edf87824ce43174ed587824ffc2474db587260e5495c95ab29a6166c1628db51c3a3d047178ed7049607e440a93371e82092c7c98f8d0c1a4b926eec205044a23426dacdb51bb938be1c983972b3536d6abc8395257236d401e839329a60b14acf4db59c5e3fbc2508db49c5f12bc254815d1fb538a601e959e9bbb00f41ca839329a60b1495c9579043e07f440c87e710ee0f046ee8e2380a201ca6eecddd095237e26dac15d200d1f7e12f95728cf703f403f42a185ce3e4a134c3970521087e13482a10cf616b47118035043e36d4ace82c5116e206443b87df1f0e3daa6dac21f1b6a0a8433d85ad1daa09a2704c25b2555087e1508e23006a36d433d85ad087610b421c821f1e1e382c7808f0904b6182c04492ab1022206440a92ef0fde4cdcaa0421fab560a8471180350cf609a4ace82c5116e205499b881125de55e421c842d08760e4c1ca83970b2a19d42cd8687043e00841238e091c5e096c7148edf1f863f5474fc60d07e538be7f48fcf20223ba404486151db938a6150825b102a4cdc40c87ef10224bbc71180350cf616b40f482691d3e0eb43058089083e18cc46880af0a6217147d34e099c8e38bc7148e3b1c12182c0458edd8a06107a711c2691b6a568c99682689c0716143174db59dba10ec7d88db51dba380c150867b0b5a09a474f842d08724aac7e48811103220547118f991f4e4bbc3f7933727f9550620f9501815e14c497c4fc984d255047d88db51c060a8433d85ad25563f246d48815266e20643f7881125de3b7421c842d1b6a380c150867b0b5a37a46eb93fda5f2182ca804fc99b6a0a8470195890cf53ec66da8e03054219ec2d682691d3e0e5c7d885c52a8237cc02993fd255536d61508269049236d47e4958d049a096c774558d84d209246da82a11c12093c7234fc988763b7670182691dba3f24acb8f6b8cf609a474f8f6b054256262d6958b25553f2676e8e03054219ec2d68fc926561f7a7e4cedd1c060a8433d85ad04d23f240ff82cd2b493f26150867b0b5a55ea76ec2692a82380c7c38269049236d4150867b0b5a0efc76e8dbb049e37ca76ec879103609a41248db51c060a8433d85ad1d3e563476e824f2b113e1e13482491b6a56c41504e0384d255041508035007200f46e6843b1b5119ee13495411c06407c1508e0304d219ec124824f1f9119ee7018def0cf65664ad78f870fbe21cc99b8e6f072e18bc32e9594ab5f10ec33d55998542380c2d9901e8cf7380c33d901e9f9336d477347df854200d41df467b9c0639041508def006a16cc12d8e6f0cf63f2404487df1022206440a92ef0fde21dc99b841f015e18cc298900b08720efc7c347df8542096c2d98035255519ee7018e412b0a3b9c70182a11bde00d412d85b31cde4aac04388111032205497687ef266e08a4055862f0c6618fc3d687df0cf539be306860b1dce56147e442a184d2550473782a11b5e00cc6fe558186665532737d5af054256fc21d8e688fd73824ac28e2885430e4c1cb8269072a08642c982170042091cac08e550096380c7468e9f1cde39a421d8dfd010e4cb472d81ef0756170c74985a70c1a0954150865d08d618bcae695ca854307bc1cb82912b3211b43f582a12b95573647282a18f960a8446855cb87262f62ac0ce031d1a0e5c1348395042e012c2d59541077e56046d75599872e0a2c148824901d6031cacc8dfcab931a149c952f78b764bdaae3c75b08ed57161998ed6ab8755ec0fe55c18e220592adfc03d006e36baadec59b048d56ee04380891dae56147b85355806e4d541e055b9806e5602ac9c0372b254c6698c83be9b6b0e4c1ca8397048236d411f55b7ab6e16b42d58e68ab6f3e1c2dc8e8cab6b211440255b3ab560baa2f4c7d10bd156c676b824b1e8156beaa08268ab5b04443e555ab87260e54ad4c11705851afe2cd86beab4f0b1c73155a5aa82371aad1d5411b79551e1ca9546a7fb206440987e70fa201c49fe85eaab4307e4a3f85e8ab3f52840fe532d87260e541cb82170046)))) (q (q (ReplayFast.packedGroup 6 0x225476e88090f0e2234087867d29d1234e1d68553097212fc6d290030ade169c30588c31126235c33e9460901b02241d6939f0ac23fdc7f190151bda3eac2d3860b0066014c2e284b907ae221443f887d1106222c20f88d314be2034244801491a73f8c24288d3204707a49d2500f8b5a00e40ff4ffd8a0636727f3d3371fcd3fa6343811705ce0b027f3c0890c163b7420f8fe704b639fa7f3c0892a013f3695c8f109f170c0c95c4f618b723fa21eac0550b960f523eac8a10fa9201645488049d23221c1e140a981523a4256ec60b113e22844458875083e000c1e140a995ba3e2c054900f2b963f9c25295dd1f9a408c2d8860b007a0f0c43993371ec21d6c12c86329c8b01749af40a9a04657747e68add1f16182c054855d0abe10f4722808900763ff42a88183204e572c7f38f6108fe0974981841ea04f15742af8ffd0aa2060c56e8f8b087a391401d95dd1f9a022481183c310f21fc4a0980ae9ffb10f4722874d15ba3e2c01d95dd1f9a022481185b10c1602a43cb878f1ec21dac12e939f0c663f9c47288eb25de21dc20f847f07852b7621c95cb1fce2b7481390232bba3f343cb878f0abe403c3b484a70a063ebe3aa8d8495bb2b747d78ffd2bcf16fcaf2c04907fe4b7a7d7c5bf015212e47d780492bc70fbc96f5327a64e21d274fc2551d3d57862cd849cabbb57742188e44abbf15742af8b751b0a14ac6c455ddaaf6408c0508e9104b609842178f61204602843cb878f0376070c807876f033e1d6c0c38b1aaaf7157c2b19519813a187c215532b8d0e0b0279ac74d0aa1130626084bf088e11149cd4d7980420342642c8ef0d4d31162b0855f26ad23ee01e932b078118ae06c9484815315742b0855f015218ac80795dd1b1a572c7f38503094a3f342168f8a8c5710e47c5862b1e6a15742af842f087a3f3472290230c1600ec2d88c4511f615443a68f6104ba4bc2622c5b11c8a0924748803b14c355ec95548fb8ac204b47b0825d1d220b4c62240a991f602a47c5843911f7157c2b08d75201e23ec7e685032b963f9a47dd00f0ac2157c6ba855d1aee14ac5b681bb038610c40cf40a9815210bc7e640a98a4a157c2b08d750aba35dc2b18d5914c2105c47d8d790c7a10f48118e4526ee00ec43c87f12bae1ee40548b7783aa57542b648fb8cba10f48118e4500763212315c8fb0cba18ac2178439087a408c7e68f8b1c8a00ec5bb8c85a8263b7a5bbc15f2b9632147fe462b8cba403c5bb843b0862408c7c58fcd0b62546430595df1b1e18acabbd57711d5577e2ae85610abe36346bb850309623f9caa9902696ef403c2ae85610376070c2af95dd1b1a35dc297819f16ed577680787970f1e363cae9c76f1af9363e2b0855f0a5214cc6ba4d7d8ac2157c6be85271b1d546601e8e90a64713a468fc8af10e132162508fe695bb4e7c7f348fbaba6158461083170ac2158caee87b911f6347c0ed932310d2219c46588f52a322b741408c850ccd54662af85630ac2358c3cb878f27ee5464292876f1ad123ee18b863d0f72199c47d886b27ea15845f655dd8aba158460f55db8f7618f40eb95d99d6a0e92642c5610ac618fc31e8c84abaf1ee49fb95d591f2199aae9c5611726408c7b082591d21504e12e8f60873f1eec1cf4eb5a826219a03aceb500e957463f492f4ab9f1284ae6ce332b9715842af95b0a73f1a149cf55b18232125a9abc3b726ad56be71385971c0d545e02e83e68a9b1f0c2a69516ab4f01f414955a58a522dbaad1c74902fe0d4aa2ec7b10e56517276fc60b0b623b7aa17c067285d56763e287248e4f1f04393559ba97617aaaccc6f90bd9565e02a82089dbb022476e55958ba20fa2ac6c2d904ae07faac4c73d0a3555f62ca821c8bcf1bbc2f35571a8fe4aaaaa6c26f0435550e04480aa810b0ebc08780850f9555060ba8522aa130224a84550d8b8a014c1ea55098c161072a72c60d04aa4e02a54c303043952862e394e4a7fb17142f6529f8ae24a7a9b1c14309a94cb63c9878b25b71aec3b550358dce54227f7c087049a08ac9b18fe9807a07fa7e7c0890c164b6c20e4fc9807200d481a4fa7846605ec1a64e2f82220b341548e2f03fd20e641c857d03f2204497688351f4d20e6152954d1072205c0fb460585ce181266dce0b19b60b3470b4cdb9c2e16e401e8cdb2af93f0e3428fb18a1a4ea27d3c2a50546160c008822a9f0f00f4a864e558f6e0e8441b86fc9c5f20d44084db583a652a26cec1110cfe1242040c21f03d60e4c1cb82050406203c3e586070102091a66dc2591c8d322600882a8990316e4714490fa94207fa480c60d0c6523f61ae8c40906f21ac487410d854239a46fe8837021a398c72f8e5b072a23f40af8e811202320414b835719bd3206734815f1d022404731879907261e4467b836d06de2cfc687819d0edd240602284a1095639ec7438119033a04ca47ec3931cc60a8472d8e691bfa20dc08687df1caa0ccc5d6410d9cc6397c72d82c505d23a642da86791b6a043472a95731c5e092474986070eae2402086ce5f05d23a646da86790b6a0b14731879907261e441998cdb021a3e1c35688fd106a0a94640819d0eda343a640ce630666397c6ce821f07260e5c6408cf7167e09940e9832d19113e1e1c987591d0e067459f837519ed336e1998679055220d447e8cda9b6b) (ReplayFast.packedGroup 6 0x57c476e939f11a657b42509412abe317142e384a32bdf572caf648d38b8a171c2f0939f2bda127c00a88d3087e56ba6eac5c50b8e17846ea8fa5002a56bcae595ed2bde127c25088d3087e504aaf7c5c70b8a3c842f08dd51f4a1be43ce878f0e4a306277fceff0b2e3a8aaf6c5610ac63af42cb8fa0a6bf1ba43b786c09bab171c2e2815d1b72178400a95af1ab600d4af644cf899e4d7a6dcc5610ac637542cb8db8abdb15e40fe881910ee57b421d9412abdb15e41df55eb9e92574e2b085630b2e3aaa790c5610ac63c842cb8ea6ab5f15842b195ae8fc34b343f04d5b8ac2158c6ad552d8122090aa80d5cb02be3c9c1698f50a9d315842b19516a9cb539416482d31de5539678b82cd1ddd52ee028952ca6e700f41df4fef8abe158c049842a9fa7011c96f4eeb9fa6140c7f64e59822219fc41e40159dd62c5c00a957b015239642178e8b1fde10b47364fef8c1a095404385a7075200ec7f78e9d2b9639fc252937726e621bc43c88730662226c3f893371fd202bc3198e5d0a62367298ec5310a6e35fa981d4bb27093fbe1d484b11d3e4ce49bb4eeb9d2e2c5e00a80a9162e3baa7ddc5610ac6171c2e294e89dd716b4abd8fbb00724aac40c8877077e10b47c84ee1814209823f1c0510fc52c5e77080152af63eec01c80a90b5a2c5c0c18eea962f3b8400a957b1f7600e405485ad162e3baeab687ef1032382258bc0151dc255ec05082611dd655ec7dd87970f1e15742af842f0ede3d7458b8c7b0a5631e258bc55d0abe14c458b8c769dd71834abd8fbb015216b405087970f1e070c1308353085a10bc3b79303030e3bac7c2863306f60da47f75303807255b45888b1b0fde0d8c40c93349dd7239447692ed103653941b093349dc30054054957b085e10b47728eeb007216b476d9303103221dc1e084a52b963b82981c0392ba53eee12d824d1dd5369641a82a4802b00546d293031f764c74044860b0152169caf7874d0c6623ac43b95012bd657b2af7c0151b4a4c0c05485a7263a3eec044860b2a0257ac2ae855f0aa2060c05787f110f257b621c83bf1cd954062ae855f103220543f79500abd702a4981931d2ba7169c7044fbba63a02a498185a71cf2382405495cb1f76206443b95d31bb657ac21c8f74abd70ebc9bb84a102ba3f02ae9c81910ee169c21c88e91ee9540699b80af0c663cd60c18f348413171c0288208a63b00e401d84391cd94c0e98180391d2d4c0e054930310f2206caee8e96a607574c6fb8fd3260602a474b85ad263a540404483ad03d216b43e592ab020e20643f795e900920efc7c855e98266060c05755d3aba63f4aaeec5ad2555574e98180a903921e3c3ce95d300b605740ad872520063cec1898bd30df22efaae9c0a902b63cec02095cb1fda057480186f9020a01fc20183f91f223ed42d583bf094221d44589382a60702241d695cb1fda02a4162930305c63a5c78881e90072403c08888110f9654040ad8df6aa0315842b1805300a253a67da85971d9d4c0e16295cb1fda02a40e4879d1e7653a41738f671d2e0c4478881e90b5a00e480781110cfe38bc40887cb066620d40258eeb054e0bbc9818ecea9d31e5c3c7855d0abe52fe3b58fd9825a15426d2cda51ece095c74b4fb785ae2efa6d2c25b1b493ebe47385ea9b4b09747334da382be3d5a6c1c2ef1d61203e16c880e9ab7171c2e28b619ca6165c739448983b61ef41d2932527bd121ea5f83be89071f2c24488d0821f2d842958d52802b043c00a8483090e3ebc6ad8d8294cb1e3c3ce8a649b07572c3c7879d0abe1c746d28da30a06127c6c14da38f2e1e3c2ae855f1fe212b46d14da58abe40247ef84a71b493ebe00a810f0906121cae58d5b0aba15842af8faf20123fc424f8fb69f5f02a43cb878f0abe1bbc7ef84a70a061da47d790029d4b3a9437886ef1e593a9680486f91e7d121e0548fd91d4a121c37886ef1e46057c7e04ea58f1e1e746ad871c890f3f64ae58fbb094e121c6ad8fc0890f572c7dd8d470ac20fbc7528f9c879f121c1e787caa8a3035c0ec945101e551860af8e60a82715842b185c70b8a4e9675885971edd4c0e13782168fab0eb47fe81110fa9409e2ca83e4a047572c7bd4fa58ac2158c76185971f493f9e0ad84109f6f140c6bf84e31ae93b762b085631da6165c7db4da58a06360a6d1cd831b0e14a43b68d8a94e3045c160480f85a23bca00ac10f00292036082847a802b005401c8e8a802b4074ae58fe30cee02a446985a91f8e02241d680a10f1e15843ce855f088240543058d5b0e3a3fdc25186ef1af6360c53884870972203c40680149ab71e3c3ce83ff14cb4f1c0af871e91a715842b185c70b8a225676385971f5520364068faa821f043c241480d809615842b1859707ce3b1c1fc80511bd912f60ae8de0897723e4332448381421102087d39f01521e5c3c7855d0ac2157c2df804925be0ffc20183ef08da11ac0878fbb1f823f1c7ce849f097235dc6ba85292ba5043e9cf83ad0112203425e810f093e400c6f38fa50b4e182c01980530b8a3b7425d889110fe0f5c2419023002912f67f68de11f42169c0198053097a12ee44584ba897b1f9403944bb8fda3f9a087c0890aba15842a9855f0ac6140c6bf8d5b14ca35d45718d8103b2035c31e87b911a6368c7da8fa50896182c25e84bb1132)) (q (ReplayFast.packedGroup 6 0x3b0e30b842a9d7b17541f44eb98f461e6c2b0814b09b23a8e03081ce9cf3493416891c299b7336c70e4e33a73a4aa410e4e2d8386070470ad4870581383e295856a864b138c1924e0786ae0d6c5964dd586ae0d6c59442dd852e0b72328c6510b45249e3de89269af718a43d686649aeb035c31e844a921f00f44874d4d812209125b6c7bf0e39238639f82ab06a206f418648d38c7a575a25ec16b0979213626f8919295615a237ac1d5031912f60ea818e864b1ed4a83400f801e1bd41928f8b1c710c9625e86f5064a178400a84391c7d12f646986f5064a178425e8015109a140c2168e2c897b1bd425e484d8ac2157c25c849f1ae91bd621d8325801e234c1d584cf0bc235342d580152b960c9437a8e391d0a400c7ef8f0703d200f433f93d10c0e182c7f78fc08deb0c942f095cb002a35342d588d30dea383c7198e012b9e19fc08884b9007a3b5237ac3252b96234c6a685ab099e10c437a803d077e21c43e884cf0aba15849c293c91c0d1bd61d58e5d1cfe3a5c73c81ef097219fc08884a10c163c82282c4b91d750c962f0800f002a35346ea92b906063a8c19285ab099e380470a95cf007a1be498183c0864b234c0078d4d0bc200546ea92b90606572c75185ab099e158421883251cc23c9c79d8f23007a12e4250860b078221bc43a92e325de22c41eb938309d2002c37a841f0a061414798892b033a2db2192c8d30bc2003c6a695cb1baa4ae41818ea30f3a1e3c39282ed05ce158437c8bbf064a39fc25c84a11af50c9637c85ab099e157401e82d3270a23844718877109a0f0419284ab1d4f51546164ea38b563a14796803d077e21e440d81fd05a63d5a703c4cf0aba15849c28ddb9826138c60a4d4d801e3e044698e6d2b963dec25c85ad1f02234c1e5855d0ac217846ed8dd1082200d46a68d3f09ca4e426edcf810f1e15843ce85e102b61c9478e86f91845003e00795e71f22003caf38e6d11a605746e880352b16577412c8f44998f13f4361400f998e003c46985ab0bc200540ae8e011c36376c01e82d31df5376e2f080151b59331e00785e102be280600a8e14897b4e7c2f08481802a38ca007c8d3001e16acae58e7f007a54040fe95910979003e469800f02be3a5c79d848105a63d9a240c5ab1d2e00f40fe88190fce057497a8df6801f057c469800f0b5628047148cc7006e1202663c5ab078221e43f4815d25ea36ca500c5ab14020eec43c87e902ba36cc01b92f494030b142d584cf0f2e1e3c01e8ddb078221c43e8935f0bd9003e46984a51402003c6638ddb1e620b4c7ae4ddb858a01140ce92d129c9331e16280451cc23a2c0ce8e6702660b1c08b8e5c940300dc01e848182ba36ca007c5ab0756133c2af8ddb1c0e4b8c24088d1001e07a40f783d71cba11fc1738a008903133c2b0855f0902121433f83d7198e014c173815d1b7d381e43783be9bb716ac303860b1fde39e40fe959102ba376a6eac8d30756133c0e4879d0bc23ae476180151c0e394cae581e90b5a3af47538fab1da6057c18992b91d4619fc7ce8eb11dba07f476788111baa2342769ced30952129c7d28eb09f573ae47618e531d4e16b47ce8eb11dba567a753cea71da60b647554ea783921e740af8ea706260b24afb4edd807a394a763c00107813ae67ce8eb11dba3ae446985610abe3e2c703843d1d8e12acae58ebd0972140c6ba4fa5887e3b1a7cecf8b0876381a7c5c5e100293c86a98848e9dbb178421880151c0d3ace13783529b73008cabe4b61aa1a220c40c48d391a6299258bc029085529962b0856316c1234eaf785e1002a56bc4698db9006a16b40f484cf075e299476e86771d662c5c46888111e412c5e3038fef162e3e72759c5610ac6165c7594f21abe607f2759ca651dba19dc1d785e1002a56bc4698db9006a16b40f484cf1d9e375446888111e4257726eac6070c163fbc75c4a65875e178400a95af14ca10ec7594a6594ca234c6dc80350b5a245c43c881b03fa57747908dd52bd53c8676782592bd53ace2b08563274929962f080152b5e15842b195cb2bda29942cb94131ede129421e8faa94cb1784ae595ed1d663c8476e84a309523e9475883f114c93c862f095cb2bda0054ad780451e423ac4252843d1d8d3c8675985bf087e4b7c76383f1093e3e9277fc303065d39161f7847a91a7356c7a48d5b1ce6234cad780fd007e16b4759805b00fe100c7b7803d1f6a09645304dd5859a0b4c77f8f8b1e41356e1fc94e8962f182c7da48d38bc22c5a33dc03f0cf5133e2e185c70b8a234c2678db91c8a356ca548dd51dfd52a62e185c70b8a133c6dc8e452bea3914af844cf8b8e1714a548eb3099e3bfc4698d5b059a574aa54c5c70b8a133c77f88d30ac2158c2cb8d5b1bab0b347a444cf9baa137403581c90376133c0b24fbb86060afc01194a8899f17142e385791ab63eec01a95f91dba4ae41818eb3099e206495582592ba5133e2e187e7099d57e66ad85c70b8a234caf9c2d92bd53bfe2b085631dfd37562e285c71f4a057c2e285c711a607242b0879d0ac63c846ea8edd1ab60b24af98597062657de95c8ea2abeb3c84af9c8d30b8a356c1698f489bab234c16b8d5a91a717142e38dd511a6057c7d255f19d66016ca5448d391a6171c2e294138bc2005421d95ae91a7504c46985791c52356a469c5c50b8e) (q (ReplayFast.packedGroup 6 0x5aee12a825d220542de85b910504aa4292b5cd1a521e209348af56b797ce2e3c1b88afaa81f503ca1156b597e22f3c18e8c2cad67076c0ea8af8ad63206c0ff540fa81e23e27fcc08b1ff1425625884a521295abe2938b02ad5b1f6c0fb56ab89424562b54c5b522d15a9e7b0945326bd5a962549368a54316b495056a393822664b50c31d13495a7e2d885ab22cd49a62d685b30b7249a2b4ec5d704355a6e01b9368ad33150c0c056978cf21ab2b4ac86f25de107ab49c6770d595a4635b8600ad1f2f841ad8b06a93f527c27f566d86b659b2b46cbe72d172fec6008afb2d134f745ec5569aad230c2b43cbf1160a0d6c5ef5685980a4f245fd56838d6e2db2b40cbfb180214d457d567f980a2fec2728c00a16f093c85b567d8b4e16c492f552b806a54aab3dd2bf02c94a4625084af21294a1e1259238a4db4a1c930926d09464962943d287094212bc9485287a53612a4943567984b6509a091c691024555d6043824d2ae959de2d981fcaceb16c49ac56738d761702b38c7950f1a1dbab37c7b92ba93ad63dd8eb5284959b60b48db4acd713fc9b85669a1b6096c89d50dda1ba4674126913caccf047424b566582d614ac37a56638f760e92530c5b914c123e63dd86648cc723e4331547ba8f64fd2a06c7b9281959860ed87bd0ade4c94a0d565f8d6e1c7ab2ec6b70e4138a62578e28acb7596c1ae83751685596e688835b1701596611694fca5b71e543c6876b25b61acc32b5351a9c64d44a31564f8f36593a67fc84105b92b5654f8ad48f431e8c3d08619048e33fc04a81ceacaf3b54b2ac1a906814fb634e84e50a664fb2561cad506f62b0ab29d34b2069553e02a820a95971e543c6954e953f2a7c5508369159554ee1b0836316a9211e4178846953f0d741ba8a9eaa0f1a7c3d581d7063e54ec41bc8372a0d4a7e94f929aaca3076c2b754e98a6a53a2076c0ed0ad9530627a94c08247048c24d54698f2a1e34a34559b80aa566a54ed65106de0dd454e565195520db4564564f88a25432b26d47f03f1592e1b08cf2ac931acc15782ea99ff0264b224cad96a233f41b48d3296a70d7459e4b2f965e32b467f836116a534be3da87b71a5d591e06e8068ac8b186412356438a5614d46a056418baa0f9264fc589193d58fe69a8b5306d233fab03d60f2c0d58f61ab836d06de2d1ab1dc351048d327e2c5865a965f58ec597835b193d58ee1b68357168958e61b6836f170558de047808d039d58d603083e8ac6718641215631852e532ab17c4f5299d57ae3c6879b09e254342bb85d52bd558b60938030ac570aac9cb81bd062158a63789296ac4f14ac0b59304ac4b225c43456238b9a17fa012c02507d1581608b9564abd757acb0243a183a60db41d0560b864e582aa74c31f29d124260e98375121220dcb0b56218c0a0c42588cb11161a0d6c61f4b1186da0d5c588561f86220c3c0a4821aa87f14e4a1f4e5983de3962b0ec1f103ea0c3ab0dc7950f1a1daab0cc9150ebd236e45a88daa98b17342fe4655a3860da40b494c48ca3195432856178f561a7437e561586f62c4ab09c5510881584626b84d302960fa2b07c3b70766134ab06c14106564e32b05c2af2889582639b816d0a11581e96184d8ac0b0f941f480231d72065c09956038f1a1e6c35c832d0e3d58061ae872d0d3a1d7aaffc6a30d3e306a3ebc4d90fae134aafec095048557ee6ab8d490d4632e2afcc72b02d650fe3af943f031957de3528bbeabeb1a7c34e8bb4a863151ca1855f385564c82af8c14d062957be09d84c4a79f4f3c2b655ed8f6a30c23ebc14709351f3e155939680e301c43eb87ceabd7005c1f455dd8a42146c0bc9392a7a71ef49e9886caba71ee42b755cf8f72159aa95d52b00d956be3d187a10f360c541a281ce80eb00d403a559f8e9e235aa74c36d29d1566e2e583d8ab2f05fc0bb849aab1705341894f0f9e1e2042530c03d14c103b696380ecaafb172cacb5567807202b4ab392aaa61b1c6c3014193a61a107a0c8c1910342064a96dc7950f1a4b6aab4cbf3063a2f42aa6c063043954ce033821aaa63019426583ea9af3005c6bc551d89e20f92a86c4f1299d540608b82bea9d34f7c992886ca9a31bc494d40b180520342056c0b1000602b2a5ec3fd00ba565262ad4bd06de0d5c62a54bd989a0d8c63054a980ba0fa2a2cd59b077d50ce5fb837d15f150b65ce8aef06ea2e32a09c021048539661d78e588fab07bc3ea54098b5652f2717c67f1c5d4bc62d892f099b70a8466d484d8a4e2132714c5ab1c514f9e01d83bea55b138c95653d1895e3e2a716c11f1c59383e0ea8e0e921f16e448744bd8a5612f2704c0391c111c9e1c987269b1f00ec1e04d7d9b1e35f29d2c5b125f14e161299568a6ef07649f353738a5e502240fc555103d4d7e2dc9372a57b0dc4a1252a9806a57727e4c03d1f9149362789532a3870da4a8e4fef83a650ca2a0c1e10a813f062a1942c9f570794a2c4fa587524dda48bc3a9122d237e0f688de90db1ef44364a338abe4af24c1cfa51f5628cc1ad89829f570d741ba89649f4b2874520836912cd3e762d588e89f1716d41e04f3b822604ca798c03d03f93c8e37394d09e4316ec388840f27893bee2e685cf0f4d0b9634382e50d853b762e9954c9dab1b3417f4ed3845a568a225c56d29ba112a767c06507cd) (ReplayFast.packedGroup 6 0x21ac1d144f38db613cc9b257578b761af20bcc17900614d263df832d0e41193632696228e8b05fc9a447418e821d142d156938b6e129c3ac82d92d255cde2da9736aeab173c36f85a2aea7156c2aa8d5caea309bca99573b8ab6155cb9d574f89623fd2967c049259d5d3643e8ea0ae9700ecb958887077d5d2616c890e8843156c2ab808b0c2a1082ba3c55b0aae15642aa8d8d07b635aa45dd72d11765ccaba2c7c50db61c72ba1d5571fd55d063e98f42ae7f0964972573d9f9e1a9499a573b90fe4b8c445886f0836000c1df572b8ab6155cb95573989625cce2ab85552e655cde25483c127fe5cd62ab85590cee122ab98c5570ab212a433b973107855cce3aa853aae634ffc245572f913622b2b96c55b0aae182c20c4ea18ab61564750572b8112106a45dd2ef11755ca608c8030ae4f014c1e9572590364aa2b91c67f054d5c862a78770ae3f144424d84970dbe533a03bc07727195c76305841eab730144adc571b8c7a14d45bb571989ee5b8ab8bc7570b5e18b26d2c2ef03ee20e440885831b494f4e0ed93d2ae2b1abc35a8650abf70e5436e87a6abef019cafb45f18bea17c42d155f78bba0fa26a3c6e309b118062c9858b0c011a36afd868d19621a7c6a34b1f8b6e2c7a505d5f714ea2a643518a0aabef1a34539869f13f91a3634e95f68d131a3434487a6ae271b7c3d3868d09b55c462539140ae1f12a48ab570d8ba6087262fc7ab0e5a518c62f875eae171a0c34087a6906f075c3db883707495c260e8837d014a063ab83c72b0a5a1d72b82c1d706e60e8a796c1d706b20e8a794cf2d1e52073aa3dc7bd28f5545643488cb2a295c0e0f287c3264213c498385770a7e048aa3dc1db28f55c0636c86d70b450bfe0eb82feadff480c90884a923e15bf636e93e106563fa4a92537f83ae035c3dd863d26fd5bee1968602adf30cac951551f8bf2567217fd51f01e50a6614c82feadeb17ccb7a47d78e7a1ce43c984f316da1ad43eb83dd26815bde3dc9514991b1ed418f8c8d06495bd62fb9340ade71efc3b456f187f25b523c0c7b32a2a231c464890b11ea1bec3c08666addf1abc5b656e38db61362b07c5bd25bd57fe2c4858d2c221f5c24d802307d154361f296412a0f17643d34925abfe2492a7dd5372dc553c63e384fb0aed51be0958125072e037c0e7817128b524965df8c190d4a30d2012c471004915ce0f8827e83c34e1c13f402588de0a4c012854b03c2536c2b989250ee216fc09594fa924b04b427c84fb09e22492761d46f0629249636084dd024a04ac0af92df0b1a0b04a784573804a15cc22d84f909e213ecb7295070a9607842ae8ec302a62492884d109180d249626e815f12493b0e2a581e10a82067c3b7844102e21cec2154925825a536c1cb86c11d861e6c4928275039e38b4a78d1b3221232e2761c39729e209e40e7817502e23b0c22054f1825a1b0409294db072e249413a81cf02ea38b424b831129f232e4a9b96cd19662fec65a847f23bd24960cf81bf02ea05c4a784025adca0e5ca83854b03c215dc3c5845b08d2049409589252c1e54349bc802501be4b9c0ba81712752166c2c6842b2dc34b7c22049258a96541cb72845b08d25bbc49250278b124b7a492c12d03c215dc3e3878b0a9a4e242a0819f256e4abcb70817126e20cbc095812d124a07c4107945a924b0c544928a71204e01a2b77c1e10a96541c2a685770f161f1c234812b025a056c9c4807f00b64a8c36096eda9f22ec2a78c27f046253c2b75c06107cd5ba61b1836f19ed5b863608a512a6e27dc52496e114895b9623896e4adcf075c1d156e588de0a42b71cd1b06ae3412b70c6a50a5a4902b6fc52d08fe4a32b6ed51f01e1313e2ca85fa95cf2b9cb6e8c4306ae313ab6ec36b06b2325a573cc5915ce3292012c59900495b6e31e940eadb311bc1495109a2122ec2a83c0cf08de0314149510997fa301455a950717cd30fe8848253227523f661f88fd188d5b5602e807eacab3534b6a824490a321944308845109e595417f482d8bea17c49a041a1905a4d34428886106860684a1156d7801e02a2b6ac099033d5aee2e883fd0bfd3aa675481f696ef1ee45bb56af86ba2bda691c3b32d7533d65ec8afb06b62f9a5a5cb4b19ea0da4691565b95f22fdc1b48bd697070d745c14cadacb632b269ac7b90f5e34d2612cc25185e14c4582569f8a6a5aba9f3c5b127cd4ab629392aca74708cc9d156918b725a7a697c7b31a5d4f4601b93d0916f00d445b566f8b663822b05c6e12c1550c639e9430ab171b9cac555338bba54ca241c3af090513062ad84c0879f0eac1e7483d83de20f2a46c54f2919574e3ca878d0b9a1dac35d96909d7b59bcae9445188a23af2b5dc5d50b45514ea299334a1bb096c88050b5a1ba426e85a825d04a6096484d50b5ad76428412790b4ad77096cb5d56d381320d1408f81808cb7173432d569d80b65a7245ec8bd10e55ae604d85170301570e2dc803d2b85083602a820ca16f42dcb5c55cf863a2f225eec16b02d22f7225dc7b90976573a2ebc5d7043150163dc94050cc95b4618e96cf97860d6c57a56cd97ce301418e8bc6ad970aac9e5568fad1e2fca5edcaff06b62f6ab64d3b118015b1e5f3892718015b1635b876aad8716b4029952aad832e345cd831d17115afe292876ead7b44ac868824d2329))))) (q (q (q (ReplayFast.packedGroup 6 0x10e47f94ebf9ea63aa41c9833317153aa612c8ffe8fbf12c46c747d99ffe0e4c3ec90070fbe3fa478247df9d023afc97688110fbe3b8c2d8803d049e3aa40ff4ebf9d021f7c771824f0b6200f475481ff102a4cdc3ec90071202093c7a983330eb638bc9ba8ff31fb63f0c7de4ea9859a3d4a734d385059a4bb440893348fbf1f7c01e8e808fbf3d4c1cb83932b063ef43ec90070b621f7c71a8e811907022412e860b059a4cd4a14881110324bbc3f7841f015e14041b495531c5e3f6a3eccf531d0200f473484a91fb655e47828ea90cf21a4c2d883a9043e07ac3cc83930f220e5c3ab82590f9a1dac4088815106a4cdc9d28fbd2b0a3b8c30683330fb223441028c8299ab0bbc66a4ea9859e3d4a734cea91dc63afc71a8fa510f2206c7408393072a39a499a4ebfaae609247a997491d013aa67408393072a093c4878e69858a0b44a698f049c7f0a5c8d44e1d8ac252226f6d487058537768d98bbe9b9b09d410d4da18b6e563267fd2b7255e0774a7f965481eb0104b9440ef81de069407a4ce5837a0d42451c56b096a228c4624cdb8f6205ac2988db49873035ca9a4c3781ae531c6ba4b358ada52ac2854b0f86b650940b494f6939716242ca86c49097086410b85932825198e33193f685bb0d8c16e48398e7a1dba3ecc67906660a923a9c6dd0e491aa631f87b92baa5bda316c7b929265bda309d5f51781172609190348ae70444b9143818b5a07e21bfc79b2d3a0c4a191ccdb1bf90c86855824b21750bde0f9826085eb097484f42a78246554c17542a38b7216b48fa42418b565aa2113c4a1095e43b2101c5930b1617f20fbccff248d06860f9857282133c8ca99958a820f1b7418840a7820e3d02009c60d266a2044976822b102a4cdc40b884b10321fbc41a88f704ca099c2d980390c1a0cec19e867905de0a9c009800d021217240d080a703a60c82053c0a703ae2cd20d0c1b110d223640d08ce5284618b20d0c7b10f560c8a083c241058a06841248e69043e0e4c1cb81071dae560c12f8f711f1a387430585b3266a56ec01c942910321d343ab87ef1f2602bc0c1836905d20b9c66a8ded1e31041e0d08221020e0ccc77a8ee10541041e12082a31dea0b8c1ca839305463bd4ab58f77075e39a415080392b76090416281a10492087c0f58da107123c640fb88111032205c97687ef10ba089c115826704ca184c354820305ee0bd43ec8085020e0b0c3438f9306fe06140d888d907361d4c1c0437f870a029c1bf875303ae4e6a354c393072a2f0a151c241058a06841248e69043e0a8c3548f1905de07e42bd88388d530a8c12081a1049239a41cb86a911ca272c01c80351c3a373407d82e91f1a0a447c9860d0cba5c5a4e5c241058a068412481f71cd11aa612082c5034209247348835139615ec2c181ff000a0aa2151c241058a06841248e69043e204441a82a30d523c62151c2ef1b4a001415146a990221aa44e5c83525da090416281a1049208ac00882e91c7e0aa2354c60d1f190906734839304821aa47a082cd17591aa61208e691396387401c958f0d51272e0d0825f1f091aa612081a1049239a41c983971e820ccc76b958304be3dc47c68e1d0c1616cc99a95bb285220641b48ebe84830e4c1ca94d31de906867348241007256ec7f181a11fee087c1c9839529a63bd43548b8903d60a7414b820313963aa2354c395072e30dc14b8c3884833fdc70e82a12ae63e1477a41a19fee1aa477a81a11c3a55cc7c241a1858a39a40d093351f190686add8395161e31241cb8c39058a3fdc73483931022205497793371bba3b5c9c382411ee23e3430385b32a1250a4b8e862f0c560d7439581a09bbb1aa477a8ff706663d02587c6a91dea0b147a08ff7053e0a747348393072e0ccc76b93872ae609047b88f8d1c3a181c1d685b3266a00e4a14881110360d740408c3a8d530b147fb8e69043e07ac1c98395072e55ac1508f7700720ebc17195ab05ce3c647a086750b363e4c12085b703ee3b5c408881711de2c3c3548ddd18751aa61ae831d0d512c3e1ca8c4906b604b45874ff787262e2c7f1cf411cd209647c64fc7851611cc1444f85ab8a3d02787c5b31c0659ba772c5c70bd53a2e1c9839505c60aea71fc6791f2537b61778ef4912b1c44a0a47cb80823cec0cb9308892f1adc9a4440fa91e55b2055ce8b24de3e1421d840f1f0a02ac2168fc6881f125c6f68e3f00723c3c2dc92ab103221dc1e0855d0f3a158c3e5901d273e3f8c25080151fee52f42078711293d1f2e2549014892f38fc01c8f0f03d215842af889524ea40742db80ab1f8e55ec77280872556204440c8877085a3e141d483c10f9612a408384971fc502ae93a901d0b6e38fc04480391e1e15742b192ab24de20647c287ef002a02ac075947e912b15842b1805100a6225293ad26f24ea3e12a3fc671080211ea93ac5bf1c7e005402492dca4df3c3c5305015ab963f8a7aec10129853c3e7ae8259202933fe93a84a924dd210e33b8490907f16b4954947f27f91a7e78792aa85bb0c6c14b872d0d3e210c41f82dc9087210c427965690a733fc4295325adee4c94b3157618a5a2462a3cc52f28f11dde3bb877508fe131428488a7916a229abafc5d107c905f6342937882f305f40bc575da5c60f42bacc17f0e8a1264bac575b82fe5d663a48350a6cb) (ReplayFast.packedGroup 6 0x9c8c480ed23e2487c19c919f073220440fc85b705d2498a1ccc3b1076a493c1d992470b4200bc97692cd26ea553c198833305da0b0c8e2433987620ecc92380272312172c02a83b5249e0cdc0f483b724a600b42ce825f048e498487187450b6659bc01c80891372120c40843378c164982076c0ed020a5c5a076c9a50762487c1cd8399062e0ecc92380272312172c4c689ab058a5c5c035893b052255b406a8475136a26f419b86e90bf21c8c92f86b713623ccc4e48533007203b219bc9a50762487c1cd8399062e009c8c483b724a60ed492783b3248e3df4016859d13825a8c18e8ce52a9e26741238821233e220c19c833709820f52bb6c0350b66380c955576b876a0edc8a9850322a93396155830f061a1e4c6725717ae2e26aabb4c0271b495d9e3e3944caecb16c447457638b724aaaba4d34307815ca63c987890e4159763df965cae2f11a4b8b572382820cac9f1571787660ec42088671137e26f43dc97172ca22692b8bc7b907660ec420885e1119223d4333863d08b226baaa7c5cb2a9d5a5604586152d295be62368292ad531e4c3b5569f943640d453f569d83b203c2a77c1d929de15b2b2ac1432ca952ae29b81d50f5e137c9b994ab0ad55a4e1d883b5018a153c220569183b25012b2bc3b3076e15542ac855b14b629542789362acab0ecc1db84f109a9594e1da83b7143e1d14524563f942e40d453d47618c521d8249fc93f206a253ab1ec7b50ace138c4a3956d129d2a4eb1e8a8f0f722a4ab1ec7b30f6a2a2ab0cd2af04fd57d64b1903512e957c68b291170596449aaeac3b5076e5622ae2c63d281956eeadd85390a6e29b2addc9730a6625f2accc2ab05d5563e12e94a4ab1b1a94a1f556f805e007c099556d87660edc0a184f509a9558e0f294f0aa6b0da43b05513876a0edc39e85430a354a5e2a294cca34f19641d983b501ce115a8b1c3b1076e27424eac12d0d892746941925d09524a5a3b9c7c10ede1cfc016859d048a1dc4a4883b3076e527c35b89d10ee648fc8cc824f22711dce8d3877322c527464e889d5139a0d5c9d851a7849609648d354f7819e1102a68c0cf29a153360ba94cca9a30ec41da8440a89f5294a27862aa98f0ecc1da80d501ae531a979c0e725e5532e508903514c5531e52992f313cd524e16c9114a91f1cac9b987ab0d3a22ccb0c548983ba53faa3fc375053951be14e963d2add12469ff8490a82b0d749f64c25ad3e3092a09c7a70a2a3b8a9c7c6b90e45367e2ec86e71b3d4e160ea852b279d4d2604d842aa607176436d8d9e91f716e447d4d1385ae0b4c91d4b838f7e1c925a2d63f17062d141ba8d1297070d6c5c146bf8b161afa96bc7bf0d894a66342849aa4eb025404b8620a4d31e6c3c68724a29349a4b4891490b4e451a937c6af0d6a168a876d15d0de24582874d4d1253142ee0ee946ea1570dec680501d89ca137c6115015a3de128c8fc5007844e43a425490f29fff176436d83ec9fef1b6c26b4ff38b56171ca2c4fe3a2521bbc8964aaf95660c745574c89866632241154fdb82861b6c27b84d68eef11fc3bb85072956159a7e1c22d04fd1f660b587d89f7b0754295856c9f270504aa64f8d8dce57c27c2d3031f393dde28681229ee30d8c14b94d72a26532a7a9c5c72b313d062d393909e331bbc9c74f05889a57da771c68909353b5e33886029d7f174c9694ea9889a0fa2740c5bf0d89249616289249c6b4c849f084fe9bc711fc3be94789b4b1b74b7c46ff89c21bfa6d0d2d92e39335629a892681df50740774ccdadfa324615593e09907094c31992d726e92306b2993208fb30754295936729561422219c58b0b361b12040c0811ea50a76ab1963d2a762cea040ce81072623041ca94d31e0a1f640538081053a3fcc21f84331ffe38d47de85b30072320a14ec7d9014e02042df839311820e54a698f05059a1e643c881b9038214942bb8c91053a1d6c7ff4c918f321e443b7429d8a4a1b146628cd30d0a149c28f8cd081030e4c460839529a63c1416687d9014e01243cc8791037207048038ccd1fb6046409980811fe61db40cf8759194232bc1ac80cf188d02066668fdb0232401c2db839311820e54a698f050cf20b343cc8791072e55947ff876b1c6a1d5c65080391b4239a45048c9118fa0a74408881b01023b8a666d007072623041ca94d31e0a0b340e387990f221e7c1cb847d09ae36947f98fff0ed61d5c12c8ca1195e33146668c4706b611fc66a8b3119a2560caa04da58b6e14943ac96930eda32bc4838ca110360d640fc48c1858a230478295791fb636947f98f5305ce3a0480396930b6e241c40d8ea903f136963ec8439014d23067408ebf1dae230466ac7d9014e10fc13048c19182335401c8e3499ab3d4c76b8ee306663afc10f81c70f32072c3c881b903823694174876f1e52033c66a4da5918200d46f1829502b60baa460cff303721e442bb8f531dae3b8c1998ebf04920b1410f81c70f320e4c0e581c11b4a3ca417490070eda19e446085b70eb2205c68888ef10ba1ab429a83849daf3afc76b803904be38d277ac75b25f13b5e1cb83932b063ef47ff860b1d7e09247a982c50b66571c0ff8ff3102a4cdc76b92e5200d3b5e2d987d9014e10fc6418e349d7f3d4c16287d9014e0e4c1cb8ea91d7e3b8cac195731ffe3ef471a80392b8e)) (q (ReplayFast.packedGroup 6 0x74c53e851b14fe29dc1ba85390d3a57e245cc98d12ea1fcc01783b1003e0edc45c85350266282c92a84af251a0b9c4a7922e9417007c4c6802f12ea14d409988b90fe60ec425084a324ce0b9c4a79220931b26344da84dd0fe654844d884df1379263656e898d149e1fcca6685a10b1e0edc09686c3136213845478a85275a2a6450596de95bb22e40128a7a949f293c2708a4494e70dd4a2a49fda02a12bc2509208855319fc15449d5a70612e4088867f2e5e123a4c6c4df09c629ca45cca6309ca29f21decd1f07791fce3f9846b131a2b7445c8a4b08d61fca4a3cf7d151d1fce45c89fd128e27543f98a4a8ffb0dd44d247f3917227f44a389d51b3a26342ac87fd052a13741d883b3082211b422c806b12aa296c06b914d15224624a8981d114da2a0c270816b151e4f840798a170fe604ec3ee514d81ae22e46ce89e5131a15643fe82950a4a1eb48a6897d0a8a29b454184e108fe1cac54793e1142e1b5446b88d90fe6217ca5c80f2a29b035c0e889a5283e3fba6cec38b134927564c6852509ba0ec41d984df15ba1044236806b13aa07649fb88c9258a03cc06994c695bb137c52249fd9172263454584df14dd251e45c8947137927b65418745145d279631e863f13c7296c8d389ec928f17844c68525128e2754aeb863f11a6137c4ecc9d9234e294a4ecc9e508b2278a4eac4df1299251e4c684df08da291245cc469131a1ff414a85590a92152c29e8a51148a25a4524937309c205ac45c8a4f27c22834238845b071e04ec4a38a4303a2035c404498d89ba25844da494f934a0dd41b68a7f13fe1adc19682ea8ffb26343fe89d512ea27644a78a7f025a26941b789fe93ef48cc2509224929f2694292854b14f6291c2369377129d276629284dd0a9a298c53d89a528aa168426e854d14f6139453e89a5005e04b44ff836b06ae276451394ed29e65da415f49d58ffa367429285a10b1e0edc8db914d13fa276c56e89f7095e12844ea9232a36f462426f854f12e546262a7897ca29b2a4426f8a7493fb26941b790e309be27f44b950e392fa3ff60968a049b3b152c234896893fb26941b7812d13f91ff63fe8d9d09c2291423487fd1b3a138c7bec4e114d936763fe898d1b3a29ec2728a629b3b11a452347fd931a1ff46ce8a63030627dc7be89a493ef00bc1d8801f076e27dc90e91b5094604cc17392249efb0dd42a48a7e9b3b1ff46ce89a506ea1524798c46914a136763fe818313b627dc672c469148927de017801f076e33923fec183131a1494017801f076e1ff44fb89db15ba339625084af236e48cc173813295bb29b4a2a89a493ef2b7453989a506b60dd41b68a2514ea27dc4fe4add89be2a3c4d2835b06ea0db45178a9113ee28123fec52514fa29ec4d287fd06b60dd41b68a2714fe27fc4fbc73f13e31efcb6247fd934a1ef43fe8a7713bf05ac9c247fd83aa0ed41db87450ffa289a4edc3b107660edc90e84b924352736a5396e6931b13744b04989944e1d1453b496187660edc9b1493b90c6470a447c0a51b6920860e187a68d5b096c89b467d93e240d44ff44c181fa539a25fd00721c5111e12d90cc87ab16e4798430f8dba0c3a154c11106660aa49659374879f05cc1a643998ab2155c249419d83d216cc305951103fd03b6a3f946e8117022c07683b1033a487c9af887910360e64ab783b7245a0ec490f85a10b1e1b142a79235094a26c21ccc3b1243e3d84b8b923b05ae056c8f0419d833a03b4ab7433986560afa19bd717076e0cda0cec08b2e2e0ec41da8339033a493c9af887910363d84169815b23f90ce6b8b83b1076e494c9af887910363d84169833782b6480a0cec08b01da067419b89f70a8a27f4501847f2ada27fa19bc2d305b25c5c2d0858f0a9e1b140ad9210833b0ec41da94cd033a140ca7b89da833b5c5c1d8925d26be21e440d8f6105a6056c905408b81da00b42ce83b5076e454c8aa808b220a44dc0ce89cd048a26943a2836f06da276c4ef89610a06153c8ad419d81da022c882819d076a454c1d89143005e007c19b90a5011257a43f8887906720efa19bc08b04be44120ced1370762450c01d90a504be0ec48a1803b214a0edc8aa83b522a600b42ce89cd048a26943a2836d13b62584281819d22b5022e1da915301da1684017808b10524dd419882c1222a0ccc89b408b876a454c30a808b076e45541d89143005e21dc447841f0a06456c19c83bf0076559485240ed866e0e6485283b522a603b41d883b707aa001421e915b2ed64e9c1e78add22bd0f5619b8399214a03b41d883b7087a456c9d3976b076a454c1de886f25de226c1e780112e3a457a1e7c3b722aa0ed48a9976b1ffa210c88a82e722c10e6619b80ed073200ec1da9153077a21d4477886f01120edc8aa82c5079e45842da86770d5a44dc3ab915e879f226c1d9914d076e45541738931148a445422c8d9d1d760f3c5294399876a0cdc8a9808901da00ec1db9155058a12a48b0913705ce445433f811106720efc4378879106a1fc415480af06b6269219cc5b122bd0cde07682c52d4d03b64c483b122860ec41da924f066e26940f483b724a60ecc9238f7d1efe0b14b8b806b074e26ac07691a705060a044d789bf1276111422387bb2ada075c9bf80f3136a17142d687f3097e07e446b88110cfa2342076c3b1058a) (q (ReplayFast.packedGroup 6 0x183c2d0858f0d7a1cac3af864708b218b44d846478fe6022c12c91608c5b27043f983b3076e527c27f86c9206a585cb508a0c8c1f11a422d8a428ad712a49384567948e11fcb2944b58f6a159a0c8c7f3076a064493f43258f821cfc3b542858b4200bc14294f285bb26944e0831f025a2652142c12d057d06462b8927c80e301c4012819100e301c44ae419183220a14a66832514da2a0c29682dc864b26c44e084b503210a1629289c103221eac3f98545050a0c9429285451382064416e84b5934a1cb40ed941485bb06444e08285142e0b747fe432594da28441928869134a0d742b5428583221fcc1428a6d134a0d749d843259196159a142c3b3076e40d44ed89c103221eac39685a10b1e18b435e838d076a1a741428a7b13c22a0cbb0847f10be49ec93988d9088a279452d845d15150a161d983b7206a0c940c8872d13820a141b1812d13fd0c960c889c1255a0c941b1812d14050c963968285a7da076c4d2419180e218b44e083b3076e29d44c28191206a29fc0128a91255a4a5c54341918c5a01c44c286950c8e18b450d8071130a0a144e0896114ea0e342aa87b50d522a1c0b68527096a230c45988d7287614241928a5d234e0642192c4850c1e149c25a88c7121624d41d383b10766190c22289a506b20c7419286a10952464c92546478c8e1aa63168071252e2612323c62d00e226143238695804a2a42323c62d150e286c4e08a750a4e12d4467886b134a15ae18e886c832306444f744b58f6a29da142c3b5076e1ca439b9541150d01c63168071139106be1ad83a28323191c31f8a5d08ba2a5a038c18300e256ec29c8ce480e301c40e989a480e30644b2b807114a61bb41b489c10f5606bc4f389a5096a18f4320864326ca01c453789a512620da44e087ab0e5a05a41d3891f0ebe4ceca9a869511aa0a1499b894d111e18ba25ac7ab0e5a0e3425a41af86d21cb40b4838d0fe60ec41da86471242236440188591196063ca32856b0142022c53685710881064603886ed13821eac3968169071a469c22f845d13ce253453781d101aa18fc0c881af096b2484401898c83231fcc982845b14d901c62d0858f0c5a1af40b4872d13821eac1b4869d18be1d7c48a884f23862474400891b114a1fcc0c1802f003e04cca1f84b50966064416281d102221fcc038815d011609348b040718076021c0f683a7076655d4824915100a601c2316d5130c5a11a4522862d0d521dcc4e087fd08d211bc29796550e6e155c1c68a4d148e1ecc31e86cb11b624623fec62d08d200944b447738c5a1dcc2348a428ee7116c31646ed93820ecc1db893c8d5318b42348a488c5b26e431689bd13620cc43f9802d0b3a0ec41da85270d52153c220846b019e09143b987f30116468c8ad824f25291aa629389c1255a1fcc1d983b7129e25d481a8963128e2692316c9bf15261d341c689c10fe60e9c3768a6912662a0c3fe85551156295c8d3845f13d6254431f81d92dee18b435488c3281a178c2f288d70e621cd48c948ab8aaa1ff41c6863d1156235c39887351291253e4d287f327b9252631e89330e9a26943f99651119e21ac46488f503b60e9c1d1940d0cce0d642f1893f8bca464a455c7f311864efcb7b89792d262542376ca93071a27043f983b3076e155c39b86ed13c229b44f288d711b22184455885f0dfa24fc50b903514f611fca3c84c512fa068c4d29663063e3ff249fc557152627944e089e111b222ac53687f3101229ec49f846d149524feab6847a901311fcaf746fd88b2292a376ca9313821fcc37686fd08be202431e8a53255a149c4d2893f128f0c742444809901226c249ec6cb0d9a532a404ca930e6e155c1c689c10fe64ab429385671186235c36689468dfb1cdc2ab838d1382253495685270dfa1b3440488d7118658f2404c63d0c7e25248d3893c8ddb05b439b8557071a27043f981d92dee230c37686cb109a2022376c7f32dee230c2ab89c107660edc3768a63206a2844366880991ae18f431f89d88ddb1fccb7b88c30aae149c40486ed0d9a235c31e863f14aa469c4f446ed8fe65bdc46181d9151e235caeb86ed264a2692404c7f32dee233c46181d907660edc5428a8f11ae1b2426d81351012035406b894e951f18f431f894f927e469c4a74a858fe607644d2831d26491ff61d983b70d961b343fe4a7d8b4e464a53bc7f30acd293e3da8e0e83171ed470788c5268e0754295816b031525861d983b70d962582316c1d90c59284e1b7831f10d9283e1da83b711ae54e439589ec8cfb0ecc1db86cb0d9a19f23d7c7af2a2a5c12505c78b2545278e3668a1293c30ecc1db86cb0d9a58fa4edc5590aae29da4ccc0d701aa278a4c6c36927a924fe1d983b7141e40d452a46fd87660edc49f43258f6a1fcc1d983b70dfa0c944b0c6cd2d3d253e1d983b713c240d44f4494787660edc4da9035133122e61d983b70d961b34afa47fd94ee40d450a47f389ba258426e87f3128e5d9c4a788b90ffa2a4245cc94f09ba1fcc4a3976714da26344be88b9005e0ec400f83b72baa2a0c23f852f24aa12bc09986b725191ff626e87f3128e5d9c4a78a6d131a25f445c83b72b761ff44ed84a1245d251e45c8a4f08d2253c4a388b8929f22e426f89b09173298c4c689750fe613741da83b7117229ec0f28577134a53c43d487890f86) (ReplayFast.packedGroup 6 0x7cc4bf90b50a6e19023b1c1db28091d863b18a810ec225ea3b1c76312ee149c4b747638a5614d453347618a5e29aa3aec75d12be0d6c4e7475d86b20dc44b246ff88d2269a37ec1d72cc51bee4e98a4106ce2872376c1f503e60d341a781bf0f2a0682354c1d72db51a561ae96e68cfb039c32c81a08c8f229c48c46438c7a23e2320c0a12cd918b606782f68c23490489c82d12375183e06782608b4319c42fe459d8f5a1d820c5c17f0315163e0fa81f32795159e19686c4854b194c13f420b841616041524507898e50ba262c351069a1874a9641398c7a04e2261c26f051512ee381870d0f4d12d69e48dda888b35545af85311a9d10766cf92a286ff193c1bf43cd8b8e16b42f643b78f361e3438e43b58db2177a1d9cd411a06352469f8f7119cd0ec6021807e874f1ef417f43a1803e1d0c3a385f0866f0b4458f42dd806e4bc2142c4af094649520fbc4ad0956127c92d41a98a5e14e429a8d9483470da4657419183aa074c0e88ad2831707d40f9874906a904e63dd95d8805f13ec017408b89f63332038c6d5101100be2a49766803f26ac23587f3003e13f404582492b4e5c5a016c7bf2cbd009e36e8312803f26ac23681912a2607dc03889c1003e26c40138a2f1456250c0d4852703b2207c46381a30d4604b44f94027803e26c44d581f713821fcc4d2802712aa04e40968a050d460c7c41b40278322007c2a794d1004e02ac016859d0322525c121873f072626c43f985a10b1e0a140968cff02821b0c43d91630eda09ec0af8a0a804f064400f89a503b626c4a8989ab00e22704293956d025a159c50186a31919007e0c8951303ee007c0138a6912e614ac5364027804e149c29a8978804f25f42978a82803f0644a8989ab03ee27043f9801f005e062c6ce89e112aa25f45418999027205ac0e88557004e285c404813b1009009e0fb895513821fcc4d28027062e0c9c50286a3106d009eab7819100e207dc51788e12d9609bc013418b8fe61ed440f93bf03b224e2017c1f713821fcc5348973149e29b200fc9b10316007c23f802e8317062c4d541a98322544c4d58071144a28ac23f956d144d007e038801f1339068e45287f30965007e4d5801f031755b44da4139aada29ea00fc8c7114a22a40fb89c10fe61b2c262813b003e29b450b84b303ee29b44e086930d4628141939598803f007c017c1912a2626e200fc9c10f6a1fcc46388a90d9613140d488c3116626ac0c8874d076e141c28486110e5e0b740c583a1003e1bc4017840908164a2c849843d006e4a3c87592f104ba48c2017c7f3076e5c5c2069284803f270435086a30fe6231c45486cb098a04ec09c81a30986233c435890b00e20e9c37f85c5107a0cdc4d5846b005e007c1db813302be46b44d282ab2cc628621d0c3b7076249544e086a10d4606443a6843d24b24384a1491408317230c45987f3118e22a44e086cb098a06a4284872f0a0e184426188c9258a26ac0c8874d074e0ec41db8931129a25cc0c5925308d6102422c8a6f24ae294c90e92590b8a563c49f418b926227043f983a70b6a0eec43792ef11a20f3420e808903150b7646188b30fe6231c45489c10d9613140d485090e5e141c30887b50986242c1d386fb0b8a0b744988973074216ac9e683ba874306443a683a707620edc90e9259134a0dc453e42dd8fe6231c45284b283ef0644038846928d6287a0c8c2dd03223cc45484191832219040fb419193821fcc2d0858f0d7a26c434e81f70a5a064494f41f7832226c44e0869d0f560b74307855b0b42163c35e807107660ed41db8a2f1b3a27843a28a832e0e49e448a8a0f088a4a020c8c2dd136201c41da83b7032214b44f68191136214b43204191896a1fcc2d0858f0d7a26c44e0869d097618b40c8860f03ee11143d5855b2caa1904395875f0742245446b86cb13c5190603884692ca5159e1da83b713110e8625d87f30b42163c35e89b113821a7431681910c1e07dc22287ab0ab61d7c48a891f10d6235c2b38317064e00944d2867d074222e2316d0050ae2405a2b3d65500e22704017801f0d921b2ca228a270556009409941f78fe60ec41d983b703ee15c493b44bb85ba26f225ac4b505ba26941b7837521c512d62d0858f0d7a26c44e0869d0c8e59544d889c10d3a13e42b889b10b42163c35e8071076e159c94642dd8d2a0b7437684b5064e1aa225ac6ed134a0ecc1db82dd206a1fcc4e089b1139214cc25a88c5120618b43da85650c821df4321876306ea0dcc04584bb09fe11ac09689808c87272432089a50fe626c42998751276119064e089a50fe627244d88533096a231c48587b50c5a1bec1c588c51206230c307855b0ebe1d7446b83730b4e18f432086431f5e18ba376c69513291aa61d983b7206a01c44e086c90d9619f451382ab28890b76038899d0fe627044d889c90a6612d4463890b05ba1b34b50961685bb0edc1da87450fe627044d889c90a6612d446289030c5a1ed450a872b0ebe26941ba896305ba122234ac7f3138226c44e48533096a233c4358a13134918b64e089b10d3a2722307c9b11382183c34e86a914b9183e30789af0dfa26bc4d8807113821fcc3da86a90a6618b425a88c512065c1c34a46a988b22942316c9af00e218b434ac4592ca518b63f989c1136214cc25a88c51206231c48587b5135e)))) (q (q (ReplayFast.packedGroup 6 0x17c600f85f08b47007cb3d42b5803e0ad22cfc01f2c59167600f865088f3007ca914467803e542a1e7c01f28b50cfe00f9218867b007c32b433b803e52d205ac01f01690cde00f8928862b007c9e1430f803e4d8217ec01f26810bee00f92c085f3007c95f42f1803e4b0a018c01f00610a7e00f85a2853319e419b42898b221664969428783822082142c7b10d29099e2568284826f04dc14c413583ca04d2132c03d2ec509063de9650844b16d43ef42238b72090203bc13f00ed081627d96fc83cf1b5cb7741a58f7a34d20c7c1171d15037e00f826305ee037a0c5c1d5279d04d6b2795ea80571ec4b00401d86ae54ea004c18b001204d42a781df02ea0314015859f08be11b421580090316153c2c8801d2dc104d617b8263051218b400440d98f8651ca004c6ff001207d40f9818b279626844ac835b1335002609a899703ea07cc0c593cb1336088c124828703161d3417b81f503ce07c411281a522da43f414f829701b219148c285b30c66464c47680092d6103660fa81f1034a45b414b8287067a0cec17b82251376063c2aa8391040a0364136883104ca06c43da82f122e219f44fa4265906220bc0d882fd0f0d03660f882f7050e036487e82230492062c3a681f304c246142d9863311ca23b4977881b1ff23d848bd843522f108160fa81f1034a45b414f8287067a0cec17b8225137615541c887bd283621a4430880111ae1b4c8c281f121fa16cc11189bb031e09240c5874d03ce464c1e7892c834b0a1c17b8225044626ec0c785550492062c3a6839103ea079c1338205034a443c4d087bd283621841328169067e24b446b91bf0d9e16cc8c94265a836218442782f7040a0d0439881f5221e09240c5874d03ce46fc2d9892f2325069617b826504ce15541c8833b05f21ef44d0418f83b607544b34135834a088c51d897b03ea07c47c68a790ab2074c0f9818b279628b40b482f704c20284063895301aa04d443496e7073a1edc18b830f151904d60c582f7072207d40f888010362063c09a82fa834b088c0fa81f303164f2c0d28167062a098405080c7283621a43fb846712ca24dc0b694a512ee3f044b5446782ce07d40f9818b279605a40b58941145252947e08a20862b28740b48966834b088c17b831501aa06944368944834b0bdc18a80d5044606944368936834b0c54a0d88691002069411183cf83e609840508188862b088c0fa81f303164f2c18a8965143a1ef413080a1100a36d43e083ce862b0c5411143cf831614943b7873d0ec10c564d087bd2d6625642aa818b05ee0e440fa81f103e6506c43482610362028409a966d05f70c542929490851707549b34223930e0a1c17b8223079d0a1e14582fb14761eac17b81f3050e251413080a1289e117451a42fb85160f3c0fa81f303164f2c17b82fb06b625ec3d582870eda0984050944f08ba25aa17dc28b079e26ec0ed941b10d220040f98261014225640b4818885170bec0fa81f303164f2c17b826313a60a24145875d101221849a6885885f70bec1e7c1f503e6062c9e5899a85f725641b2824905ee098c14589a11376506c430934d0c560bea0c5c2f704c61bb412482890b3a119c0c589c50dda0bdc3208479079e088c3fe8964879f1bb42ce818b079e27140f9919d0c5228c44bf8a3d28c6218c7f746418b3a119c0c589c50dda0bdc42a88a704461bec32048a792ca14dc516485592ce14dc51d46fb938a16740c583cf0df61bb2320c59d03160f3c4e286ed049207cc8ce86290c822a2237dc2f7101221849a6884f0c561174510946512d516760f983cf05ee1bb42ce86ed05ee062c4e28467079e092413181f3216a0314147846f145a14cc51144678dda092417b826303e6119c37d909b018a0a2237dc18b0df6287423383cf138a48fc2a58545145a28a40ed945c8df7119c1e786ed05ee07cc2cec223233a0bdc376824904c60a240f986ed018a426a233c95903160f3c4e286ed05ee167450e822302d2119a2cec6ed05ee27147f78861109e51940c5899a88cf519442b8855109e200441789152e1216744a28a3d08ce18ac51a418b915607d40f9834d02e6062c4e288b908e2229c29b86fa917307d40f9834d02e622e405089a1138a1ec40b383cf1b6a256245cc6ed03e60f3c85a48ab8dda07d40f9834d02e60f3c124802b003a034485a48a792ee14a44bd46fb8a622a021e7c9c50dda09240fa81f306e60df437d83cf12cd223e1ab83191c7d1bb6376898710db0a1c40247ab85ee098c402828a8ddb1bb417b826305120a443168983134227144cd89590f5611bc29b89ba90b318ac23389d6907b050418a4809a83626ea402c2f704c607cc401c261018e0a423fec53914451eae3d8816903e63b846da46ed8dda271230ac61519051bb60fa81f3069a05cc3d586ec8fe719fcac08e2e8f5726841ba89588ddb261c0fa81f3069a05cc0c589a1136e25647708cda85f711744d642f78dfe26ec17b846d134d0bde4c582f713421bb44cd835906ba0d6c4c389c505f6256217bc2f713411dce0a197188cfb0cb451f42f78f7a51543d5829305ee02840678773131619f4a2080d713590bde3d582f705251eae23589a68ee71dcc49b42fb83e207cc2a78acb019e586217cc33d05f20bec9cd47738a6a252a3b6c94512820d6c49b4641947a1ef454a8a3113ba) (q (ReplayFast.packedGroup 6 0x372c9e888790fd2399c2b78ef30f4a0b143cb81c3101e123c755480f806a388a2a9c56f1de6045c16281a901560054ab28e1a8217216433b87a505b2257c73685b50952042c054880f02b61bbc6d993d11d2e21d43ab8c8482170b644af8e6d0ade39743d2880f114e21bc97185531ca6174c18193a10215229e3d293d102b636ca2a9c2d9101e21642b1810b297a251c739410b85b236cc0858858891f0c0c4158eb329a504de3ab92f082170b644af8e6d006e12a42b78e5d022e366c33b95cb0f4a229c16281a9015615742b085532aca380449693d110de21e443a92e311361fa4458894b14ca394c4a9805327060c0c52f8ceb091e0f4c6bb808500de1b34085813701ae0764ada494b928e252a42cd5cb1cfe3fc416c8f508f4b229c3d28f3f1e2e0b6473047a5914e15bc77781c90f3a1e94b6b820106264ae23d2c5bb114e15bc777868703ea0b143d2879703921e3c0e1879d25723fa442c83128adf229c4b082cf059a3a7473089650e2615bc4b28e8512cf1c4c49a4965835202ac9cf80152dae39fc0af8e011d0a10fc73684a102b654a46d949638812527a4b0c2950b41252e73983f71295257e0d484390155203e453892c8b4316844078e668b43229c78b85a112bb057c7ab81a90156572c7a880152dae386c21f8f450942056ca948dca8b43229c78b82c50e2616eca5785950b4124d62ae8561126a12d44aad01d185921663028859053e0d4c388823b1235254e73f84b914c9229e4aa895d062e07243ce96d70b76229c388962112a5229e4ae96d7062e1e740e489530626174cb0e85bb06221a1c14f81a901564e7c16287970ac2070c4538e851cfe299408b8fe90972399cab283531d2e380411a825d1725229e2b08563062e1e740e489530626165c1888687058a0b4c4af939f0ac23d5c7a48f51097220845f688a71601257e3c7879d0d82236c392495d862e1e740e482010626254c4aac9551d3a0b547334959808204ca4aac2d705a63da24a9c3172572539472e82c71ccd15ce78e81c90f3a0c4477c94011b0615ca4a8c24f1201203e4078f69059a3c4a4a7c5d30bfd179e26785e68fe70ccc3f9494dabc210aa4a5c5610ac65d7a087c10f1aa125262948b02928f12e4412494580722c7a421d71d0022210a4a1c5610ac60fecbaf49418b6e0b44b4b49398cee19e449c8e7e927b15842af8f1126ae3fb249ccc451cb9242e4858b62926f19c49de49358aba158425a8c18926716fcaac41a98f2e06a43c796be926302a4b6b81dfab723e720d4c1df035224c4aef41a98aba157c0d489330a4e14b45c049338abe15740d48b7b0a662de2498c1df0aba157c49895a516e124c62ae855f2639218e431941a925f1c442b7c409278d077e29281bb0386157c0cf80cf126224bc0ef856f18e614a4637456f8a66149c63c41df838614940dd819f126224bc6be80a103be157c2b189350a66149c26f8d6d1266076406b8937127215ba49bc7bd1a5924d60e185250376067c0678931125e24d449b8529025a33141b58d2892732324962969c926f157c6c283731a4924d6ae5855f1ea210ec2188f451e9e3d9c25285031b0a31bc3148d8108d63502497c1c30a4a06ec0cf80cf0aba157c49c8937126a10ec2188f45125e3d3a49bc55d0ac2157c63a8c7708fe31c249ac931127224d43cb855d06e60d9c49e85030a5a24dc686957b29f924f62ae855f1a5524e649885250376070cae5819f019e15747a8893908623bac3ad8c7b04b239fa49cc55d0abe31dc6ca83731a5524de2ae81c30a4a06ec0cf80cf18e23d3c1b98d26926b15742b0855f1b22365423f8d8892672b8c2998aec926314943cb878f0edd24be28184a51afd24b6a308e84925319dc33c8f7b188a3be2490c4e5277d246e19586dd1b4a1c942e9943704364ad499e49198a96548248ac0d72909242e5a98b488dab1b54af748f98d721ac414f48f18c0a369495c48eb8b6a12c43aa932707851ec6b4a935e828f1ec40a384d49133427c86982d1217920ce36d87208ff31c4ca57426da5fa10aa078c1d901aa1ee431f88991126520c41987f911e24dac13680f301e254f43338051006618342d38633204a23aa37bc90125b21bda46dc5bb0d8923666598cb709be32c2460c0651d4522e62fb85f3053d22ae0bf87492a4e12641a848a78abe157460e8c1f02d61ef49c2486d89fa547a42ac0a52881214e16091b29043208442986b7176e1efc5f689b303ba04ac0928855062e0c645e58395028236949f082011fd21cfca4b817310b21bec19b823b039e50dcae096d690b308049ce85d32dad2156a4c8a33183a304c293892717d9214e5f68565293228cc60e8c23025a304c25a8bb70a4e0c7c244483190a6535a416c0e5006120860128c1e90130dc4a2a48058abe150c97f93b70f4d1ff611a932d053d02fe1aa81cf04f64fc2059c0b3017e0be23efc16b03aa2cd23ebc1d927d51ec62698f230dbe0afa3d5c03d1d8a0f523c3c5990ba6174403480308edb1cf43b54761918257dcac5475d8f361e3438f474185a607e237fc4df2cc117562ea95068c8f191c038401f803e42ea37dc01f24dd1bb600f92da81eb007c07a46d3803e1d02367c01f2ea905e600f81788d2b007ca4d467d803e5bd232bc01f0fad194600f882c8c8b007cb804641803e5122316c01f2e29) (ReplayFast.packedGroup 6 0x3c9ae430f801e0c3a202c00f25fd073e0079314839b003c98541c9801e4bea089c00f022506ee00787a68353003c0e7410b92aa3062055c1750a8e52b2054c00f11820fa200ac8bf0a75003e00781bb0152042c20681a90156005421e8e38821702a420581ba8153003c054855d0ac213fc3ed8e39002a07340dd40a98376056c0dd878f0f3a02a40ae87208153003c0dd878f0f3a02a40ae872481534e7c08585610abe1c447ef81c9196632d423f8cb0801f02a400741c38ce25bea054c1bb081a070c1dc810b0aba1584054895d2d0a101446c41cd8ce2540a054c4dd021615742b09685039232c2007c7db0152003c25c80152b9902a60d480ab0152073421e8e26839b356c0dd40a9815206ec6ad80a1090239cc0e1810b190102a60e181bb0ac652f40e687db1c4e3ed40548fa4839b070c1dc895d09421e5a054c1bb0ac652f4085887910364cd4739400f801e137408585610ac632ec0e485610ac615746b28d6709ca3562007c1cd0aba1584b4281c3079613741dc81bb035202ac21e840d015216ac24083bb10de21d497188b1104a13ac0078fe71d4912060e183b912ba12849cf8480839b13740dd810b0aba15840e48cb3199201f456381cd08d6332a0e4c1a9015615743ce855f092e3f620e1c95f1cda07247c087db1c4206ec20581c31f2e042c0d480ab0aba158c2db855308f610bc32e8f751f224cd412d8585267d154e08281ba899f16542c685fe839b06ec03581a9039907260e1895d09ba3e5c49481bb00d6042c0d4878f0aba15843ce8563039202a438e85a90dde1aac6c38d5f2d0a23fc03e87d115c2179c0e6c0d70fad07260e1895d0376103426e878f0aba15843ce81cd0e425a120e1c95f03861f6c71041c3a73e257c7bd81bb021607243ce856303863e0400a94bd0b763dbc267860502b615cc188883b2802220c4a38eb0899f257c7c0810b0aba158420288d9081a06ea202c1a9015615742af86b71fb1070e4978014837721642a981c31ba2241c0dd41c38386154c0d480ab0aba158421f84ff1b5a101400a41c38aa606ec0e186e9099e1c4405496d71b9616b41e68df711c6096440d8740899f133c37481c3062e1e3c3ce871f080a572c2a98dfb1bc2229c33b87f8899f1ba42a981bb2b963784267871127e637ec6e888a70cee15ba267c6e90aa606ec0e1831702161e3c3ce80a90e3e133c4998f33007a37422a9c1bb0216570c2f78035035202ac2ae855f12be3e5c2db81fd10321fbc21e842f1c423e447ba825b0aa6022479a80ae8bdf06ec08585ef12be24c4ae18f80926306a4055843d12be24bc49880151c4117be26e88588377070c18b81c9037617bc0b2485983860c5c42c45ef92861ba46d9810b0bde24d4054871127e63a74736893909525a6a4a1c55d0f3a24d405489432b96258a49acdb30386133c2f081a901560054700843f1cda3e1449886f11d391e5e9cf8fa08aa7042c99a8815266e16cc4a8942b1db6182cabd8f748387154c0af81c28aa7154c6f38e85006a042c0d480ab0f2e16e421e83bf1c72514c80149078216570a3cbc1a9015610e47c045538386154c3cb8dfb120e36cc08586e90e2602a4b6b84cf079a3ccc471803d103624d46e8490785d225823cbcdb30b6e1a4c08595cb1bc219dc25187970d56241c40d87f9126b36cc08581a9015610fc6d693351bed1fe66d98dd10adf00f42b74797835202acae58de109461a4c3cb878f0aba157ca5f894a8aa7070c3fc8553126925860858bbf1296042c2ae856109ca1384664494b821615742b08cc309c632fa49ec26f04c124b62c685fc8bdf572c73f45538dd2042c4968713129600d4200895d0aa616dc49e89290bdd24f637487130aa600d4085890f26d219e433b896104b224f24b0cf51188a3bca2a9c10b1f2e243c2a98f6892bb25747cb84a12b963fc24aec4af0946408a4a5c10b1d3a24e4ae58e7f09465a6c4af8e6c925b1ba4085878f0f3a02a438e84cf12ca237601a8f328ff3070c085855d0ac25a1419688d885cb18f45bb41cd821615742b08cb1065a5a120e1ce611b8a07340e4855d0ac206ec0e187f91e52237427f894b1e3a24b479f840905c9254e01a94ba85cb042c05496d705ca22da4a5c1a901564fcc21f8a00925b572c793810b0952320246ed5cb1e4e00d408586e911ba1c449f98f3f1e3a19dcb5248dd806a042c05484cf1e65229e6fd8de10952374242cc1c9037605923fcc1c9037613740b247db835210f405547a58812180a2d0c5950d8515be0858dd126d237ea247c25b14c10b963ed880e82171e940ad810b0f4a15bc16281a901560b946df8687022e55946d687f900290b96172848f0f4a15bc16281a9015600540af8f072c0a38e2247c2e502161e944b282e50152042cb6b84cf0f4a15bc2d6895d091e17b446e88e3259a206ca5092a905da09647e6448f8aba158425a42e582161e942b787130b76123c1728e5c891f216408585bb0f4a1c4cae5856f091e18142d08f031e2209644534859821616ec3d287130ade0b940af8f06891f042c2dd87a50e2615bc24782e51df23c1c02492f6891f042c4b387a4821706a4055885902163a747b4848f2012154c45384391f2d229e25088fa8aa70964816448f82be1e92085c7a50216368c3d2815b021606a4055848f08723d12247c10b0aa6))) (q (ReplayFast.packedGroup 6 0x5dc15c4a038012280a586c32725452c0e5818b0d06de0dd45964b3185b20b3c88b4b238622587417d4b1f80120f3a505ca0b03e20c32586ccab06f62d42581cb811a660db46694641ac3a1902580c68909ad2bb660c95cf17d50ae600482b906a52b8e08f81a895c329ac60093d317cd0ace159834e95bb002423c4ad395f6301c1ba8be695331f1438f4a9795322a5a565cbd717860c745f14ac7958e2b2c655836119f92b2e703836d19392b1e5a88e0716852a66b2d837506b62f9254bcb0b2d5e2be215cc23505720d420d1c1a31925007600e90aa95172a2c83b4a9586b63412501c31514052a4e32893b4952302641234a8f97f613946024a8d964a328c1ba8cb887670ecc6584a8ba47a44e441f9226823b047442c4a8998d6315c18e8c4a950f1b6c5c149db93b606ea53bcc4714ee310247ecc5511f929d653a961518c12a163e0876e950731a4a3d8c5695030b141974a7f86d2313253ec797295d29ee6328c6909ca31aa53cc35b187929de1ba8b0c94eb0dbc1b68b1a93e71e4c4f946ff98ae31a463386ff18c929be37384fe94db080410c8497843e125a0cec3ad033929ae6038c010a6e2bea534c1790a3909468538251220d299e12b824b21712996a878afe94c7283c591837316610d961b28b2294bf0d2408f82c294bb0d641b88b20849b431c88d824d231d296e1a9817713020d3a52bd19921b2093489c49e38556278a52ac5350a662c2a4dec4dd268a5a1235ec7970d791f6e3ed8d47053d26864d089bd14a700f484f4a51872606a2527c0090df61daa526cc3f04b230fc127919a94970114355497396122bd418e8af8888b11144b9964316c52926032814307d9291e8c7911b049e479a522c03d1fe5290e521903b04a64102521c24f04b24132190d0b50642094412b910a92ef42944bb90d6948316242ca86bc947f01142d14a3d895e28ee16b8c80946b4a1c8d24a3397e20dc45824a31a32a092c8f34a15822600c2509ca13142a2cec1b38b54945f18740dd4975a47225d48af4a2d84ae4342515c25904b6431a514cbe72cc23002513cbe728f63002512cbb117ce0c645e34a1f8f8a1c743cf8a1e944707cc0a88113009206a40348099006128865fe8bfb09be3002265c883099606a250fc7c50e3a5d143c9878e943b3e34afb8f2294372f545fb831d18692866b5e8a1904aa437250cd09f049e42ca223d20f088e449250bc34705d528561ac8373168d284e1b8837d06ca3402508c0690d29283e1b5837706f22d52506c68f05d5282e3708310940b1b84a2244cd899a06ea501c621053d280604c82448e8f1d1c3a188b893ff16d42dc967522d5167e097859e93eb1e6c3c6872093bb17446a341cf872606ec0e789dc93e7188436749ef8bbe0a7a4f6c689272527ae87786f121e527a644183ea93cf00a4074410b896a042a4f2c935042d003e155800e93c70c9ca2249e1892e08720a3d1af028d27763a1829e93b73874371829e932b265469849d98b3609123f0c7e100e51d7637d875c93af485c87449d3a19a1bbc86749cf9b0e362c29b8b7293932e142998b7e8dc31b94370829e8c37186c0dd49c58e0a1c3c0dd49c18ac61b1a268c06509a126fe04a80e8936f26dc4df92450de648da4dfc6f10df248ea4dec03b134126ee6a1964316b126e60a98159035126de8f491e50dde47824dac9f10f2600b2262c091098a08fa4cec99d21b526ce3df876a93631e4c3c4871e935f26bc1b9837116e926be694837d169926b6a19837106e62c2a4d5c1dd25cd0ae615c829e934f191418749a58f2e0a7a265c4cb07cd26862d59458933b1bc486f499b8d2a06a207fc117006103de07f80f70351051699582bd028a17ea4ccc63d1d69265e369897c932b0c6c670498d82f2147a2fdc0270626173c2fd498b9162139a4c4c79f0f221c824c3c6db2c21064e3058192930b026c04b85ee93070d1413049818ac60afa009c0870025146628c897c92ff19acb11497d8c3610aa318c75b0c6125ee369852092f30d2c12348d588de558c301484387260e840dd45878b5e182c1d685030cee23542c3888b1142210a4bbc25912eb095c87849738a6e14a45ae496f82f625ae0bb803092d31c8436b82be89a31344a594967872a05040d4491b86561b7427e87bf17061c842f985f70df60c3c329891a92cb038406d847a92c7568c0914961824e04bc06f495f895613a24aec7c30a7e15da4aac2e902c91146266850f0a2206ec441845092971f0c2a4857692870cf449cc0df04fd141e1fa8506926b018c02f81a8926319c40828292925f562c24c49298d56244e0ca81a8920f1b6c27b872091ff02640d448d987f2102c26c46818d7a230434086830ae5230662786bc914f16cc0fc40bf97a62eacaa58bbe801f003c05f4883801e23022eac00f0ba912ee00784ba90f7003ca094859801e3b8a41dc00f2911007e007801e8c6b003c31a4825801e37b23e5c00f0f951fe600796668fb7003cb8947a7801e38523cec00f2c6d1a2600786888f2f003cb85478f801e54323a0c00f28151c9e00795fa8d57003c79d45ef801e4c222f3c00f1c6516160078efa8ae7003c9b7456f801e1c9a2b1c00f290d158600794fe867f003c19f411d801e047219dc00f0675157e00793ba8abb003c9944553801e21ea2a3c00f1225125e007939c8903) (q (ReplayFast.packedGroup 6 0x26f4391960d257201dc9be85e71b364dc41a8818b1456304c3df8a9702020c845cb8aef171a511c5ce418ba6e20b944258723137a583495c937d06a249a40db8fc703424e340a194990bce08844cc93870a460cfc4da87bf0ede14942368bdd172e2bbc5c68b8706da062a19fc9bd26e20b9442587232c1a4ae49be8351152e4e340a19499270e148c2f3846d067d26f62f382929097212c2f3829303c611b44de8a35171d212e00489990bce28cc149938d0282212a519c5e72df126660db85530122078c51f45e78bce0b94519959d0db62a3c2358998951f28cc17292690f8a4df439385e7151e04b42358b8f17bb289417a4a8f94660b94ace86db24d21f149be87270bce4dc42358b8f0e46526495c937d06a20bd49c38523144a04bc9c78d3525be584a519ca3308d6179c1908b8e946711ac7e3826f0bce212cac596850d5a2e3a425ca8f171d1fee2728bea8bcf11740db84730aa60b946cd87fb0e4649a49be8a330bce212a519c7c526fa49a42398d791826212a3fdc0090ff6077405d8a3e8ff706dc23985531af219b42358fc704fe57dc3fd968513bf5adc51447fb82863c8c6a3821c867f30046018afb13be2ffa172c2e519c24e340a1833f0ff626665c78a21216d02ce00480b2867f040467042e583e619c46c38d9b036e3384b068077271a078c09e833f0ff6133c172812b025a0f3c15f809d1b06153c46d91b317610b967e393711b3633840f18d9d0ff636043388d871afa133c0db8077271a04f4b068a330b765ca417284571b3e4e1a172ca330b7a366c67081e31b3a1fec33884cf036e01dc19f938d027a17844cc8bdd088214941724d9f83e608e46cf4a3399c2117c5194d9f8b3e0afc1a84a338ce21fec2678ce1271a04f46ce8bdd2ab228ca5eed387085e54649c99526946717843388bdd13332e5c6158b0517e228cc4cc8c0a97bb19c43fd8ce1036e078c03b8d9b067e110429285e105cb2fe460182e515f51fee2368ce0868707cc51888f91a09062e5ee86f503161fec3ba87b9109e0d0c5f04d9d8ce2050c9c682929b3706e40e381649b2f083c7e34a038f261b5c5014d95825a02fa2a9c1f3008a0244ab982f90aa5361e338829308da180a0dbc1b727dd2abe5578abc951f1ab417a8a8f2d6936161ef8068989f2edc5df84e31775179e9b892b503ba04b40b285e7189e55326c1d60f088136062e889e893bf1ee44ef4d7d93ea16ecb114d7787ee01a26b6cb9728f62e320f0c65925e6039c0f045d98b0a0a7a189d58b07ca3b3c2ec83129acf19646b34d2b8db60faa51acd2b146a096412791969a5734ac8af4d6781ce09fa0e2d58b038a4d3c37283129abf09bc7e3484b84fe3f1a275c26f10950ef61de84ea9ab7587c415406f806e01ba666c25304b24402518c6190c3a1012516ca3122550bd617a8ccd145a44aa6a8c1bf04fd34fe200955a9a6b59743df86b72d5128ae1498fc701f209fa4c5c8750dde262a17acccd14560bd24e9c9d321a534ce53891b29a63002437d4d2f812234b613996329a57441412991369a0b1c2c3808d049a3f1a0c3b288da9a2711745d944d3a60e33ec26984d50bb65532682c30f0f2e236a67fc3971f8d33f636e959c8213042410b95330432052c6a34cf38ba217fa675d03f20ba09648354ce58f8a0a4a16acd13226e0b548b042c182360b02670c6710525336e9989124999b431c88d825b23cd332e1a78351047225aa664cb711a4e0d6c6864cbfacc60e946978d96993b32741ae8cd299771d1c1a74cb39966346c1bd8b4884231b741084cb98d6e2e144f84c798e1e1e5c63c4cb78fee4d6a65ac25721ed2c46b34924284230cf410843c987922c447b58d2899670dbc1b68b62991b301c1ba8afa92ef350c4938d1486c733f41b18d3292eb54dca7d8cb88d5b25d4356897687930f2458849ef867a09fc11886e113dd1ab612e86ac990b1c7434488b88643426c1904c838c7e18f458e421184220c3a63cc74b138931de63b82d9059a472a63bd14b059e4442637cc6f2295251633c894498eb128c8704c6fa286128c8a04c6b895e128c90e4b15a38a494c92782a9233d26be4d78c7318b20dd458a4c678f3e1e4438e4c6597d651ec60a4ae38062046e08d8ae298bf192c2ef4c578f8e1f0c36047538f8e1d4a627c5890b2a4b5a625c79f0f221c7a108c211076931162d69481255530fe5d7947b177530f665b947b194525f63b2873d12fa1102528c11f0236294415e4c238f7e1c7a30dc6fb0aa1185e30b861a879b0f342d69570983b1d945c24c138e4e27821bec37d06e232ba3edc61d0c322712334c6690fb50b0e1a295bd05852f9630e84ba97ab1b742334bd38dca50da5d5c5930b1617fa34fc0390d3d2e163c987890e392dfeac1975b2a3124b62ca892c96f712949444b7597d6306c1ba8afe96e70dd46794b5da43e5a9c89b4b11967e2dd41ae8b4c94eb0b64b5348d588d22352421c7c51085246e1ca891a90ab0dc442a47df8a561f7a52eca5d1621283e5078a7494bb0dac52e49518b662542376c0090dd9195e33e865685671d0c15949218f6a248252fc68f14bd2d56004829e892f080424b4b538bb606ea009c2cb002527360e889cc8eef149c3bb4b4786f656323b1c63d0ec52d0e297948e9677096c7874b3582425c7a15ac1f50569119eb0e84668573) (ReplayFast.packedGroup 6 0x2a7c567835b15510ce608b8338991732646ea8ca68c8f324c6548c8b0c8e329a742cb31255e01a236fc6df26f12dce5b9832e98cf0e54633832e84473a14111914b0b52451a762c393057530966128a6488cb1194a8e4e3f896232026e5c3471b0d328e84582d120ad31fe1ad8c7e992b425c254908e94ab372c01849cf94aa29924e4c9cf139214d429c8d98966300245984c6b841e0cba4fbcc6b13ed279e99e86ab13ce04ca266c689099903260cf9389152102e605c80c90061321e05c83ce99073254651835b16492bde1ab8af69837329467b836116992dce370883c95ff4e64ad8859512f52a5660d8c1517d6242ea338afe8c7f242c54a8b7306620da4485429d8c7a18fc5a58c8306ea321a0d1d13b226e1bbc89f401d83460a74076801c92eb25d4a6d8a8c834703b40d1829c905b03844164b3d86ae2cf25aec1d92b89135e08d8824836b06d426b4b1596ba38fcb538b14907b20f419744d79c66135a759d15509524582482cf8b0b6a2412758c19b032e06a2091cf8d02464c1a266d3a90a1e133474b4acd95a22a8c1ad8acc9d572b44574837515453a9625789531bf13a8e89791b505a24892745c68f29f90d260d4834905813a1611185b70b5a49aa730ce851cc23a2a3c7c78f26da0f9274ec93905213a5e34493988553424482c907720a20aa48464267a38e468492a82a924a107de0fb82669d175c448a54a95952a346a742d1652e1e4512713d29d24ca12a49454e21a2725a9c9104d89a12a4204253908a9a23389c1484d0f998a14a46604b7badd234a41ab8d0e83ef07dc5bd84b11c412dee0fb8b7b24c53346293853319a10d8e13f829085670acc1b1836f06ae3442532ca65182932ae0ee8e7e993b3f6c983832e93b7050c26b878b13b5274665289271985250e6938b7106ea3622159cc9d1955099e4e8826724ce128494642b185660ac44a149db8f261e6c4ed4b31833e05c41e741239662048a73fd38914e139ce204930c9cdb0f8c23d4b31ab464d2a308cb310c21399e09096b89cc312c425291589cbb4124167903c9ca7048c769934a9c7f4554882915305524452598cb3122ca0b348e94e399c7238fc16794929c7f474416691609c7348ec8dc82d1226d38ce3c9879b0f3e276a528ca51057d38be67d8d669c4f359c67d92f29c43129c929496392c655aa70dc20f1c35387615589e30f260d3a70dc141003d18beabb862e9c2b16242c9859514e22812703c2c705a6396a700cbad15e60d6c5d74d9f94ba2ebc1bb8af88bd7367c2f584fd1c0e3804707cda51449381e6cf86710bd6369470084fd09ba13ec4da8a25025a36fa701c6d30a4538066cf85eb09f613f46fdc4dd144d277e26e89de9bef51f4034492585065232309c9250c262efa6f6c0df1f8d025e04b83ce9b3f37b4237846b0bd6367cb664ded8bd61374237846b144d379e29c8b0495c32b4c5704de18de61be487c4c8f9f8e19b413f47af97ce301c6008ab50f5e2e3a508ca11033d26564ca8bbf19560c746474ddb812a26e26e8cb8d17360c7c5c340a9910606a405480e1006133c644181a9012a00c24cac99506320c7c6784dcb85f201a26e2c6e1254536fe5f38ad314d65b226dac535091136ce6a68f1491ff025447f4dad92c209fa058c01b0161368e06580bb05f1367eac584fe9b3b054c6cac79d2985361e08b87a69b07132443d4a11a55e2842695c6d91a55192e325856e9a9b397c1668eec8c970024324864b0eb9348e55f8ab306ba2ac2172c34705c9280e36c8a02999b1f1400488430f4d28365068a34979318345e44ac385b247e2550ca9d15862a82546ccb3151932e65598a9b06ea2afa517d573145e35325ffcb8d2cc22e5a580cbeb09123052523c037007a40fa4a4c537129128b65168ccd148d28ce9d1834f05620d4c01881bd037e01a22f5ca330bd619c40598283160232e45ff96cd137a050495a937102ca07945f38afb17f630049ec8c8d0f9f1f3c67a4cb98bd602cc14195330ce209245ff9065241e47c48fd80372cfa4494ac892aa97ff19c42f580b305062c040848a330402087c9b881b72d0a07944b389e496031f14934937d0e4e29b2519c5eb0ce202cc20888e3850654ca2f5c8e30bd611bc33887c50e4a1b6c934937d0e4e26642358a29144a32e40968ad28bd7238c3e286710e4a1b6c059865d0bd611bc4ccc46b1441238e338865d11c611d44cc9371036e07944b396cc933302cc2f58c0517f63eac2708bfc91c72c04471846b13325b3451989bc97bb15a4963969d294a2e8e06a8ba2960302cc338865d0bd6238e235967e8bd709249069065241e45d42e3967d0bd64494b9288e293fb30045f38afb17fe14ac49349dd93fa5bfa367c9dd053e1b3c5804bc98b66380c0ff4a8f951e0b5c165903c951f416c1649048947f48ec90f84a9245928d6ad482ea94674f045fd8c0117ce2bec1559688937b2f9c5d8831f1809266695a8d94909747c453091248cd34764530911a8bcf47fc3779200862716fc7e942e58c3a1d2a059c0b305ca11c414942e588de02ca0c5d5f7062505f60a189db0cd21e6c0be8d228167062c0ee8165025a4dc495a85e705ca212c391937d25720d4416a829301660bd42368a2485ab2e345c48b87111e2e2a0fdc2d503f50cfe29a945483432f245f583191769062e172884b24d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26e441d817102ea00241e787f9009615ac0c58b948ad726c4b7980b500121ba4012812b025a078c23980eb142225d47e384c31c3653e42968d0104a215ac573497593625bcc05a8025025a078c4ba8a2895bb2b747584b95844653e47938bb495230a04548406f83ee2b9c037482b98823acc63747e3861a2f4ca22409981321f6c12245c98b6659e4b3744458b9212bc22245c9814e56fc10f882b1e0d111610f8df90fc63a6205ac105016a1e640e0879f0b92078c080844508da2e5402492df085a117c21c83e50a4257fa5cac1c7172a255463a4b958f320e4c3c8876b0c7e2e52222c1e3016a071c2e48165062e1e643c8879f299e11b464f804925be24cc2388439085a1634aee8769088a5b1a64fc1e3016a071c2e4816508da1e7ca678101010231d419684712d0931d61c98b3d172b397419140b5820a02d2144d00718e902d66fd85c9016a02ca09ec72317061b1205ac1e31bf617240b2813d00ee11cc2368f45193e2e5405a847108e6180c14485c903c64d1409785a31442098469a82331e753d3e46d87650809327e2e48dfb03c606dc52586ab050200640b2813d08da11cc7a284cf02820afc9b8955b08be327c3018bab099e3d3cb94963b04c13d3e46d897d08093d162388f449e932ff42708c049e8b37ec2e481e302ca05047a2812f08da4d145108c7100125b342d1968d26fa4e8a7a2c46d1bf617240f1816502824d142388a2594422892799cb83139526962df870f0fb626926fdc4711bf531066208c6e9ccf493459a93628bab17541f54dfb88da0c5cb4096c687db3e34a8d83ec99075a145134c719442289a59ecc8314ef29dc1b68b3c8947128c840482b80a24d522e4c46d0b911d266388b0884cf47cc91091c7058e099a2e4c0f9105604042e4874905025b940f1896727c21d2426e8a29130633d2415c1530b9213dc3a482812dca041422f80f902be11cc6fd84cf05125d7c388882b2c8e399c2cf8a352b6605ec4dc4e6789ba28926fdc5c90e920a04b7284dd144a057c26e8a29136a2b4a512ca25144d1726799874905025b94080845f01f2057c0f184ff1bf6062c2e48967206a05fc7338511088137eeb66874905025b946fd4f3f817e37ea799c0f902021d2414081e31e663cfc9f089672ab2260c2c58a909e7f4fcc082845f1e6613dc1f2874905025b9407c815f09ba078c0a995e70092556462589b10d5616242c889b913e20864b23859f02f63cee54b8a289e671d2414096e5020203e40af81e309fe55642c58f332642259c4c18a909e671374b668a2692f30264143861d12f10f961f383e5002e409a798c0892e392a465488260972b16642c885fe97272e345c88b9717262e2c5ca81db109917262e4932096370db46214b19963214d42998b1a9e5324cc1754f27993254ac73049ff93fe4d6263dc1f100ce00c258ccc7b0a722c62680d227247a340489c4f1d975e4ec45dd4f119e221dc264fcc9f2c453c5e6aa96611a35277e12e90408e9311c423689de8b4316242d045238e92148a789c73d2bb920964128b5e95132a245414825acc22d22291d527085e148a08dc11b068a2092788d3cb2d31276604c834513b20b0226dcd8909b539760538f63091e398a53bd64b1691283e72e82cd05b2416a037ca7714c63c4403782d120f90df6507837c9e23298c037905494ef44bc820806f806e4d4c037437d86fa29da626ca6717612c4e626836116253c3e239846d08be11045d593489e0f36f46fc82991b5d2536a17827f1ace5902090c5b5264d026e090809b0a2e2532781c6f92c513bee37c93908fe7468c91a91cf252a456c941860d0fe53be612e90a896b71e643b542c38352046c16144e3821e138c5ad852b1a953bce32f959e9ddf2ebca2a8bba9d8b4c44183975a9d4724e47e34e73972a2e5c2948b9c97bb07645ee41479e46051a63bc6c71c71298e63b8ea286fb0df453149819d8a2602734c3150519389e04680e89b331a8c6cc409fa6e206dc04f4d658aaa15642ad8d649bcf50dc70a953e939f273c6f38c2e96a733e471044678df2502210ac21508cd25ae1a68fa712d5175e10c85d726da2d4a703c0bf1e2909ee13d89be9a1f12848ab4cf9a27246ec16491e299a32eb45e0835d175d20fe5a7836119f101ce00680728bdb16b4b2685ec8a5b343c6688cd30a5a333a2b5ce611932389c41f92490ad649da6a6c2c923b12b0e1698ac28fe7092c3f94c559c0e3532161c09905852f561948bd486bf0d7c62a4a238ce239ca13ec61904f9146604d851881ff07d407f40139cd2004a4f9c15b1445003e1ca800e828b1a1c0a248058f7e2012494c79b13e5161e25385868ffb011449446818b761a022c7c58f0ff91fce16687f28eef137c3bb4a4f8f7e293a4ebc31713ad3bae31c863b11a13b8e16b91d89a1f343c6614c71985214ac6164a67aa0246ca52bc53718e10946533825114ad3406b61907686f31a540cf435f86d60d7c1bc8d009db7045c745d5011d160aea620c4af2d55047e15f82bd023e4e2a1b2ca5d19260d94620427d84fa57f2767c4f526f138ce5389501028220ea533ca6714ad375603d8079006136263c58e32995308b45384ca7a236243c8ec4c999b12426215cc2bf05720af256ad0e721ea429c41f90368bcf179c8fe4acfa42a482c37792129553037c1484a9f95aa) (ReplayFast.packedGroup 6 0x90a179c5b705ae0bcc0fe44bf8be22e1206dc0db097d14868c390fd05a245b226ac4d909aa1e2c3c9852110b1158e7f186f90de645a22a6c06d051907de9c981f68a97053c00f44918b1a16247dd40118cee004400184a909220f0228cd1af2a4e5382284c16b280d134e32e84d180da0a4a142c86b0509130e26187b92bd9130e61587b31859030e06181ba890f19f44d944798076121ca3b4465985e2f7c582844592763fba1f5c5bb11810ede12480b287674aec8f992050942482a172c9cf14c905be130822110c650f20b6c06d155a26440128bbb02da05bc0508da3019e20ec5c38bad175e1ef479688690fee5294689416f975e05b41d98173175a05bc1b28bb90f82153c01281dd0ee25244aa9932b176a0b941ac8925170d0b965dd852705ca478c9179445017e11fc7ed8bb68767153ca5643658f824cba0b6c0251776153c0ee874d00da2ab44c88bbd02da2ee439e8175076653240788b9f072e06a409f83ce82db01b40128bbd155a2eec0ec854f03ba26445d78365176a149c9b388c3116605b45d6883b1b464e220b6c0251776149c0368aad03b2153c0b6873706b253d44268509170e104c5db847d019e5c8422094912bce4de21b2c06d175e00945de8aad177607649bb942310d2225c1d9836517710ecea2b943128862eca1b2c52717690b9618b8bbb27a62eba144c5d107ee3aa2128c4a51f0d090e01c92aa844f00d4abf41df83e60be40ef41e3825604940f980310d2a376a0efc2450486037c41d41c78e221024340418b8ce21e9207cc92f12c501fe00d802300fd03a602b80e881d70e3c1c58cdc81bb351468a8d370d522b5a06dc22705124392062cbf3091230aa061c61d048502d63aa8d48815b0c144ec81a8813329746cf8b1306c901f62b182e5037501be53f8c6080db0414036806f016a04b41cb847300fa366c06180990159030e3888076815b01bc67f824900da01f46cd95e70646029c05a821f030603acadb95671d1a077c6d7407d816a01bc1cb809903c601bc18b81c1016a067c292846d17ce249c2a58c0080db01bc1c98395016a04b4a69847300da01f40ad815d1312180c05f8e4f1dda3cf45df82d11cbd01b605a812d00de071c1c9839500da02b440e96ec815b01bc10f8201016a04b43cf8393072a534c41e86e900da057c04080eb1a7e33fc053824913fe1112036c0b5025a01bc1ca95472a9202fc03680c319fd01b6037821f1b82014405a818301d6384467f8033049201b43f287ed015902660618fc680df02d4062810508e601bc2368603099e02d40f180992c1a04b406d8165256e153c46d8c4c81b701bc0f180f9016a05440d48eb102ea34fc787409981f201bc05a812b024a34fc0a989b915ba05d47874077925a52ba037c105020211b405a81e3025a04ac092806f2ab224cc22f8025087216942c5858d0b2211e4719809900ee054406d883b03520f940b881752bfe1dc454893a90db609141908a7b0fe638e42964077813202d4037843903c601dc59840db816a04ac0928479025a11b40f18151107606a40b881750ee2284454893a909a6091419088fd0dfd026605a812d08da01bcaac858d025604942c884791c66162c21c80251266057c0a989b9107605c40ba91b30ee22a44296824504a22e1a037c0b5025a11b40f1806f01b603e40c5809900ee05949a283eb09a23ccc2d0409988da02d40958125025a078c0a88add107606a4995817102ea31ecaa980dd07663f6c04c894d1f8d0ece36094911079062e23680b50256049406d80f900de04b40af8153137220ec0b88175265631ec18683b3031613dc27d8b93064228046968be4876702d4092812b01b611b407c89b902e231ec0af806f02a604b441d932b061a05d40f18281031613dc386845f291a1e3a0c5c4dd0b4202fc2328a2681b701bc05a812d08da078c0c580db07664ad49a283b7123228921dbd2b50d8202fc2a68c82876702d4092812b025a078c0a88add107606a45988e8501ba09347e38277138a117c28c8440849b31ac7e340dd84c22a442c5859b0fb61b0a06dc0b501b6037458f418b80de02d4092812b025a11b40f1847302be054c56e80f9137220ec0048a11031609347e3827708be110428c84ba849b00240ba84dd1f8e130c70d80bf076613c45448c3d04a2314412643b3804a13fa0c5c0b5024a04b40a9883b265626e40ba81710256078c56e815f0502062c9f0870d291a175a0c5c6c10b420864a488b2280df02d4096846d03c6062c1d9806f256a01dc9a283eb0b2a3132037c0b5025604941d980f90316054456e856b08da02d4096812b024a054456e81e3035205c40ba8b31009631ec41d80eb1f8e0edc0378f8d26963272037c7f9129a276403743b783c602d4598804b02ea04b423980eb29a60cbc1db8a2b140201bc2cd93a88ad702d40a880f90ad50ece0c580b5025a11b40f180f907664ad49a28723017e2fec4ee95b101561a347a49210876702d4095812503c6054456e8b311d0a1d846cb846d016a04b4095812502a22b740f181a902ea20ec18b832f170a1dccb7987f903ee0eca3b0c151016a15ae41d828104c2560c220406f83ee01bc658418b816a04b4236815f08be03e40c5815310761d8427b80251e7d062e05a812b024a054c56e802508be057c26e812d08da078c07584ff01f2)) (q (ReplayFast.packedGroup 6 0x8461ca821093e7055c4f941458b760512158c1f5056127b66c189ec8c5f16c43174ae783e633c252dc39314b5201639e88048d1f4a4464a43498d1e0d22571c1011b2916662cc8e1495bb00246654ad7801232ea1a1c5bb06852aae0368aaa952315243b84379801207741bc4a5780924b223f6c7ed17ee2f041b68b0a937f2bbc58c8a5718e5269612f93e8929b25343da87b71a2d25366a987bd1a3123f69be92690c411e9602885b12b25172612d88fa8a631134a5445038a061bda0c9c0892cde064c305825b0ad614c42e447a3807e5bc23cfc05b263d1d8621792f28d8f16b439b468b85921fca26dd42f1ace5bac4a642f185e2136a2f6c1ef2b591356018888305e23ae426a44758ca61e921b9c7c50e410806a489671061d072e08c956482030404134867103961e643c880a119fe09243b5843b054256dc08682012a8e0b14053821f02b6057c0408ea5121d08061c98395189653e41758cd11c0d072e1b98475072a4ae410f80a119fe09240e5868b0dd210ec08695b70e6e37bc6de8dc70b8e0b342f641cb99fe1e8c03681cb043e08041b18373087617aa1b9c06d02b60dca23ac06d08ea0e5c36387130ec20a4410f82010f3e17aca8f89328ec31b1c38983728d8f11d4363868b06e51b1e6cd868b872a4ae410f82010f3e0ba441e44758f321e441cb815d27e61d8440e43a19cde407a1b9ccff072e0a441ca92b9074202f41b943a182ba02041ca879f00da049c08c807f1d9e21b423a80bf1b66313a1b9c06d02ba09a43cf815500120104018807900ba533c21e80810f221e7c2bb86712b3a5a1208ecc8f0525040e08e849b020601fa0a3c14709310d9e0048c8686bf01b41d0435986be0d9c6578c4706b232821b3c74d11fa0d9c1b98c928743039c148434d84be09c47e3423995ca515456840e18742038411c8151072604ac036800903ba04940b9834d19e25b8c195883b01be27940ad83170d160d443c98795170a177c4d2829108de1044638468b865601b436392b90d161c743e28290874308e40a8883b0256049406f839300da00243848291074215ca1a6c239065604b41a642398256049407081730726077411c8989137e17bc04692ae937f26fc070812d256a0d324dfc1dd072605cc07081250256262404a82330bde02ca4c4c0090676168a11cc12b025a049407081730726077400489bf15220d3456b8351235e4ae415f86df0e4627d411c8add105a11642b08d81027e262422b4239825604b4092839303ba002406f82390f96168a56ec12d069a04ac0ee806d001203a42b082f904660a3a074c06d036e02540744ad787261e549be97290e863d3a1a6c1731db60d324dfc12b024a03840b9839303ba01b40048da5256a259c49a80df105a26fca1c937d29f92a463e28a9106a225a695c896895230e849be4a7f95320a4a070c173072626e453f800901c203941e74a89825620b253fc4fd09f605cc1c981dd00da11ec3e2815d02be0494096812b1372037c54485eb126a0cdc13d949714fd2a2621c94db1f8d29fe4e593e494cb0a549f04a5d84e6196a518d06d05a2414a515ca2b04b609648574a2ba30a095c8584a2584ae0b34b534a118c1a4ccc78049cf871e0e2c62449918072096caaa966e931307d4ac2809d15c50f3601c83cc8dc34cb437049758f160c1c4c0493b8d6e04c44da492fa6fa49a4609441fa66a20643f7881125de00e43058089083e50ac05785011e6924962d987368b4316841f449198c064f142f542f380720b5c1798583285523c61fa95f6918304141fe96d48fe74464478881910ee1fcc9af91ca8fe723048eb87f3223216cc4788815266e2044977842d087247348e9808925f215ac298971c91e3446447890c52cde475a478d1190876472c13291c1223209648eb47f3a23210ec3f990c4918310ec86248bd80b619ea410c159104122e61fa8f048763100c1d848638b5a014c113485980da0494058482180da367240ec06d05210ca619481068ff301b4aa847f384ae47022f4d66f1676204c2bf85e88fdb1fb41bd8375175d1fb6579836f15f11f96197903526963e323edc26f052103be07786fc8f4b1ceca254787a8324daa3bbc5eb052119f619e964482df5c8402480cf0a9e16fc96f846b08da0cd41f7816e8bf71a1c1738e3282df09840b7822f052105be13092b7255e0a44004826f02dd121e3b88eb125662d6a094c0cf02510d8e12f836282db1e2cb5441318012121a094c1290b765c82094c67102da540c338806d04d209840b6829104e208bcb9094c50bfa080c00480770bb204c409492b70f0d05b6036867104d205b41308009052208c4137827104e608bc322830f0ba25c842ec92b702df01a41e7416d8ce204141348041020a00240b689b30ee219f40cd81970e8105b63388041020a1efc99782611a7e002401286b72aa61c4c38887010d5e28c49bc829f117207740a782910b9a174c2fd874129da09c42ec88f102ce1104209816d0f4a06843bb8319179a2f0c5e7835702dd1dde0128bf110422f145f7813b0eed1e961d98d150f4a33bc4478d0c8f4b4fd4430884f1a063504673835729ad17663b387650f2e17623c7c2e900ed1d861ca815f14da17aa39bc051044d1c3620587408dff116ca8c4681aaa64ea439c87688baf22f41e0459193621da22b5c0391d92) (q (ReplayFast.packedGroup 6 0x3de00980f68903004c40244798026220a233c0130975107e009887a880b004c31a43d780261f2a1d0c0130f4d0e5e009879c872b004c344439380261e5a1c4c0130e810e1600986aa869f004c9734347802617ba1a2c0130b090cee009833a8667004c2af430f8026151a161c01309010ade009830e855b004c20241138026044a0ddc013037506a600981a8850f108c979421180ba19ea102c2e725a1058600988ff048d047e08f93ca81170064974408182c20cac36e808118461ad49f086870012022c48d8da5170613dca1782111f8d058616193e11fd2058419586dd00da29fc6d286dd00da00249dc82ac82c34f8415b808b0d8a16242dd8333040a022c0a08da527c20cac36e806d052650dc3e2959d04ea1c9c0b08348840b004c19985bb0b16162404580e106fa08146d293e106561b7403680090dd20a4c3e2886d2b3a1c9c98884f7068e186ca17828710420c82199cda504ee3f1a156c84305250a1e4df8a8a8117004c36e832b09a221b43e293e1055a278cb05808b1b4a00247f4812f025a1c7c39093e5066e17d42f8955b0cfa26e418a85470c2e0a1c369961280df284c03742c38dba0cac03682930ce22a62102d3e106561b743e3808b09f608143908753056e236a037caef14f201ba10ac5db042902b60098155067502060368ce080fb020403e80ad04e63f1a056c1570026020403e811705c625d41a78a5d0e320ccc22a80ad02a20b0a03ec0130e320b8c2408d870e7e01f2056c305060656bc3d0407d80260b8c08b89750bda361c762807c8103004c171811712ea055c056830501020e141998389125a080c5388347068a06ec0d484550cb50e26009866b1b9615ca1c2c2e3022e25d40ab80ad010201b4337892d19520a42056c2e3065d02060098305015a23fc9f48271010219bc101434f802619ac6664333802608b41398d8686471acc35d829e8637004c0ee899a85e7004c03681610e190a6e06b80d5163a31fc5a5422b84ba4b92001c333059a16cc3ad860d070a216c42e92ed102e08ac00181fe8393004c0e4427d802631e4360426999564b4210fc5b12632237a0e0c5cb00aa00f40f585b107524d7c522940914c2570c4378625049e4b8c96688d1119a0f5cabe954f0c560c6c14d813b108e3b520dcc5b1077d067603580b2831f093c780417b802629f20bbd21f2472123c89b41018ac643b489240c3820200741be80c304c1040600e879506fa030c1a9817b02ee06fc0de8009019a031c018829104ee0404086c40d1aed04061be80c7052209dc00e879501860d4c0df81b3069e133c3018da514a1030e11682350cb5029e004825f019a25aa040c01304fa030a009c41f0ff202040ce80a7043e1e641c9879107120e5408089332ab2312c2d2858d0ed256ac086818f1d0e3cbc8058e3b1b4e406478490110de20bcc00982ef0e9e17a466c8ce3161e2ce20c7c10d014e067449987910f321da417283972dc9043608081b90382067a040c081014e06744994081821a020481481011c96063c0538193087240620c7c0a7085a3f52040c10d06461fe4040815b1bde00d480f83a104d2063c95542698ff20e4c1cb824904b6093c72095611dcd063e1918815266e1fe405386330eaa10e48054081821a0c8c3fc821f072e171c0c78fc700da058c1248c6704d20204162865d0dde56820c7c10d0202119c6d48039031e36f47668815266e029c1c98397087237cc6f481931d3e375cac18dba88cf04340af8035043e01442e383231e320202086c0a7087637f474c87f91d1a16a410f85c7014e07ac749841f1d0e1d542168e75075a182c2c38e7b2af2396c33c810d2325107e21c80a686471fe42d68eac854316cc4a9419d872e01b42358290826f290429840a7814e33fa086c25d04b6398a053c7f9021a029c1248a611d190436053810d2b7e087c03682690cba3fca086c10d04921fe40538393072e56dc09b80a104c2560c01d821f02b6067479b901f0b8e119c626419d82b60e4c7f4803b043e06747af8f151cc63d2c77885c70592064c2338f59010215c420f419d82ba0e4c7f4815b18aa00ec10f80810542171c0ce84671dd90a867468a251e19067610f85c700760ea40f58a251cea022430583bf25e211e4437836925de234472c971d0cea39ec28093a8826f0404191410d84921fe4053821f026e0a84086803d0202385c7208e0b1c8e392c13082d90b8e19e4110819d0fd504de12480a707260e5c770958314ea029c01d8a611cea398c74c860b026d29d6749902914ea3d8a626c15d01011fe61cb87f8988f1a14aab44978eca1d9c24b4c418ba6356a61ec5850e49304e26395c897cb110422e951897a7110422c9518979f01b4b6a8b350e8104860908f8a979b1d5c2d7860d120223945cfd2ed106a2e7a5d6c3330c292e7e33c8c8891e735ec31487ad11e5277e81789df208d2e561248fc693830bf43b747fd82021ff22f6c18f13810ebe1d785ec832716cc0c94a5d8c322972008c5b5002119f6080882083e707cc33e45098a5e14225c9c4f11ccd2d6e0968e3286931e641a4455380da154a0e6c101039925d63cd8974876304141d8453187f214c2598c05f1b9909ee02f827a81a30114068891383320404489401384b6004a58fc1dd1d0928ce0048a3296334fd465f4b138b7634124f7c00913dd) (ReplayFast.packedGroup 6 0x155447f84f70f7e364247fc55511fe150c6cc8cd291ff155c2aa8ccf0d46364a3e6c5570aaa1de62c385111a9d1bbe2ad85570aaa35cc2a18d6a8b8b143402a88cd044a16bc0dc8f8300765cc47f0896b00765d2c1df8fc510de026c97188df1f5115d602a88cd044a1d5c7ad88cd0aea15c434e855509ee30b22bac5710ab2155460f450d80aa0894466850d0d4a10e42ad8e89266a204497795090f99143611288cd0b5e01542ad8439085a3a242868fc480ab233411285af0ab61d5425884a70aea01547bc842d1cfa14347dc4575895a12c43aa85af0ab63dfc2168e830a1a3efa02ac225119a1d5429285af0372028402a85750ab610b4aac858d2aae39c42868f9a8aeb3db404d844080ab1d5429285af00aa39ac3aa855b0ab215d47c48a231e360b5c99a942b102215fcbae45758ab215d4aaf89748aeb00e4442881b0ddd015621680548a1b096c7e740558ab61564aad95590b1616349d487790a1a39dc74795091f9e1714444824904aa21f472b83d912220154728450d8ab6096c7e78fcb02ba37645b0850e844b06e4466855b0aae15641128f8f0a1a40042ba84392026129c7f59559085a556c2c68fd12042555c044841b11fe3eca2bac50d200208947c781b90aea3ecc2168fd1011223342ad85570836223402488a125be5cd42c697428aeb15d4810850d200208947c7891b085a3f4248dc55b0aae1564044841b11ff222443e955f11fd15d62869001044a4fcc7c7450d844a3e3c28688cd095a15d2286c2251f1e10b42868fd08aeb10e4809450d8ab2155427488ad25de5caa112c03b044a400446684af0ab215549918f8a844b23342da81b90a1a3ecc1128feb098e026c7e8892f09624e6480995b10b2a14440ac85a88137131c22683e71aca026c2ba8478844b23342da84a9125e5cd47e888a1085e21d411290128a1b00ec46685b503725d2cb9b8fd11fd61434809822510de4b8c46f88ff82ba37d2286c5570aaa15c42868d4e8f9b10b47e244e78ab2155427441b98372139c1ff840907ea102c7c78f6d1f12373c75088851036143c73544e78372233427390011f1e0fbc2008fb3130a4082273c1b9119a156c2ac84e70d9e1f3420084031f5a37c402983d310fe222ca84842d1f951f36367855b0ab23db47c4840d1b9e014c1e98885103600cc73586ef8f9a3d0a367c3ef07ee3e22273c1b9119a156c2ac85550d9e1bbc27383ef11fe12b47c1842f1ee6542448d888c89cf23340dc86cf0dde156c2ac855513123db44c584e7115a4bbca84842d1f35262e46684ad08723ea24c4c6cf130b1bbc2ac85551d42220448dc8b109d91b3e7bf83ef08063e8c6f28ea1110a206c741850f84b64aa20dcc6cf0a1e23342da974b007606e47e88fb3123612c42179012837316d4ba5803b037221bc43a92e3117e3a847cd842f2e723ea2367c50f00761b3c204840b1f5a40846f881b92686237a367c8cd0b6a5d2c36788ff8ab6155423484591ab9143e46685b52e9600ec1fb83f511fe3e2c287887520423f2c45f9733085e403247fc8cd0d9f12bc4a9842f1f7d143e46685b52e9600ec7c588ff10ea40047df88bf2e6610bc7fa44219db210847b944c9872a1b3c9d484c90a1e06ea4bac15d1b9d25ae0ae8dea92a712bcba7493580da2b6247fc5590aaa23fa497d72b110e363a48dcf8b26863a8247fc98b1f15233681588cd1d352366206931e919b233472688d9091e3e5246fc55b0ab25c9a46cc8d90876393246cc439085a406c0c98fd6919b233421d8f94919b18042188fd68c03156c2ab860b08324bbc437935e84170bbc164820a86931e4c1a483108bb3180477480092eae16eca5795d30bb111462789379299e07943e384512ac5225603c83ce91071584160487b9dfe09dc161417b82f61b0242dc15d12310d765bd8ca5192e0d7466248478dfa58946ba484383ae5b723aec00901be08bc3ae47eb84de032213ec43304f90d9e0ee8367032a11e23aec2f903511a0e0a188d926890dce26786d706e5193638088db0b761c2c341864d037515de21d84108a631cfc953876e8997582c70e858f13c50f963cc80f4836b1d74298407780ee19ac0bdc0770f8205ea00dc5490f865134548801b087611a423892f700321c44a3587c3112a180c1a282832915006e21d84710a921f0c3b7873b01b251a4548946b0fd60024012826118a611a422d92df0032006c0c0948b253209bc40283e5099606d42bb44cb8aea132a410c5b3284e4aaa402d4910bbe27023fccaef03a6074456047eb8a9216fc3b8447188e25b623e5cc09182e2fac61c8ab68f4f1a4c3b8401380262f3a3d0c0131879040e009810289ab004c26a479d80262622100c01304011e6600989848f2f004c47f45d9802617623c8c013125d071e00981c68bab004c2ea41e38026078a08dc01302351da600989d88e83004c525470d80263d3a367c0131d2d133600984cc8d7b004c75846ab8026276a344c01313cd135e00984d68cb7004c4f6463580261b3a312c01315cd02a600980a882fb004c0be461b80262c4a160c01305810d0e00983428c2f004c30b45f5802632122f7c01313e517b600986bc8997004c26545e9802628522d4c01313d1161e00989b88b0b004c4f04573802627122afc01313c9151e00989aa88a3004c22845318026269a25dc0131269)))) (q (q (ReplayFast.packedGroup 6 0x2c62056c555083e156c2ab8d6b084e10a452c828907320ee402a846109ea4d8c08c8517299e36242dd80ad0821118620f85550ab634f2226c289028e4c84226815f1e4511362ad8555083e155c6b58289028e3e3422685dd0a2e4c840ab8b31069d113681a88f1260d107e21184590aae15546a742898aae15642aa8d65084636320a6c369287d051e217805525723fa417385570ab209a400c8147029a549c27785b51a95053602a92b905ce1a1c08b855b0aaa4e64aa986e7084634f462b8135083d051e2348015073200ec02a92b91fd209a400c82e7089a1a1c9cc955308c213d40a383b9002e0a248a483bf10ea22c40a693b303ea1dfc2ad81ad034e1dec2aa9753197a11ac23684271ade2b7c2fd86fb1ae62d1c09584928bf715542ad8cbd073201543498783035a069c2ac8d711a420c7c37e812b10d2335c249880112be0db40c6446180aa4ae43438fe905ce09a400c844d27321b9ca60444d8aae15642aa952709de113423085fa84d30b9c34382688bf740d46c644ef80aa156c2ab85590aaa10ac6b58d63296213bc98345d78bf608122dac44d206916be38588db1a3e0d1437d4575ae56143e98084368927156c2aa849308d211645b444938ab615545ab845b16bd0e6600a839900aa117c24985750b5e143c73545af8ab6155c2aa8d3b0a7a34f2287c50f049201541cc845f089a3dcc7c780390efe156c0d681a70ef616ccb968fcf045622443f8881b086e2d1c0ff4575802a01541cc845f092611042ad853b889a2fe2287c0550732117c2ad85551cd614ec634845b18c5124e02a80150732117c249850f1cd614ee12b8f428a1f015422f83f91b9e1b3c9548e6a8927015422f881125de5cac7b9844d0ab615542348c0a88bf0fbc499439980aa0e647b689331f6610b420084031f363eb46e9972b1122206c2878e7087330e6422f850d110a206c2498f8e8a1b156c2ac88df07a6373c025804111b1124e1cc966f1cd5117e1cc8f8f1f123a84442881b0b4e3824735439980aa24cc2168401080606e4442887f1036222cb958fcb1bb23f442878e7683733a8446f8df0802b015400a8e1f1266392421683ef080238ac7128e4303725cb2088c74d0d81005600a81111c7a12ac2ac855512be22c443a8f871bfd044600a85570ab2044472185ab073222b445892ef113621d422f8e3109420f04002848c88bf01543428fb11c565cb472443998222390c02a80150ab2155427484ed09421ba437c8e311c26554c17485430d8104460888e25038f17441fb8ed100a904462ad8559022236ac02081c7115a4b8c75083d31c86012c46c41c7822236ac0ad8e1302aa010400a83cb00aa002426e85590aaa13a427684a10df238c472194990d0a046459a85bb299e0d3c7d8879d012a24a2088c03711be5744442409b8cfe04441cc40159c6e143471b8055002a071c7218e491f3a1e944378e0525c64bbc46f972d1c4a22e471540158e9a117c6ff85570aaa00f47c3809b10ea005471e445f9c9201541dc85570aaa117c2ba85bb2ce6390c6ff853b1c62129471e85710a86057c6678e1905a6384a22fc0550aae156433a86850d0e38c470684a5022238f4249842f113e117c7154575877201542ba8e4308121c440af885a8aeb156c2ab85550a7638c42528e3d0ae2150c6b584591a9d14ee72485b12aae389475092e310de23a4286c15d1b55117e445972c88ab4c8c1e0409b885e38ac22f8e4880ab115404d80550a1a39244668439085a38f445d8e2a88ab026c02a850d119a37fc29d8dab087238f425684548a770154286809b1c92233401a842d087238ac71e860b0eaa208412c8e188a1b10ec04dc055119a16bc04d8e1f1f1e39ac28688112e811436977843104bb5cb47b9409b8a1a16bc12e88cd096212a44a990131fc23a2429d881125c64bbc46f972d1f52026c7e2453b8fa63d6a286c25d0bae16bc01b857508621434809845f1f89143646685b5078221d445f85570aaa143429d87591ec9175e12e8055119a387c7c786ef1f0516be12e8055119a16bc70f8f8f1f06175c377c8bb08623dca2ebc5af1b9e09747c188cd095a05747bf45af84ba23342d784b112d6254a2e2c05900ae244a2d7c5c504ba175c8098e89007a117c2d745d7919a175c6fa8e9502b628ec79c45d7919a16d4b9988bf10ea0eea2e2c8cd04ba015471e84b10aea00f46ff45af88623f12286c5b50a19026e1fa809a8aeb23342da80551c9238f4286c5d72e65108604980910841117e748972c88ab057471b425d80aa10f42178e491c56182cb9692ef11ca01546ff80551c922334b9f8e1883735d34444405580aa06e4115c55b0aaa350c22d8d36844b0414b6a4055844a23342ad805508aa08ac4a98f83085a3a2422f8fc48457115411288cd04ba10e4115842f1ee508ae2ad860b2a124bbc472822b1e85117ea848891103616bc12d973c84bb16bc2ad84af04ba10bc7df8fcf0eae3d5212ec25d1ea9115646682250b5e156c28685750b8a11542178f731f9e09747a14455837215d42e288cd044a16bc01d973108aa15c437787790a9e156c2ab8555085e117c2a18fb915d62de40528fce8ef315c42aa8d548993156c2ac959a88ab06e42ba85c5023215c437785570aaa002422a812f105a1de222ac5710dde233447f84c908aa1f3247fc5710ab2) (q (ReplayFast.packedGroup 6 0x23c2f5868527320f7c736408d800a02a400a8009011a05340ca8479079d0536002806d0012005402284dd011a0be4054805515c6092409b81b91cd6023c218825d0d0a4e64aa9811902f23dcc9778f8f09aa00c447285b325f20f8c0a6408f802a011402a8f7904ba2234450809b040a3bda046c01500aa0234049808f12ce0d3c95c9499052e10fc2108f7905123bda14bc55b0aae15642aa851d1ac6116c6c641b988be01520d3c51d2e8d02a6000801500c310ec7b6400589ba001403081e5015205e600a804500aa0794342939900120464018829705d24d143ce805d172502a600a80550d0a4e64046808f069d018600a80552aa6011403085d7015206cc0cc975b002a155409b8431282232b47a68f650c02399209bc43d0029018600a800902320114000808d105a00c4ba98061095610f47d440a9802a0154342939900da0024aa9804509ba000405481bd011e05e428887fd01a20b141748249268a01747388fa90956243a054c0550d0a0d3c9cc4065aeca221cb96400b80ca008c0228195033202a2002c00b007a00540d380050ab2155409b41a78ab2155425081b88017002c2ac85551d1e39f425081a71b6200dc0dcc4e90aae156445688b1113621d41cc848a834f00047388015008a0174a5e81cd0012055422985e88017000400581a71ce239f41fc84a10455069e01e800b0b5615642aa815b077e21d445884e909da128437c8f24801715642aa800b1bbe12846d88137a6463e1a005c5ab0ab2155401b8455002a1284002c4ab087a3f82000c001034e00141e580550ab6156409b8fe50d0a4e64791800b09920f4c1e88ecb0096170c10e41379d42002e09b81a7002a10f4218800a826f00040dc8f8907b23a82000c1b900020974444887d026d000600a8431087a069c0058000828f4004b968fbe80174b8c437814700163efa0a3c87f1116156c2ab973b0af61062005cfd11f8a16c425583ba80030054218855b0aae156446f84c907a60f4400580010af20efc43792ef083637640a38eb6835b1c440c541a78372069c0d68dcf11be0f6643f888b04bb0054218825d1f1d06b60d381b9002a01542188f8f1ee65cb4444887d09923a847578f211f11069e0d6887f25c6222c437935f1d2a5cb49af8e77001b10c400a4005802a10ec00680051efe11f41e58015087a069c04d889d10fa237c4ba41a7802a011402a85570ab2155477b92b91fd2081481a9527004a3632006c005002a0154006849f034e026c21d8f83083e3bda006c5590aaa003444e88af09d106e621d8014834f227443e8005002a10ec09bcea10a1a3e22006c55b0aae1564246848b001a16041ec88811162139a002c55b0aae15640d384a1037212342458005026d06e62ad8559113a228443e887507a20f4c2bc8ec6834f00540d384a503720f7621e8ff48373069c25281b90136227443e81ac837306e446f92e310de3e741ee441f85ce58121eec015087a01548068f0b0b761c4430241b982ba005421e8dea834f06e443792e3034d06e62ab8559037212342458005073315f41e041b9913a21f40d3c8df09923a840d381ad82ba132446f8db7037201542dd84090e224f120d3c0151bca3b047fd8147881a22f209bc00d0afa5d241e940ad8ce606ea00ac3dd084e0e6402a81370d0a4e640a38009034e11342aa80152eb64ae417386c101022c0c1248a611cc900561ee8427015a0e641dc8441028e015434293990a4a04dc00481a708ba11342aa841f17022df46568015073200ec3c2877f1e9a23cc2ba41a7823210a20a3c44d026e02b41cc83b90ab615546b984410aaa04dc2ad8d5d07ba01543bf81ad034e1dec2a28b69083e2d1c0a38cbc829b15542ad8d5d00aa1a14349877f035a069c3bd81752b2e2da40a68d08889b0f7405683990772150c220442982ea2a242a34427815a0e641dc844107ba02b43a285450926107e1ee85430a4a04dc02a86930efe06b40d3877b0aaa107c0c68801123a1d7c617441f826e15545ef813707ba15542a18369185d0f7609b85570aaa15646c683dd09ea353a1eec1370aaa155c2ac8d8d00aa554c2ad8d6b26c60f6c6a74289a5c2026a09bc0550ab6155c2ac81e508b604dcaa98d631fb613c40a1936326f21b8c234894b29522554360413788d204da0a3c2e72eb504de02a845b03ca051c342939909e2050c09b895d14821b044aa94a90a7a49320a3c0ad08b614f43a280252b12146c20f879309e24de209bc6db08a102b6056845b015a10bc0a3805505120ba41ee80d90a825d6c20f84272ac604dc7d54427815a0f7406c8541028e5d6c20f842f2499107e02a86930efe156c0d681a70ef615646ac8b671ad2053468343dd8ab6155c37f832104c231b2144c0ad085e01542ad855918ae0a5c144924d275634e214bc02526790a2614495630d810a26ab193ad0b4102b605682971e0a155c2aa855b083e35ac2148a5907320ee402a806d08f60a24174859f00ba17aa144c297083e01b423d80ad0aae15542ad8d6b1aba10bc14480550efe06b40d3877b197a0f746b986c113962d1c27b89872c6a2da428b854687bb1f0441c4297815a155420f855b089a33a42ab8d6b085e109c2148a591aba0a2402a87830efe06b40d3877b07be0f74235859f079e32f45b48b471ae614c437d8d091a422b1c4ca829710a2) (ReplayFast.packedGroup 6 0x2f52083c67104ba1b74083832b2b39041e12e80cd017a002417d80cf05121c5410281068513097436e86710f8a1c7c195825d84be19c4235846f086210ec3e2825d0b82280c38f871d09ba0c5c513425d84be19b433880cf08d611bc218800b001a0a2414f871504b90a7e3b983b500120a7c5468a2114510a7e19688fd11f10a2633687c5072619c4006828308d611bc218845d043216242b382830432162445e80cf08e6028414484dd14520b946008bdd19710a5e02f8e26842711ac23988bd042602ca144c0b32b3a097c50142678dba29b212ec43b02ba17aa128c8e30165002e144815f04ba0a24174843b08ba11acafb8267001a0024005845d08d60a241288023254909463e282512b2a0fa414b871d001a0ba44e5429789ee0f9a144c46b08ba57dc21d85eb297a545c27b828884bb11ac22e825c801702ec4e5800b079d0a26ace93030bd5099e38994bd0bd509763388a1e84a31e4c36d85d4847f40e48178259206508ae02b84568427054c0ac8397001219f4068805f079d07d60f2896683e7092417a8a2d03c70244a7341e183c20a320efc06d1559072e70081c715f20d845eb41c786da2bda0dcd33912a106c658d8c58834f4494905920f219a064c8fe419b8b760d142ff417984e208fa0b8cfe902e6525c0b885bf0b121a1c0fa811702f207745ad812b012a0cdc138833b0eed05e695c873f292e05c435d858b0d0e055c18283070ac226941388e7f0ece06ec336829082e304a4343812d0d85058e9108267228a092c8d0416180120c520a6c26305ee0cf2094c0e1029a002435786b50f7e04a40b0806d0256058c3b281bb067a39a20b1c1dd00121efc3b7820106f2067c39d8a01104e3f1a0b0c12902c2002435a87930f361c0c32294910336065c092812b0f3a49d40a386bc825305340b080090d6a09840ee8125025604a43818645292208dc0cb879c825305840ee814d04c204a40b787bf265e002435786b50d6e04f40a981e30f2e07cc0dd82b70eca1ceca45821328fa20120a6c1610012033c0cc8195029a0ccc2a58fc6829b02cc388814c82c3058c067816303ba01b4382815102e20a44187816104c105c60a8816302de077438287bf265e002435786b5067a06ec15b87650e764abc0cf815b026e05c41098df682c7077438280090d5e1ad43df816309a23f1c18a830f03760adc3b29505104e04da0b1c713029b0034268414782a2053c0a980b2826f054400f400180023bca07ec001100d02a6000880a813700040d8408f80021f72046c00111ad01ce0ee879703bd019607f8b2280c304ac18d40479ba22e1c0408b8d06322e2200ad215224e0b448d8400d8d6a00243578315001a1c142b787c5002a28bc35b85730e7a0c3c38a8c1d1f8e11ac023880504ea01560a881570ff9011e26d95530d55005635a80090d5e0c5400685730e2a1c1460e956306561f140048283062a15bc235873d062e002400a836713f9005639e8805042e0084011805f019e06040e4400d8d6a1f1423980090d5e0c54006843b002a0a0c3c987650e7e0bf435b886d008e17ac2cc8217002e008c0678132808f002401f96f10cf6016c4024015801a4df40ae8009001a10ec2f58015017606640ca84bb079d005633e937c801b1ad435787c500120c540dd843d292100162dd8393053d000600081c7008d00060008e710002011c02a80051f461c44204800d0bb23ea2006c001002a011c21d8f6d007a00147d18fb300aa1c442dd80611f3e1a1400697570d863e6c3a682c508ee09647a34061800200147d18047002a10ec7b680550e2216ec128886f1136026c3028efc808f000400a804700c2000402380051f46057c00080471e3e39c4ae18001008e39c41698f46808f023c0028015008e02340328ffb07ba0054218807280cb01940468fe5008e04dc80684a507ea08aa032c13707ea0234023808f0ab614ec0398fc500ca404a039c0370aae156405484a5122e21bc43c889b0fd201cc24640a99f7201947f5408d800a156404680fd1d05023605480050ab2023479580fd87ea131c5fe408d808e001402a8119182603f2023c0a900aa156404680471e36051c7bc84c71826141c24c8eaf29be3bdc1778bca828f023402380a91e3639ac0a382d31e85051e02a808d008e00540228f89011e39ac2aa88b71022226c04d8ef705ce08140128bba815302a40af808c808f005402a804707e2517a054c08f000a00540af8e8301523f740a384a507b9051e00a8005008a23ec124815702a22164a94839718f63b02054c01500aa011417494990232072c952814302ae0654004839708621352047c005011e02a40af8de4815302a4002800102c63e8a047c005011e3cac0ae8dc2811f023c002800100aa051c6f28dd31b6204dc6f5814d103221dc1288c471bbd05361ea82d31b91051e047800502ba3a0c07ec0fd1122206c1ea82d31ea903f600280150862051a054c0a90029023e046815d0002005402a8dd3011e373a046c00500aa3dfc2df8005000200547d1808d1efd02a607e87a2811f16fc046c3ef1fa500160028015015202340cc808f005205540dc84211cd6373c4488035103600547c792a5058a59da047c015033206cc054804500aa01b40aa81e502ae002409b814d006204640478933086a069a0a6c0a900aa117c054806700aa))) (q (ReplayFast.packedGroup 6 0x128c280854f2e425244085967f2aa63b3a251cbf5094601b4b3084c90521128ea768bf517c6128cb3043658aca01b4149836518522fd426a852718310d9603683650525139e29a8c1889b711bc60c8c2d0a66515226cc4d5186a0dbc1ba8bbf025a2c2226acc2d0f7a11cc55e81d91d4e15b446188c9269a4b1422e8c0f294a02842648b0906e20db41ad8b9b177e2f8c39f83250d761814130890d044224545d344c984ae2f8c251c12d06ae2efa240cc0508d22c245fa8c35185a272453940018d261eb40004455881a02ca000c5e100021b2438e425bac9258acb6586e50b1d095ea79847302e20c9211fc23f13be096c12b907a889f033c05d81dd032a21643ce41e3807e078c2e284608847420c251908a86bb14e44e6434b8c32187416142cb82d227320fbc2cb2139066e00e822d04c1046e3b98a2080bb066c338810502361f1c23d87190e161c5c3df878b099e4c3c03f840700121ba40208155029e0cec02e931f105a0034217805b267a07dc6d28173110606841ae8a67099211520cdc671020a046c3e3847b0e321c2c38b87bf0f1a1e243c587a9099e4c3c03f8407001201ac0aa833b0b3e04b402e800d02ce016c217842303ee30940c0819b2d6615b446288c9268e4b141a58eab135e03cc24980d517490d2ea2a86f51699066e5728b711a4e250c4e6411b8ce2133c082807f089e046c35c96bb2c4600245d588f90d6e066c380930f02aa0cec2cf834b104e55421a5c97906961d2c2899563050d046e082844f065a0574987807f00125ca44fa87272802055419d832d05d606fc08d827f2aa1113e0828009089e0794987807f090206fc19d448183ca0f5cab1444f8ce2041423d84cf17564c3c03f8407001213542dd819b0c9a16bcb11873f025212042208181089e0d1a26ac4d90ce2041423d815d099e056c02e972913ea1c84211816d0e4e299c29684d489b30414338815d099e01fc203815b00ba20cc21781f689ab06844e844c9a3d2446c8d482f512890016335800480bb056c020931f02ba20346be805c816b12b405a434d869a3f2482180332145131e3cc859e898b04a4099413d8b12165436c813c8743041403f41078012041c23d40158742005224bc1bb26fa0d0c3904493a9d608b46a8448d8dba1902245c16929a911de91f913904b64362230c009275e02440ca819901fe00c4262827102250a2614482688087100c02144538f2e09821dad2690769010eaae8043080e118421d806d02ba056c4db872308ee04cc17584390ee20a540aa838916122af460c8c3503a2114c29c86551736260c5f14453814a114c3564477824e045c6ee4461aaba010c96f858d080e4c7c02b815b02ba04b45ad89b70e463772229c4612142557486d90c70df2137486f872308a63eda230c40d08ab041486384550ce2180c1498e0f00b63b74130445582ba435c20390d508aa437c25782c51902428222ac105261e431c00482e70b3e053c85f805b061a42bc1778bc688a70b1486d90a11c52435422990c70d261374391899d1831114e256843921b11086210872288a32c441158cb522cd08ae12c8ef880bb0174115442580da17a423d842508ad041e4168106801b050c00684d8889b2ec4223cbe7178e223c5ec443f89224ef220dc5d1083509ae24b8a40815302a4417826a886b14149ff8f86885301e403d896e87635acc0c88b5087430c5c1f895f083831e2c3c9879b29fa0e820d3cf9327c5001e0039065034e016c1d88434834f10a4003906522ea449490785b31262483466d81a723e20704132865d10261f44772443599b6212a0e0d125000e41942148931241a483c8ba843508060fe48f881c123f510d60039065020a10a4146826322ea24c490685c7224a483c2d9807f261e01040a7931f01be012c06890cd088e1a7a214c249034e212a0cec07f12b1001e003920d085210d442540078bc201ac0ce8249000d10d603583b6800f212c90680b304924194892800707de218c8fd41a7887210b421d81a6800f001c7e98439085a069a214c0070ce2100430185ff0872173c905920f12664844b9495250eaa5bcc6aa947b1a35109e2d991f6884316f496e4287850e11ea20dc3fb2a6107c6518903e82f7174c0f8861b02f50b461688260883310b42084345a6da0d12207c25f134a154a127c24f17910fc616b868a87d30b1442943df935a50b21eed1e320ee4904a97913887b32bfc28e40b7816e0a4a1e9c29304620a421e8c4f727250e662078f0086cf16cc12d856a869f1c0430b8004869b00ec01b803d205d0cf619e816d18450cf60048a92866713ec1959723081a1d4a18dc22d05250c565d7848917750c1e3db80d710850c163e1944c841b172c10642fb8a3e4bf44e586d285130124343820505ce153c74042138ec211ea083c42d08ad00360368009268a4de402e930f01e9002e005810705f610ec109400b801611bc23581070ce20a2438a8705001a11cc18b80090f5e2b8406580bb2c0e288217dc46b117a19b401f810708d611cc17b807f1d450bde1a685528513041c235847300120a2401f930f0cf60be414fc05701a10a2621d81070512084e10985ea851310ec21881070ce20a7c3e285c11f8e0bdc138828885ef11cc2a9811c85a306643fe429f8f8a19c421d81070b8210c47e3826f0513280caa2425d841e) (q (ReplayFast.packedGroup 6 0x1324a9f40598cf64c3c02c829e864319c40cb43158a1a0b5639180aa85a316cc950427d946a0af213dc2c51a6509a60c0847884af0a4449e8292849b13d424c4245822e007c0994135826a1332119c7bf0d6e241a0fad34b1439067e9b881b703e905be0b78b970a4a2e34a2a854307bd05d6217975882df2e442a88b970a4a2e34a2a8b8d15de0db41ad8b8717161cfc4f880ab09ca122418b96c11f8e238413796ca828f1d942a8413f82521efc2a793b70e3904ae117839704c10496036815702a22b8a074c47d1fb503263478422812f488c8bc86c720dd01a637c80aa80c311745f4401f828e007c095812d004a0774036800901d201a4067809700c205bc137829109da032495b819f06f2162c2cd861d02ca05d40258a71198e2a148d9852d19a20f72030c061012e007c03480cf01d2051c096802503ba002414184ed02de032495b85930b36059410c8a711c6901860348061003e0494095812d004a0774036800915520a4413b826f05a204fc2124097812e054400f8069024a04ac096806d15521f6c168409788d6054400f8069019e03a4092812b025a077404b92df0b12162c19b87eb05a1025e0a8801f00d2033c074812d03ba002422082330976025c0e44233837e05d45f282d082df183c00f4069803e183c09281dd003e04ac0b7875d02ea08cc0ca80e904d208bc0048695037a08c406f8147025a0914499844127f201a40ad807308990916119816f0256049400f80e903ba1d740ca817500121a540de80df00f201a422f8bd2846705bc00f80250256049407481dd0eba05d414180090d2a06f406f8147025a1dc4119806d048a0c5c0af85ef07de391496f83e30b1a29c45108e39187d091603994f90a5a3344777423383ba049400f812b02de1d74074822f032a05d40048695037a08c406f8147025a11045e993f900d2056c03996ec832f10d4301416f803e097c0ee80e9025601b4064819f07a605d40b7815b09d2065c1f78be4832f162c0cb416f83ba03a4064806d07a6067c0ba858b256e04ac1bc92af02de01e40cbd2df17c905be9b88069259e17aa074c197025a0494ab2801f0256077400482610eba03a425d855f079e05043cb40e980da007c09681252aca07740cb812b04c21d741488147004a00241198649046e18741e7847901d205bc2b994b082df166c538806d052214940b782450fca042a122c773133105be0af83171c720c52074c06d00120494095819703ba007c096956504c208cc11b82f9035220b419d81470b3629c43ae82910a4a009407493c10bd613740b78e8129f20932119c06d003e04b4092956503ba065c09582610eba0a442928147004a002462983d70392259c2a385870bd605bc12294f9046609366688f1c848b1b0474089330dae21b2119d4f9189e1c8c2fc83730be1051e0368009024a04ac0b98147039220b400f8233019e09ec130423381c204b403682330522007c12b8147065e0494095817302a2056c0af8249004a0774126810b0d82184c122424d9e4618940914245a2c2425c94d89252319051e0a38233803e05cc092812b025a077406f96591246259c3a18a50828f007c307806d0522007c0b994b7024a0774004840f0466067c1e7833b0976047621c85ea803f04940958147003e37b441d4073a9b24a8a00fc14703ba0494095801f1bda06a2023c20f2545007e0ba8197003e0474096802506b201cc0238e7323c501ce0ba8195032e007c08e8147025a04940958025064201cc2cd843307d214b423b401f823a051c09681250256077403680091f8e0a4c06f801f0c9e095c3e081a90ffa1af40108e2d150a52441a48245026f0c8416a411d82b6051c09681250256077403680091f8e037c09b80550ac21af413e824d023909f6092812b1f8e037c0a3827d0252121a13ec14703ba04940958fc701be1584096808129a607240ba86bd00aa01b4149864f04c600941ac827d0a2613ac1908e73247e4364308913911ee4662289c12d028e0774092812b1f8e037c2b0806d0d7a0154004813702b6047608e8069024a04ac03993870882162caf145118a3210aa1ecc00907b24f5c4bd42cf859e2f32030d42f02860494095800900ce57dc416806082ef05dc86b450da42e275c003450786da0dac577422b845659a2251c4a313c5122e1b0848a886b103402e4395894210d20c7c5b3031d052e0a58d8482f31b643d04095812a05e2082c1052de10d960df836482070e5408144f1ae423c420f6c1ed142113be1b1829289db056c6f344e9a56e2c7a273c17f0a45138e2b284e289b731dc0fd44d980121b8226ac0090b3d132e3df8590899305043f144818e1a52ba1f8c2c514cd0d960d98768861b0aac18641f791320fc40fb90ac815702ac6168469180902ae05584810aca13242658365173602ac26a8ed30e9208b458484c3293a059c770892a89ab132440e436581562c24273836489a7500ca52436581560d9458444cb81562c2460c853517c61324618806d157a4fdc467886b17ea0d6ca0d44c981562c2460c8535099110a6214937089932fd42b284d489471b94265436590122fd2055c4c918622fd405583650945132605584d2848b09cc122873b037502ae0558c3517ea04b45df836f28aa14cc60c44a3986a159460c853309b2136a055c4a31852033c05544a38aca) (ReplayFast.packedGroup 6 0x7c499832909ee55649f9858d1362132caee8c25002a0d144b280e50b3e04ca1a2c01f00923ca41c2432992660124210413397722bcc5dd8bb7176a52ac5e04107820e012400f8205026613f421041078266007c02492d12ab655649c784f7022e16341e882051362580c2c484392ac601b4216847b020e146ca1785a91b4a0ca2099c117003e01241968132868710b46884329ada63442168c5b705a10c461af8384856f00a400c8939045e0a4a04dc16901350aa6b4284ff000d0a86338930c851b33d4a4e8ad285131a749bd42878e321c241a585f484ff1d4c36e80052a49092e024828883c703ec0f141cf809209120d3c261004251d20bdc31114160ca4a488f9881bf19e4ac080df28e1058ea0b94dd27ed051617a86f908a1037e1258b9e812b064c2f34081833a01b40ad8041263e016c0408293052205541c481bf2daa01fc00f961b02da24e458682eb045a135cb6987c3050d020603680412daa06740aa807f263e016c00f8205052602543b28291121a020429f8286812b1adc30186bb0d6601b40048291029a24e411894910bbe0c8a040c07f07124c3c0c0407b803e05540208385026601b40ad8081086601fc7e393e900f50206036801f02b6055404092b900820e140998115012a01fc03d8fc6812b4e5c04a400581be001403685bb008a19c44a78145263e25fc149805706c5051600285bb0ce2253c06f81450bfd031e063843d2ac505160d68427036e01b42e683630165037e33885bb000a33cc06f8163000a24cc0048427035a16ec4bf89191a6a1c0420782ad056e05ec39f8599028a11320b1c0050641037e0028321000a24cc0048427035a16ec059897f12321c2c38080df0ba6253c0e782831fd2310206fc005035a109c33883eb1b4a4ae438581b726e201b42dd80b312fe17fc267829112460d14036827f050e558c0f28481022604bc3ae40c3806a5ab44074005818601b400485bb000a049c09781a70ce2058c2fe8293052217441ac80df045e29520d3c5bb126d058e03685bb0ce2531474e4077a2fe45e4250917c800b030c03b80c30009051e83b9181247e0a8489c40c3803e002421381ad0b7617cc2fc870b0e020a34124840107ee10343b99371036e5264061834f055a0adc1a18e0307d23fa4a22843504fe5c340d3804b267a0b1458a8147184a0aa40b18e210f56343c1e44395800e477c8d491d923b60e5488d443580da17e414840c38bf201b41488427035a17cc2fc870b0e020a3420693710802092400f806d001216ec21a86590ca6053447c86870186112421e843112f6558c6128b52851b01b4146807b04e6125a224c29104e6098221ac6af029a0ada213c7130ce21e3a101c6710405001600485bb14823e6400285fc884b075c0e98aa6864b18f419244238b0e049c0c0441ba9220c3a192c7b30ccd0a062dc8426818f031c23d425784ae162c1409435004219c41238802850309bc130843d0ee1095e2e9873f0b16293c19286030ee210f42368256804f0a04013440f8012194415643f1852a4f8467743e98e8e4df21f1c06d15a10f7e3ba877d0ccd0f765968b270a4e2caa1e7c01f14ad049600f81248637196c28a8b16800b19bc0024027803e26cc3b8873f0a925ca426e8525099e10f4109841b04c209bc0138a0d07e2072c78e428582525c82119c31b1acd05fe196893a82eb007c4ac40c5881a065a038c43108ad00ae00f8706801f003c00f8b06801f305c1198c2100e202ac270800f17c200ac1e78c2a8057003c5f08233184201c405586cb182e13840c1968f00564c4c613402b80e202ac5f9800f17c201b455d8c1701b230cc29c802b050a247a007c233184201c405586cb182e13840368abb03a2003c5de86a317e60db418f8e54801f08cc6108c17018a30cc0078c2b2956309c0ba88aa801f03146198233184201c405586cb182e13840f28bf312120dd418b9569168605044f1830d184e1e4c2ed817f001d03160368293018a30ac3e18bf30e7e08cc610807101561b2c60b84e100da2aec0e884a32ad2335c349876a818b2fcc60b8233184201c405584e10aca14d49ed8b99094655a406243cfa7ba2fca038cc17046630841e78c2b09be2fcc1ef83dd177a01b455d81d1182e08cc61083cf1856137c29a8569118e22a46488bd100e21b54613847d09cd0f7660b823318420f3c61584df07c50036341800c846708cc1e7c469180508ce0368abb03a2305c6158535079e30cc1ee8233177a305c1f1c53517e60db49d843dd9856050c60b806d157600242728c03015613cc32b87bf0db61dcc6068bf303760f2c06b87bd0c6e112a119c3cf186630ac60b83dd09ca02ac196823287bb0f3c6198bf3182e30ac29a806d157607449ef88cf10d60f7411983e32ad22c621f1c3cf186630ac5f98c1727b62e6425183dfa7ba2f821eecbf31856305c29a93df119e21ac0368abb03a20c5c1968b18879f30ac60b853514e62fca1bcc22d1c3906263dd81d7014a4af41b8885510d206ac400818886b301e40aa814f0b3e0d561cb8452869318f43dc844886774ec4232433793ee28fa09bc07901eb002407a407b89fa02cc03d813709fa115209bc4fd016602046728079066e00249be92690e460e4c49c827f005206fc4b0889529ce54041aa8081026d0cdea008790833b007c036819c853f))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc33d80570422002c05f846f08e601fc3e09671150a524439e81030552043c9b1405980c6008c05d805908d611cc542841b0e7e1174005810708de17ac14b818d019a06640848b3d028d06660ac8384831b00246bc80b1042e086c99585891409041e235831281a31cfc54240638046002c197846b0059008e174846b0d763f4c00486b700b23f1c06680bd150a524439e82fd0ce2117423780d10bd657dc10a82170046018c0878d47015a0aa2068c211117a317a05dc059019e3f1a02cc283024a0a0c327843b08de002c22e846b08e601642f595f704ea041c05d80cb036a0342083c059016617ac2398d790162041c3c9873d021f4a64a4f41078f8206ec537858480b311cc02c402d97ce00b42378c00805b00b400f8106805b0cac016947b124e14940c6810f003e0c9cb3884dd0f8215bc0dd873d09c64c1c22e81f4821f00b4493852529220632083c02d28f6249c292818d292213740cc85250f821594b3881bb0e7a041c08741998ce233f2016c18d062e02b414286710dba5674016864b09ba2cf4b30418d803e15940e6410789ca26ea05ac1d9020e009468b40a584a60b3a037d13d00de029489b8933087244fc89c8771016901be21c8043208210ec85080330802017c05291370b4e0fbc8988efb2236014c89c841908d644cc0c6913f03461dc4256875500de362a0c6d0a10112010c8208033014a44dc12582e9221e0f3c0c69134814b029421d90a0814b028426e806d085a0ffc21c913d226644e4af295e70b1a44fc3b887551a92029425391350232126c2a08f16814b1d54305808916c62b6c6a480a50a5e36841f94195aea244c207bc19320e1017e07b805f2445063624f87d480bf017c92140f7a48610ec21c923d21b610b491581932275024618b924301ee44ec0488a4d08762984911417184e208b4160405fa276298402f95c281f703ec0d7405f80be29320a4c9b705a903de86d913b2486114407b842d091e488a07bd66f102a4cdc40c87ef10224bbc2d980392456064c044860b2a8610dca84933f0c665c740e8816b0c7a06343ff92d4812344ec12f81e320f200d4036843b275e074c91192430332065402584bb2306298489d85b323ca017c0fe8091102246f4966883505de081c105826306625582048d13b049216cc11581e320f200d40fe8811259a01b41248091008a03fc9d78199032a11e425d9229230655f41318fc680bf08ac048913b04920b14022812523ca0b2416b91bd248a03fc1b292b9029203dc9d780d102e24fa402f848d0d7d074e0228460837306e41e141cd98022f9c5358ad328a906de69181808237072405681cd02ba1ab4338846f036e046a0e6c24908e606ba0e4c24905ea0bdc51641b7a6061174ace84f72a2d06d600482f8835f007c0e694e683032acca2a8ab882ff0104102417983a606ba054c39101510596b66816512c20c5c0bc819f0b0e059c0a0801f00da02ac55a8be717f61edc0bf8a910a920b9c35d817a82ff2bec5f38ad306ba301a0bcc0ad00da5b3418b801f052630045f38afb28ce301c12d817882cb01b4b66930f02ca083c26a4179acfe5a2a0b2d6cd2c16050403680ad0c060c5c95193c1061a107414a8179052611ec07389ef265a04b40b24179804a02b4b66831727820a540a0830d01020592099c13317b102b600f8be72d9a26f418b81792be62f64990829515f6111405687b7129a5c0c6ab40ad97ce5b344de831702f257cc57d80ad02fe3eac26e968a82ff562c1288f22815b2f9cb6689bd062e05e4af98bd926420a541ad816908e62ad4b738861109e0d0439486e702820dfc056417988de5a140bc806b129a11cc55a8c0128a211745fc417988de5b344de8317003e59acb4281470f9e36fa0b2cafb17b2301c2228be6828f5a145144133980e111457d41139aea3ad405186272721041e0e881d71691027ea0e935a802b00540ab8159065201be04f83cf1fb600540ee806f02aa05640ab81b30872558c0368401027a10b42df80090166041c0da84750521041e2df8009079e0bec0248205184a04cc3f68cf8813f012400a81dd00de08142df815502b2055c0d984392ac61ba40bf83ef080210b49be83d906a230940598a9704922a2a037c01502b2055c2008722802b10e4ab18107002a0cb4024815f013e044c0378b852de6051c00f832d0621051e036801f07de0f3c0af815b009200243448419070a4cf45348c2515ba184413a801d028d01be00a806d003e027c1f78113065a057c0ad8049087216fc387838508b21a2403786c504f20e4a037c06f09a1044e200809faab600540af8933170a0cb41e7801f020e4f8421c956300da2074149890d08f6027c21680e7045e146c072c1c90226060204fc34308f501be387800903ce05342bb893d100900562168015080203940248015003e13f40048723070a116435b817911f2027c1a3804306b210a4037409f80da00240b285a3149215dc04f8237047a0a3a0bcc01509fa1c8c00f804901ca0e1435886b7058a01b400484590d264df408384392ac60ee437485930b864f5c0bc95dd0f52309420185a326e20d441f7843b076a027c4888249045e2b545458a9f168a32b41e4829b053a1f5cb4881d92bae00cc46e88a30b4e453c77d912681cb005427e8403036d005608384392ac601b4004847b085a) (ReplayFast.packedGroup 6 0x51c087884f10c2215c400873d0e7e3fa49f0817928360e7418c8cee82f3349c6929665169904f63b29562821f1cf439f87650d6e04a4087956302f9043e39e873f0e521adc0948179027a043a0bccc1b19ee34940bc931714ca337a0becd7f1a1a2b1ca6b83f1262d04f609487652ac6051c39e873f0e521adc18b832b027a003c60a87b92cc621a443088cb109e05f45938fbd198105f60a3817d04830d5c1b68b3e82fb1ee42b687b902fa05e4676852b166d05f659f8fbd1a1505e624594d716dd04f639f86b706560c5c3b295630e7a04a4349813d19de330c6bf8d0d158e20c209ec3170eca558c39e8129124e11ac4dd410f8f261efc08784dd0482233c43586b702521ef4b3081c702f103a60949661038e04f435b96610252071c0748c8b03b62c844268b2b0f7e1cf42a1876e827b1adc09e9661025203a46458241118622cc9ee817d0e521cf42848c9a82fb04a435b813d2cc203a464586930f7e1dbc9ee85350482231c45284b308fe150c64d40e9827a51ec18b96610d5e1ad435b812903b61efc36d80e9037618dc0b08b2f1d7a178427b8a8681d304f412088c311661adc09485650e521cf40be8b2107ba2cac074960882fb4f7464d80e928f104f635a86b702521efc26e84df061e050c0be87950e76085412b829d027a2c9418b8cd4861f322c19f8b2882fb137435a87bf0db605f40dd830f0ca620720bccb2702f2325a065c0cb089d0d6635b84c4816b075c05a434f8e7e2432190c40d06410cce12f8d2e80bb558c27d832b033e1d4c199805d27c21f1c36e841f0e41066e0cd837c8623045c4b4425584aa0e620f8ca8f03e1094e1b98ee88007094c00141918096089a0a3c1912d66051c188434b9766077c5ae8bba84cf0ed4133434793a637844f54345959e3c0c94e86f3252506ae49581ab29dd0bee037912e83cf053440e413f887a04fc12b82bc827f0fdc1fa81e7027e0fe421d8431087a11ac22c86e90b2e3c4c24a82bd0f262e1439d873f2d0634c42e180b71eba072c12480a100be00ac17d8f8500ee1b1c89742bd8f7e1dba05bc0bd016d0aee15d8db90579069600783a328aa21a443387f7112e23d41a281a5031a14cc0cc4345982214cc60441a5a8aa18f4a5294170c8600cc0d2801f1615069604485291af6143cb8e409f801e027c0fa8b0515fa2be40d29420813f0d145fb818d1822027ca124345868a078c5f48bf101ae14dc3eb4345a84a519c4348c0b196e064a19ac3350881051e0eb814680db01b43ed4009801237520dbc06d036d0a1e0048286830301b40c042b780da0ada1a1c06d08490d06004835886770024214423380da08ca19cc00907d10ca60368aa886470024191431f80122952189c009098d0c4603683b0861b01b41e942fd80120f92109c06d042507ce03681f283c301b40f042fb80da1f2a05cc00901710be603687f8847301b411c42f180120bc2100c00904010bde03684ee85df002425f40dd80da037216bc00913190b560048b72859f01b468842c180da2b32058c06d01610a760048634853701b455742998012371214bc06d154105f6004817c852701b498742918012265a147c0090bd10a16004874684cf002447c419180da064212dc06d2211095e004865684a30024322423f801218b211ec06d071108de00485a2845701b454e421b8012167210ac00905f9082e036847a840f01b456241fd80da2b22018c009006107d60368a9a83c701b455941dd80da2b020e9c06d156106e60368ab4835f01b4551419980da2ada0cac06d15d1064e0368ab8831b01b455f414780da2a92088c2e5152e0cea087c0050e49041e00282568207301c57d853917f5026e1c6809a817704640ba402ba0f602ec837842d20e200ac819810320ee064c8204103817610e483740bba08200ac11f8a608057410483d802b04be413421e9077087641bc081907d086241c405d84a520e6554c28087b08177410483d802b04be413421e9077087641bc081907d007a0924005890f017606e2081c03d0eaa12c40dc40bb858a0442015c01f0cfa10ec837802b00be41042d6803d077e21e440d8125017503de00f867c8017410407b800b0492134207bc43b14c241ba015c10301ee1004837840920ea109c83e84af20f6041c820806d11f609240158a42820703dc2048401208241740a38102820f40cc07b840120de4104247907a81ef410408380f720dd041e76b8671208200f42dc800520fa043c0c6871b20ba0b5c1ea8811103220549778877266e41ec11f8106831b043c002907d20ea12bc81990410b9241ea087c00520fa410401e8ed70ce21ba40c69075095e043c82e84cf09a2092414c9055121e0b1419c418d800a41f476b90410e3610f482e907705ae38fa083c1070b060f0434c8632828f41bc087ca3d20e9041e03688eb20ee15c421e847b2066110c217950920e103de21d8439085a40cc83d80f720ed040e002907c8177417400f83b72082099483780490176229c83d40bb858a0b24968905480ff169c05093e710e21f4424780bb20ba41d47a986f920964ff403f40bb891e169cac9805121fa00ec9f388790fd24bd424780a100ff02cc0ca826080e71f14059959d26fa0a0c1334063a67a166410d4059863e02aa011c43d0ee2008c239846b00b201fc03180d1117a4c3c01f800905f2)) (q (ReplayFast.packedGroup 6 0x84402b86710416180c21880711b4a0ccc167400381320254001832100c6197488e828123ee24c4124803f118247ac1d58283287245cc002825f0b9647e48c891d90c1a07b456180df0cee46ac07c91ee80c7447414091f71262092406080c4807310f446a4003812a0264001803901f6432201cc003012a47dc058911d0546028401c80631abe46440418d5f010d018e031809523ee47b4305800301624474151917304860d9c5558b3b1022074432e92cd25de1534a8482632afa30da043d1f72322183488e90c9007202c4151854d0cba09540c7824f11ca4bb49c0836123b1020e13188f70c1a021c131822925da239441487ef015e24041bd91d880c7025421890c923b210bc8f981870105000e04c8041012a447415180b123ee000c0c180c1219203540ae842f000e476413081850152016c137879f2a7e0a7c1a082b500c502a604a90c923da02248fb860b075a02c488e82a323ea07a48b985c70486264459d881125c64bbc46895091e6219d461b8501275202a206ad11d054602c48fb80c1219247cc0c391d88183097c8c891d9086210f48f691f30eb6140c5d686150dee47bc8d583310a020464ab5869101aa562c24e4003812a026406090c9087a476412f919123ee02c488e82a323ea47cc00191ab01aa45cc2e3843123b247dc8f9875b223a47b41d692f90c2a4e5447683310cea3fa440d827b0701035601f805b017a03fa060c095018247cc8ec8083812a47dc3ad911d007202c415191f50486559c40c8817102a1fbc42e9337015e18c4041866105fe0e1c1c18ac3059a0cc47f491aa818347dc88e842f06ce47b2058d11d23ee09648ec40a9928e47ba04ac09902ba02640548407080624cc3918007087210ec21680ab0ac60d1c04a8344815302640ae8099080624cc2038314813341ac81f809920be33ac0589031007202a4015824b087210b4829906720c20b34ae340a98132417c024906d1a7e02a40159069016240c4675900f102a4cdc04c905f0b661d5c21692f920c102c604c843b20bd02a6162824503e1026683580a9207e00ac12c88fb207e00ac12c80450162419c252809920c6046406792eb2d4d02c621e80a9a062123c81f409981ee02ca040d35b2bb6218c423407f941e00aa03dd5630f8e5b8c09a8ff680e7009c5df404389a635d2017c0170042079411b4027805200bc021833d127626d426880271039010e196802f805e00a4098816d09fa2db2017c029005e010c0af833c808700a44d9802f09a22074021815f1361010e014871b004d00be01487710f7e1db401789b30e761ce400f8b8505de2074109933d27523f6ca514029800a00a402186b702521efc03d815706561344b38876f00e61cfc39e881d056e01fc07380e480ff1adc094807b0052010c0ab870509a20cac0399671002a1efc3b7873d0d02207415b8fdb0d6a08042ef933d07ce04fc4be407b80861efc3b786b70d6a1cfc10a937d1fd2166427e844c80e74cf410b893d04ea1d02014c0430f7e1dbc22e802300521ad42359558805325f400c802906b1010e35786b50f7e1d9403d807f0046058420781bb0ae6119c36d8073008611bc4cc817680e701cc08e407f80fe13f435786b503ce1ad43b287bf037609442b982ad085e0c3447e407f8eca01fc11f87bf08ce15cc39386af0d6a1adc04080b32a0208d4226407f8a92082a03dc6af0d6a01ec0b081e680f71adc3b287bf03761b6c03d812908ce1c9c2b9831101320d44645852500fe152456384df0152150c32340a981d201fa03dc6b50eca1efc0dd86db08ce15cc393807f0d6e04a403d850706ae0db411a8b4116660c64058407b8d6e1d942b98467025201fc3df87270d6a01ec11a81bb0db21abc15c86db107e10e49cc80a90163001c26f8549158d02a616982c7222a44442509112813306cc0df83d726e101ee35a87650f7e06ec12886db08ce15cc393807f0d5e1adc0948099023e088430f823b2eb202a41bb8b4f01624e5c03d937081630afc05886ad09be15342378b5081532bbc61d89cf03ba0be46248c5b18ba035409d816b01fa02a445a8de280ff1ad435b81290f7e043c0bc80c100fe03c45a68c1b06ee08d40d8407f82fa00bc08787bf018206ec35b8467055a15cc39386af02521b6c0d091e7000e017c29286e906224e6499e84392352477c8ec89d523b634ac7ff8463001e305433093d304720fe45a6807f035505f608782bc81e3090411a85068183043c3df96bf0d5e1ad40a68161001e2e9410d863702521ba43a6817d035e00bc0a38c1528aa08e407895d7280a030468e94171aea169c30593fd11ce18ca0d7c17d025206bc5a6937716e211a45ac417d8d5e1ad40b0800f029a2e940bc812902fa06bc4b68971169a075c12087bb06d6081ca358b70840f1fd42b6417d8d5e1ad40a68161001e2e9435b817902520db41bb8a37183628e41f1946b02fa30520bcc10f0d5e1ad435b81290f7e2c9c652817906e20d6c6218c97046a1dbc292946b040d08d639381bb14b608d41284207998627ec4fc8207029a05845d2800f02fb1fd414541798d6e3294103810f0f7e05e466196bf26ed05e635b84691961043e35b8765021e05e4ab18cc282f31adc0878ca502522c9c39f8c9706b61cf466082070a564dda087c73f0d6e04a4087813d8482306a087c129027a) (q (ReplayFast.packedGroup 6 0x20e22c8bb2805300a43b64079804e2c0c07082b2807f00ec04c4025841201443f0401b8a9211c400d80d9007e0c14a48946b152211a4013802504c202f406680a90492057c10294452d9a19a459e805792c2108a01fc6ff04be110201dc03b00d6000c02b912b010623ea01dc40b0106007c02b800700d6000c2d8803f077601e4437889b07f2447c0bf910d0a0a448c01d80ba8107007c0f94079810601ac00185b100ae0eec439933710ea23bc437889b007e44b403c80410816001c9d286332242160c18982fd0d4e09148918563221a3aec25c83fd223d020e01f912d0eae446a01fc06b0006015c03c814f02aa044c00f804101ea09140ba808b022a046c01f811d023e3e1c43993370d821d34217939705ea4e94b53808323b9047e20580f2823b102c19a8459081a0474014937d08660b5c215411da96209b4360403f80d600fa08dc06b0006015c03c814f02aa044c0ba8041048a003c08d8859049246ccb53411b80ae01ac001811b091e07da08dcf8710ea23bc43c881b121e4cd431490bd1282434a089c2c509aa243c1cb8797143103d60aa814f00d6000c08c80f502ea0e5c3cb82c51432243a02bc11300770b14035800300f2007c189814f02aa13541a081f3072e1e5c01d96a71f8e440489580572241044e035840b0082000c00384a1048a02ec89191ad02ea044c865885904925a9c16691de822746b451291de803b009c00e410f84920252021c3cb0085042611882a481f706540078d292bb6358207cc263015103ce013801f08d20b940798bf7003e2c2c23480f9001e06340c48b9d1386271c3dc81470ada515454b87f506760ce4a758ba881f3009c61740f3803e11a40a3800f0f5a1d3407d8957160a256c0fa8af901f2110c084862915de027c54b875b06760ce410394eb15e1027e57c8b05028e03cc04f4109801e18f43a6940f0ec62a5c009894881f7007c2348147001e1ba407d946703c603f4082c45917d103f6a7188c911ea4b1429b87ad0c7a035ca3688d308964d6c98d80a31e8103ee00f8469028e1d34374800f03262fc41ba942501f221a4221863d18721aa444b8113013d03e6411946708b2302a07bcbaf28ce2bca031cbf1183e20dc0c940138026018a04fc013013d03ce00981a480db004c036401580260052078c013056d03a60098342818f004c06340e5802608ca007c013001d037e009832881bb004c18640d580260bda069c0130985034600980dc8197004c58c40c58026133a060c0132c7102be009892c815b004c3e440a98026207204ac01309a10186009843e80730c0c15d403184d200c2016c2150c422d52011c2cd0fe500861968722802711ac00940198296042a00bc5dd0aba31ea009c02d0152030400b801900d6046c01096c10025008600c801f00d6005c292802d08de0a0c0a38021018211bcb3f96b5053615a422e88c9258a03cc9ad8ba2804302a400c811b00d6005c009c0a9085e004a00cc017005a02a423780190506007c0b7802109d60472010c0a90182008c0568a18803302540548fc7002e00b406080af003219cc21c85eb043229b41358a1680333f1c01680170a4a02bc110846f018259fc04a8019160204b40a38c01018202ac40f848911862e849a6862b00c1006604a80a9018211bc09680cb0872034c2f5401781a202a401c80a9002e02cc26e81c908de35b200bc0a908de0304154802d00460a0c01c8017018a006413040178cda19cc22e80a9004611042f58f050432085c0848a6d0b12164c00b802106360bc2068c0c10159032e4b996b514364d44565401981a21dc420d8019048d02a623780c1129a007c0a3831701562f9c57d8c01074a21a4465892117f500e603580030772008c01c8440812b00b404a409d984a02a204ac67108ba03041978023013a1f0405f82f501aa034c5c782610cda025406f806b0195037e2f5801f087203440e540d585062e3a069c7c1004629b410b8fc70e7e069a065c3a1002626045bf409d81a6030419780bf0492008c13082830196025622e80230cba479c863911b012a2cec8ee8607085e02742888b7e81a7030419780230156034c0a28b8e81a70304197846f0046007c1be80bf05ea2ffa065c01f0fd90316237801f0399030623780b7803e009c0e640b1816202dc605830717e102de3da892729de035c5f440b183c6249c0c940af80460982054c7ed1ddd006600c945e812b182c2d9933f2eda23b440d82650005021e013837c81070b1409e406389a23b4c40e405784c6087a01cc43105ea000c21780390132000c0ae800709562fea01cca61224d004e01f80030772110404c8003007e00ec01c804102ba0554009403b8076294a009c00700060ee48a4809900ae0efc250887300264cdc90383b922921974317933f0afe26848ff40578cba23ec8958edf224100fe01f802388de007c011846b039900fe02b8099007e041403180cf0196102c17988bd041605cc0f040638862015c04c803f020a018c10592f31039018e21e8057013200fc082840b00f202dc03180030772026407a83b280c702dc04c84c1001200fc03c80030772018c093828f026e091406980a7072a332416083a71835018e0aa809880af11a421e80990cf6015c45e82f70f1a0574a26403981321034031846f0072065a031c0990642026420688bd096e) (ReplayFast.packedGroup 6 0x17c01a8737044e311402585c3043a01dc09f40db81ea007c054806b008e0c0c19580ab01b61a1c08b815702e2040e952826081b7007c03991490152050435181171ca64a94089926d091e036a07ac15f008d01ae1718047812a02a4035811700c603d47f4822d04c2011c95240f58042052400f9371039652743f6406b85ce01aa043c00d2d9e2a5c043968681470444006406b81520084051806b003e04bc9b880f50e46003405581490b820a342088cfb020655acb67831d13b9040e11682b081eb00841629371003e1c8c00680f515da52745ba8ca680d7028c08b80a9055e0aac00f812f0b820534010814919ea2a5c208806b0bba31ec137893d012600b207ac149003e2f6a051c2230152008402b80f5020613f40a98159049a04ac0a580a28207015c0548961003e161c0b3800d001e1eec3b881b9191a2bec08189cc81eb015c11180a90042051427c877101ea054c0ac824d025632640a5c19109a905161558057052a007c00687710265050e53d8a82828304fc16c802111f6422c39b918a827f0084015813d91f604f2089c02124d6422c363918a812f008404b40c989ba06b4089400384920b1401080bd09aa012c11380c9000500f60398139007a27fc08980212556206409f82d305b2026439b9176827f21dc3f3802b27a2388c8c3413d8e6e45e209ccac31dc6489208fc0af020e0312035c1c502120a62010c15b027201ac01f802100e6016408f81388277472486083cd22dd016602c800c827300840ce4041837e004a010c09502aa05740ad804106821e7c01080051dae08f419089f5037e0352010c15b058a01ac010800982b600240544003921e2bb40014021826e570c001400987420a4c020815d12c2002411280210212099a074c39d073e03a209bc165015104d61318024825300d4012411d864e05043b886bb1fd205ea08dc01b015600340c981f50332335408d84e527ba0a6c03984a303a5046e27294e8810f076c366831d19ae021c24441158dd6197c046411380e6018c0fd4107881203ca082c0a90926025207ed45508c903de26a807281eb007c54a40e1801a007c4858c14815b003c0a3966310d2232c22c81391aba538c5b24057887a02b427c801f021e05bc130842f09ea015c2a184dd01c1015e0a981590f2e018c054822d00ad038629285512eb20382076c40901590386006800f152e06dc3dd93b1160a02e61658bde815b15c4292806309ba0254054800d015a009c0b28489180102b600787bb0a4a018c26e801f12c215442c38ed302ce18fc41293b1139a24d2023c25f01723a2c0e0804680c702b427e84f509f201cc26e80ab001a0164a3d8c650d46018a06bc095017724f405440ad82ba057c00f8afb00e61374006836d2cc2300400d84fb1f56096a051c09919322bb203dc5430ee100a60838936802702547e180a8801b01ec00680ad002500360068013803e2be2006c00f03c6004c0ec8be7001a1ecc0c18029152e072c0518bef0e7a11642a18be929221dc406b863d02c6112c3598413079658bcaee40a380522f5c00781e327ee230c45994f52c12004c1b488c911ea02541248be7001a1ecc4cf89a3017611645f58be92e36121498d8415127d00a600781e3001a025401480bb2b462fbc9fb88c911ea09244cf89a301461df4395872f0e660f7c49f96908147003c0f1800d005202ecad18bef133e4fdc46488f5258a07645f387b30fbe1f6422c8be901ae18f42258325294a4d6c20b841500a6179405184832b0d004e00781e3012a02a40708bd7045a004c5f780ed27ee23149a380f515f23b8425e40f5801e078c07693f7118a240c04a80e117ae004c5f780a9001a53b45fb828917d503b604a80e117ae004c5f780a90a5614a457c94ed17ed038600f8af9015a003c00687b3003e4fec57c40ad8a6a2faa014c221012a00340f1800f045a2e843fd80ac801b2f9c03d800d17da02ac0f1800f09fa03cc18b832b065a2f14039802915f203845eb96311092232cb7b84df17d500a6082800d17da02ac27e80f306562f1409d838f00f6003c0f181d90f72035c07e8bf70f7e00a45f78beb09be589a03dcbf108d22f9a006c0ab0db6050c27b80ed17e20794006832d08d201ea076c0ab0ee60f2c0f1800f0aca1ee40ec8be707b62fa406b863d0896007c01382e481cf1a4c352872301b30cb403940ad8f0e5bda04ec0ad0bd9022e1fa831e80b70bac8d980728013016c0208009263d01c632c80e700e101ce5d8846900e5021e29287a681074df4002972880e72ed4039801f15e501ce5dd853501062efc0398bbb03aa003c9b38183021e2ebca2a9467004e0a5c5048a070fea03b2039cbbb03aa003c29a9367119e21ac0458073175e03645d78083177e2eec29a818326ee021c00e8ed3013903667f781fc80e7020c039408b81062efc013808b18f9020e0ef8bbb001e14d405d84e50116020c2f286a10f0102ee2f1863b16ed022e5dd818301ed020e5dd81d5001e14d49b380d91326263c27288c911ea4b1446188b31126043c0898781176203d4045863311ca4b8c977808303aa0d246ba935b294a3cc4aaf80bb0a11022e045800e81eb2eec00787b90c7203d433241138a6a1a5c378866316ee18e48c940f58c160d2404140d9977613945d78db5177502ee304872b0e5e464a045c4590695)))) (q (q (ReplayFast.packedGroup 6 0x160c16e400b82be056c04a800300e60ba4171800b22be445489b91610042097c05291048043000c822915d04c24294036803321fe006609a80a8801701cc0058019065a59fa00cc00b05d2006c00f8003065a02ac56981a2801711a400580a9002f007c0ab825f01420ba41718317065a05444b08127015602f422c81a909e20b94058400b88d20984054806d045e09c400584d5004e0062005c00305d208b4196801f01562a5c0d140078006017c015802521f9000e04a80030062002c02d8005019a02f401182490042298402781b527c6001c16284d5009610ec8a481f9044e20540159089266e01aa003c0ab0006016c039805d00c6525400383cf0dbe12d2005c249004600c405e80cf019a00d421d802700060084530832d09fa02a403987ed14c6002c213870502ae00f400b8410806b00d401880cd017a097c0118249004229840548049009a109c4ff84d50096089c01c802a809b008c018825f017a033401a824914c202a40248327062e033c0108469009a33ec0af8410809b003c00681472cc621944228861229202ac05082490006359c05882e52796046c02680ee809306d4001802100e60cbc531842702be055c208845900a60c2400b4035887600c60118249000600c4130805b000a018402e804f003e04bc23480a90092034c22c822d2ce62a5c01a4061802a008c1e283c700620126001805b000a098401080a904c624f4116827104e608bc11881b527c602740248323024e13541f0831e8093000c9e0801f00e6072c05f804900be04a48b8404f89fa03ca01ac00d05ca027c0c09455017100c601a832d006a09840368023025e02a4138822f036a00c408684d4806300d4010803104c202a411683271f92092401182c52d4e0c5c234812d2292003400787bb01560e2c0108147019621944308845009a00ac8449087010e018408a4031804600d4130806d015208b4138822f025a0ba41e38d3f04920084168812709aa055c2f7804b0062089c015807b152d013639b838b0156089c03a804d009e075c180808f178605a457a40539d86038c1f6403580e6008c12480030042298401a86e909fa4f8400a8053082233ec09d82cd012d00d6124802314c201cc054800d006a014c130893d045a025c00f81c680a7000c010842713fe328c113805307ee39e201ac0230152000c1e28261127a08c416a40238006008c01a805b000a24cc8a482490006016c499805d019a02f412f812709aa012c03386b10d7202a40a68dad18f601c406340678492008411381370131017602e80728073000c01090572112413c052908a806b008c01a824904be0c5c0078327001a02a40dc86fd10d21fdc03b8e2f00e100d60118317019e09240078035004e1fb4006839f10d21fdc57d8c0700ee519c22d8c00806b01cc18b81b9019e2bec0e88ed7001e097c05082490006008400680a906da03a461c802b00be21a45fc85ad00e2359c1138067009a013c053809b17b1008e0118039049200840018f291f920b1402d8005229207fc40c887710224b34130812d0102009c0548263127a08b454b802b00be00d47ce9178810304b40018f29049202a409b822d19ea19a201cc023049201cc01c805d94c2017201cc023000624cc02d402384c2008c1968249058a01b41108ed7015208b4006800f004207a44d480ab003e33d45ec8afb0056017c58787350e62030c2d685e30e5a464c8c240238492000c03980230072109c04040398146009c603802304c20084054893d045a54dc01c40a3804601cc13080211dae02a449e822d003e29dc01cc039005502065308a6280470054039808104c2092400180a9127a08c416a85a50b7e1cdc01185208103000c010893300fd01de007800d03722fe405a808080d710c421e907f1dea4212030c6090ea2208202ec05d059a353202ec003236a0b4c8d54049804200ac1698098800f000c00382d3059246e201ec073000600f402f8125059a092453091c8807b0494124803c807301cc001803900be0b3486191c9091e475201cc0211f9200f401c8a2a807b1b1c53080730006025c166916e807304d45ca402380060b6401140038072073c0014039807210ec0014039812a0b8c00680a900060a540108049022e00e400d801f03ca09843ae822d037a4f8c099403985ce000c024800d0152092469f82950042098449e82d101ba08b411780ff002a007c02580ab00d6089c01596d1013100d6015820900bd000e087800300e600d40028039007a01845308138807b000c01a8005007a007c08b807d0206025201cc003006a02a402e8077092200e443d82851d7d01de00180a9006a017419591af000a1c6c013801f0fda0cdc010802b13fe04f202ec09500e6001401080c901e6020c9b8825329d609ea023c00500ee3b5a001c2e3006a00140548021008e01740599371014602bc13e89ff1da608b4153800304c1028e00280f300ef020c12994eb04f9017601a801f025e02a40108961052a161c52f818b09ba009c08384fb09ee101404a80a304ee09cc32c96411465011e01a801f052a008415580470166067c006805d040601ac0148a9705ca03f2035d58b161a042c26c80a280bb003401380f30265011e00f829509ba062c013805d014500d6087809500d6011c8a4802101ea007c06d832f235e1ba401387ed0056) (q (ReplayFast.packedGroup 5 0x72052c0f10151028e1628310814302a4162819a813f02a412e8072813b56640394003800620aa04dc2c504890266162883c812f0b1409140939ace02a2048c0031cc1023e162950081170b144de4087815236b40394081961a01ca03dc07312c202a203cc1c300e501de162838480eb0b145384071921a02a2037c273015101ae13c80a880d3049c039406780064472031c003224d018611780a880bf04bc039405d8006446a02bc00322450156001912a80a7000c880404d800643f2025c0032259012611680a88087083c05440418006448201ec003226900ee00191308067000c887402d800644fa012c003226d0066001913c8017000c17d4007800e102c00f84f900160034054805900e6258400c914902a6056402b812f024e04ac26a804b004a0e6c01680a100660de408e8a96806725cc14d96b515da14d40d5402d815204ac205893d01150096001802b2b260bea00cc3ff000f002c02c80730682001a009c0930061001e005805900e602a400c8001003e4dc4208802505ce248c003825f0862004c54b86b32ce61bb401685dd1b59004e001809100d244da003c0a904c624f40098006804b000c000810101550066201800300de10ec009c003001601640398001024e04bc9b880a912c2007c49e82610212004c11780ab152e135418f810107c20c8a005c019000602a4131800100760924895800b223a097c5239101043e10c489040198876002e0018001225202a401d8099127a427c87d80330031000600f802500160b1418b800100820c5c012800b000200f4162806301520cbc5139685193a046472992a501ae3e32000c003001e0b14031831700362a34603805f00860cac3e3845b001a03ac074886510c2210417080e700020342021c003058a2a3418b868d05c22104006886501d10106013800d151a000c07488651082301c53589770d4a0b8201ec10f028500960ad801f004a002c01cc2c500c500960548039004a002c162803d004e098c003843d033500f600180a904c60254006802500160c5c00380350036051c0658865108200f434982df052a0d3c0e3403d862e002c0128035003600e400682c50a4a586c4938ac70e7e041201cc0a904c60034012800b058a001c1b7836d0072007401380152ac60394060822b0336104403c8b6b0142010a01cc09501520b1401a801b0ee25244b388693107a00e40208fe8800f000c17d802b006e001a009c095015208b41a98795002500e60018317001a051c065886510820b14a48949d107a0a540e582da806b0b143f64031800644f4881821f22650096054827501ae002c011c2c500a9008601b88eb0eaa) (ReplayFast.packedGroup 4 0xc7c0218aec800703e403d8007000a017c001806100da03dc0da810c8007004402d800700be005c00f81071a7e000c04e800b010e1e6c040400b84c2001c0088107049200a41858043152e019401580130015000e57689630005005e00380111a7e092401f8067148e001402e80550096016c3ab802125e2018c2c1860b024201042548f7700ad0046003840d003e001c1248017006a008c008825f017a03e40498045084e17dc2f98d3f02ae026c03b807f14c62b5c0358037003a0b0c14880308023008c01a8007084e005c098871b0dd2003418b8d3f04c20d34050807d00de00ac00c802d0016013407492b10066009414382c327a212bc0f5805110d219e401e872910de217c48283af010a1d5400880890a15008e01a8007002e17cc06b8b31004500d606c8017800e003421383171a7e178405780170072055c540804f006a097c02280930136025c9cc8099000605b423480ad01f500d6003801702ae2a0407c804f05da00e469f842704c201f403f8a631c7202640b68035005a01349e8886f259a0fdc106803a809f035c2e98b31008a01da00bc017009d004e01b8012809f001c0a8815700d2017c03d835507ee0c7a00bc0d708d2005a003c0070002013a00bc0a9002e01ca023c047015100260048072814f04dc039401d858a))) (q (ReplayFast.packedGroup 3 0x13ec13f823713ea00bcb8680a48017001c013805f003e000400580030399002e0f284fb0f8e08dc934802f0f220292003c01f0002000c00680a700ba2bec5fd8375180e006c66a8c008003056c00080031dae0cac00f8079001a0e2c3748005018a0a8469f831713fe009c26d808f00fe298c1d48037001e32cc603839f0f76006401680330e9e1a6c35288610c463e2c0f783bd10de3bac46886d10119000e003840d00060044003800500b6041c69f8249001a016408f805500ba019c03a836f148e0124978860d00a5000e0088007000a016c02f8069002e041c69f807b00060fec076815902a609341aa809101ee) (q (ReplayFast.packedGroup 2 0x260038003016d001e00180050002007c045800d00ba0db457d40058002000c034805f000e002c0ae879f0012001419089f501be0352005c00b000a000c0038027180e005402f806900020314007801101da0f4404880e080230004005800500be001c02d800326e2011c6d2809f017a02ea007c00503ca) (ReplayFast.packedGroup 0 0x12a00040018005000e00243e384fb04fe020c0518071088d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35629 : (runProg 6 (evenMask 217) (s35629,get4 s35629 0) p35629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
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
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h74 h76 h82 h84 h88 h94 h96 h102 h104 h106 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35629 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R Z6683 u118 118),(R u1 Z3 1)⟩,⟨Z917,Z4401,Z7666,Z917⟩,⟨(R u104 Z1856 104),(R (R (R Z5273 u20 20) u36 36) u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2697 u84 84),(R Z6036 u82 82),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z194,Z3647,Z6842,Z194⟩,⟨(R u88 Z1211 88),Z4694,(R Z7817 u118 118),(R u88 Z1211 88)⟩,⟨Z2086,(R Z5447 u106 106),Z2086,Z2086⟩,⟨(R u113 Z2940 113),(R Z6214 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3845,(R Z7190 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1366,(R (R Z5067 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2295,(R Z5662 u96 96),Z2295,Z2295⟩,⟨Z3099,Z6418,Z3099,Z3099⟩⟩,⟨⟨Z669,Z4180,(R Z7349 u94 94),Z669⟩,⟨Z1522,Z5189,Z1522,Z1522⟩,⟨(R u49 Z2515 49),(R Z5844 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),Z6552,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3505,(R Z6703 u118 118),(R u65 Z24 65)⟩,⟨Z1023,Z4482,(R Z7693 u94 94),Z1023⟩,⟨Z1897,(R (R Z5300 u20 20) u84 84),Z1897,Z1897⟩,⟨(R Z2750 u118 118),Z6064,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z247,Z3703,(R (R Z6906 u82 82) u94 94),Z247⟩,⟨Z1254,(R Z4757 u96 96),(R Z7852 u118 118),Z1254⟩,⟨Z2138,Z5531,Z2138,Z2138⟩,⟨Z2979,Z6242,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R Z7230 u82 82),(R u65 Z450 65)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5103,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2345,(R Z5728 u96 96),Z2345,Z2345⟩,⟨Z3120,Z6460,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4210 u20 20) u84 84) u96 96),Z7449,(R u15 Z726 15)⟩,⟨Z1629,(R (R (R Z5211 u20 20) u84 84) u96 96),Z1629,Z1629⟩,⟨(R u113 Z2537 113),Z5915,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3260 127),Z6580,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3566,(R (R Z6753 u82 82) u94 94),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1071,(R Z4550 u96 96),(R Z7729 u94 94),Z1071⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5329 u96 96),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z2820 63),Z6090,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z285,Z3756,Z6961,Z285⟩,⟨Z1286,(R Z4788 u96 96),Z1286,Z1286⟩,⟨Z2204,(R Z5567 u106 106),Z2204,Z2204⟩,⟨(R Z3014 u106 106),Z6275,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4002,(R Z7251 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1470,Z5132,Z1470,Z1470⟩,⟨Z2378,(R (R Z5769 u36 36) u106 106),Z2378,Z2378⟩,⟨(R u127 Z3162 127),(R Z6494 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4248 u20 20) u84 84),(R Z7587 u94 94),(R u79 Z749 79)⟩,⟨(R Z1736 u36 36),(R (R Z5234 u20 20) u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2593 u82 82) u118 118),Z5982,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨(R u127 Z3292 127),Z6612,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z6821,(R u65 Z127 65)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z4651 u106 106),(R Z7761 u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u104 Z2061 104),(R Z5372 u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2870,(R Z6188 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z341 79),Z3799,Z6995,(R u79 Z341 79)⟩,⟨(R Z1314 u10 10),(R Z4883 u106 106),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2245,(R Z5604 u96 96),Z2245,Z2245⟩,⟨(R u127 Z3057 127),Z6328,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4128,(R Z7286 u82 82),(R u76 Z609 76)⟩,⟨Z1506,(R Z5155 u36 36),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5822 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3201,(R Z6524 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z788 79),Z4320,(R Z7638 u94 94),(R u79 Z788 79)⟩,⟨Z1801,(R (R Z5255 u20 20) u84 84),Z1801,Z1801⟩,⟨Z2647,Z6008,Z2647,Z2647⟩,⟨Z3351,Z6659,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3463,Z6688,(R u1 Z7 1)⟩,⟨(R Z940 u20 20),Z4419,Z7677,(R Z940 u20 20)⟩,⟨(R u104 Z1861 104),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2705 49),Z6042,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3663,(R Z6846 u118 118),(R u1 Z201 1)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),Z4710,Z7836,(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2102,Z5509,Z2102,Z2102⟩,⟨(R u113 Z2952 113),(R Z6219 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3854,(R Z7199 u82 82),(R u1 Z420 1)⟩,⟨Z1376,(R (R Z5071 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2318,Z5683,Z2318,Z2318⟩,⟨Z3106,Z6434,Z3106,Z3106⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4192 u20 20) u84 84),Z7357,(R Z692 u10 10)⟩,⟨Z1553,(R (R Z5195 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2525 113),(R Z5849 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),Z6559,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,(R Z6710 u118 118),(R u65 Z28 65)⟩,⟨Z1046,Z4494,(R Z7702 u94 94),Z1046⟩,⟨(R u102 Z1906 102),(R (R Z5305 u20 20) u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2768,Z6070,Z2768,Z2768⟩⟩,⟨⟨(R Z269 u38 38),Z3719,(R Z6914 u82 82),(R Z269 u38 38)⟩,⟨Z1260,Z4767,Z1260,Z1260⟩,⟨Z2144,(R Z5537 u96 96),Z2144,Z2144⟩,⟨Z2987,(R Z6250 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u74 Z491 74),Z3885,(R Z7235 u82 82),(R u74 Z491 74)⟩,⟨Z1424,Z5109,Z1424,Z1424⟩,⟨Z2351,(R (R Z5737 u96 96) u106 106),Z2351,Z2351⟩,⟨Z3124,Z6474,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4215 u20 20) u36 36) u84 84),(R Z7567 u94 94),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5221 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z5954,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,Z6587,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3578,(R Z6763 u82 82),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1076,(R Z4572 u36 36),Z7737,Z1076⟩,⟨(R Z2001 u40 40),(R Z5341 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),(R Z6095 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z290,Z3761,Z6972,Z290⟩,⟨Z1290,Z4825,Z1290,Z1290⟩,⟨Z2218,Z5573,Z2218,Z2218⟩,⟨Z3018,Z6282,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),Z4020,(R (R Z7255 u82 82) u118 118),(R u79 Z555 79)⟩,⟨Z1492,(R (R Z5138 u36 36) u96 96),Z1492,Z1492⟩,⟨(R u102 Z2388 102),(R (R Z5773 u36 36) u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3166 127),(R Z6500 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4252 u20 20) u84 84),Z7594,(R u79 Z753 79)⟩,⟨(R Z1762 u106 106),(R (R (R Z5240 u20 20) u84 84) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2609 49),(R Z5987 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R Z3316 u96 96),Z6618,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z139,Z3618,Z6826,Z139⟩,⟨(R Z1151 u24 24),(R Z4656 u106 106),(R Z7766 u118 118),(R Z1151 u24 24)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5378 u36 36),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6194 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3813,Z7022,Z349⟩,⟨(R u74 Z1330 74),(R Z4888 u106 106),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5628,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3071,(R Z6342 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),(R Z4152 u36 36),(R Z7291 u82 82),(R u15 Z621 15)⟩,⟨Z1510,Z5168,Z1510,Z1510⟩,⟨(R Z2476 u40 40),Z5827,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3224 u118 118),(R Z6532 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4348,(R Z7642 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1814,(R (R (R Z5260 u20 20) u84 84) u96 96),Z1814,Z1814⟩,⟨(R Z2669 u20 20),Z6014,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3359,(R Z6666 u118 118),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R Z6694 u118 118),(R u1 Z12 1)⟩,⟨Z961,(R Z4444 u106 106),Z7681,Z961⟩,⟨Z1868,(R (R Z5291 u20 20) u84 84),Z1868,Z1868⟩,⟨(R u49 Z2717 49),Z6054,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3670,Z6870,(R u65 Z226 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4720,(R Z7842 u118 118),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2108,Z5520,Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z6224 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R Z7217 u82 82),(R u1 Z426 1)⟩,⟨Z1390,Z5076,Z1390,Z1390⟩,⟨Z2328,Z5704,Z2328,Z2328⟩,⟨Z3111,(R Z6444 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4198 u20 20) u84 84),Z7424,(R Z696 u10 10)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5201 u20 20) u84 84) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z5859,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3252 127),(R Z6564 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,Z6719,(R u65 Z34 65)⟩,⟨Z1053,Z4502,(R Z7720 u94 94),Z1053⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5310 u20 20) u84 84),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2777 u38 38),Z6079,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),Z3729,(R Z6930 u118 118),(R Z273 u38 38)⟩,⟨Z1267,(R (R Z4772 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2153,(R (R Z5544 u36 36) u106 106),Z2153,Z2153⟩,⟨Z2995,Z6256,Z2995,Z2995⟩⟩,⟨⟨(R u74 Z502 74),(R Z3946 u106 106),(R (R Z7239 u82 82) u94 94),(R u74 Z502 74)⟩,⟨Z1447,Z5114,Z1447,Z1447⟩,⟨Z2358,(R Z5748 u96 96),Z2358,Z2358⟩,⟨(R u63 Z3137 63),Z6480,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4228 u20 20) u84 84) u106 106),Z7574,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5225 u20 20) u36 36) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z5963 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),(R Z6594 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,Z6789,(R u1 Z91 1)⟩,⟨Z1084,(R Z4588 u36 36),Z7744,Z1084⟩,⟨(R u104 Z2009 104),Z5358,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2846 127),(R Z6171 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z294,Z3765,(R Z6980 u118 118),Z294⟩,⟨Z1297,(R (R Z4852 u96 96) u106 106),Z1297,Z1297⟩,⟨Z2235,Z5580,Z2235,Z2235⟩,⟨(R u63 Z3035 63),Z6290,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4032,(R Z7264 u82 82),(R u76 (R u74 Z594 74) 76)⟩,⟨(R Z1496 u94 94),(R Z5144 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2397 u106 106),(R Z5781 u36 36),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3186,(R Z6512 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z760 15),Z4268,Z7626,(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),(R (R Z5244 u20 20) u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2623 113),Z5992,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3320,(R Z6623 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3633,(R Z6831 u94 94),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 Z1158 88),(R Z4665 u106 106),Z7783,(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5399 u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6199 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3826,(R Z7029 u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1344,(R (R Z5058 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u76 Z2275 76),Z5648,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3086,(R Z6406 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z646 79),(R Z4163 u106 106),(R Z7332 u94 94),(R u79 Z646 79)⟩,⟨Z1514,(R Z5174 u106 106),Z1514,Z1514⟩,⟨(R u104 Z2491 104),Z5833,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R (R Z3228 u94 94) u118 118),Z6538,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4372,Z7647,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1846,(R (R (R Z5264 u20 20) u84 84) u96 96),Z1846,Z1846⟩,⟨Z2678,Z6019,Z2678,Z2678⟩,⟨Z3380,Z6672,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z6698,(R u65 Z20 65)⟩,⟨(R Z965 u84 84),Z4460,(R Z7687 u118 118),(R Z965 u84 84)⟩,⟨(R Z1892 u38 38),(R (R (R Z5296 u20 20) u84 84) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6059 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3688,Z6880,(R u65 Z237 65)⟩,⟨Z1238,Z4732,(R Z7846 u118 118),Z1238⟩,⟨(R Z2133 u106 106),Z5526,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2971,(R Z6230 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3875,(R Z7226 u82 82),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1395,Z5084,Z1395,Z1395⟩,⟨Z2341,(R (R Z5715 u36 36) u96 96),Z2341,Z2341⟩,⟨Z3115,Z6454,Z3115,Z3115⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4204 u20 20) u84 84),(R Z7440 u94 94),(R u74 Z708 74)⟩,⟨Z1618,(R (R Z5205 u20 20) u84 84),Z1618,Z1618⟩,⟨(R u113 Z2533 113),Z5871,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),Z6570,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R Z6729 u118 118),(R u1 Z41 1)⟩,⟨Z1063,(R (R Z4527 u96 96) u106 106),(R (R Z7725 u94 94) u118 118),Z1063⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5314,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2808 63),Z6084,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z281,Z3741,Z6942,Z281⟩,⟨Z1280,(R (R Z4780 u20 20) u84 84),Z1280,Z1280⟩,⟨Z2191,(R Z5550 u36 36),Z2191,Z2191⟩,⟨Z3006,Z6264,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z525 15),Z3980,(R (R Z7244 u82 82) u94 94),(R u15 Z525 15)⟩,⟨Z1456,Z5125,Z1456,Z1456⟩,⟨Z2367,(R Z5762 u36 36),Z2367,Z2367⟩,⟨(R u127 Z3151 127),(R Z6487 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4236 u20 20) u84 84),(R Z7583 u94 94),(R u79 Z745 79)⟩,⟨Z1712,(R (R Z5230 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z5968,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),Z6607,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z6814,(R u65 Z116 65)⟩,⟨Z1094,Z4634,(R Z7757 u118 118),Z1094⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z5366 u96 96) u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z2852 127),(R Z6176 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R Z6988 u94 94),(R u15 Z320 15)⟩,⟨Z1306,(R Z4864 u36 36),Z1306,Z1306⟩,⟨Z2240,Z5596,Z2240,Z2240⟩,⟨(R u127 Z3049 127),Z6311,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),(R (R Z4122 u20 20) u84 84),(R Z7282 u82 82),(R u76 (R u74 Z604 74) 76)⟩,⟨Z1502,(R (R Z5150 u36 36) u106 106),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5817 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3196,(R Z6518 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z767 15),Z4292,(R Z7633 u94 94),(R u15 Z767 15)⟩,⟨Z1791,(R (R (R Z5248 u20 20) u36 36) u84 84),Z1791,Z1791⟩,⟨(R u113 Z2634 113),Z5999,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,Z6628,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3641,(R Z6836 u94 94),(R u76 Z176 76)⟩,⟨(R u88 Z1165 88),Z4678,(R Z7796 u118 118),(R u88 Z1165 88)⟩,⟨(R u104 Z2076 104),Z5411,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2921 49),(R Z6204 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3831,Z7035,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1355,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1355,Z1355⟩,⟨(R u76 Z2286 76),(R Z5657 u96 96),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3091,Z6412,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z657 79),Z4172,(R Z7343 u94 94),(R u79 Z657 79)⟩,⟨Z1518,Z5183,Z1518,Z1518⟩,⟨(R u49 Z2509 49),(R Z5840 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3234 63),Z6547,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z886 u20 20),(R Z4393 u106 106),Z7651,(R Z886 u20 20)⟩,⟨(R u104 Z1851 104),(R (R (R Z5269 u20 20) u36 36) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2690,Z6026,Z2690,Z2690⟩,⟨Z3399,Z6678,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z6684 u118 118),(R u1 Z4 1)⟩,⟨Z934,Z4404,Z7673,Z934⟩,⟨(R u104 Z1857 104),(R (R (R Z5274 u20 20) u36 36) u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2698 u84 84),Z6038,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,Z6843,(R u1 Z195 1)⟩,⟨(R u88 Z1212 88),Z4696,Z7833,(R u88 Z1212 88)⟩,⟨Z2087,Z5453,Z2087,Z2087⟩,⟨(R u113 Z2943 113),(R Z6215 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3847,(R (R Z7191 u82 82) u94 94),(R u88 Z396 88)⟩,⟨Z1369,(R (R Z5068 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2300,(R (R Z5665 u36 36) u106 106),Z2300,Z2300⟩,⟨Z3100,Z6428,Z3100,Z3100⟩⟩,⟨⟨Z671,Z4186,(R Z7350 u94 94),Z671⟩,⟨Z1524,Z5191,Z1524,Z1524⟩,⟨(R u49 Z2518 49),(R Z5845 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3242 63),Z6555,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3506,(R Z6704 u118 118),(R u65 Z25 65)⟩,⟨Z1025,(R Z4486 u106 106),(R Z7694 u94 94),Z1025⟩,⟨(R u102 Z1899 102),(R (R Z5301 u20 20) u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2755,Z6066,Z2755,Z2755⟩⟩,⟨⟨Z258,Z3708,(R Z6907 u82 82),Z258⟩,⟨Z1256,(R Z4761 u106 106),Z1256,Z1256⟩,⟨Z2139,(R (R Z5532 u36 36) u96 96),Z2139,Z2139⟩,⟨Z2981,Z6244,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R Z7232 u82 82),(R u65 Z452 65)⟩,⟨(R Z1416 u20 20),(R Z5104 u96 96),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2347,(R Z5731 u96 96),Z2347,Z2347⟩,⟨Z3121,Z6464,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4211 u20 20) u84 84) u96 96),Z7479,(R u15 Z727 15)⟩,⟨(R Z1630 u24 24),(R (R Z5214 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),Z5918,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3261 127),Z6583,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z6754 u82 82),(R u65 Z65 65)⟩,⟨Z1072,(R Z4560 u36 36),(R (R Z7730 u94 94) u118 118),Z1072⟩,⟨Z1977,(R Z5333 u106 106),Z1977,Z1977⟩,⟨(R u63 Z2823 63),Z6091,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z287,Z3758,Z6968,Z287⟩,⟨Z1287,(R Z4815 u96 96),Z1287,Z1287⟩,⟨Z2210,(R Z5568 u106 106),Z2210,Z2210⟩,⟨(R Z3015 u106 106),Z6276,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4004,(R Z7252 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1471,Z5134,Z1471,Z1471⟩,⟨(R u102 Z2382 102),(R (R Z5770 u36 36) u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3163 127),(R Z6495 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4249 u20 20) u84 84),Z7588,(R u79 Z750 79)⟩,⟨(R Z1737 u38 38),(R (R Z5235 u20 20) u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,Z5983,Z2594,Z2594⟩,⟨(R u127 Z3293 127),Z6614,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z6823,(R u65 Z128 65)⟩,⟨Z1129,(R Z4652 u106 106),Z7762,Z1129⟩,⟨(R u104 Z2062 104),(R Z5374 u36 36),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6190 u82 82) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3800,Z6996,(R u79 Z343 79)⟩,⟨(R u74 Z1317 74),(R Z4884 u106 106),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2248,(R Z5606 u96 96),Z2248,Z2248⟩,⟨(R u127 Z3061 127),Z6330,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4140,(R (R Z7288 u82 82) u118 118),(R u76 Z611 76)⟩,⟨Z1507,(R Z5156 u36 36),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5823,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3203,(R (R Z6526 u94 94) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4332 u36 36),(R Z7639 u94 94),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1809,(R (R Z5256 u20 20) u84 84),Z1809,Z1809⟩,⟨Z2652,Z6010,Z2652,Z2652⟩,⟨Z3352,Z6660,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3464,Z6690,(R u1 Z8 1)⟩,⟨(R Z941 u20 20),Z4420,Z7678,(R Z941 u20 20)⟩,⟨(R u104 Z1862 104),(R (R Z5288 u20 20) u84 84),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2706 49),Z6050,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3665,Z6847,(R u1 Z213 1)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),Z4712,Z7837,(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2104,(R Z5510 u96 96),Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R Z6220 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3860,(R (R Z7200 u82 82) u118 118),(R u1 Z421 1)⟩,⟨Z1382,(R (R Z5072 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2319,(R Z5688 u106 106),Z2319,Z2319⟩,⟨Z3108,Z6435,Z3108,Z3108⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z4194 u20 20) u84 84),Z7361,(R Z693 u10 10)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5196 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R Z5852 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),Z6560,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R Z6711 u118 118),(R u65 Z29 65)⟩,⟨Z1048,Z4496,(R Z7709 u94 94),Z1048⟩,⟨Z1923,(R (R Z5307 u20 20) u84 84),Z1923,Z1923⟩,⟨(R Z2774 u38 38),Z6071,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),Z3722,(R (R Z6915 u82 82) u118 118),(R Z270 u38 38)⟩,⟨Z1262,(R (R Z4768 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2147,(R Z5538 u96 96),Z2147,Z2147⟩,⟨Z2989,(R Z6252 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z3886,(R (R Z7236 u82 82) u118 118),(R u76 (R u74 Z496 74) 76)⟩,⟨(R u76 Z1430 76),Z5110,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2352,(R Z5743 u96 96),Z2352,Z2352⟩,⟨(R u63 Z3127 63),Z6475,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4216 u20 20) u36 36) u84 84),Z7568,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5222 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z5955,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),Z6588,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z88,Z3585,(R Z6768 u94 94),Z88⟩,⟨Z1081,(R Z4576 u36 36),(R Z7739 u118 118),Z1081⟩,⟨(R Z2002 u40 40),(R Z5342 u36 36),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),Z6098,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3762,Z6976,(R u102 Z291 102)⟩,⟨Z1292,(R Z4838 u96 96),Z1292,Z1292⟩,⟨Z2224,Z5574,Z2224,Z2224⟩,⟨(R u63 Z3024 63),Z6283,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4022 u106 106),(R Z7256 u82 82),(R u79 Z556 79)⟩,⟨Z1493,(R Z5140 u96 96),Z1493,Z1493⟩,⟨(R u102 Z2389 102),(R Z5774 u36 36),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3175,(R Z6502 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z754 79),Z4259,Z7596,(R u79 Z754 79)⟩,⟨Z1765,(R (R Z5241 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R Z5988 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3317,Z6619,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R Z6827 u118 118),Z141⟩,⟨(R Z1153 u24 24),(R Z4658 u106 106),Z7767,(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5380 u36 36),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u88 Z2892 88),(R Z6195 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z353,Z3816,Z7024,Z353⟩,⟨(R (R Z1336 u82 82) u94 94),Z4894,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5632 u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3079,(R Z6344 u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z622 15),Z4158,(R (R Z7292 u82 82) u118 118),(R u15 Z622 15)⟩,⟨Z1511,Z5171,Z1511,Z1511⟩,⟨Z2477,Z5828,Z2477,Z2477⟩,⟨(R (R Z3225 u94 94) u118 118),Z6534,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4352,Z7643,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),Z1815,Z1815⟩,⟨(R (R Z2670 u20 20) u36 36),Z6015,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3372,(R Z6667 u118 118),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R Z6695 u118 118),(R u1 Z16 1)⟩,⟨Z962,Z4448,Z7682,Z962⟩,⟨Z1871,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1871,Z1871⟩,⟨(R u49 Z2718 49),Z6055,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,Z6871,(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),Z4724,Z7843,(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2109,(R Z5521 u96 96),Z2109,Z2109⟩,⟨Z2965,(R (R Z6226 u82 82) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3868,(R Z7221 u82 82),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1392,(R Z5077 u96 96),Z1392,Z1392⟩,⟨Z2331,Z5706,Z2331,Z2331⟩,⟨Z3112,Z6448,Z3112,Z3112⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z4199 u20 20) u84 84),Z7429,(R Z697 u10 10)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5202 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z5864,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),Z6566,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3543,(R Z6720 u94 94),(R u1 Z36 1)⟩,⟨Z1057,Z4510,(R Z7722 u94 94),Z1057⟩,⟨(R u102 Z1955 102),(R (R Z5311 u20 20) u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2778 u38 38),Z6080,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z275,Z3733,Z6934,Z275⟩,⟨Z1268,(R (R (R Z4773 u20 20) u84 84) u96 96),Z1268,Z1268⟩,⟨(R Z2159 u10 10),(R Z5545 u36 36),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2998,Z6260,Z2998,Z2998⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z3954,(R (R Z7240 u82 82) u94 94),(R (R u74 Z510 74) u106 106)⟩,⟨Z1452,Z5115,Z1452,Z1452⟩,⟨Z2360,(R Z5749 u96 96),Z2360,Z2360⟩,⟨(R u63 Z3138 63),Z6482,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4230 u20 20) u84 84),Z7577,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5227 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R Z5964 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),(R Z6595 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,Z6806,(R u1 Z92 1)⟩,⟨Z1085,(R Z4624 u106 106),Z7754,Z1085⟩,⟨(R u104 Z2010 104),Z5359,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2847 127),(R Z6172 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3767,Z6981,Z300⟩,⟨Z1299,(R Z4855 u96 96),Z1299,Z1299⟩,⟨Z2236,Z5583,Z2236,Z2236⟩,⟨(R u63 Z3036 63),Z6292,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4034,(R Z7267 u82 82),(R u76 (R u74 Z595 74) 76)⟩,⟨(R Z1497 u94 94),(R Z5145 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,(R Z5784 u36 36),Z2401,Z2401⟩,⟨Z3190,(R Z6514 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z761 15),(R Z4270 u96 96),Z7629,(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),(R (R Z5245 u20 20) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2624 113),Z5995,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3322,(R Z6624 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3635,(R Z6833 u94 94),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u88 Z1159 88),(R Z4668 u106 106),Z7786,(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5402 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6200 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3827,Z7030,(R (R Z378 u24 24) u40 40)⟩,⟨Z1345,(R (R Z5059 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2276,(R (R Z5653 u36 36) u96 96),Z2276,Z2276⟩,⟨Z3087,(R Z6408 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z647 79),(R Z4164 u106 106),Z7333,(R u79 Z647 79)⟩,⟨Z1515,(R Z5176 u106 106),Z1515,Z1515⟩,⟨(R u104 Z2497 104),Z5834,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R (R Z3229 u94 94) u118 118),Z6539,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4376,Z7648,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1848,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1848,Z1848⟩,⟨Z2681,(R Z6022 u118 118),Z2681,Z2681⟩,⟨Z3392,Z6674,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z6699,(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z4468,(R Z7688 u94 94),(R Z966 u84 84)⟩,⟨(R Z1893 u38 38),(R (R (R Z5297 u20 20) u84 84) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6060 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3697,(R Z6902 u82 82),(R u65 Z238 65)⟩,⟨Z1239,(R (R Z4751 u20 20) u84 84),(R Z7848 u118 118),Z1239⟩,⟨(R Z2134 u106 106),Z5527,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2972,(R Z6231 u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R (R Z7227 u82 82) u94 94),(R u65 Z446 65)⟩,⟨Z1398,Z5087,Z1398,Z1398⟩,⟨Z2342,(R (R Z5716 u36 36) u96 96),Z2342,Z2342⟩,⟨Z3117,Z6455,Z3117,Z3117⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4206 u20 20) u84 84),(R Z7441 u94 94),(R u74 Z710 74)⟩,⟨Z1619,(R (R Z5206 u20 20) u84 84),Z1619,Z1619⟩,⟨(R u113 Z2534 113),(R Z5886 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z6571,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R Z6749 u82 82),(R u1 Z42 1)⟩,⟨Z1064,(R Z4538 u96 96),(R Z7726 u94 94),Z1064⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5316 u96 96),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2811 63),Z6086,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3742,(R Z6944 u118 118),(R u102 Z282 102)⟩,⟨Z1282,(R (R Z4781 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2192,Z5560,Z2192,Z2192⟩,⟨Z3009,Z6270,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z3984 u20 20) u84 84),(R (R Z7245 u82 82) u94 94),(R u15 Z531 15)⟩,⟨Z1464,(R Z5127 u96 96),Z1464,Z1464⟩,⟨(R Z2369 u38 38),(R Z5763 u36 36),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3152 127),(R Z6488 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4238 u20 20) u84 84),(R Z7584 u94 94),(R u79 Z746 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5231 u20 20) u84 84),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2569 113),Z5970,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3273 63),Z6608,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3598,Z6817,(R u65 Z117 65)⟩,⟨Z1095,Z4636,Z7758,Z1095⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5367 u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2855,(R Z6182 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R Z6989 u94 94),(R u79 Z328 79)⟩,⟨Z1310,(R Z4867 u36 36),Z1310,Z1310⟩,⟨Z2241,Z5597,Z2241,Z2241⟩,⟨(R u127 Z3050 127),Z6312,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R Z4123 u20 20) u84 84),(R Z7283 u82 82),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1503,(R Z5151 u36 36),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5818 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3197,(R Z6519 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z768 15),Z4296,(R Z7634 u94 94),(R u15 Z768 15)⟩,⟨Z1796,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2635 113),Z6000,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,Z6654,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3642,(R (R Z6837 u94 94) u118 118),(R u76 Z182 76)⟩,⟨Z1167,Z4680,Z7807,Z1167⟩,⟨(R u104 Z2081 104),Z5414,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u49 Z2927 49),(R Z6210 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3832,(R Z7176 u82 82),(R u88 Z391 88)⟩,⟨Z1356,(R (R (R Z5063 u20 20) u36 36) u84 84),Z1356,Z1356⟩,⟨(R u76 Z2287 76),(R Z5658 u96 96),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3092,Z6414,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z658 79),Z4174,(R Z7345 u94 94),(R u79 Z658 79)⟩,⟨Z1519,Z5186,Z1519,Z1519⟩,⟨(R u49 Z2510 49),(R Z5841 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),Z6548,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z887 u20 20),(R Z4395 u106 106),Z7655,(R Z887 u20 20)⟩,⟨Z1852,(R (R (R (R Z5270 u20 20) u36 36) u84 84) u106 106),Z1852,Z1852⟩,⟨Z2694,Z6028,Z2694,Z2694⟩,⟨Z3451,Z6679,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,Z6685,(R u1 Z5 1)⟩,⟨Z935,Z4408,Z7674,Z935⟩,⟨Z1858,(R (R (R Z5275 u20 20) u36 36) u84 84),Z1858,Z1858⟩,⟨(R Z2699 u84 84),Z6039,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u1 Z199 1),Z3651,Z6844,(R u1 Z199 1)⟩,⟨(R u88 Z1218 88),Z4704,Z7834,(R u88 Z1218 88)⟩,⟨Z2089,Z5482,Z2089,Z2089⟩,⟨(R u113 Z2946 113),(R Z6216 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3848,(R Z7197 u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1370,(R (R Z5069 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2313,(R Z5671 u36 36),Z2313,Z2313⟩,⟨Z3101,Z6430,Z3101,Z3101⟩⟩,⟨⟨Z685,Z4188,(R (R Z7351 u94 94) u118 118),Z685⟩,⟨Z1525,Z5192,Z1525,Z1525⟩,⟨(R u49 Z2522 49),(R Z5846 u106 106),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3244 63),Z6556,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3517,Z6706,(R u65 Z26 65)⟩,⟨Z1038,(R Z4488 u106 106),(R Z7696 u94 94),Z1038⟩,⟨(R u102 Z1901 102),(R (R Z5303 u20 20) u84 84),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2757,Z6067,Z2757,Z2757⟩⟩,⟨⟨Z261,Z3710,(R Z6912 u82 82),Z261⟩,⟨Z1257,Z4764,Z1257,Z1257⟩,⟨Z2141,(R (R Z5535 u96 96) u106 106),Z2141,Z2141⟩,⟨Z2984,Z6246,Z2984,Z2984⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z3882,(R Z7233 u82 82),(R u76 (R u74 Z486 74) 76)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5105 u36 36),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2348,(R (R Z5733 u96 96) u106 106),Z2348,Z2348⟩,⟨Z3122,Z6471,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4212 u20 20) u84 84) u96 96),(R Z7481 u118 118),(R u15 Z728 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,Z5934,Z2541,Z2541⟩,⟨(R u127 Z3262 127),Z6584,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3575,(R Z6759 u82 82),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1074,(R (R Z4564 u36 36) u106 106),(R Z7731 u94 94),Z1074⟩,⟨Z1989,Z5334,Z1989,Z1989⟩,⟨(R u63 Z2824 63),Z6092,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3759,Z6970,(R u102 Z288 102)⟩,⟨Z1288,(R Z4819 u106 106),Z1288,Z1288⟩,⟨Z2212,(R Z5571 u106 106),Z2212,Z2212⟩,⟨(R Z3016 u106 106),Z6278,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4006 u96 96),(R Z7253 u82 82),(R u79 Z550 79)⟩,⟨Z1490,Z5135,Z1490,Z1490⟩,⟨(R u102 Z2383 102),(R (R Z5771 u36 36) u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3164 127),(R Z6496 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4250 u20 20) u84 84),Z7592,(R u79 Z751 79)⟩,⟨(R u102 Z1750 102),(R (R (R Z5236 u20 20) u84 84) u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2597 49),Z5984,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3295 127),Z6615,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,Z6824,(R u65 Z129 65)⟩,⟨Z1141,(R Z4653 u106 106),Z7763,Z1141⟩,⟨(R u104 Z2065 104),(R (R Z5375 u36 36) u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6191 u82 82) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,Z7000,(R u79 Z344 79)⟩,⟨Z1318,(R Z4885 u106 106),Z1318,Z1318⟩,⟨Z2254,(R Z5607 u96 96),Z2254,Z2254⟩,⟨(R u127 Z3062 127),Z6336,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z616 76),Z4142,(R Z7289 u82 82),(R u76 Z616 76)⟩,⟨Z1508,(R Z5165 u106 106),Z1508,Z1508⟩,⟨Z2454,Z5824,Z2454,Z2454⟩,⟨Z3209,(R (R Z6527 u94 94) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4340,(R Z7640 u94 94),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1812,(R (R Z5257 u20 20) u84 84),Z1812,Z1812⟩,⟨Z2658,Z6011,Z2658,Z2658⟩,⟨Z3353,Z6663,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,Z6691,(R u1 Z9 1)⟩,⟨Z943,(R Z4432 u36 36),Z7679,Z943⟩,⟨(R u104 Z1863 104),(R (R Z5289 u20 20) u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2707 49),Z6051,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3666,Z6859,(R u65 Z221 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4714,Z7839,(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2105,(R Z5514 u106 106),Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R Z6222 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3861,(R Z7215 u82 82),(R u1 Z423 1)⟩,⟨Z1388,Z5074,Z1388,Z1388⟩,⟨Z2326,(R Z5689 u106 106),Z2326,Z2326⟩,⟨Z3109,Z6438,Z3109,Z3109⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4196 u20 20) u84 84),Z7391,(R Z694 u10 10)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5197 u20 20) u84 84) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z5853,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),(R Z6562 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R Z6712 u118 118),(R u65 Z30 65)⟩,⟨Z1051,Z4498,(R Z7718 u94 94),Z1051⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5308 u20 20) u84 84),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2775,Z6072,Z2775,Z2775⟩⟩,⟨⟨(R Z271 u38 38),Z3725,(R Z6916 u82 82),(R Z271 u38 38)⟩,⟨Z1264,(R (R Z4770 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2148,(R Z5539 u96 96),Z2148,Z2148⟩,⟨Z2990,Z6254,Z2990,Z2990⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z3903,(R Z7237 u82 82),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u76 Z1436 76),Z5111,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2354,(R Z5746 u96 96),Z2354,Z2354⟩,⟨(R u63 Z3128 63),Z6476,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4222 u20 20) u84 84),Z7572,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5223 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),Z5956,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),Z6591,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3587,(R Z6782 u94 94),(R u1 Z89 1)⟩,⟨Z1082,(R Z4580 u36 36),Z7740,Z1082⟩,⟨(R u104 Z2004 104),(R Z5352 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),Z6099,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3763,Z6977,(R u102 Z292 102)⟩,⟨Z1293,(R Z4842 u106 106),Z1293,Z1293⟩,⟨Z2229,Z5576,Z2229,Z2229⟩,⟨(R u63 Z3025 63),(R Z6286 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4024 u106 106),(R Z7260 u82 82),(R u79 Z557 79)⟩,⟨(R Z1494 u94 94),(R (R Z5141 u96 96) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2390,(R Z5775 u36 36),Z2390,Z2390⟩,⟨Z3177,(R Z6503 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z755 79),Z4260,Z7611,(R u79 Z755 79)⟩,⟨Z1782,(R (R Z5242 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u113 Z2621 113),Z5990,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3318,Z6620,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3620,Z6828,(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1154 u24 24),(R Z4660 u106 106),(R Z7768 u118 118),(R Z1154 u24 24)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5392,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6196 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3817,Z7026,(R Z375 u40 40)⟩,⟨Z1341,Z4897,Z1341,Z1341⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5633 u106 106),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3080,Z6402,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z634 15),(R Z4161 u106 106),(R Z7321 u94 94),(R u15 Z634 15)⟩,⟨Z1512,(R Z5172 u106 106),Z1512,Z1512⟩,⟨(R Z2478 u40 40),Z5831,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3226 u94 94),Z6535,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4356,Z7644,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R (R (R Z5262 u20 20) u84 84) u96 96),Z1817,Z1817⟩,⟨(R (R Z2671 u20 20) u36 36),Z6016,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3375,(R Z6668 u118 118),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z6696 u118 118),(R u1 Z18 1)⟩,⟨Z963,Z4452,Z7684,Z963⟩,⟨Z1885,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1885,Z1885⟩,⟨(R u49 Z2719 49),Z6056,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,Z6873,(R u65 Z232 65)⟩,⟨Z1235,Z4726,(R Z7844 u118 118),Z1235⟩,⟨(R Z2130 u106 106),(R Z5522 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2966,(R (R Z6227 u82 82) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3873,(R Z7222 u82 82),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1393,(R Z5081 u106 106),Z1393,Z1393⟩,⟨Z2338,(R (R (R Z5710 u36 36) u96 96) u106 106),Z2338,Z2338⟩,⟨Z3113,(R Z6450 u94 94),Z3113,Z3113⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4200 u20 20) u84 84),(R Z7432 u118 118),(R u74 Z702 74)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5203 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z5865,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),Z6567,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,Z6721,(R u1 Z38 1)⟩,⟨Z1058,(R Z4522 u96 96),(R Z7723 u94 94),Z1058⟩,⟨(R u102 Z1957 102),(R (R Z5312 u20 20) u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2779 u38 38),Z6082,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z276,Z3735,(R Z6935 u94 94),Z276⟩,⟨Z1273,(R (R (R Z4774 u20 20) u36 36) u84 84),Z1273,Z1273⟩,⟨(R Z2162 u10 10),(R Z5546 u36 36),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3002,Z6262,Z3002,Z3002⟩⟩,⟨⟨Z512,Z3970,(R (R Z7242 u82 82) u94 94),Z512⟩,⟨Z1454,(R Z5116 u96 96),Z1454,Z1454⟩,⟨Z2361,(R Z5751 u96 96),Z2361,Z2361⟩,⟨(R u63 Z3139 63),Z6484,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4232 u20 20) u84 84),(R Z7578 u94 94),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z5966,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3270 63),(R Z6596 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,(R Z6807 u94 94),(R u1 Z104 1)⟩,⟨Z1086,Z4628,Z7755,Z1086⟩,⟨(R u104 Z2013 104),Z5362,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2849 127),(R Z6174 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3769,(R Z6982 u94 94),(R u15 Z308 15)⟩,⟨Z1301,(R Z4858 u96 96),Z1301,Z1301⟩,⟨Z2237,(R Z5587 u96 96),Z2237,Z2237⟩,⟨(R u63 Z3037 63),Z6298,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4036,(R Z7278 u82 82),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1499,(R Z5147 u96 96),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5785 u36 36),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3194,(R Z6515 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z762 15),(R Z4272 u96 96),(R Z7630 u118 118),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),(R (R Z5246 u20 20) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2632 113),Z5996,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,Z6626,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3637,(R Z6834 u94 94),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u88 Z1161 88),(R Z4672 u106 106),Z7790,(R u88 Z1161 88)⟩,⟨(R u104 Z2073 104),Z5404,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2912,(R Z6202 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3829,Z7031,(R (R Z379 u24 24) u40 40)⟩,⟨Z1349,(R (R Z5060 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u76 Z2277 76),(R Z5655 u96 96),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3088,Z6410,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z648 79),Z4168,Z7338,(R u79 Z648 79)⟩,⟨Z1516,(R Z5177 u106 106),Z1516,Z1516⟩,⟨(R u104 Z2498 104),(R Z5838 u106 106),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3232 63),Z6540,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4378 u96 96),Z7649,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1849 104),(R (R (R Z5266 u20 20) u84 84) u96 96),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2684,(R Z6023 u118 118),Z2684,Z2684⟩,⟨Z3395,Z6675,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z6700,(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z4470 u96 96),(R Z7691 u94 94),(R Z967 u84 84)⟩,⟨(R Z1894 u38 38),(R (R Z5298 u20 20) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),Z6062,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3699,(R Z6904 u82 82),(R u65 Z239 65)⟩,⟨Z1247,Z4754,Z7850,Z1247⟩,⟨Z2135,Z5528,Z2135,Z2135⟩,⟨Z2977,(R Z6232 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R Z7228 u82 82),(R u65 Z447 65)⟩,⟨Z1401,Z5094,Z1401,Z1401⟩,⟨Z2343,(R (R Z5725 u96 96) u106 106),Z2343,Z2343⟩,⟨Z3118,Z6456,Z3118,Z3118⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4208 u20 20) u84 84),(R (R Z7442 u94 94) u118 118),(R u74 Z715 74)⟩,⟨(R Z1627 u24 24),(R (R Z5207 u20 20) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2535 113),(R Z5887 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3258 127),Z6572,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3561,(R Z6751 u82 82),(R u1 Z45 1)⟩,⟨Z1065,(R Z4542 u96 96),(R Z7727 u94 94),Z1065⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5327,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2814 63),Z6087,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z283 102),Z3745,Z6959,(R u102 Z283 102)⟩,⟨Z1283,(R (R Z4782 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2193,Z5562,Z2193,Z2193⟩,⟨(R Z3012 u106 106),Z6272,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3992,(R (R (R Z7246 u82 82) u94 94) u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1465,(R Z5128 u36 36),Z1465,Z1465⟩,⟨(R u102 Z2376 102),(R Z5764 u36 36),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3153 127),Z6490,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4240 u20 20) u84 84),(R Z7585 u94 94),(R u79 Z747 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5232 u20 20) u84 84),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2570 113),Z5978,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3274 63),Z6610,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3602,(R Z6818 u94 94),(R u65 Z118 65)⟩,⟨Z1096,Z4648,Z7759,Z1096⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5368 u96 96),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2859,(R Z6184 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R (R Z6990 u94 94) u118 118),(R u79 Z331 79)⟩,⟨(R Z1311 u10 10),Z4877,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2242,(R (R Z5598 u36 36) u96 96),Z2242,Z2242⟩,⟨(R u127 Z3051 127),Z6314,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R (R Z4124 u20 20) u84 84),(R Z7284 u82 82),(R u76 (R u74 Z606 74) 76)⟩,⟨Z1504,(R Z5152 u36 36),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5819 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3198,(R Z6520 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4302,(R Z7635 u94 94),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1799,(R (R Z5253 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2636 113),Z6006,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,Z6655,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3644,(R Z6838 u94 94),(R u76 Z185 76)⟩,⟨Z1171,Z4688,Z7811,Z1171⟩,⟨Z2083,Z5430,Z2083,Z2083⟩,⟨(R u49 Z2929 49),(R Z6211 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3842,(R (R Z7177 u82 82) u94 94),(R u104 Z392 104)⟩,⟨Z1357,(R (R Z5065 u20 20) u84 84),Z1357,Z1357⟩,⟨(R u76 Z2288 76),(R Z5659 u96 96),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3094,Z6415,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z659 79),Z4176,(R Z7347 u94 94),(R u79 Z659 79)⟩,⟨Z1520,Z5187,Z1520,Z1520⟩,⟨(R u49 Z2511 49),(R Z5842 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),Z6549,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z888 u20 20),(R Z4396 u106 106),Z7662,(R Z888 u20 20)⟩,⟨Z1854,(R (R (R Z5271 u20 20) u36 36) u84 84),Z1854,Z1854⟩,⟨(R Z2695 u84 84),(R Z6034 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3452,Z6680,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,Z6686,(R u1 Z6 1)⟩,⟨(R Z938 u20 20),Z4417,(R Z7676 u118 118),(R Z938 u20 20)⟩,⟨Z1860,(R (R (R Z5276 u20 20) u36 36) u84 84),Z1860,Z1860⟩,⟨Z2700,Z6040,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3661,Z6845,(R u1 Z200 1)⟩,⟨(R u88 Z1224 88),Z4708,(R Z7835 u118 118),(R u88 Z1224 88)⟩,⟨Z2096,Z5487,Z2096,Z2096⟩,⟨(R u113 Z2947 113),(R Z6218 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z3849,(R Z7198 u82 82),Z406⟩,⟨Z1371,(R (R Z5070 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2317,Z5681,Z2317,Z2317⟩,⟨Z3105,Z6432,Z3105,Z3105⟩⟩,⟨⟨Z691,(R (R Z4190 u20 20) u84 84),(R Z7352 u94 94),Z691⟩,⟨Z1526,(R (R Z5194 u20 20) u84 84),Z1526,Z1526⟩,⟨(R u49 Z2524 49),(R Z5848 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3247 63),Z6558,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,Z6708,(R u65 Z27 65)⟩,⟨Z1044,Z4492,(R Z7701 u94 94),Z1044⟩,⟨(R u102 Z1905 102),(R (R Z5304 u20 20) u84 84),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2764,Z6068,Z2764,Z2764⟩⟩,⟨⟨Z268,Z3718,(R Z6913 u82 82),Z268⟩,⟨Z1259,Z4765,Z1259,Z1259⟩,⟨Z2142,(R Z5536 u96 96),Z2142,Z2142⟩,⟨Z2986,Z6248,Z2986,Z2986⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z3884,(R Z7234 u82 82),(R u76 (R u74 Z488 74) 76)⟩,⟨(R u76 Z1423 76),(R Z5108 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2349,(R (R Z5734 u96 96) u106 106),Z2349,Z2349⟩,⟨Z3123,Z6472,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4214 u20 20) u36 36) u84 84),(R Z7484 u118 118),(R u15 Z730 15)⟩,⟨Z1659,(R (R Z5220 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u49 Z2542 49),Z5939,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),Z6586,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,(R (R Z6762 u82 82) u118 118),(R u65 Z68 65)⟩,⟨Z1075,(R Z4568 u36 36),Z7736,Z1075⟩,⟨Z1990,Z5339,Z1990,Z1990⟩,⟨(R u63 Z2826 63),(R Z6094 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3760,(R Z6971 u94 94),(R u102 Z289 102)⟩,⟨Z1289,Z4820,Z1289,Z1289⟩,⟨Z2217,Z5572,Z2217,Z2217⟩,⟨(R Z3017 u106 106),Z6280,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4012 u36 36),(R Z7254 u82 82),(R u79 Z551 79)⟩,⟨Z1491,Z5137,Z1491,Z1491⟩,⟨Z2384,(R (R Z5772 u36 36) u106 106),Z2384,Z2384⟩,⟨(R u127 Z3165 127),(R Z6499 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4251 u20 20) u84 84),Z7593,(R u79 Z752 79)⟩,⟨(R u102 Z1751 102),(R (R (R Z5237 u20 20) u36 36) u84 84),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2598 49),(R Z5986 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3296 127),Z6616,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,Z6825,(R u65 Z130 65)⟩,⟨Z1142,(R Z4654 u106 106),Z7765,Z1142⟩,⟨(R u104 Z2066 104),(R Z5376 u36 36),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6192 u82 82) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3811,Z7005,(R u79 Z346 79)⟩,⟨(R u74 Z1324 74),(R Z4887 u106 106),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R Z2263 u36 36),(R (R Z5610 u36 36) u106 106),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3063 127),Z6338,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R Z4146 u96 96),(R (R Z7290 u82 82) u118 118),Z618⟩,⟨Z1509,Z5166,Z1509,Z1509⟩,⟨(R Z2475 u40 40),Z5826,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3215,(R (R Z6528 u94 94) u118 118),Z3215,Z3215⟩⟩,⟨⟨Z811,(R Z4344 u106 106),(R (R Z7641 u94 94) u118 118),Z811⟩,⟨Z1813,(R (R (R (R Z5258 u20 20) u36 36) u84 84) u96 96),Z1813,Z1813⟩,⟨(R Z2668 u36 36),Z6012,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3357,Z6664,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3467,Z6692,(R u1 Z10 1)⟩,⟨Z960,Z4440,(R Z7680 u118 118),Z960⟩,⟨Z1864,(R (R Z5290 u20 20) u84 84),Z1864,Z1864⟩,⟨(R u49 Z2712 49),Z6052,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3668,Z6869,(R u65 Z225 65)⟩,⟨(R (R u88 Z1232 88) u96 96),Z4716,(R Z7840 u118 118),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2107,Z5517,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z6223 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3864,(R (R Z7216 u82 82) u94 94),(R u1 Z424 1)⟩,⟨Z1389,Z5075,Z1389,Z1389⟩,⟨Z2327,(R Z5692 u106 106),Z2327,Z2327⟩,⟨Z3110,(R Z6442 u118 118),Z3110,Z3110⟩⟩,⟨⟨Z695,(R (R Z4197 u20 20) u84 84),(R Z7423 u94 94),Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5198 u20 20) u36 36) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z5856,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3251 127),(R Z6563 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R Z6714 u82 82),(R u65 Z32 65)⟩,⟨Z1052,Z4500,(R Z7719 u94 94),Z1052⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5309 u20 20) u84 84),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2776 u38 38),Z6078,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3726,(R Z6921 u94 94),(R Z272 u38 38)⟩,⟨Z1265,(R (R Z4771 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2150,(R Z5541 u96 96),Z2150,Z2150⟩,⟨Z2992,Z6255,Z2992,Z2992⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R (R Z3907 u20 20) u84 84),(R (R Z7238 u82 82) u94 94),(R u76 (R u74 Z499 74) 76)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5112,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2355,(R Z5747 u96 96),Z2355,Z2355⟩,⟨(R u63 Z3136 63),Z6478,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4224 u20 20) u84 84),Z7573,(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5224 u20 20) u84 84) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z5962 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),Z6592,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,Z6783,(R u1 Z90 1)⟩,⟨Z1083,(R Z4584 u36 36),Z7743,Z1083⟩,⟨(R u104 Z2007 104),(R Z5356 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2841 127),(R Z6170 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3764,Z6979,(R u102 Z293 102)⟩,⟨Z1295,Z4848,Z1295,Z1295⟩,⟨Z2230,Z5577,Z2230,Z2230⟩,⟨(R u63 Z3031 63),(R Z6288 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4028,(R Z7261 u82 82),(R u76 (R u74 Z593 74) 76)⟩,⟨(R Z1495 u94 94),(R Z5142 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u102 Z2394 102),(R Z5779 u36 36),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3182,(R Z6504 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z757 79),Z4266,Z7623,(R u79 Z757 79)⟩,⟨Z1783,(R (R Z5243 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u113 Z2622 113),Z5991,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3319,(R Z6622 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3632,(R Z6829 u94 94),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1156 88),(R Z4664 u106 106),Z7782,(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5398 u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u88 Z2903 88),(R Z6198 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3823,Z7028,(R (R Z376 u24 24) u40 40)⟩,⟨Z1343,(R (R Z5057 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2274,(R Z5634 u106 106),Z2274,Z2274⟩,⟨Z3085,Z6404,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z645 79),(R Z4162 u106 106),Z7322,(R u79 Z645 79)⟩,⟨Z1513,(R Z5173 u106 106),Z1513,Z1513⟩,⟨(R Z2479 u40 40),Z5832,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6536,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4368,Z7646,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1845 104),(R (R (R Z5263 u20 20) u84 84) u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6018,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3378,Z6670,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z6697,(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z4456,(R Z7685 u118 118),(R Z964 u84 84)⟩,⟨Z1886,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1886,Z1886⟩,⟨(R u113 Z2738 113),(R Z6058 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,Z6877,(R u65 Z233 65)⟩,⟨Z1236,Z4728,Z7845,Z1236⟩,⟨(R Z2131 u106 106),(R Z5525 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2968,(R (R Z6228 u82 82) u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3874,(R Z7223 u82 82),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1394,Z5083,Z1394,Z1394⟩,⟨Z2339,(R (R Z5713 u36 36) u96 96),Z2339,Z2339⟩,⟨Z3114,(R Z6452 u94 94),Z3114,Z3114⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4202 u20 20) u84 84),(R Z7439 u94 94),(R u74 Z704 74)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5204 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z5869,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3255 127),Z6568,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3557,Z6727,(R u1 Z39 1)⟩,⟨Z1059,(R (R Z4525 u96 96) u106 106),(R Z7724 u94 94),Z1059⟩,⟨(R u102 Z1959 102),Z5313,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2806,Z6083,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z277 102),Z3739,Z6941,(R u102 Z277 102)⟩,⟨Z1274,(R (R (R Z4777 u20 20) u84 84) u106 106),Z1274,Z1274⟩,⟨Z2189,(R Z5547 u36 36),Z2189,Z2189⟩,⟨Z3004,Z6263,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z524 15),Z3978,(R (R Z7243 u82 82) u94 94),(R u15 Z524 15)⟩,⟨Z1455,(R Z5120 u106 106),Z1455,Z1455⟩,⟨Z2364,(R (R Z5761 u36 36) u106 106),Z2364,Z2364⟩,⟨(R u63 Z3140 63),(R Z6486 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4234 u20 20) u84 84),(R Z7582 u94 94),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5229 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),Z5967,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3271 63),Z6600,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z6808,(R u65 Z115 65)⟩,⟨Z1093,Z4632,Z7756,Z1093⟩,⟨Z2029,(R (R Z5363 u36 36) u96 96),Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R Z6175 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3771,(R Z6987 u94 94),(R u15 Z309 15)⟩,⟨Z1303,(R (R Z4861 u36 36) u106 106),Z1303,Z1303⟩,⟨Z2238,(R Z5591 u106 106),Z2238,Z2238⟩,⟨(R u127 Z3045 127),Z6310,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R Z4121 u20 20) u84 84),(R Z7279 u82 82),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1501,(R Z5149 u36 36),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5788 u36 36),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3195,(R Z6516 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z766 15),Z4282,(R Z7632 u118 118),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),(R (R (R Z5247 u20 20) u84 84) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2633 113),Z5998,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,Z6627,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3639,(R Z6835 u94 94),(R u76 Z172 76)⟩,⟨(R u88 Z1162 88),Z4676,Z7793,(R u88 Z1162 88)⟩,⟨(R u104 Z2075 104),Z5408,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u49 Z2920 49),(R Z6203 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3830,(R Z7034 u118 118),(R u88 Z382 88)⟩,⟨Z1350,(R (R Z5061 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u76 Z2278 76),(R (R Z5656 u96 96) u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3089,Z6411,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z656 79),Z4170,Z7342,(R u79 Z656 79)⟩,⟨Z1517,Z5179,Z1517,Z1517⟩,⟨Z2503,(R Z5839 u106 106),Z2503,Z2503⟩,⟨(R u63 Z3233 63),Z6546,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z885 u20 20),(R Z4384 u36 36),(R Z7650 u118 118),(R Z885 u20 20)⟩,⟨(R u104 Z1850 104),(R (R (R Z5267 u20 20) u84 84) u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2687,(R Z6024 u118 118),Z2687,Z2687⟩,⟨Z3397,Z6676,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R Z6702 u118 118),(R u65 Z23 65)⟩,⟨Z969,(R Z4476 u36 36),(R Z7692 u94 94),Z969⟩,⟨(R Z1896 u38 38),(R (R Z5299 u20 20) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),Z6063,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z3701,(R Z6905 u82 82),Z244⟩,⟨Z1248,Z4756,(R Z7851 u118 118),Z1248⟩,⟨Z2137,Z5529,Z2137,Z2137⟩,⟨Z2978,Z6234,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z449 65),Z3879,(R Z7229 u82 82),(R u65 Z449 65)⟩,⟨Z1407,Z5102,Z1407,Z1407⟩,⟨Z2344,(R Z5726 u96 96),Z2344,Z2344⟩,⟨Z3119,Z6459,Z3119,Z3119⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z4209 u20 20) u84 84) u96 96),Z7448,(R Z721 u94 94)⟩,⟨(R Z1628 u24 24),(R (R Z5208 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2536 113),Z5891,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3259 127),Z6579,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,(R Z6752 u82 82),(R u65 Z62 65)⟩,⟨Z1070,(R Z4546 u96 96),(R (R Z7728 u94 94) u118 118),Z1070⟩,⟨(R u102 Z1968 102),Z5328,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2815 63),Z6088,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z284,Z3746,(R Z6960 u94 94),Z284⟩,⟨Z1285,(R (R Z4783 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2203,(R Z5566 u106 106),Z2203,Z2203⟩,⟨Z3013,Z6274,Z3013,Z3013⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4000,(R (R Z7247 u82 82) u94 94),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1467,(R Z5131 u106 106),Z1467,Z1467⟩,⟨Z2377,(R (R Z5768 u36 36) u106 106),Z2377,Z2377⟩,⟨(R u127 Z3154 127),Z6492,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4244 u20 20) u84 84),(R (R Z7586 u94 94) u118 118),(R u79 Z748 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5233 u20 20) u84 84),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2575 113),Z5980,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),Z6611,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z6819,(R u65 Z126 65)⟩,⟨(R u88 Z1105 88),(R Z4649 u106 106),Z7760,(R u88 Z1105 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5369 u96 96),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2860,(R Z6186 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),Z3794,(R Z6991 u94 94),(R u79 Z340 79)⟩,⟨(R Z1312 u10 10),Z4879,(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2243,(R (R Z5601 u96 96) u106 106),Z2243,Z2243⟩,⟨(R u127 Z3056 127),Z6318,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z4126,(R (R Z7285 u82 82) u118 118),(R u76 (R u74 Z607 74) 76)⟩,⟨Z1505,(R Z5153 u36 36),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5821 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3200,(R Z6522 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z786 79),Z4312,(R Z7637 u94 94),(R u79 Z786 79)⟩,⟨Z1800,(R (R Z5254 u20 20) u84 84),Z1800,Z1800⟩,⟨Z2645,Z6007,Z2645,Z2645⟩,⟨Z3328,Z6656,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3645,Z6840,(R Z190 u84 84)⟩,⟨Z1181,Z4692,Z7814,Z1181⟩,⟨Z2084,Z5446,Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R Z6212 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3843,(R Z7183 u82 82),(R u88 Z393 88)⟩,⟨Z1364,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1364,Z1364⟩,⟨(R Z2289 u106 106),(R Z5660 u96 96),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3096,Z6416,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z660 79),Z4178,(R Z7348 u94 94),(R u79 Z660 79)⟩,⟨Z1521,Z5188,Z1521,Z1521⟩,⟨(R u49 Z2514 49),(R Z5843 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),Z6551,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z889,Z4400,Z7664,Z889⟩,⟨(R u104 Z1855 104),(R (R (R Z5272 u20 20) u36 36) u84 84),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2696 u84 84),(R Z6035 u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3455,(R Z6682 u118 118),Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35629 ok35629)
